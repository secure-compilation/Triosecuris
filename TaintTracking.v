Set Warnings "-notation-overridden,-parsing,-deprecated-hint-without-locality".
From Stdlib Require Import Strings.String.
From SECF Require Import Maps.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import Arith.EqNat.
From Stdlib Require Import Arith.PeanoNat.
From Stdlib Require Import Lia.
From Stdlib Require Import List. Import ListNotations.
Set Default Goal Selector "!".

From QuickChick Require Import QuickChick Tactics.
Import QcNotation QcDefaultNotation. Open Scope qc_scope.
Require Export ExtLib.Structures.Monads.
Require Import ExtLib.Data.List.
Import MonadNotation.
From Stdlib Require Import String.
From SECF Require Import ListMaps MapsFunctor MiniCET Utils TestingSemantics.
Require Import Stdlib.Classes.EquivDec.


Notation t_apply := ListTotalMap.t_apply.

Definition reg_id := string.
Definition mem_addr := nat.

Definition taint : Type := list (reg_id + mem_addr).

#[export] Instance showTaint : Show (reg_id + mem_addr) :=
  {show := fun x =>
     match x with
     | inl x => show x
     | inr a => show a
     end}.

Definition sum_eqb (s1 s2 : (reg_id + mem_addr)) : bool :=
  match s1, s2 with
  | inl x1, inl x2 => String.eqb x1 x2
  | inr x1, inr x2 => Nat.eqb x1 x2
  | _, _ => false
  end.

Definition join_taints t1 t2 := remove_dupes sum_eqb (t1 ++ t2).

Module TaintTracking (Import ST: Semantics ListTotalMap).

Definition tcptr := taint.
Definition treg := ListTotalMap.t string taint.
Definition tamem := list taint.
Definition tstk := list tcptr.

Definition tcfg := (tcptr * treg * tamem * tstk)%type.
Definition input_st : Type := ST.cfg * tcfg * taint.



Variant output_st (A : Type) : Type :=
  | RStep : A -> obs -> input_st -> output_st A
  | RError : obs -> input_st -> output_st A
  | RTerm : obs -> input_st -> output_st A.

Record evaluator (A : Type) : Type := mkEvaluator
  { evaluate : input_st -> output_st A }.



Definition interpreter: Type := evaluator unit.


#[export] Instance monadEvaluator: Monad evaluator :=
  { ret := fun A value => mkEvaluator A (fun (ist : input_st) => RStep A value [] ist);
    bind := fun A B e f =>
      mkEvaluator B (fun (ist : input_st) =>
        match evaluate A e ist with
        | RStep _ value os1 ist'  =>
            match evaluate B (f value) ist' with
            | RStep _ value os2 ist'' => RStep B value (os1 ++ os2) ist''
            | RError _ os2 ist'' => RError B (os1 ++ os2) ist''
            | RTerm _ os2 ist'' => RTerm B (os1 ++ os2) ist''
            end
        | RError _ os ist' => RError B os ist'
        | RTerm _ os ist' => RTerm B os ist'
        end
      )
  }.

Definition _calc_taint_op (a: operand) (tr: treg) : taint :=
  match a with
  | ANum _ | FPtr _ => []
  | AId x => t_apply tr x
  end.

Definition _calc_taint_exp (e: exp) (tr: treg) : taint :=
  match e with
  | AOp a => _calc_taint_op a tr
  | ABin _ a1 a2 => join_taints (_calc_taint_op a1 tr) (_calc_taint_op a2 tr)
  | ACTIf a1 a2 a3 => join_taints (_calc_taint_op a1 tr)
                                 (join_taints (_calc_taint_op a2 tr) (_calc_taint_op a3 tr))
  end.

Variant taint_ctx :=
  | CMem (n: nat)
  | CDefault.

(* YF: I think we can remove taint stack as we either way use tmem for stack *)
Definition taint_step (i: inst) (c: ST.cfg) (tc: tcfg) (tobs: taint) (tctx: taint_ctx) : option (tcfg * taint) :=
  let '(pc, rs, m) := c in
  let '(tpc, trs, tm, ts) := tc in
  match i with
  | <{ skip }> | <{ ctarget }> | <{ jump _ }> | <{ exit }> =>
      match tctx with
      | CDefault => Some (tc, tobs)
      | _ => None
      end
  | <{ x := e }> =>
      match tctx with
      | CDefault =>
          let te := (_calc_taint_exp e trs) in
          let tx := join_taints te tpc in
          let tc' := (tpc, (x !-> tx; trs), tm, ts) in
          Some (tc', tobs)
      | _ => None
      end
  | <{ x <- div e1, e2 }> =>
      match tctx with
      | CDefault =>
        let te1 := _calc_taint_exp e1 trs in
        let te2 := _calc_taint_exp e2 trs in
        let tx := join_taints (join_taints te1 te2) tpc in
        let tc' := (tpc, (x !-> tx; trs), tm, ts) in
        let tobs' := join_taints tobs (join_taints (join_taints te1 te2) tpc) in (* YF: We add the taints of v1 and v2, since the actual observation would be [ODiv v1 v2], right? *)
        Some (tc', tobs')
      | _ => None
      end
  | <{ branch e to l }> =>
      match tctx with
      | CDefault =>
          let te := (_calc_taint_exp e trs) in
          let tpc' := join_taints te tpc in
          let tc' := (tpc', trs, tm, ts) in
          let tobs' := join_taints tobs tpc' in
          Some (tc', tobs')
      | _ => None
      end
  | <{ x <- load[e] }> =>
      match tctx with
      | CMem n =>
          let te := (_calc_taint_exp e trs) in
          let tv := nth n tm [] in
          let tx := (join_taints (join_taints te tv) tpc) in
          let tc' := (tpc, (x !-> tx; trs), tm, ts) in
          let tobs' := (join_taints (join_taints te tpc) tobs) in
          Some (tc', tobs')
      | _ => None
      end
  | <{ store[e] <- e' }> =>
      match tctx with
      | CMem n =>
          let te := (_calc_taint_exp e trs) in (* *)
          let te' := (_calc_taint_exp e' trs) in
          (* YF: why don't we join the taint of "pc" and "te'" to tm[n], but just overwrite it? *)
          let tm_val := join_taints (* (join_taints te te') *) te' tpc in (* YH: te is actually need for tm_val? let's remove te and run the tests to see. *)
          (* YF: Here -------------------|||||| *)
          let tc' := (tpc, trs, upd n tm tm_val, ts) in
          let tobs' := join_taints (join_taints te tpc) tobs in
          Some (tc', tobs')
      | _ => None
      end
  | <{ call e }> =>
      (* sequentially does <{{ store[sp + 1] <- pc + 1; sp := 1 + sp }}> with call *)
      match tctx with
      | CMem _sp =>
          let te := (_calc_taint_exp e trs) in
          (* The pc and sp are added to observations later, and observations are the only sink *)
          let tsp := join_taints (t_apply trs "sp"%string) tpc in (* "sp" is also leaked *)
          let ts' := tpc :: ts in
          let tpc' := join_taints te tpc in
          let tc' := (tpc', ("sp"%string !-> tsp ; trs), upd _sp tm tpc, ts') in (* remove tainted call stack ts and ts' *)
          let tobs' := join_taints (t_apply trs "sp"%string) (join_taints tobs tpc') in
          Some (tc', tobs')
      | _ => None
      end
  | <{ ret }> =>
      (* sequentially does <{{ pc <- load[sp]; sp := sp - 1 }}> with ret *)
      match tctx with
      | CMem _sp =>
          let tv := nth _sp tm [] in
          let tsp := t_apply trs "sp"%string in
          let tpc' := join_taints tv (hd [] ts) in (* remove tainted call stack ts *)
          let tsp' := join_taints tsp tpc in
          let ts' := tl ts in
          let tc' := (tpc', ("sp"%string !-> tsp' ; trs), tm, ts') in
          (* [ORet pc' sp] leaks both the return address and the stack pointer *)
          let tobs' := join_taints tsp (join_taints tobs tpc') in
          Some (tc', tobs')
      | _ => None
      end
  end.


Definition get_ctx (rs: ST.reg) (i: inst) : option taint_ctx  :=
  match i with
  | <{ x <- load[e] }> => n <- to_nat (ST.eval rs e);;
                        Some (CMem n)
  | <{ store[e] <- e' }> => n <- to_nat (ST.eval rs e);;
                          Some (CMem n)
  (* We read at sp when calling *)
  | <{ ret }> => n <- to_nat (t_apply rs "sp"%string);;
                          Some (CMem n)
  (* We write at sp + 1 when calling *)
  | <{ call e }> => n <- to_nat (t_apply rs "sp"%string);;
                          Some (CMem (S n))
  | _ => Some CDefault
  end.

(* The call stack is in memory: a [ret] is final when the slot "sp" points at
   holds no return address (see [MiniCET.ret_addr]). *)
(* Definition final_cfg (p: prog) (c: ST.cfg) : bool :=
  let '(pc, rs, m) := c in
  match ST.fetch p pc with
  | Some i => match i with
             | IRet => match MCC.ret_addr rs m with
                      | Some _ => false
                      | None => true
                      end
             | _ => false
             end
  | None => false
  end. *)

Definition step_taint_track (p: prog) : evaluator unit :=
  mkEvaluator _ (fun (ist : input_st) =>
    let '(c, tc, tobs) := ist in
    let '(pc, rs, m) := c in
    let '(tpc, trs, tm, ts) := tc in
    match ST.step p (S_Running c) with
    | (S_Running c', os) =>
        match (ST.fetch p pc) with
        | Some i => match get_ctx rs i with
                   | Some tctx => match taint_step i c tc tobs tctx with
                                 | Some (tc', tobs') => RStep _ tt os (c', tc', tobs')
                                 | _ => RError _ [] ist
                                 end
                   | _ => RError _ [] ist
                   end
        | _ => RError _ [] ist
        end
    | (S_Term, []) => RTerm _ [] ist
    | _ => RError _ [] ist
    end).

Variant exec_result : Type :=
  | ETerm (st: input_st) (os: obs)
  | EError (st: input_st) (os: obs)
  | EOutOfFuel (st: input_st) (os: obs).

Fixpoint steps_taint_track (f: nat) (p: prog) (ist: input_st) (os: obs) : exec_result :=
  match f with
  | O => EOutOfFuel ist os
  | S f' =>
      match evaluate unit (step_taint_track p) ist with
      | RTerm _ os' ist' => ETerm ist' (os ++ os')
      | RError _ os' ist' => EError ist' (os ++ os')
      | RStep _ _ os' ist' => steps_taint_track f' p ist' (os ++ os')
      end
  end.

Fixpoint _init_taint_mem (vals: list val) (n: nat) : tamem :=
  match vals with
  | [] => []
  | h :: vals' => ([inr n]) :: _init_taint_mem vals' (S n)
  end.

(* One taint per cell, heap and stack alike. *)
Definition init_taint_mem (m: mem) : tamem :=
  _init_taint_mem m.(memory) 0.

Definition taint_tracking (f : nat) (p : prog) (c: cfg)
  : option (obs * list string * list nat) :=
  let '(pc, rs, m) := c in
  let tpc := [] in
  let trs := ([], map (fun x => (x,[@inl reg_id mem_addr x])) (map_dom (snd rs))) in
  let tm := init_taint_mem m in
  let ts := [] in
  let tc := (tpc, trs, tm, ts) in
  let ist := (c, tc, []) in
  match (steps_taint_track f p ist []) with
  | ETerm (_, _, tobs) os | EOutOfFuel (_, _, tobs) os =>
      let (ids, mems) := split_sum_list tobs in
      Some (os, remove_dupes String.eqb ids,
                remove_dupes Nat.eqb mems)
  | _ => None
  end.

End TaintTracking.
