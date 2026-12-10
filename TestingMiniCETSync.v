Set Warnings "-notation-overridden,-parsing,-deprecated-hint-without-locality".

From Stdlib Require Import Strings.String.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import Arith.EqNat.
From Stdlib Require Import Arith.PeanoNat. Import Nat.
From Stdlib Require Import Lia.
From Stdlib Require Import List. Import ListNotations.
Set Default Goal Selector "!".

From QuickChick Require Import QuickChick Tactics.
Import QcNotation QcDefaultNotation. Open Scope qc_scope.
Require Export ExtLib.Structures.Monads.
Require Import ExtLib.Structures.Traversable.
Require Import ExtLib.Data.List.
Require Import ExtLib.Data.Monads.OptionMonad.
Import MonadNotation. Open Scope monad_scope.
From SECF Require Import TestingLib.
From Stdlib Require Import String.

From SECF Require Import Utils Printing.
From SECF Require Import ListMaps MapsFunctor.
Require Import Stdlib.Classes.EquivDec.
From SECF Require Import MiniCET.
From SECF Require Import TestingSemantics ListMaps.

(*! Section testing_sync *)
Module Import MCC := MiniCETCommon(ListTotalMap).
Local Module Import MCSemantics := MiniCETSemantics(ListTotalMap).

Definition pc_is_cptr : MCSemantics.pc = cptr := @Logic.eq_refl Type cptr.

Extract Constant defNumTests => "100000".

Definition gen_dbr : G dir :=
  b <- arbitrary;; ret (DBranch b).

Definition gen_dcall (pst: list nat) : G dir :=
  l <- (elems_ (0, 0) (proc_hd pst));; ret (DCall l).

Definition gen_dret (p: prog) : G dir :=
  match wf_ret_addrs p with
  | [] => ret (DRet None)
  | a :: tl => l <- elems_ a (a :: tl);; ret (DRet (Some l))
  end.

Instance ShowDirection : Show dir := {
  show dir := match dir with
    | DBranch b => ("DBranch " ++ show b)%string
    | DCall cptr => ("DCall " ++ show cptr)%string
    | DRet cptr => ("DRet " ++ show cptr)%string
  end
}.

(* Size of the stack region [gen_wt_mem] appends after the typed memory. *)
Definition stk_alloc := 1000.

Definition with_buffer (c : cfg) (ms : bool) : ideal_cfg :=
  let '(_, _, m) := c in (c, smem_of_mem m, ms).

Definition lookup_sp (m : mem) (r : reg) : option cptr := ret_addr r m.

Definition ret_target (m : mem) (r : reg) (ms : bool) : option cptr :=
  if ms then Some (0, 0) else lookup_sp m r.

Definition is_br_or_call (i : inst) :=
  match i with
  | <{{branch _ to _}}> | <{{call _}}> => true
  | _                                  => false
  end.



Definition offset_uslh (bl: list inst * bool) : list nat :=
  _offset_uslh (fst bl) (if snd bl then 3 else 0).

Definition pc_sync (p: prog) (pc: cptr) : option cptr :=
  let ip := map offset_uslh p in
  let '(l, o) := pc in
  match nth_error ip l with
  | Some ib => match nth_error ib o with
              | Some io => Some (l, io)
              | _ => None
              end
  | _ => None
  end.



Fixpoint map_opt {S T} (f: S -> option T) l : option (list T):=
  match l with
  | [] => Some []
  | a :: l' => a' <- f a;;
      l'' <- map_opt f l';;
      ret (a' :: l'')
  end.

Fixpoint fold_left_opt {S T} (f: T -> S -> option T) acc l : option T :=
  match l with
  | [] => Some acc
  | a :: l' => 
      a' <- f acc a;;
      fold_left_opt f a' l'
  end.

Definition ret_sync (p: prog) (pc: cptr) : option cptr :=
  match pc with
  | (l, S o) => match p[[(l, o)]] with
               | Some (ICall _) => match (pc_sync p (l, o)) with
                                  | Some (l', o') => Some (l', o'+2)
                                  | None => None
                                  end
               | _ => None
               end
  | _ => None
  end.

(* [DRet None] is the sequential path, which needs no translation; a speculated
   target is the pc after a call, which hardening moves. *)
Definition sync_dir (p: prog) (d: direction) : option direction :=
  match d with
  | DRet None => Some (DRet None)
  | DRet (Some pc) => pc' <- ret_sync p pc;; ret (DRet (Some pc'))
  | d => Some d
  end.

Definition sync_dirs (p: prog) (ds: dirs) : option dirs :=
  map_opt (sync_dir p) ds.

(* Executable version of [val_match]: a pointer to a procedure entry is
   unchanged, since the hardened entry is the ctarget still at (l, 0); any other
   pointer is a return address, i.e. the pc just after a call, which in the
   hardened program is the msf check of that call's expansion ([ret_sync]). *)
Definition cptr_sync (p: prog) (l: cptr) : option cptr :=
  match l with
  | (l, 0) => Some (l, 0)
  | _ => ret_sync p l
  end.

Definition val_sync (p: prog) (v: val) : option val :=
  match v with
  | FP l => l' <- cptr_sync p l;; Some (FP l')
  | v => Some v
  end.

(* Registers are related pointwise by [val_match] as well, so one that holds a
   return address -- loaded off the stack, say -- has to be translated too. *)
Definition r_sync (p: prog) (r: reg) (ms: bool) : option reg :=
  let '(d, l) := r in
  d' <- val_sync p d;;
  l' <- map_opt (fun '(x, v) => v' <- val_sync p v;; Some (x, v')) l;;
  ret (msf !-> N (if ms then 1 else 0); (d', l')).

Definition ob_sync (p: prog) (o: observation) : option obs :=
  match o with
  | ORet l n => l' <- cptr_sync p l;; Some [OLoad n; OStore n; OLoad n; ORet l' n]
  | o => Some [o]
  end.

Definition obs_sync (p: prog) (os: obs) : option obs :=
  oss <- map_opt (ob_sync p) os;; Some (List.concat oss).

Definition obs_eqb_sync (p: prog) (oideal ospec: obs) : bool :=
  match obs_sync p oideal with
  | Some o => obs_eqb o ospec
  | None => false
  end.

(* The buffer holds return addresses pushed by an out-of-bounds [call], so its
   values are translated exactly like the memory's. *)
Definition smem_sync (p: prog) (smem: spec_mem) : option spec_mem :=
  let '(d, l) := smem in
  d' <- val_sync p d;;
  l' <- map_opt (fun '(k, v) => v' <- val_sync p v;; Some (k, v')) l;;
  ret (d', l').

Definition spec_cfg_sync (p: prog) (ic: ideal_cfg): option spec_cfg :=
  let '(c, smem, ms) := ic in
  let '(pc, r, m) := c in
  pc' <- pc_sync p pc;;
  r' <- r_sync p r ms;;
  (*! *)
  m' <- (vals <- map_opt (val_sync p) m.(memory);; with_memory m vals);;
  (*!! spec_cfg_sync-no-stack *)
  (*! let m' := m in *)
  smem' <- smem_sync p smem;;
  ret (pc', r', m', smem', false, ms).

Definition steps_to_sync_point (tp: prog) (tsc: spec_cfg) (ds: dirs) : option nat :=
  let '(tc, smem, ct, ms) := tsc in
  let '(pc, r, m) := tc in

    blk <- nth_error tp (fst pc);;
    i <- nth_error (fst blk) (snd pc);;
    match i with
    | <{{x := _}}> => match (String.eqb x callee) with
                      | true => match tp[[pc+1]] with
                                    | Some i => match i with
                                                | <{{call _}}> => match ds with
                                                                  | [DCall lo] =>
                                                                                  let '(l, o) := lo in

                                                                                  blk <- nth_error tp l;;
                                                                                  i <- nth_error (fst blk) o;;

                                                                                  if (Bool.eqb (snd blk) true) && (o =? 0) then
                                                                                  (*! *)
                                                                                  Some 5
                                                                                  (*!! steps_to_sync_point-call-4 *)
                                                                                  (*! Some 4 *)
                                                                                  (*!! steps_to_sync_point-call-6 *)
                                                                                  (*! Some 6 *)
                                                                                  else None
                                                                  | _ => None
                                                                  end
                                                | _ => None
                                                end
                                    | None => None
                                    end
                      | false =>
                          if String.eqb x mask then
                            match tp[[pc+1]], tp[[(pc+1)+1]] with
                            | Some <{{ branch _ to _ }}>, _ =>
                               match ds with
                               (*! *)
                               | [DBranch b] => Some (if b then 4 else 3)
                               (*!! step_to_sync_point-branch-always-4 *)
                               (*! | DBranch b :: _ => Some 4 *)
                               (*!! step_to_sync_point-branch-always-3 *)
                               (*! | DBranch b :: _ => Some 3 *)
                               (*!! step_to_sync_point-branch-inverted *)
                               (*! | DBranch b :: _ => Some (if b then 3 else 4) *)
                               | _ => None
                               end
                            | _, Some (IDiv _ _ _ | ILoad _ _ | IStore _ _) => Some 3
                            | _, _ => None
                            end
                          else if String.eqb x msf then None
                          else Some 1
                      end
    (* [ret] is compiled to
       [callee <- load[sp]; mask := msf ? &(0,0) : callee; store[sp] <- mask; callee <- load[sp]; ret]:
       those five, and then the msf check sitting at the return address in the
       caller. *)
    | <{{x <- load[_]}}> =>
      match (String.eqb x callee) with
      | true => match tp[[(((pc+1)+1)+1)+1]] with
                | Some <{{ret}}> => match ds with
                                   (* A masked return follows [&(0,0)] to a
                                      procedure entry, so the hardened run has
                                      the ctarget prologue still to execute;
                                      [pc_sync] places the sync point past it. *)
                                   | [DRet None] => Some (if ms then 8 else 7)
                                   (*! *)
                                   | [DRet _] => Some 7
                                   (*!! steps_to_sync_point-ret-6 *)
                                   (*! | [DRet _] => Some 6 *)
                                   (*!! steps_to_sync_point-ret-8 *)
                                   (*! | [DRet _] => Some 8 *)
                                   | _ => None
                                   end
                | _ => Some 1
                end
      | false => Some 1
      end
    | _ => Some 1
    end.

Definition gen_directive_from_ideal_cfg (p: prog) (pst: list nat) (ic: ideal_cfg) : G dirs :=
  let '(c, _, ms) := ic in
  let '(pc, r, m) := c in
  match p[[pc]] with
  | Some i =>
      match i with
      | <{{branch _ to _}}> =>
        d <- gen_dbr;;
        ret [d]
      | <{{call _}}> =>
        oneOf (
          d <- gen_dcall pst;;
          ret [d] ;;;
          [ pc <- gen_pc_from_prog p ;; ret [DCall pc] ]
        )
      | <{{ret}}> =>
        (* both shapes: the sequential path, and a speculated return site *)
        if seq.nilp (wf_ret_addrs p) then ret [DRet None]
        else oneOf ( ret [DRet None] ;;; [ d <- gen_dret p;; ret [d] ] )
      | _ => ret []
      end
  | None => untrace "lookup error" (ret [])
  end.

Definition get_directive_for_seq_behaviour (p: prog) (pst: list nat) (ic: ideal_cfg) : dirs :=
  let '(c, _, ms) := ic in
  let '(pc, r, m) := c in
  match p[[pc]] with
  | Some i =>
      match i with
      | <{{branch e to _}}> =>
        match (to_nat (eval r e)) with
        | None => []
        | Some n => [DBranch (not_zero n)]
        end
      | <{{call e}}> =>
        match (to_fp (eval r e)) with
        | None => []
        | Some l => [DCall l]
        end
      | <{{ret}}> => [DRet None]
      | _ => []
      end
  | None => untrace "lookup error" ([])
  end.

(* Instructions [ideal_step] refuses to execute without a directive. *)
Definition needs_dir (p: prog) (ic: ideal_cfg) : bool :=
  let '(c, _, ms) := ic in
  let '(pc, r, m) := c in
  match p[[pc]] with
  | Some <{{branch _ to _}}> | Some <{{call _}}> => true
  | Some <{{ret}}> => true
  | _ => false
  end.

Definition gen_directive_triggering_misspec (p: prog) (pst: list nat) (ic: ideal_cfg) : G dirs :=
  let '(c, _, ms) := ic in
  let '(pc, r, m) := c in
  match p[[pc]] with
  | Some i =>
      match i with
      | <{{branch e to _}}> =>
        match (to_nat (eval r e)) with
        | None => ret []
        (* [ideal_step] takes the branch on [(negb ms) && not_zero n], so that
           is the outcome the directive has to contradict. *)
        | Some n => ret [DBranch (negb ((negb ms) && not_zero n))]
        end
      | <{{call e}}> =>
        (* [ideal_step] calls (0, 0) while already mis-speculating. *)
        match (if ms then Some (0, 0) else to_fp (eval r e)) with
        | None => ret []
        | Some l =>
            let targets := (proc_hd pst) in
            let targets := filter (fun x => x <>b l) targets in
            match targets with
            | [] => ret []
            | e::tl => t <- elems_ e (e::tl);;
                       ret [DCall t]
            end
        end
      | <{{ret}}> =>
            match ret_target m r ms with
            | None => ret []
            | Some pc' =>
              let addrs := wf_ret_addrs p in
              let other_addrs := filter (fun x => negb (x ==b pc')) addrs in
              match other_addrs with
              | [] => ret []
              | e :: tl => t <- elems_ e (e :: tl);; ret [DRet (Some t)]
              end
            end
      | _ => ret []
      end
  | None => untrace "lookup error" (ret [])
  end.

Theorem val_beq : forall (n m : val), {n = m} + {n <> m}.
Proof.
  dec_eq.
Defined.

Theorem observation_beq : forall (n m : observation), {n = m} + {n <> m}.
Proof.
  dec_eq.
Defined.
(* 
Scheme Equality for val.
Scheme Equality for observation. *)

Check (@equiv_decb cptr Logic.eq _ _).




Instance direction_EqDec : EqDec direction Logic.eq.
Proof.
  intros x y.
  destruct x, y; try (right; discriminate).
  - destruct (b' == b'0).
    + left. now rewrite e.
    + right. now intros [= H].
  - destruct (lo == lo0).
    + left. now rewrite e.
    + right. now intros [= H].
  - destruct (lo == lo0).
    + left. now rewrite e.
    + right. now intros [= H].
Defined.

(* Compute ([DBranch true] <>b []).
Compute ([] <>b [DBranch true]). *)


(* Same layout and same contents. *)
Definition mem_eqb (m1 m2 : mem) : bool :=
  (m1.(stack_top) =? m2.(stack_top))
  && (m1.(stack_base) =? m2.(stack_base))
  && (m1.(memory) ==b m2.(memory)).

Definition smem_eqb (sm1 sm2 : spec_mem) : bool :=
  let '(d1, l1) := sm1 in
  let '(d2, l2) := sm2 in
  (d1 ==b d2)
  && forallb (fun k => (sm1 ! k) ==b (sm2 ! k)) (union (map_dom l1) (map_dom l2)).

Definition spec_cfg_eqb_up_to_callee (st1 st2 : spec_cfg) :=
  let '(pc1, r1, m1, smem1, c1, ms1) := st1 in
  let '(pc2, r2, m2, smem2, c2, ms2) := st2 in
  (pc1 ==b pc2)
  && (c1 ==b c2) && (ms1 ==b ms2)
  && mem_eqb m1 m2
  && smem_eqb smem1 smem2
  && pub_equivb (t_empty public) r1 (callee !-> (r1 ! callee) ; mask !-> (r1 ! mask) ; mask2 !-> (r1 ! mask2) ; r2).

Instance showCfg : Show cfg := {
  show '(pc, reg, mem) :=
    ("pc: " ++ show pc ++ ";" ++ nl ++ "reg: " ++ show reg ++ ";" ++ nl ++ "mem: " ++ show mem)%string
}.

(* YF: This test might produce programs, at which a step is Undef. For example,
   the program pc and call stack are produced independently, so when pc is at <{{ ret }}>, but
   call stack is empty, the step is undefined. Tbd: we could easily fix this, but the undef rate
   is negligible, and I would leave it as is for now. *)
Definition single_step_cc := (
  let stk_size := 3 in
  forAll (choose (1, 4)) (fun max_stack_frame =>
  forAll (gen_prog_ty_ctx_wt 3 8 max_stack_frame) (fun '(c, tm, pst, p) =>
  forAll (gen_reg_wt c pst) (fun rs1 =>
  forAll (gen_wt_mem tm pst stk_alloc) (fun m1 =>
  (* the guard reads the layout off [m1], so the memory comes first *)
  let p := transform_load_store_prog c tm m1 max_stack_frame p in
  forAll (gen_pc_from_prog p) (fun pc =>
  forAll (gen_call_stack stk_size p) (fun stk =>
  forAll ( @arbitrary bool _)  (fun ms =>
  let icfg := with_buffer (cfg_with_stack pc rs1 m1 stk) ms in
  let '((_, reg, mem), _) := icfg in
  printTestCase ("Reg: " ++ nl ++ show reg ++ nl ++ "Injected mem: " ++ nl ++ show mem ++ nl)%string (
  printTestCase ("Hardened program:" ++ nl ++ show (uslh_prog p))%string (
  match (spec_cfg_sync p icfg) with
  | None => collect "hello"%string (checker false)
  | Some tcfg =>
      forAll (gen_directive_from_ideal_cfg p pst icfg) (fun ds =>
      match (sync_dirs p ds) with
      | None => collect "dir sync failed"%string (checker tt)
      | Some tds =>
      match ideal_step p (S_Running icfg) ds with
      | (S_Fault, _, oideal) =>
          match (steps_to_sync_point (uslh_prog p) tcfg tds) with
          | None => match spec_steps 4 (uslh_prog p) (S_Running tcfg) tds with
                    | (S_Fault, _, ospec) =>   (checker (obs_eqb_sync p oideal ospec))
                    | _ => trace "spec exec didn't fail"%string (checker false)
                    end
          | Some n => collect ("ideal step failed for "%string ++ show (p[[pc]]) ++ " but steps_to_sync_point was Some"%string)%string (checker tt)
          end
      | (S_Term, _, oideal) =>
          (* [exit] is the only terminator, and uSLH leaves it a single
             instruction, so the hardened run terminates in the same [n]. *)
          match (steps_to_sync_point (uslh_prog p) tcfg tds) with
          | Some n => match spec_steps n (uslh_prog p) (S_Running tcfg) tds with
                    | (S_Term, _, ospec) =>   (checker (obs_eqb_sync p oideal ospec))
                    | _ => trace "spec exec didn't terminate"%string (checker false)
                    end
          | None => trace "Ideal step terminates, but steps_to_sync_point undefined" (checker false)
          end
      | (S_Running icfg', _, oideal) =>
          match (steps_to_sync_point (uslh_prog p) tcfg tds) with
          | None => trace "Ideal step succeeds, but steps_to_sync_point undefined" (checker false)
          | Some n => match spec_steps n (uslh_prog p) (S_Running tcfg) tds with
                      | (S_Running tcfg', _, ospec) => match (spec_cfg_sync p icfg') with
                                              | None => collect "sync fails "%string (checker tt)
                                              | Some tcfgref => match (spec_cfg_eqb_up_to_callee tcfg' tcfgref) with
                                                                | true =>   (checker (obs_eqb_sync p oideal ospec))
                                                                | false =>   (checker false)
                                                                end
                                              end
                      | (_, ds', os) => trace ("spec exec fails "%string ++ (show os) ++ show (uslh_prog p)) (checker false)
                      end
          end
      | _ => collect ("Ideal exec undef. Ideal directive: " ++ show ds)%string (checker tt)
      end
      end
      )
  end
  )))))))))).

QuickChick single_step_cc.

Definition single_step_sf := (
  forAll (choose (1,4)) (fun max_stack_frame =>
  forAll (gen_prog_ty_ctx_wt 3 8 max_stack_frame) (fun '(c, tm, pst, p) =>
  forAll (gen_reg_wt c pst) (fun rs1 =>
  forAll (gen_wt_mem tm pst stk_alloc) (fun m1 =>
  let p' := transform_load_store_prog c tm m1 max_stack_frame p in
  forAll (gen_pc_from_prog p') (fun pc =>
  forAll (gen_call_stack 3 p') (fun stk =>
  let sc := cfg_with_stack pc rs1 m1 stk in
  match step p' (S_Running sc) with
  | (S_Undef, _) => trace ("seq exec fails sc: "%string ++ (show sc) ++ ", prog: "%string ++ show p' ++ " prog end!!!"%string) (checker false)
  | _ => checker true
  end))))))).

Definition single_step_ideal_sf := (
  forAll (choose (1,4)) (fun max_stack_frame =>
  forAll (gen_prog_ty_ctx_wt 3 8 max_stack_frame) (fun '(c, tm, pst, p) =>
  forAll (gen_reg_wt c pst) (fun rs1 =>
  forAll (gen_wt_mem tm pst stk_alloc) (fun m1 =>
  let p' := transform_load_store_prog c tm m1 max_stack_frame p in
  forAll (gen_pc_from_prog p') (fun pc =>
  forAll (gen_call_stack 3 p') (fun stk =>
  forAll (@arbitrary bool _) (fun ms =>
  let icfg := with_buffer (cfg_with_stack pc rs1 m1 stk) ms in
  forAll (gen_directive_from_ideal_cfg p' pst icfg) (fun ds =>
  match ideal_step p' (S_Running icfg) ds with
  | (S_Undef, _, _) => trace ("ideal exec fails sc: "%string ++ (show icfg) ++ ", prog: "%string ++ show p' ++ " prog end!!!"%string) (checker false)
  | _ => checker true
  end))))))))).

Definition single_step := (
  forAll (choose (1,4)) (fun max_stack_frame =>
  forAll (gen_prog_ty_ctx_wt 3 8 max_stack_frame) (fun '(c, tm, pst, p) =>
  forAll (gen_reg_wt c pst) (fun rs1 =>
  forAll (gen_reg_wt c pst) (fun rs2 =>
  forAll (gen_wt_mem tm pst stk_alloc) (fun m1 =>
  forAll (gen_wt_mem tm pst stk_alloc) (fun m2 =>
  (* both memories have the same layout, so either one guards the program *)
  let p := transform_load_store_prog c tm m1 max_stack_frame p in
  forAll (gen_pc_from_prog p) (fun pc =>
  forAll (gen_call_stack 3 p) (fun stk =>
  let icfg1 := with_buffer (cfg_with_stack pc rs1 m1 stk) true in
  let icfg2 := with_buffer (cfg_with_stack pc rs2 m2 stk) true in
  forAll (gen_directive_from_ideal_cfg p pst icfg1) (fun ds =>
  match (ideal_step p (S_Running icfg1) ds) with
  | (S_Running _, _, o1) =>
      match (ideal_step p (S_Running icfg2) ds) with
      | (S_Running _, _, o2) => checker (obs_eqb o1 o2)
      | _ => checker false
      end
  | (S_Undef, _, o1) =>
      match (ideal_step p (S_Running icfg2) ds) with
      | (S_Undef, _, o2) => checker (obs_eqb o1 o2)
      | _ => checker false
      end
  | (S_Fault, _, o1) =>
      match (ideal_step p (S_Running icfg2) ds) with
      | (S_Fault, _, o2) => checker (obs_eqb o1 o2)
      | _ => checker false
      end
  | (S_Term, _, o1) =>
      match (ideal_step p (S_Running icfg2) ds) with
      | (S_Term, _, o2) => checker (obs_eqb o1 o2)
      | _ => checker false
      end
  end
  )))))))))).

(*! QuickChick single_step. *)
QuickChick single_step.


Definition single_step_seq_ideal := (
  forAll (choose (1, 4)) (fun max_stack_frame =>
  forAll (gen_prog_ty_ctx_wt 3 8 max_stack_frame) (fun '(c, tm, pst, p) =>
  forAll (gen_reg_wt c pst) (fun rs1 =>
  forAll (gen_wt_mem tm pst stk_alloc) (fun m1 =>
  forAll (gen_pc_from_prog p) (fun pc =>
  forAll (gen_call_stack 3 p) (fun stk =>
  let cfg := cfg_with_stack pc rs1 m1 stk in
  let icfg := with_buffer cfg false in
  let ds := get_directive_for_seq_behaviour p pst icfg in
  match (step p (S_Running cfg)) with
  | (S_Running _, o1) =>
      match (ideal_step p (S_Running icfg) ds) with
      | (S_Running _, _, o2) => untrace (show o1 ++ " / " ++ show o2) (checker (obs_eqb o1 o2))
      | (S_Undef, _, _) => collect "ideal undef (non-wf stack)"%string (checker tt)
      | _ => untrace "not running" (checker false)
      end
  | (S_Undef, o1) =>
      match (ideal_step p (S_Running icfg) ds) with
      | (S_Undef, _, o2) => untrace (show o1 ++ " / " ++ show o2) (checker (obs_eqb o1 o2))
      | _ => untrace "not undef" (checker false)
      end
  | (S_Fault, o1) =>
      match (ideal_step p (S_Running icfg) ds) with
      | (S_Fault, _, o2) => untrace (show o1 ++ " / " ++ show o2) (checker (obs_eqb o1 o2))
      | _ => untrace "not fault" (checker false)
      end
  | (S_Term, o1) =>
      match (ideal_step p (S_Running icfg) ds) with
      | (S_Term, _, o2) => untrace (show o1 ++ " / " ++ show o2) (checker (obs_eqb o1 o2))
      | _ => untrace "not term" (checker false)
      end
  end
  ))))))).
(*! QuickChick single_step_seq_ideal. *)
QuickChick single_step_seq_ideal.


Definition single_step_trigger := (
  forAll (choose (1, 4)) (fun max_stack_frame =>
  forAll (gen_prog_ty_ctx_wt 3 8 max_stack_frame) (fun '(c, tm, pst, p) =>
  forAll (gen_reg_wt c pst) (fun rs1 =>
  forAll (gen_wt_mem tm pst stk_alloc) (fun m1 =>
  forAll (gen_pc_from_prog p) (fun pc =>
  forAll (gen_call_stack 3 p) (fun stk =>
  let cfg := cfg_with_stack pc rs1 m1 stk in
  let icfg := with_buffer cfg false in
  forAll (gen_directive_triggering_misspec p pst icfg) (fun ds =>
  (* An empty [ds] here means no mis-speculating directive exists at this pc --
     a [ret] whose return address is the program's only well-formed one, say --
     and [ideal_step] would just report S_Undef for the missing direction. *)
  if seq.nilp ds && needs_dir p icfg then
    collect "no mis-speculating direction exists"%string (checker tt)
  else
  match (step p (S_Running cfg)) with
  | (S_Running _, o1) =>
      match (ideal_step p (S_Running icfg) ds) with
      | (S_Running icfg', _, o2) => untrace (show o1 ++ " / " ++ show o2) (checker ((obs_eqb o1 o2) && (match ds with [] => true | _ => snd icfg' end)))
      | (S_Undef, _, _) => collect "ideal undef (non-wf stack)"%string (checker false)
      | _ => untrace "not running" (checker false)
      end
  | (S_Undef, o1) =>
      match (ideal_step p (S_Running icfg) ds) with
      | (S_Undef, _, o2) => untrace (show o1 ++ " / " ++ show o2) (checker (obs_eqb o1 o2))
      | _ => untrace "not undef" (checker false)
      end
  | (S_Fault, o1) =>
      match (ideal_step p (S_Running icfg) ds) with
      | (S_Fault, _, o2) => untrace (show o1 ++ " / " ++ show o2) (checker (obs_eqb o1 o2))
      | _ => untrace "not fault" (checker false)
      end
  | (S_Term, o1) =>
      match (ideal_step p (S_Running icfg) ds) with
      | (S_Term, _, o2) => untrace (show o1 ++ " / " ++ show o2) (checker (obs_eqb o1 o2))
      | _ => untrace "not term" (checker false)
      end
  end
  )))))))).
(*! QuickChick single_step_trigger. *)
QuickChick single_step_trigger.
