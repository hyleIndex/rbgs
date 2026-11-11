Require Import Stdlib.FSets.FMapPositive.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Lists.ListSet.
Require Import Stdlib.PArith.PArith.
Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Relations.Relation_Operators.

Require Import models.EffectSignatures.
Require Import LinCCAL.
Require Import LTS.
Require Import Lang.
Require Import Semantics.
Require Import TPSimulationSet.
Require Import CompLin.
Require Import models.simlin.AtomicLTS.
Require Import models.view.ViewLift.

Require Import examples.Common.ThreadDomain.
Require Import examples.Common.IndexedFamilySpec.
Require Import examples.WriteSnapshot.WriteSnapshotSpec.
Require Import examples.WriteSnapshot.WeakWriteSnapshotSpec.
Require Import examples.WriteSnapshot.WriteSnapshotTraces.
Require Import examples.View.TicketTowerSpecs.
Require Import examples.View.WSSeqLock.
Require Import examples.View.WSSeqLockProof.


(** * The double collect over view-based SeqLocks separates the weak and the strong write-snapshot specifications

    For the domain [D2] of threads [1] and [2] and two different values
    [a] and [b], the module [WSSeqLockImpl.ws_impl D2] over the cells
    ([WSSeqLockImpl.E D2]) is not [CompLin] against the strong
    write-snapshot specification ([WriteSnapshotSpec], layer
    [F_strong D2]), whereas it is against the weak one
    ([ws_seqlock_weak], from [WSSeqLockProof.MWSSeqLockLinearizable]).
    Two traces of the module witness this; in both, thread [1] returns
    [[a]] and thread [2] returns [[b]]:

    - [ws_seqlock_not_strong]: the calls overlap ([sb_trace]).  Both
      threads write their cells; then each reads its own record and the
      other's initial record (store buffering).
    - [ws_seqlock_not_strong_seq]: the calls do not overlap ([seq_trace]).
      Thread [2] invokes only after thread [1] has returned, and reads
      thread [1]'s initial record: thread [2] has no earlier
      operation on that cell, and its read may take a timestamp below
      thread [1]'s write.  So the module fails the strong specification
      already on a sequential history; any correctness condition that
      accepts only legal sequential histories of the strong specification
      rejects it (sequential consistency included).

    The traces are runs of the thread pool of [CompLin]
    ([impl_sb_trace], [impl_seq_trace]): the program of each thread
    ([prog_thread]) makes one write and one scan of the two cells, sees
    [new = old], and returns.  The strong specification rejects them by
    [WriteSnapshotTraces.sb_not_strong] and [seq_not_strong]. *)
Module WSSeqLockNotStrong.
  Import Reg LinCCALBase LTSSpec Lang Semantics CompLin.
  Import TPSimulationSet.TPSimulation.
  Import AtomicLTS ViewLift TicketTowerSpecs.
  Import IndexedFamilySpec WriteSnapshotSpec WeakWriteSnapshotSpec WriteSnapshotTraces WSSeqLockImpl.
  Import (coercions, canonicals, notations) Sig.

  Local Open Scope nat_scope.

  (** * Two threads and their cells *)

  Definition D2 : ThreadDomain.t.
  Proof.
    refine {| ThreadDomain.first_thread := 1%positive;
              ThreadDomain.other_threads := 2%positive :: nil |}.
    constructor; [intros [H | []]; discriminate | constructor; [intros [] | constructor]].
  Defined.

  Lemma family_inv_step (D : ThreadDomain.t) owner t (m : ROp)
      (rows : State (li_lts (E D))) s :
    ThreadDomain.contains D owner ->
    TMap.find owner rows = Some (Idle s) ->
    Step (li_lts (E D)) {| te_tid := t; te_ev := InvEv (@indexed_call ERec owner m) |}
      rows (TMap.add owner (Pending s t m) rows).
  Proof.
    intros Hin Hf.
    apply (step_indexed_family D CellObject
             {| te_tid := t; te_ev := InvEv (@indexed_call ERec owner m) |}
             rows (Idle s) (Pending s t m) Hin Hf).
    apply (step_inv (VStep RecP)). eapply vstep_inv. reflexivity.
  Qed.

  Lemma family_res_step (D : ThreadDomain.t) owner t (m : ROp) (r : RAr m)
      (rows : State (li_lts (E D))) s s' :
    ThreadDomain.contains D owner ->
    TMap.find owner rows = Some (Pending s t m) ->
    VStep RecP {| te_tid := t; te_ev := ResEv m r |} s s' ->
    Step (li_lts (E D)) {| te_tid := t; te_ev := ResEv (@indexed_call ERec owner m) r |}
      rows (TMap.add owner (Idle s') rows).
  Proof.
    intros Hin Hf Hv.
    apply (step_indexed_family D CellObject
             {| te_tid := t; te_ev := ResEv (@indexed_call ERec owner m) r |}
             rows (Pending s t m) (Idle s') Hin Hf).
    apply (step_res (VStep RecP)). exact Hv.
  Qed.


  (** * The trace of the implementation *)

  Section TraceSteps.
    Context {E F : Op.t} {VE : @LTS E} (M : ModuleImpl E F).

    Lemma steps_cons x y z :
      @trace_step E F VE M x y -> trace_steps M y z -> trace_steps M x z.
    Proof. intros H1 H2. eapply rt_trans; [apply rt_step; exact H1 | exact H2]. Qed.

    Lemma tr_inv s σ0 c t f :
      TMap.find t c = None ->
      @trace_step E F VE M (mkTraceConfig s σ0 c)
        (mkTraceConfig (s ++ TEvent {| te_tid := t; te_ev := InvEv f |} :: nil) σ0
           (TMap.add t (Build_ThreadState f (M f t) None) c)).
    Proof. intros Hf. apply TraceStepInv. constructor; [exact Hf | reflexivity]. Qed.

    Lemma tr_call s σ0 σ1 c t f (P : Prog E (Sig.ar f)) op k :
      P = Vis op k ->
      TMap.find t c = Some (Build_ThreadState f P None) ->
      Step VE {| te_tid := t; te_ev := InvEv op |} σ0 σ1 ->
      @trace_step E F VE M (mkTraceConfig s σ0 c)
        (mkTraceConfig s σ1 (TMap.add t (Build_ThreadState f (Vis op k) (Some op)) c)).
    Proof.
      intros -> Hf Hs. apply TraceStepU with (ev := {| te_tid := t; te_ev := InvEv op |}).
      econstructor; [exact Hf | constructor; exact Hs | reflexivity].
    Qed.

    Lemma tr_return s σ0 σ1 c t f op (k : Sig.ar op -> Prog E (Sig.ar f)) ret :
      TMap.find t c = Some (Build_ThreadState f (Vis op k) (Some op)) ->
      Step VE {| te_tid := t; te_ev := ResEv op ret |} σ0 σ1 ->
      @trace_step E F VE M (mkTraceConfig s σ0 c)
        (mkTraceConfig s σ1 (TMap.add t (Build_ThreadState f (k ret) None) c)).
    Proof.
      intros Hf Hs. apply TraceStepU with (ev := {| te_tid := t; te_ev := ResEv op ret |}).
      econstructor; [exact Hf | constructor; exact Hs | reflexivity].
    Qed.

    Lemma tr_tau s σ0 c t f (P p : Prog E (Sig.ar f)) b :
      P = Tau p -> TMap.find t c = Some (Build_ThreadState f P b) ->
      @trace_step E F VE M (mkTraceConfig s σ0 c)
        (mkTraceConfig s σ0 (TMap.add t (Build_ThreadState f p b) c)).
    Proof. intros -> Hf. apply TraceStepTau with (t := t). econstructor; [exact Hf | constructor | reflexivity]. Qed.

    Lemma tr_ret s σ0 c t f (P : Prog E (Sig.ar f)) ret :
      P = Ret ret -> TMap.find t c = Some (Build_ThreadState f P None) ->
      @trace_step E F VE M (mkTraceConfig s σ0 c)
        (mkTraceConfig (s ++ TEvent {| te_tid := t; te_ev := ResEv f ret |} :: nil) σ0
           (TMap.remove t c)).
    Proof. intros -> Hf. apply TraceStepRet. constructor; [exact Hf | reflexivity]. Qed.
  End TraceSteps.

  Section ImplTrace.
    Notation E2 := (WSSeqLockImpl.E D2).

    Lemma set_eqb_single (v : nat) : set_eqb (v :: nil) (v :: nil) = true.
    Proof. unfold set_eqb, subset_b. simpl. destruct (Nat.eq_dec v v); [reflexivity | contradiction]. Qed.

    Ltac ret_unfold :=
      match goal with |- context [bindProg (Ret ?x) ?k] => rewrite (bindRetUnfold x k) end.

    Ltac hide_body :=
      match goal with |- loopAux ?b _ = _ => let B := fresh "B" in set (B := b) end.

    (** The program of a thread of [D2]: its write, its two reads, and its
        return when the reads give [r1] and [r2]. *)
    Lemma prog_thread (v : nat) (actor : tid) (r1 r2 : nat * nat) (res : list nat) :
      match rec_val r2 with
      | Some x => set_add Nat.eq_dec x
                    (match rec_val r1 with
                     | Some y => set_add Nat.eq_dec y (empty_set nat)
                     | None => empty_set nat
                     end)
      | None => match rec_val r1 with
                | Some y => set_add Nat.eq_dec y (empty_set nat)
                | None => empty_set nat
                end
      end = res ->
      set_eqb res (set_add Nat.eq_dec v (empty_set nat)) = true ->
      exists (k0 : unit -> Prog (li_sig E2) (list nat))
             (K1 K2 : nat * nat -> Prog (li_sig E2) (list nat))
             (P3 : Prog (li_sig E2) (list nat)),
        ws_impl D2 (write_snapshot v) actor = Vis (cell_write D2 actor v) k0 /\
        k0 tt = Vis (cell_read D2 1%positive) K1 /\
        K1 r1 = Vis (cell_read D2 2%positive) K2 /\
        K2 r2 = Tau P3 /\
        P3 = Ret res.
    Proof.
      intros Hres Heqb.
      eexists. eexists. eexists. eexists.
      split; [reflexivity |].
      split.
      { unfold loop. hide_body.
        cbn beta iota delta [set_add empty_set scan foldM ThreadDomain.threads D2
                             ThreadDomain.first_thread ThreadDomain.other_threads fst snd].
        assert (Hf : set_eqb (v :: nil) (empty_set nat) = false) by reflexivity. rewrite Hf.
        unfold scan_step.
        rewrite bindVisUnfold, bindVisUnfold, loopAuxVisUnfold. subst B. reflexivity. }
      split.
      { cbn beta. ret_unfold. unfold scan_step.
        rewrite bindVisUnfold, bindVisUnfold, loopAuxVisUnfold. reflexivity. }
      split.
      { cbn beta. ret_unfold. ret_unfold. rewrite loopAuxRetUnfold. reflexivity. }
      cbn beta iota delta [fst snd]. rewrite Hres.
      cbn beta iota delta [set_add empty_set] in Heqb |- *.
      rewrite Heqb. rewrite loopAuxRetUnfold. reflexivity.
    Qed.

    (** The calls overlap: both writes come before the reads. *)
    Lemma impl_sb_trace (a b : nat) :
      @ImplTraces (li_sig E2) (@EWriteSnapshot nat) (li_lts E2) (ws_impl D2) (li_init E2)
        (sb_trace 1%positive 2%positive a b).
    Proof.
      destruct (prog_thread a 1%positive (pair 1%nat a) (pair 0%nat 0%nat) (a :: nil)
                  eq_refl (set_eqb_single a))
        as (k0 & K1 & K2 & P3 & E0 & E1 & E2' & E3 & E4).
      destruct (prog_thread b 2%positive (pair 0%nat 0%nat) (pair 1%nat b) (b :: nil)
                  eq_refl (set_eqb_single b))
        as (l0 & L1 & L2 & Q3 & F0 & F1 & F2 & F3 & F4).
      assert (H1 : ThreadDomain.contains D2 1%positive) by (left; reflexivity).
      assert (H2 : ThreadDomain.contains D2 2%positive) by (right; left; reflexivity).
      unfold ImplTraces. do 2 eexists.
      (* the two invocations *)
      eapply steps_cons; [apply tr_inv with (t := 1%positive) (f := write_snapshot a); reflexivity |].
      eapply steps_cons; [apply tr_inv with (t := 2%positive) (f := write_snapshot b); reflexivity |].
      (* thread 1 writes [(1, a)] at 5 *)
      eapply steps_cons.
      { eapply tr_call with (t := 1%positive) (f := write_snapshot a); [exact E0 | reflexivity |].
        eapply family_inv_step; [exact H1 | reflexivity]. }
      eapply steps_cons.
      { eapply tr_return with (t := 1%positive) (f := write_snapshot a); [reflexivity |].
        eapply family_res_step; [exact H1 | reflexivity |].
        refine (vstep_app RecP 1%positive (rwrite 1 a) tt 5%positive (pair 1%nat a) _ _ _
                  eq_refl eq_refl _ _ _ eq_refl); [reflexivity | intros o h [] | reflexivity]. }
      (* thread 2 writes [(1, b)] at 5 *)
      eapply steps_cons.
      { eapply tr_call with (t := 2%positive) (f := write_snapshot b); [exact F0 | reflexivity |].
        eapply family_inv_step; [exact H2 | reflexivity]. }
      eapply steps_cons.
      { eapply tr_return with (t := 2%positive) (f := write_snapshot b); [reflexivity |].
        eapply family_res_step; [exact H2 | reflexivity |].
        refine (vstep_app RecP 2%positive (rwrite 1 b) tt 5%positive (pair 1%nat b) _ _ _
                  eq_refl eq_refl _ _ _ eq_refl); [reflexivity | intros o h [] | reflexivity]. }
      (* thread 1 reads its own cell at 6 *)
      eapply steps_cons.
      { eapply tr_call with (t := 1%positive) (f := write_snapshot a); [exact E1 | reflexivity |].
        eapply family_inv_step; [exact H1 | reflexivity]. }
      eapply steps_cons.
      { eapply tr_return with (t := 1%positive) (f := write_snapshot a); [reflexivity |].
        eapply family_res_step; [exact H1 | reflexivity |].
        refine (vstep_retro RecP 1%positive rread (pair 1%nat a) 6%positive _ _ _
                  eq_refl eq_refl _ _ _ eq_refl).
        - reflexivity.
        - intros o h Hin _. simpl in Hin. destruct Hin as [Heq | [] ].
          injection Heq as <- <-. reflexivity.
        - split; reflexivity. }
      (* thread 1 reads thread 2's cell at 2: the initial record *)
      eapply steps_cons.
      { eapply tr_call with (t := 1%positive) (f := write_snapshot a); [exact E2' | reflexivity |].
        eapply family_inv_step; [exact H2 | reflexivity]. }
      eapply steps_cons.
      { eapply tr_return with (t := 1%positive) (f := write_snapshot a); [reflexivity |].
        eapply family_res_step; [exact H2 | reflexivity |].
        refine (vstep_retro RecP 1%positive rread (pair 0%nat 0%nat) 2%positive _ _ _
                  eq_refl eq_refl _ _ _ eq_refl).
        - reflexivity.
        - intros o h Hin _. simpl in Hin. contradiction.
        - split; reflexivity. }
      (* thread 1 sees [new = old] and returns [[a]] *)
      eapply steps_cons; [eapply tr_tau with (t := 1%positive) (f := write_snapshot a); [exact E3 | reflexivity] |].
      eapply steps_cons; [eapply tr_ret with (t := 1%positive) (f := write_snapshot a); [exact E4 | reflexivity] |].
      (* thread 2 reads thread 1's cell at 2: the initial record *)
      eapply steps_cons.
      { eapply tr_call with (t := 2%positive) (f := write_snapshot b); [exact F1 | reflexivity |].
        eapply family_inv_step; [exact H1 | reflexivity]. }
      eapply steps_cons.
      { eapply tr_return with (t := 2%positive) (f := write_snapshot b); [reflexivity |].
        eapply family_res_step; [exact H1 | reflexivity |].
        refine (vstep_retro RecP 2%positive rread (pair 0%nat 0%nat) 2%positive _ _ _
                  eq_refl eq_refl _ _ _ eq_refl).
        - reflexivity.
        - intros o h Hin _. simpl in Hin. contradiction.
        - split; reflexivity. }
      (* thread 2 reads its own cell at 6 *)
      eapply steps_cons.
      { eapply tr_call with (t := 2%positive) (f := write_snapshot b); [exact F2 | reflexivity |].
        eapply family_inv_step; [exact H2 | reflexivity]. }
      eapply steps_cons.
      { eapply tr_return with (t := 2%positive) (f := write_snapshot b); [reflexivity |].
        eapply family_res_step; [exact H2 | reflexivity |].
        refine (vstep_retro RecP 2%positive rread (pair 1%nat b) 6%positive _ _ _
                  eq_refl eq_refl _ _ _ eq_refl).
        - reflexivity.
        - intros o h Hin _. simpl in Hin. destruct Hin as [Heq | [] ].
          injection Heq as <- <-. reflexivity.
        - split; reflexivity. }
      (* thread 2 sees [new = old] and returns [[b]] *)
      eapply steps_cons; [eapply tr_tau with (t := 2%positive) (f := write_snapshot b); [exact F3 | reflexivity] |].
      eapply steps_cons; [eapply tr_ret with (t := 2%positive) (f := write_snapshot b); [exact F4 | reflexivity] |].
      apply rt_refl.
    Qed.


    (** Thread [2] invokes after thread [1] has returned. *)
    Lemma impl_seq_trace (a b : nat) :
      @ImplTraces (li_sig E2) (@EWriteSnapshot nat) (li_lts E2) (ws_impl D2) (li_init E2)
        (seq_trace 1%positive 2%positive a b).
    Proof.
      destruct (prog_thread a 1%positive (pair 1%nat a) (pair 0%nat 0%nat) (a :: nil)
                  eq_refl (set_eqb_single a))
        as (k0 & K1 & K2 & P3 & E0 & E1 & E2' & E3 & E4).
      destruct (prog_thread b 2%positive (pair 0%nat 0%nat) (pair 1%nat b) (b :: nil)
                  eq_refl (set_eqb_single b))
        as (l0 & L1 & L2 & Q3 & F0 & F1 & F2 & F3 & F4).
      assert (H1 : ThreadDomain.contains D2 1%positive) by (left; reflexivity).
      assert (H2 : ThreadDomain.contains D2 2%positive) by (right; left; reflexivity).
      unfold ImplTraces. do 2 eexists.
      (* thread 1: the whole operation *)
      eapply steps_cons; [apply tr_inv with (t := 1%positive) (f := write_snapshot a); reflexivity |].
      eapply steps_cons.
      { eapply tr_call with (t := 1%positive) (f := write_snapshot a); [exact E0 | reflexivity |].
        eapply family_inv_step; [exact H1 | reflexivity]. }
      eapply steps_cons.
      { eapply tr_return with (t := 1%positive) (f := write_snapshot a); [reflexivity |].
        eapply family_res_step; [exact H1 | reflexivity |].
        refine (vstep_app RecP 1%positive (rwrite 1 a) tt 5%positive (pair 1%nat a) _ _ _
                  eq_refl eq_refl _ _ _ eq_refl); [reflexivity | intros o h [] | reflexivity]. }
      eapply steps_cons.
      { eapply tr_call with (t := 1%positive) (f := write_snapshot a); [exact E1 | reflexivity |].
        eapply family_inv_step; [exact H1 | reflexivity]. }
      eapply steps_cons.
      { eapply tr_return with (t := 1%positive) (f := write_snapshot a); [reflexivity |].
        eapply family_res_step; [exact H1 | reflexivity |].
        refine (vstep_retro RecP 1%positive rread (pair 1%nat a) 6%positive _ _ _
                  eq_refl eq_refl _ _ _ eq_refl).
        - reflexivity.
        - intros o h Hin _. simpl in Hin. destruct Hin as [Heq | [] ].
          injection Heq as <- <-. reflexivity.
        - split; reflexivity. }
      eapply steps_cons.
      { eapply tr_call with (t := 1%positive) (f := write_snapshot a); [exact E2' | reflexivity |].
        eapply family_inv_step; [exact H2 | reflexivity]. }
      eapply steps_cons.
      { eapply tr_return with (t := 1%positive) (f := write_snapshot a); [reflexivity |].
        eapply family_res_step; [exact H2 | reflexivity |].
        refine (vstep_retro RecP 1%positive rread (pair 0%nat 0%nat) 2%positive _ _ _
                  eq_refl eq_refl _ _ _ eq_refl).
        - reflexivity.
        - intros o h Hin _. simpl in Hin. contradiction.
        - split; reflexivity. }
      eapply steps_cons; [eapply tr_tau with (t := 1%positive) (f := write_snapshot a); [exact E3 | reflexivity] |].
      eapply steps_cons; [eapply tr_ret with (t := 1%positive) (f := write_snapshot a); [exact E4 | reflexivity] |].
      (* thread 2 invokes only now; its write is at 5 of its cell *)
      eapply steps_cons; [apply tr_inv with (t := 2%positive) (f := write_snapshot b); reflexivity |].
      eapply steps_cons.
      { eapply tr_call with (t := 2%positive) (f := write_snapshot b); [exact F0 | reflexivity |].
        eapply family_inv_step; [exact H2 | reflexivity]. }
      eapply steps_cons.
      { eapply tr_return with (t := 2%positive) (f := write_snapshot b); [reflexivity |].
        eapply family_res_step; [exact H2 | reflexivity |].
        refine (vstep_app RecP 2%positive (rwrite 1 b) tt 5%positive (pair 1%nat b) _ _ _
                  eq_refl eq_refl _ _ _ eq_refl); [reflexivity | intros o h [] | reflexivity]. }
      (* thread 2 reads thread 1's cell at 2, below thread 1's write at 5 *)
      eapply steps_cons.
      { eapply tr_call with (t := 2%positive) (f := write_snapshot b); [exact F1 | reflexivity |].
        eapply family_inv_step; [exact H1 | reflexivity]. }
      eapply steps_cons.
      { eapply tr_return with (t := 2%positive) (f := write_snapshot b); [reflexivity |].
        eapply family_res_step; [exact H1 | reflexivity |].
        refine (vstep_retro RecP 2%positive rread (pair 0%nat 0%nat) 2%positive _ _ _
                  eq_refl eq_refl _ _ _ eq_refl).
        - reflexivity.
        - intros o h Hin _. simpl in Hin. contradiction.
        - split; reflexivity. }
      eapply steps_cons.
      { eapply tr_call with (t := 2%positive) (f := write_snapshot b); [exact F2 | reflexivity |].
        eapply family_inv_step; [exact H2 | reflexivity]. }
      eapply steps_cons.
      { eapply tr_return with (t := 2%positive) (f := write_snapshot b); [reflexivity |].
        eapply family_res_step; [exact H2 | reflexivity |].
        refine (vstep_retro RecP 2%positive rread (pair 1%nat b) 6%positive _ _ _
                  eq_refl eq_refl _ _ _ eq_refl).
        - reflexivity.
        - intros o h Hin _. simpl in Hin. destruct Hin as [Heq | [] ].
          injection Heq as <- <-. reflexivity.
        - split; reflexivity. }
      eapply steps_cons; [eapply tr_tau with (t := 2%positive) (f := write_snapshot b); [exact F3 | reflexivity] |].
      eapply steps_cons; [eapply tr_ret with (t := 2%positive) (f := write_snapshot b); [exact F4 | reflexivity] |].
      apply rt_refl.
    Qed.

    (** * The results *)

    Theorem ws_seqlock_not_strong (a b : nat) :
      a <> b ->
      ~ @CompLin (li_sig E2) (li_sig (F_strong D2)) (li_lts E2) (li_lts (F_strong D2))
          (ws_impl D2) (li_init E2) (li_init (F_strong D2)).
    Proof.
      intros Hab Hcl.
      apply (sb_not_strong D2 1%positive 2%positive a b); [discriminate | exact Hab | left; reflexivity
                                                           | right; left; reflexivity |].
      apply Hcl. apply impl_sb_trace.
    Qed.

    Theorem ws_seqlock_not_strong_seq (a b : nat) :
      a <> b ->
      ~ @CompLin (li_sig E2) (li_sig (F_strong D2)) (li_lts E2) (li_lts (F_strong D2))
          (ws_impl D2) (li_init E2) (li_init (F_strong D2)).
    Proof.
      intros Hab Hcl.
      apply (seq_not_strong D2 1%positive 2%positive a b); [discriminate | exact Hab | left; reflexivity
                                                            | right; left; reflexivity |].
      apply Hcl. apply impl_seq_trace.
    Qed.

    (** Against the weak specification, the same module is linearizable. *)
    Corollary ws_seqlock_weak :
      @CompLin (li_sig E2) (li_sig (F D2)) (li_lts E2) (li_lts (F D2))
        (ws_impl D2) (li_init E2) (li_init (F D2)).
    Proof. exact (CompLin.li_correct (WSSeqLockProof.MWSSeqLockLinearizable D2)). Qed.

  End ImplTrace.

End WSSeqLockNotStrong.
