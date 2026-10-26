Require Import Stdlib.PArith.PArith.
Require Import Stdlib.Lists.List.

Require Import models.EffectSignatures.
Require Import LinCCAL.
Require Import LTS.
Require Import TPSimulationSet.
Require Import models.view.UnderlayRefinement.

Require Import examples.Common.ThreadDomain.
Require Import examples.WriteSnapshot.WriteSnapshotSpec.


(** A weak one-shot write-snapshot object.

    [WriteSnapshotSpec] (copied from upstream master) is the paper's
    interval-sequential specification: the invocation of [write_snapshot v]
    by [α] adds [α ↦ v] to the state, and the response returns exactly the
    values in the state at that point ([ws_snapshot]).  Since the state
    only grows, the results of any two responses of a run are comparable
    by inclusion ([strong_results_chain] below).

    The weak specification keeps the invocation and the errors and weakens
    the response: [write_snapshot v] by [α] may return any list [l] with

    - [In v l]: the caller's own value, and
    - [forall x, In x l -> ws_value s x]: only values written so far.

    The correctness condition stays the same ([CompLin], linearizability
    against this specification); only the specification is weaker.  It
    is weaker than the strong one: [WriteSnapshotTraces.strong_CompLin_weak]
    shows that a module that is [CompLin] against the strong specification
    is [CompLin] against this one ([snapshot_weak], [strong_step_weak] are
    the step-level facts).

    What it allows.  A response may omit the value of any other thread,
    even of a [write_snapshot] that returned before the caller invoked:
    real-time order gives no visibility.  Two overlapping calls may return
    [{a}] and [{b}] ([weak_sb_run]); the strong specification forbids
    this when [a <> b] ([strong_no_sb]).

    What it guarantees: the caller's own value, and no value that was not
    written.  Nothing about other threads' values; the module that returns
    [[v]] without reading anything meets it.  It is the specification met
    by the double collect over one view-based SeqLock record per thread
    ([examples/View/WSSeqLockProof]).  There, the cells are independent and
    unsynchronised, and a read of another thread's cell may return its
    initial record.  So the module is not [CompLin] against the strong
    specification, even on a sequential history
    ([examples/View/WSSeqLockNotStrong]). *)
Module WeakWriteSnapshotSpec.
  Import LTSSpec.
  Import LinCCALBase.
  Import TPSimulationSet.TPSimulation.
  Import WriteSnapshotSpec.

  Section Sig.
    Context {A : Type}.

    (** The weak response condition. *)
    Definition ws_weak (s : WSState A) (v : A) (l : list A) : Prop :=
      In v l /\ forall x, In x l -> ws_value s x.

    Variant StepWeakWriteSnapshot :
        @ThreadEvent (@EWriteSnapshot A) -> WSState A -> WSState A -> Prop :=
    | step_wws_inv t v s e :
        e = {| te_tid := t; te_ev := InvEv (write_snapshot v) |} ->
        TMap.find t s = None ->
        StepWeakWriteSnapshot e s (TMap.add t v s)
    | step_wws_res t v s l e :
        e = {| te_tid := t; te_ev := ResEv (write_snapshot v) l |} ->
        ws_weak s v l ->
        StepWeakWriteSnapshot e s s.

  End Sig.

  Section Spec.
    Context {A : Type}.
    Context (D : ThreadDomain.t).

    Definition VWeakWriteSnapshot : @LTS (@EWriteSnapshot A) :=
    {|
      State := WSState A;
      Step := StepWeakWriteSnapshot;
      Error := ErrorWriteSnapshot D
    |}.

  End Spec.

  Module WeakWriteSnapshotLayer.
    Section Layer.
      Context {A : Type}.
      Context (D : ThreadDomain.t).

      Definition L : layer_interface :=
        {|
          li_sig := @EWriteSnapshot A;
          li_lts := @VWeakWriteSnapshot A D;
          li_init := @ws_initial A
        |}.
    End Layer.
  End WeakWriteSnapshotLayer.

  (** * Relation to the strong specification *)

  Section Relation.
    Context {A : Type}.
    Context (D : ThreadDomain.t).

    (** A strong response by a thread whose own value is in the state is a
        weak response. *)
    Lemma snapshot_weak (s : WSState A) t v l :
      TMap.find t s = Some v -> ws_snapshot s l -> ws_weak s v l.
    Proof.
      intros Hown Hsnap. split.
      - apply (proj2 (Hsnap v)). exists t. exact Hown.
      - intros x Hx. apply (proj1 (Hsnap x)). exact Hx.
    Qed.

    Lemma strong_step_weak (s s' : WSState A) e :
      StepWriteSnapshot e s s' ->
      (forall t v l, e = {| te_tid := t; te_ev := ResEv (write_snapshot v) l |} ->
        TMap.find t s = Some v) ->
      StepWeakWriteSnapshot e s s'.
    Proof.
      intros Hstep Hown. destruct Hstep as [t v s0 e0 He Hnone | t v s0 l e0 He Hsnap].
      - eapply step_wws_inv; eauto.
      - eapply step_wws_res; [exact He |]. apply snapshot_weak with (t := t); [| exact Hsnap].
        apply (Hown t v l He).
    Qed.

    (** ** Strong results form a chain *)

    Definition ws_le (s s' : WSState A) : Prop :=
      forall t x, TMap.find t s = Some x -> TMap.find t s' = Some x.

    Lemma ws_le_refl s : ws_le s s.
    Proof. intros t x H. exact H. Qed.

    Lemma ws_le_trans s1 s2 s3 : ws_le s1 s2 -> ws_le s2 s3 -> ws_le s1 s3.
    Proof. intros H12 H23 t x H. apply H23, H12, H. Qed.

    Lemma strong_step_le e (s s' : WSState A) :
      StepWriteSnapshot e s s' -> ws_le s s'.
    Proof.
      intros Hstep. destruct Hstep as [t v s0 e0 He Hnone | t v s0 l e0 He Hsnap];
        [| apply ws_le_refl].
      intros t' x Hx. destruct (Pos.eq_dec t' t) as [-> | Hne].
      - rewrite Hx in Hnone. discriminate.
      - rewrite TMap.gso by exact Hne. exact Hx.
    Qed.

    Lemma strong_reach_le (s : WSState A) evs s' :
      UnderlayRefinement.Reach (VWriteSnapshot D) s evs s' -> ws_le s s'.
    Proof.
      induction 1 as [s | s ev s1 evs s2 Hstep Hreach IH]; [apply ws_le_refl |].
      eapply ws_le_trans; [exact (strong_step_le _ _ _ Hstep) | exact IH].
    Qed.

    (** Equal response events have equal results. *)
    Lemma ws_res_event_inv t v l t' v' l' :
      ({| te_tid := t; te_ev := ResEv (write_snapshot v) l |} : @ThreadEvent (@EWriteSnapshot A)) =
      {| te_tid := t'; te_ev := ResEv (write_snapshot v') l' |} ->
      t = t' /\ v = v' /\ l = l'.
    Proof.
      intros H. pose proof (f_equal te_tid H) as Ht. pose proof (f_equal te_ev H) as He.
      simpl in Ht, He. assert (Hv : v = v') by (injection He; auto). subst v'.
      apply LTSSpec.ResEvInversion in He. auto.
    Qed.

    Lemma strong_res_step t v l (s s' : WSState A) :
      StepWriteSnapshot {| te_tid := t; te_ev := ResEv (write_snapshot v) l |} s s' ->
      s' = s /\ ws_snapshot s l.
    Proof.
      intros Hstep. inversion Hstep as [t0 v0 s0 e0 He Hnone | t0 v0 s0 l0 e0 He Hsnap]; subst.
      - pose proof (f_equal te_ev He) as Hev. discriminate Hev.
      - destruct (ws_res_event_inv _ _ _ _ _ _ He) as (_ & _ & <-). auto.
    Qed.

    (** Every response in a run of the strong specification returns the
        values of a state reached at that point. *)
    Lemma strong_reach_res (s : WSState A) evs s' t v l :
      UnderlayRefinement.Reach (VWriteSnapshot D) s evs s' ->
      In {| te_tid := t; te_ev := ResEv (write_snapshot v) l |} evs ->
      exists sr, ws_le s sr /\ ws_le sr s' /\ ws_snapshot sr l.
    Proof.
      induction 1 as [s | s ev s1 evs s2 Hstep Hreach IH]; [intros [] |].
      intros [Heq | Hin].
      - subst ev. exists s. split; [apply ws_le_refl |].
        split; [eapply ws_le_trans; [exact (strong_step_le _ _ _ Hstep) |
                                     exact (strong_reach_le _ _ _ Hreach)] |].
        exact (proj2 (strong_res_step _ _ _ _ _ Hstep)).
      - destruct (IH Hin) as (sr & H1 & H2 & H3). exists sr.
        split; [eapply ws_le_trans; [exact (strong_step_le _ _ _ Hstep) | exact H1] |].
        auto.
    Qed.

    Lemma snapshot_le_incl (s1 s2 : WSState A) l1 l2 :
      ws_le s1 s2 -> ws_snapshot s1 l1 -> ws_snapshot s2 l2 -> incl l1 l2.
    Proof.
      intros Hle H1 H2 x Hx. apply (proj2 (H2 x)).
      destruct (proj1 (H1 x) Hx) as [t Ht]. exists t. apply Hle, Ht.
    Qed.

    (** Two states of one run are comparable, so two results are. *)
    Lemma strong_reach_two (s : WSState A) evs s' t1 v1 l1 t2 v2 l2 :
      UnderlayRefinement.Reach (VWriteSnapshot D) s evs s' ->
      In {| te_tid := t1; te_ev := ResEv (write_snapshot v1) l1 |} evs ->
      In {| te_tid := t2; te_ev := ResEv (write_snapshot v2) l2 |} evs ->
      incl l1 l2 \/ incl l2 l1.
    Proof.
      induction 1 as [s | s ev s1 evs s2 Hstep Hreach IH]; [intros [] |].
      intros Hin1 Hin2.
      destruct Hin1 as [Heq1 | Hin1]; destruct Hin2 as [Heq2 | Hin2].
      - subst ev. destruct (ws_res_event_inv _ _ _ _ _ _ Heq2) as (_ & _ & ->).
        left. apply incl_refl.
      - (* the head response reads a state below every later one *)
        subst ev. destruct (strong_reach_res _ _ _ _ _ _ Hreach Hin2) as (sr & Hle & _ & Hsnap2).
        destruct (strong_res_step _ _ _ _ _ Hstep) as [-> Hsnap1].
        left. eapply snapshot_le_incl; [exact Hle | exact Hsnap1 | exact Hsnap2].
      - subst ev. destruct (strong_reach_res _ _ _ _ _ _ Hreach Hin1) as (sr & Hle & _ & Hsnap1).
        destruct (strong_res_step _ _ _ _ _ Hstep) as [-> Hsnap2].
        right. eapply snapshot_le_incl; [exact Hle | exact Hsnap2 | exact Hsnap1].
      - exact (IH Hin1 Hin2).
    Qed.

    Theorem strong_results_chain evs (s' : WSState A) t1 (v1 : A) l1 t2 (v2 : A) l2 :
      UnderlayRefinement.Reach (VWriteSnapshot D) ws_initial evs s' ->
      In {| te_tid := t1; te_ev := ResEv (write_snapshot v1) l1 |} evs ->
      In {| te_tid := t2; te_ev := ResEv (write_snapshot v2) l2 |} evs ->
      incl l1 l2 \/ incl l2 l1.
    Proof. apply strong_reach_two. Qed.

  End Relation.

  (** ** Store buffering: a run of the weak specification *)

  Section SB.
    Context {A : Type}.
    Context (D : ThreadDomain.t).
    Context (α β : tid) (a b : A).
    Hypothesis Hαβ : α <> β.

    Definition sb_events : list (@ThreadEvent (@EWriteSnapshot A)) :=
      {| te_tid := α; te_ev := InvEv (write_snapshot a) |} ::
      {| te_tid := β; te_ev := InvEv (write_snapshot b) |} ::
      {| te_tid := α; te_ev := ResEv (write_snapshot a) (a :: nil) |} ::
      {| te_tid := β; te_ev := ResEv (write_snapshot b) (b :: nil) |} :: nil.

    Lemma weak_sb_run :
      UnderlayRefinement.Reach (VWeakWriteSnapshot D) ws_initial sb_events
        (TMap.add β b (TMap.add α a ws_initial)).
    Proof.
      set (s1 := TMap.add α a (@ws_initial A)).
      set (s2 := TMap.add β b s1).
      assert (Hβ : TMap.find β s2 = Some b) by apply TMap.gss.
      assert (Hα : TMap.find α s2 = Some a)
        by (unfold s2; rewrite TMap.gso by congruence; apply TMap.gss).
      econstructor; [apply step_wws_inv with (t := α) (v := a); [reflexivity | apply TMap.gempty] |].
      econstructor; [apply step_wws_inv with (t := β) (v := b); [reflexivity |] |].
      { unfold s1. rewrite TMap.gso by congruence. apply TMap.gempty. }
      econstructor; [apply step_wws_res with (t := α) (v := a) (l := a :: nil); [reflexivity |] |].
      { split; [left; reflexivity |]. intros x [-> | []]. exists α. exact Hα. }
      econstructor; [apply step_wws_res with (t := β) (v := b) (l := b :: nil); [reflexivity |] |].
      { split; [left; reflexivity |]. intros x [-> | []]. exists β. exact Hβ. }
      constructor.
    Qed.

    (** The strong specification has no run with these two results, in any
        order of the events. *)
    Lemma strong_no_sb evs (s' : WSState A) :
      a <> b ->
      UnderlayRefinement.Reach (VWriteSnapshot D) ws_initial evs s' ->
      In {| te_tid := α; te_ev := ResEv (write_snapshot a) (a :: nil) |} evs ->
      In {| te_tid := β; te_ev := ResEv (write_snapshot b) (b :: nil) |} evs ->
      False.
    Proof.
      intros Hab Hreach H1 H2.
      destruct (strong_results_chain D _ _ _ _ _ _ _ _ Hreach H1 H2) as [Hincl | Hincl].
      - specialize (Hincl a (or_introl eq_refl)). destruct Hincl as [Heq | []]. exact (Hab (eq_sym Heq)).
      - specialize (Hincl b (or_introl eq_refl)). destruct Hincl as [Heq | []]. exact (Hab Heq).
    Qed.
  End SB.

End WeakWriteSnapshotSpec.
