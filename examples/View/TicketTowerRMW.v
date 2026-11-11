(** * The read-modify-write tower: one lock, two presentations

    [VL MemHW  --M_TL-->  ticket lock  --M_SLT-->  VL RecT]

    The ticket lock with data is one object with two view-based
    presentations of the same sequential specification [tl_spec]
    ([TicketTowerProbeSpecs]):

    - A, [VLP TLC tl_probe]: every [tacq] at [w] records a probe, an
      earlier timestamp [e] such that the timeline is constant on
      [[e, w)], equal to the current state; a later data read of the
      same thread is above the probe;
    - B, [VL TLCp]: no probes, and a data read is ordered after the
      reader's own [tacq].

    Each proof uses the presentation that keeps it simple:

    | proof                          | presentation | why                                             |
    |--------------------------------|--------------|-------------------------------------------------|
    | [M_TL_probe] (lock on TSO)     | A            | pointwise: the probe is the acquirer's last spin read |
    | [M_SLT_B] (SeqLock with tick)  | B            | the ticker's data reads are above its acquire; no probe |

    One bridge connects them: A is simulated by B ([lock_A_sim_by_B]),
    so the SeqLock's proof over B also holds over A ([M_SLT_A], by
    [UnderlayRefinement.cal_refine]), and the two proofs compose at A
    ([tower_RMW_CompLin]).  B is also simulated by A ([lock_B_sim_by_A]).

    [TLC], the presentation with neither the probes of A nor the order of
    B, admits more than the object: a holder can read data from before
    the last release, even a torn state ([tlc_torn_holder_read],
    [torn_TLC]); this trace is neither a trace of B ([torn_not_B]) nor
    of A ([torn_not_A], through the bridge).

    Why the lock's proof uses A: on TSO the acquirer's data read can be
    timestamped below its write of [l_own] ([mem_read_below_acquire]);
    TSO orders it after the acquirer's spin reads ([hw_dep]).  At
    the timestamps of the memory accesses, the lock's operations form a
    run of A, with the probe at the last spin read
    ([vlp_read_below_acquire]), but not of B ([tlcp_read_above_acquire]).

    As in [TicketTower], the underlay is [VL MemHW], the timeline
    presentation of TSO memory of [TicketTowerSpecs]. *)

Require Import Stdlib.PArith.PArith.
Require Import Stdlib.Lists.List.
Require Import models.EffectSignatures.
Require Import LinCCAL.
Require Import LTS.
Require Import Lang.
Require Import Semantics.
Require Import TPSimulation.
Require Import TPSimulationSet.
Require Import CompLin.
Require Import CompLinSound.
Require Import CompLinVComp.
Require Import models.simlin.AtomicLTS.
Require Import models.view.UnderlayRefinement.
Require Import models.view.ViewLift.
Require Import models.view.ViewLiftRG.
Require Import models.view.ViewLiftProbe.
Require Import models.view.ViewLiftProbeSim.
Require Import examples.View.TicketTowerSpecs.
Require Import examples.View.TicketTowerProbeSpecs.
Require Import examples.View.TicketTowerLock.
Require Import examples.View.TicketTowerLockProbe.
Require Import examples.View.TicketTowerSeqLockRMW.
Require Import examples.View.TicketTower.
Import ListNotations.

Module TicketTowerRMW.
  Import Reg LinCCALBase LTSSpec AtomicLTS ViewLift ViewLiftRG ViewLiftProbe ViewLiftProbeSim
    TicketTowerSpecs TicketTowerProbeSpecs.

  (** ** The two proofs and the bridge *)

  Theorem presentations :
    (* the ticket lock on TSO memory, against A *)
    TPSimulation.TPSimulation.cal (VE := VL MemHW) (VF := VLP TLC tl_probe) TicketTowerLock.M_TL
      (Idle (vinit MemHW hw_init)) (Idle (pinit TLC tl_init)) /\
    (* the SeqLock with a read-modify-write writer over the lock, against B *)
    TPSimulation.TPSimulation.cal (VE := VL TLCp) (VF := VL RecT) TicketTowerSeqLockRMW.M_SLT
      (Idle (vinit TLCp tl_init)) (Idle (vinit RecT crec_init)) /\
    (* A is simulated by B, and B by A *)
    UnderlayRefinement.UnderlaySim (VL TLCp) (VLP TLC tl_probe) (ARel TLC tl_probe) /\
    UnderlayRefinement.UnderlaySim (VLP TLC tl_probe) (VL TLCp) (ARel' TLC tl_probe).
  Proof.
    split; [exact TicketTowerLockProbe.M_TL_probe|].
    split; [exact TicketTowerSeqLockRMW.M_SLT_B|].
    split; [exact lock_A_sim_by_B | exact lock_B_sim_by_A].
  Qed.

  (** The SeqLock's proof over B, moved to A. *)
  Theorem M_SLT_A :
    TPSimulation.TPSimulation.cal (VE := VLP TLC tl_probe) (VF := VL RecT) TicketTowerSeqLockRMW.M_SLT
      (Idle (pinit TLC tl_init)) (Idle (vinit RecT crec_init)).
  Proof.
    exact (UnderlayRefinement.cal_refine (VL TLCp) (VLP TLC tl_probe) (VL RecT) (ARel TLC tl_probe)
             lock_A_sim_by_B TicketTowerSeqLockRMW.M_SLT
             (Idle (pinit TLC tl_init)) (Idle (vinit TLCp tl_init)) (Idle (vinit RecT crec_init))
             lock_init_AB TicketTowerSeqLockRMW.M_SLT_B).
  Qed.

  (** ** Composition *)

  Theorem tower_RMW_CompLin :
    @CompLin.CompLin.CompLin EHW ECRec (VL MemHW) (VL RecT)
      (CompLinVComp.CompLinVComp.implVComp TicketTowerLock.M_TL TicketTowerSeqLockRMW.M_SLT)
      (Idle (vinit MemHW hw_init)) (Idle (vinit RecT crec_init)).
  Proof.
    apply (@CompLinVComp.CompLinVComp.VComp.CompLin_vcomp EHW ETL ECRec (VL MemHW) (VLP TLC tl_probe) (VL RecT)
             TicketTowerLock.M_TL TicketTowerSeqLockRMW.M_SLT _ (Idle (pinit TLC tl_init)) _).
    - apply CompLinSound.CompLinSound.cal_to_CompLin.
      apply TicketTower.cal_set. exact TicketTowerLockProbe.M_TL_probe.
    - apply CompLinSound.CompLinSound.cal_to_CompLin.
      apply TicketTower.cal_set. exact M_SLT_A.
  Qed.

  (** ** [TLC] is weaker than the object *)

  Ltac dep_solve :=
    let o := fresh "o" in let h' := fresh "h'" in let Hin := fresh "Hin" in let Hd := fresh "Hd" in
    intros o h' Hin Hd; cbv in Hin;
    repeat (destruct Hin as [Hin | Hin]; [injection Hin as <- <-; first [reflexivity | discriminate Hd] |]);
    contradiction.

  (** Over [TLC], thread 1 takes the lock at 10, writes [x := 1] at 20
      and [y := 1] at 30, and releases at 40.  Thread 2 takes the lock at
      50, then reads [x] at 21 and [y] at 22, between thread 1's two
      writes: it holds the lock and reads [(1, 0)], which is not the data
      of any release. *)
  Lemma tlc_torn_holder_read :
    let v1 := upd_app TLC (vinit TLC tl_init) 1%positive tacq 10%positive (mkTS 1 (Some 1%positive) 0 0) in
    let v2 := upd_app TLC v1 1%positive (tdw dx 1) 20%positive (mkTS 1 (Some 1%positive) 1 0) in
    let v3 := upd_app TLC v2 1%positive (tdw dy 1) 30%positive (mkTS 1 (Some 1%positive) 1 1) in
    let v4 := upd_app TLC v3 1%positive trel 40%positive (mkTS 2 None 1 1) in
    let v5 := upd_app TLC v4 2%positive tacq 50%positive (mkTS 3 (Some 2%positive) 1 1) in
    let v6 := upd_retro TLC v5 2%positive (tdr dx) 21%positive in
    let v7 := upd_retro TLC v6 2%positive (tdr dy) 22%positive in
    VStep TLC (Build_ThreadEvent 1%positive (ResEv tacq tt)) (vinit TLC tl_init) v1 /\
    VStep TLC (Build_ThreadEvent 1%positive (ResEv (tdw dx 1) tt)) v1 v2 /\
    VStep TLC (Build_ThreadEvent 1%positive (ResEv (tdw dy 1) tt)) v2 v3 /\
    VStep TLC (Build_ThreadEvent 1%positive (ResEv trel tt)) v3 v4 /\
    VStep TLC (Build_ThreadEvent 2%positive (ResEv tacq tt)) v4 v5 /\
    VStep TLC (Build_ThreadEvent 2%positive (ResEv (tdr dx) 1%nat)) v5 v6 /\
    VStep TLC (Build_ThreadEvent 2%positive (ResEv (tdr dy) 0%nat)) v6 v7 /\
    th (cur TLC v7) = Some 2%positive.
  Proof.
    intros v1 v2 v3 v4 v5 v6 v7.
    split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
    - refine (vstep_app TLC 1%positive tacq tt 10%positive (mkTS 1 (Some 1%positive) 0 0) _ v1 _
                eq_refl eq_refl _ _ _ eq_refl); [reflexivity | dep_solve | split; reflexivity].
    - refine (vstep_app TLC 1%positive (tdw dx 1) tt 20%positive (mkTS 1 (Some 1%positive) 1 0) v1 v2 _
                eq_refl eq_refl _ _ _ eq_refl); [reflexivity | dep_solve | split; reflexivity].
    - refine (vstep_app TLC 1%positive (tdw dy 1) tt 30%positive (mkTS 1 (Some 1%positive) 1 1) v2 v3 _
                eq_refl eq_refl _ _ _ eq_refl); [reflexivity | dep_solve | split; reflexivity].
    - refine (vstep_app TLC 1%positive trel tt 40%positive (mkTS 2 None 1 1) v3 v4 _
                eq_refl eq_refl _ _ _ eq_refl); [reflexivity | dep_solve | split; reflexivity].
    - refine (vstep_app TLC 2%positive tacq tt 50%positive (mkTS 3 (Some 2%positive) 1 1) v4 v5 _
                eq_refl eq_refl _ _ _ eq_refl); [reflexivity | dep_solve | split; reflexivity].
    - refine (vstep_retro TLC 2%positive (tdr dx) 1%nat 21%positive v5 v6 _ eq_refl eq_refl _ _ _ eq_refl);
        [reflexivity | dep_solve | split; reflexivity].
    - refine (vstep_retro TLC 2%positive (tdr dy) 0%nat 22%positive v6 v7 _ eq_refl eq_refl _ _ _ eq_refl);
        [reflexivity | dep_solve | split; reflexivity].
    - reflexivity.
  Qed.

  (** Over [TLCp], a data read of a thread is above that thread's
      acquires: the reads of thread 2 above are impossible. *)
  Lemma tlcp_read_above_acquire v t w l (r : nat) v' :
    In (tacq, w) (vs_past TLCp v t) ->
    VStep TLCp (Build_ThreadEvent t (ResEv (tdr l) r)) v v' ->
    exists h, Pos.lt w h /\ v' = upd_retro TLCp v t (tdr l) h.
  Proof.
    intros Hin Hs.
    destruct (vstep_res_cases TLCp t (tdr l) r v v' Hs)
      as [ (_ & h & _ & Hdep & _ & ->) | (Hr & _) ]; [|discriminate].
    exists h. split; [exact (Hdep tacq w Hin (TLCp_dep_acq_dr l)) | reflexivity].
  Qed.

  (** *** The torn trace *)

  Definition op_events (t : tid) (m : TOp) (r : TAr m) : list (@ThreadEvent ETL) :=
    [Build_ThreadEvent t (InvEv m); Build_ThreadEvent t (ResEv m r)].

  (** The trace of [tlc_torn_holder_read]: thread 1 writes [(1, 1)] under
      the lock; then thread 2 takes the lock and reads [x = 1], [y = 0]. *)
  Definition torn_trace : list (@ThreadEvent ETL) :=
    op_events 1%positive tacq tt ++ op_events 1%positive (tdw dx 1) tt ++
    op_events 1%positive (tdw dy 1) tt ++ op_events 1%positive trel tt ++
    op_events 2%positive tacq tt ++ op_events 2%positive (tdr dx) 1%nat ++
    op_events 2%positive (tdr dy) 0%nat.

  Lemma reach_cons_inv {E : Op.t} (V : @LTS E) s ev evs s'' :
    UnderlayRefinement.Reach V s (ev :: evs) s'' ->
    exists s', Step V ev s s' /\ UnderlayRefinement.Reach V s' evs s''.
  Proof. intros H. inversion H; subst. eauto. Qed.

  Lemma reach_op (P : @Params ETL) s t m r evs x :
    UnderlayRefinement.Reach (VL P) (Idle s) (op_events t m r ++ evs) x ->
    exists s', VStep P (Build_ThreadEvent t (ResEv m r)) s s' /\ UnderlayRefinement.Reach (VL P) (Idle s') evs x.
  Proof.
    intros H. cbn [op_events app] in H.
    apply reach_cons_inv in H as (x1 & S1 & H).
    apply reach_cons_inv in H as (x2 & S2 & H).
    apply (astep_inv_cases P) in S1 as (v & Hv & ->). injection Hv; intros; subst.
    apply (astep_res_cases P) in S2 as (v1 & v' & Hv1 & -> & Hs). injection Hv1; intros; subst.
    exists v'. split; [exact Hs | exact H].
  Qed.

  Lemma reach_op_intro (P : @Params ETL) s s' t m r evs x :
    VStep P (Build_ThreadEvent t (ResEv m r)) s s' -> UnderlayRefinement.Reach (VL P) (Idle s') evs x ->
    UnderlayRefinement.Reach (VL P) (Idle s) (op_events t m r ++ evs) x.
  Proof.
    intros Hs Hr. cbn [op_events app].
    econstructor; [apply (step_inv (VStep P)); eapply vstep_inv; reflexivity|].
    econstructor; [apply (step_res (VStep P)); exact Hs | exact Hr].
  Qed.

  Lemma torn_TLC : exists x, UnderlayRefinement.Reach (VL TLC) (Idle (vinit TLC tl_init)) torn_trace x.
  Proof.
    destruct tlc_torn_holder_read as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & _).
    eexists. unfold torn_trace.
    rewrite <- (app_nil_r (op_events 2%positive (tdr dy) 0%nat)).
    eapply reach_op_intro; [exact S1|]. eapply reach_op_intro; [exact S2|].
    eapply reach_op_intro; [exact S3|]. eapply reach_op_intro; [exact S4|].
    eapply reach_op_intro; [exact S5|]. eapply reach_op_intro; [exact S6|].
    eapply reach_op_intro; [exact S7|]. constructor.
  Qed.

  (** Over B, thread 2's reads are above its acquire, hence above thread
      1's release: the trace is impossible. *)
  Lemma torn_not_B x : ~ UnderlayRefinement.Reach (VL TLCp) (Idle (vinit TLCp tl_init)) torn_trace x.
  Proof.
    intros H. unfold torn_trace in H.
    rewrite <- (app_nil_r (op_events 2%positive (tdr dy) 0%nat)) in H.
    apply reach_op in H as (v1 & _ & H).
    apply reach_op in H as (v2 & _ & H).
    apply reach_op in H as (v3 & S3 & H).
    apply reach_op in H as (v4 & S4 & H).
    apply reach_op in H as (v5 & S5 & H).
    apply reach_op in H as (v6 & S6 & H).
    apply reach_op in H as (v7 & S7 & _).
    destruct (vstep_res_cases TLCp _ _ _ _ _ S3) as [(Hr & _) | (_ & h3 & st3 & _ & _ & Hsp3 & ->)]; [discriminate|].
    destruct (vstep_res_cases TLCp _ _ _ _ _ S4) as [(Hr & _) | (_ & h4 & st4 & Hh4 & _ & Hsp4 & ->)]; [discriminate|].
    destruct (vstep_res_cases TLCp _ _ _ _ _ S5) as [(Hr & _) | (_ & h5 & st5 & Hh5 & _ & Hsp5 & ->)]; [discriminate|].
    destruct (vstep_res_cases TLCp _ _ _ _ _ S6) as [(_ & h6 & _ & _ & _ & ->) | (Hr & _)]; [|discriminate].
    destruct (vstep_res_cases TLCp _ _ _ _ _ S7) as [(_ & h7 & _ & Hd7 & Hsp7 & _) | (Hr & _)]; [|discriminate].
    cbn [vs_hor upd_app] in Hh4, Hh5.
    assert (H57 : Pos.lt h5 h7).
    { apply (Hd7 tacq h5); [|reflexivity].
      cbn [vs_past upd_retro upd_app]. rewrite !push_past_self. right. left. reflexivity. }
    assert (Hy3 : ty st3 = 1%nat) by (destruct Hsp3 as (_ & ->); reflexivity).
    assert (Hy4 : ty st4 = 1%nat).
    { cbn [vs_tl upd_app] in Hsp4. rewrite (tl_write_ge TLCp _ h3 st3 h4 (Pos.lt_le_incl _ _ Hh4)) in Hsp4.
      destruct Hsp4 as (_ & ->). exact Hy3. }
    assert (Hy5 : ty st5 = 1%nat).
    { cbn [vs_tl upd_app] in Hsp5. rewrite (tl_write_ge TLCp _ h4 st4 h5 (Pos.lt_le_incl _ _ Hh5)) in Hsp5.
      destruct Hsp5 as (_ & ->). exact Hy4. }
    cbn [vs_tl upd_retro upd_app] in Hsp7.
    rewrite (tl_write_ge TLCp _ h5 st5 h7 (Pos.lt_le_incl _ _ H57)) in Hsp7.
    destruct Hsp7 as (H0 & _). cbn [tdat] in H0. rewrite Hy5 in H0. discriminate.
  Qed.

  (** Over A as well, through the bridge. *)
  Lemma torn_not_A x : ~ UnderlayRefinement.Reach (VLP TLC tl_probe) (Idle (pinit TLC tl_init)) torn_trace x.
  Proof.
    intros H.
    destruct (UnderlayRefinement.us_reach (VL TLCp) (VLP TLC tl_probe) (ARel TLC tl_probe) lock_A_sim_by_B
                _ _ _ _ lock_init_AB H) as (y & Hy & _).
    exact (torn_not_B y Hy).
  Qed.

  (** ** Why the lock's proof uses A *)

  (** On TSO, an acquirer's data read can be timestamped below its write
      of [l_own] that takes the lock (a write and a later read of another
      location are unordered), though not below the spin read that saw
      the turn.  Thread 1 draws ticket 0 at 10, reads [l_own = 0] at 11,
      takes the lock by writing [l_own := 1] at 20, and reads [x] at 15.
      With the operations of the lock at the timestamps of their accesses
      (as in [TicketTowerLock] and [TicketTowerLockProbe]), the acquire is
      at 20 and the data read at 15: a run of A, whose probe is the spin
      read at 11, but not of B ([tlcp_read_above_acquire]). *)
  Lemma mem_read_below_acquire :
    let u1 := upd_app MemHW (vinit MemHW hw_init) 1%positive (hFAA l_nxt 2) 10%positive (hupd hw_init l_nxt 2) in
    let u2 := upd_retro MemHW u1 1%positive (hR l_own) 11%positive in
    let u3 := upd_app MemHW u2 1%positive (hW l_own 1) 20%positive (hupd (hupd hw_init l_nxt 2) l_own 1) in
    let u4 := upd_retro MemHW u3 1%positive (hR l_x) 15%positive in
    VStep MemHW (Build_ThreadEvent 1%positive (ResEv (hFAA l_nxt 2) 0%nat)) (vinit MemHW hw_init) u1 /\
    VStep MemHW (Build_ThreadEvent 1%positive (ResEv (hR l_own) 0%nat)) u1 u2 /\
    VStep MemHW (Build_ThreadEvent 1%positive (ResEv (hW l_own 1) tt)) u2 u3 /\
    VStep MemHW (Build_ThreadEvent 1%positive (ResEv (hR l_x) 0%nat)) u3 u4.
  Proof.
    intros u1 u2 u3 u4.
    split; [|split; [|split]].
    - refine (vstep_app MemHW 1%positive (hFAA l_nxt 2) 0%nat 10%positive (hupd hw_init l_nxt 2) _ u1 _
                eq_refl eq_refl _ _ _ eq_refl); [reflexivity | dep_solve | split; reflexivity].
    - refine (vstep_retro MemHW 1%positive (hR l_own) 0%nat 11%positive u1 u2 _ eq_refl eq_refl _ _ _ eq_refl);
        [reflexivity | dep_solve | split; reflexivity].
    - refine (vstep_app MemHW 1%positive (hW l_own 1) tt 20%positive (hupd (hupd hw_init l_nxt 2) l_own 1) u2 u3 _
                eq_refl eq_refl _ _ _ eq_refl); [reflexivity | dep_solve | reflexivity].
    - refine (vstep_retro MemHW 1%positive (hR l_x) 0%nat 15%positive u3 u4 _ eq_refl eq_refl _ _ _ eq_refl);
        [reflexivity | dep_solve | split; reflexivity].
  Qed.

  (** The same timestamps in A: the acquire at 20 with its probe at 11
      (the spin read), and the data read at 15. *)
  Lemma vlp_read_below_acquire :
    let w0 := pinit TLC tl_init in
    let w1 := mkPS TLC (upd_app TLC (pv TLC w0) 1%positive tacq 20%positive (mkTS 1 (Some 1%positive) 0 0))
                       (probe_upd TLC w0 1%positive tacq 20%positive (Some 11%positive)) in
    let w2 := mkPS TLC (upd_retro TLC (pv TLC w1) 1%positive (tdr dx) 15%positive) (pp TLC w1) in
    PStep TLC tl_probe (Build_ThreadEvent 1%positive (ResEv tacq tt)) w0 w1 /\
    PStep TLC tl_probe (Build_ThreadEvent 1%positive (ResEv (tdr dx) 0%nat)) w1 w2.
  Proof.
    intros w0 w1 w2. split.
    - refine (pstep_app TLC tl_probe 1%positive tacq tt 20%positive _ (Some 11%positive) w0 w1 _
                eq_refl eq_refl _ _ _ _ _ eq_refl).
      + reflexivity.
      + intros o h' [].
      + intros o w e q [].
      + split; reflexivity.
      + split; [reflexivity|]. intros h' _ _. reflexivity.
    - refine (pstep_retro TLC tl_probe 1%positive (tdr dx) 0%nat 15%positive w1 w2 _ eq_refl eq_refl _ _ _ _ eq_refl).
      + reflexivity.
      + intros o h' Hin Hd. simpl in Hin. destruct Hin as [Hin | []]. injection Hin as <- <-. discriminate.
      + intros o w e q Hin Hq Hd. simpl in Hin. destruct Hin as [Hin | []]. injection Hin as <- <- <-. reflexivity.
      + split; reflexivity.
  Qed.
End TicketTowerRMW.
