(** * The ticket lock on TSO memory, against presentation A of the lock

    [M_TL] (the implementation of [TicketTowerLock]) implements
    [VLP TLC tl_probe], the presentation of the lock in which every
    [tacq] records a probe ([TicketTowerProbeSpecs]).  The probe of an
    acquire is the timestamp of the acquirer's last spin read: there it
    read its own ticket from [l_own], so from that timestamp on the
    lock's timeline is constant (free, at the acquirer's turn) up to the
    write of [l_own] that takes it ([TLSpec_const]).  A
    later data read of the acquirer is a memory read after that spin
    read, and TSO orders a read before a later read, so the data read is
    above the probe ([probe_ok]).  Every operation stays timestamped at
    its access to memory, as in [TicketTowerLock]: the proof is
    pointwise.

    Compared with [TicketTowerLock] (the same implementation against
    [TLC], which has no order between an acquire and a later data read):
    - the invariant has two more conjuncts ([TLInvP]): [ProbeRel], each
      probe of a thread is the timestamp of a read of [l_own] in the
      thread's memory past; and [TLSpec], in the lock's timeline the
      version never decreases, the lock is free exactly when the version
      is even, and nothing changes during a free epoch;
    - the waiting assertions remember the spin read that saw the turn
      ([Seen]);
    - the acquire's linearization point records that read as its probe,
      whose window is constant by [TLSpec_const];
    - the data reads discharge [probe_ok] with the memory's [dep_ok]
      ([probe_ok_read]), the appended operations with the horizon
      ([probe_ok_app]).
    The implementation, the invariant [TLInv] and its preservation, and
    the facts about the memory's steps are those of [TicketTowerLock],
    reused.

    Against presentation B ([VL TLCp], where a data read is ordered after
    the reader's own [tacq]) this pointwise proof does not go through:
    the data read may be timestamped below the acquire's write of
    [l_own], because TSO does not order a write before a read of another
    location ([hw_dep (hW l_own _) (hR l_x) = false];
    [TicketTowerRMW.mem_read_below_acquire]).  A proof against B
    directly would have to timestamp some operations of the lock away
    from their memory accesses, e.g. move such a data read above the
    acquire, as [ViewLiftProbeSim.probe_sim] does once for all clients.
    This is a statement about the shape of the proof, not about the
    correctness of [M_TL] against B, which would follow from
    [M_TL_probe] and [lock_A_sim_by_B] by a transfer along the overlay
    (not stated in this repository).

    Results: [M_TL_probe_ghost] (over [MemHWg]), [M_TL_probe] (over
    [MemHW]). *)

Require Import Stdlib.FSets.FMapPositive.
Require Import Stdlib.Relations.Relation_Operators Stdlib.Relations.Operators_Properties.
Require Import Stdlib.PArith.PArith.
Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Program.Equality.
Require Import Stdlib.micromega.Lia.

Require Import coqrel.LogicalRelations.
Require Import models.EffectSignatures.
Require Import LinCCAL.
Require Import LTS.
Require Import Lang.
Require Import Semantics.
Require Import Logics.
Require Import Assertion.
Require Import TPSimulation.
Require Import RGISimulation.
Require Import RGILogic.
Require Import models.simlin.AtomicLTS.
Require Import models.view.ViewLift.
Require Import models.view.ViewLiftRG.
Require Import models.view.ViewLiftGhost.
Require Import models.view.ViewLiftProbe.
Require Import examples.View.TicketTowerSpecs.
Require Import examples.View.TicketTowerProbeSpecs.
Require Import examples.View.TicketTowerLock.

Module TicketTowerLockProbe.
  Import LinCCALBase.
  Import LTSSpec.
  Import Lang.
  Import AssertionsSingle.
  Import RGILogic.
  Import TPSimulation.
  Import AtomicLTS ViewLift ViewLiftRG ViewLiftProbe TicketTowerSpecs TicketTowerProbeSpecs TicketTowerLock.
  Import (coercions, canonicals, notations) Sig.
  Import (notations) LinCCAL.
  Open Scope prog_scope.

  (** The overlay: presentation A.  [VE], [M_TL], [TLInv] and the facts
      about the memory are those of [TicketTowerLock]. *)
  Notation VF := (VLP TLC tl_probe).

  (** ** The lock's timeline *)

  (** Reachable timelines of [TLC]: the version never decreases, the lock
      is free exactly when the version is even, and during a free epoch
      nothing changes (only a holder writes data). *)
  Record TLSpec (v : VState TLC) : Prop := {
    ts_mono : forall h1 h2, Pos.le h1 h2 -> tv (vs_tl TLC v h1) <= tv (vs_tl TLC v h2);
    ts_par : forall h, th (vs_tl TLC v h) = None <-> Nat.even (tv (vs_tl TLC v h)) = true;
    ts_epoch : forall h1 h2, Pos.le h1 h2 -> tv (vs_tl TLC v h1) = tv (vs_tl TLC v h2) ->
      Nat.even (tv (vs_tl TLC v h1)) = true ->
      tx (vs_tl TLC v h1) = tx (vs_tl TLC v h2) /\ ty (vs_tl TLC v h1) = ty (vs_tl TLC v h2);
  }.

  Lemma TS_ext (a b : TS) : tv a = tv b -> th a = th b -> tx a = tx b -> ty a = ty b -> a = b.
  Proof. destruct a, b; simpl; intros; subst; reflexivity. Qed.

  Lemma TLSpec_init : TLSpec (vinit TLC tl_init).
  Proof.
    constructor; simpl.
    - intros. apply le_n.
    - intros. split; intros; reflexivity.
    - intros. split; reflexivity.
  Qed.

  (** An appended operation of [TLC], from a state of the right parity. *)
  Lemma app_facts (c : TS) t (m : TOp) (r : TAr m) (st : TS) :
    vl_retro TLC m = false -> vl_spec TLC c t m r st ->
    (th c = None <-> Nat.even (tv c) = true) ->
    tv c <= tv st /\ (th st = None <-> Nat.even (tv st) = true) /\
    (tv st = tv c -> Nat.even (tv c) = false).
  Proof.
    intros Hr Hs Hp. destruct m as [ | | | l | l a]; simpl in Hr, Hs; try discriminate.
    - destruct Hs as (Hn & ->). cbn [tv th].
      assert (He : Nat.even (tv c) = true) by (apply Hp; exact Hn).
      rewrite even_odd_succ, He. split; [lia | split; [split; discriminate | intros Habs; exfalso; lia]].
    - destruct Hs as (Hn & ->). cbn [tv th].
      assert (He : Nat.even (tv c) = false).
      { apply not_true_is_false. intros E. apply Hp in E. congruence. }
      rewrite even_odd_succ, He. split; [lia | split; [split; intros; reflexivity | intros Habs; exfalso; lia]].
    - destruct Hs as (Hn & ->).
      assert (He : Nat.even (tv c) = false).
      { apply not_true_is_false. intros E. apply Hp in E. congruence. }
      destruct l; cbn [tset tv th]; rewrite Hn, He;
        (split; [lia | split; [split; discriminate | intros _; reflexivity]]).
  Qed.

  Lemma TLSpec_app v t m r h st :
    Inv TLC v -> TLSpec v -> Pos.lt (vs_hor TLC v) h -> vl_retro TLC m = false ->
    vl_spec TLC (vs_tl TLC v h) t m r st -> TLSpec (upd_app TLC v t m h st).
  Proof.
    intros HI HS Hhor Hr Hsp.
    pose proof (spec_app_cur TLC v t m r h st HI Hhor Hsp) as Hc.
    destruct (app_facts (cur TLC v) t m r st Hr Hc (ts_par _ HS (vs_hor TLC v))) as (Hmono & Hpar & Hneq).
    assert (Hle : forall h', tv (vs_tl TLC v h') <= tv (cur TLC v)).
    { intros h'. rewrite <- (tl_above TLC v (Pos.max h' (vs_hor TLC v)) HI (Pos.le_max_r _ _)).
      apply (ts_mono _ HS). apply Pos.le_max_l. }
    constructor; cbn [vs_tl upd_app].
    - intros h1 h2 H12. destruct (pos_le_gt h h1) as [Hh1 | Hh1].
      + rewrite (tl_write_ge TLC _ h st h1 Hh1), (tl_write_ge TLC _ h st h2 (Pos.le_trans _ _ _ Hh1 H12)).
        apply le_n.
      + rewrite (tl_write_lt TLC _ h st h1 Hh1). destruct (pos_le_gt h h2) as [Hh2 | Hh2].
        * rewrite (tl_write_ge TLC _ h st h2 Hh2). pose proof (Hle h1). lia.
        * rewrite (tl_write_lt TLC _ h st h2 Hh2). exact (ts_mono _ HS h1 h2 H12).
    - intros h1. destruct (pos_le_gt h h1) as [Hh1 | Hh1].
      + rewrite (tl_write_ge TLC _ h st h1 Hh1). exact Hpar.
      + rewrite (tl_write_lt TLC _ h st h1 Hh1). exact (ts_par _ HS h1).
    - intros h1 h2 H12. destruct (pos_le_gt h h1) as [Hh1 | Hh1].
      + rewrite (tl_write_ge TLC _ h st h1 Hh1), (tl_write_ge TLC _ h st h2 (Pos.le_trans _ _ _ Hh1 H12)).
        intros _ _. split; reflexivity.
      + rewrite (tl_write_lt TLC _ h st h1 Hh1). destruct (pos_le_gt h h2) as [Hh2 | Hh2].
        * rewrite (tl_write_ge TLC _ h st h2 Hh2). intros Heq Hev. exfalso.
          pose proof (Hle h1) as Hl.
          assert (Hsc : tv st = tv (cur TLC v)) by lia.
          pose proof (Hneq Hsc) as Hodd. rewrite Heq, Hsc in Hev. congruence.
        * rewrite (tl_write_lt TLC _ h st h2 Hh2). exact (ts_epoch _ HS h1 h2 H12).
  Qed.

  Lemma TLSpec_retro v t m h : TLSpec v -> TLSpec (upd_retro TLC v t m h).
  Proof. intros [Hm Hp He]. constructor; cbn [vs_tl upd_retro]; assumption. Qed.

  Lemma TLSpec_vstep ev v v' : VStep TLC ev v v' -> Inv TLC v -> TLSpec v -> TLSpec v'.
  Proof.
    intros Hs HI HS.
    destruct Hs as [t m s e He | t m r h s s' e He Hr Hf Hd Hsp Hu | t m r h st s s' e He Hr Hh Hd Hsp Hu];
      subst.
    - exact HS.
    - apply TLSpec_retro. exact HS.
    - exact (TLSpec_app s t m r h st HI HS Hh Hr Hsp).
  Qed.

  (** From a timestamp where the version is the current one, and even,
      the timeline is the current state. *)
  Lemma TLSpec_const v r1 :
    Inv TLC v -> TLSpec v -> tv (vs_tl TLC v r1) = tv (cur TLC v) -> Nat.even (tv (cur TLC v)) = true ->
    forall h', Pos.le r1 h' -> vs_tl TLC v h' = cur TLC v.
  Proof.
    intros HI HS Hr1 Hev h' Hle.
    assert (HH : vs_tl TLC v (Pos.max h' (vs_hor TLC v)) = cur TLC v)
      by (apply tl_above; [exact HI | apply Pos.le_max_r]).
    assert (Hh : Pos.le h' (Pos.max h' (vs_hor TLC v))) by apply Pos.le_max_l.
    pose proof (ts_mono _ HS r1 h' Hle) as M1.
    pose proof (ts_mono _ HS h' _ Hh) as M2. rewrite HH in M2.
    assert (Htv : tv (vs_tl TLC v h') = tv (cur TLC v)) by lia.
    assert (Hev' : Nat.even (tv (vs_tl TLC v h')) = true) by (rewrite Htv; exact Hev).
    assert (Htv2 : tv (vs_tl TLC v h') = tv (vs_tl TLC v (Pos.max h' (vs_hor TLC v)))) by (rewrite HH; exact Htv).
    destruct (ts_epoch _ HS h' _ Hh Htv2 Hev') as (Hx & Hy).
    rewrite HH in Hx, Hy.
    apply TS_ext; [exact Htv | | exact Hx | exact Hy].
    rewrite (proj2 (ts_par _ HS h') Hev').
    symmetry. rewrite <- HH. apply (proj2 (ts_par _ HS _)). rewrite HH. exact Hev.
  Qed.

  (** ** Probes *)

  (** Each probe of [t] is the timestamp of a read of [l_own] by [t]. *)
  Definition ProbeRel (u : VState MemHWg) (w : PState TLC) : Prop :=
    forall t o w0 e, In ((o, w0), e) (pp TLC w t) -> In (hR l_own, e) (vs_past MemHWg u t).

  Definition TLInvP (u : VState MemHWg) (w : PState TLC) : Prop :=
    TLInv u (pv TLC w) /\ ProbeRel u w /\ TLSpec (pv TLC w).

  Definition PastMono (u u' : VState MemHWg) : Prop :=
    forall t x, In x (vs_past MemHWg u t) -> In x (vs_past MemHWg u' t).

  Lemma past_retro_mono u t m h : PastMono u (upd_retro MemHWg u t m h).
  Proof. intros t' x Hin. cbn [vs_past upd_retro]. unfold push_past. destruct (Pos.eqb t t'); [right|]; exact Hin. Qed.

  Lemma past_app_mono u t m h st : PastMono u (upd_app MemHWg u t m h st).
  Proof. intros t' x Hin. cbn [vs_past upd_app]. unfold push_past. destruct (Pos.eqb t t'); [right|]; exact Hin. Qed.

  Lemma ProbeRel_mono u u' w : ProbeRel u w -> PastMono u u' -> ProbeRel u' w.
  Proof. intros HPR Hm t o w0 e Hin. exact (Hm _ _ (HPR _ _ _ _ Hin)). Qed.

  Lemma ProbeRel_upd u u' w t m h oe v' :
    ProbeRel u w -> PastMono u u' ->
    (forall e, oe = Some e -> In (hR l_own, e) (vs_past MemHWg u' t)) ->
    ProbeRel u' (mkPS TLC v' (probe_upd TLC w t m h oe)).
  Proof.
    intros HPR Hm Hnew t' o w0 e Hin. cbn [pp] in Hin.
    destruct oe as [e0|].
    - change (In ((o, w0), e) (push_probe (pp TLC w) t m h e0 t')) in Hin.
      apply push_probe_In in Hin as [(<- & _ & _ & ->) | Hin].
      + exact (Hnew e0 eq_refl).
      + exact (Hm _ _ (HPR _ _ _ _ Hin)).
    - exact (Hm _ _ (HPR _ _ _ _ Hin)).
  Qed.

  Lemma TLInvP_mem u u' w :
    ProbeRel u w -> TLSpec (pv TLC w) -> TLInv u' (pv TLC w) -> PastMono u u' -> TLInvP u' w.
  Proof. intros HPR HS HT' Hm. split; [exact HT' | split; [exact (ProbeRel_mono _ _ _ HPR Hm) | exact HS]]. Qed.

  (** An appended operation is above every probe. *)
  Lemma probe_ok_app u w t m h :
    ProbeRel u w -> Inv MemHWg u -> Pos.lt (vs_hor MemHWg u) h -> probe_ok TLC tl_probe w t m h.
  Proof.
    intros HPR HI Hh o w0 e q Hin _ _.
    eapply Pos.le_lt_trans; [exact (past_le_hor MemHWg u t _ _ HI (HPR _ _ _ _ Hin)) | exact Hh].
  Qed.

  (** A read of memory is above the reader's earlier reads, so above its
      probes. *)
  Lemma probe_ok_read u w t l h m :
    ProbeRel u w -> dep_ok MemHWg u t (hR l) h -> probe_ok TLC tl_probe w t m h.
  Proof. intros HPR Hd o w0 e q Hin _ _. exact (Hd (hR l_own) e (HPR _ _ _ _ Hin) eq_refl). Qed.

  (** ** Guarantee and rely *)

  Definition assertion := @Assertion (@ProofState _ _ VE VF).
  Definition rg_relation := @RGRelation _ _ VE VF.

  Definition U (s : @ProofState _ _ VE VF) : VState MemHWg := state (σ s).
  Definition O (s : @ProofState _ _ VE VF) : PState TLC := state (ρ s).

  Definition I : assertion := fun s => exists w, ρ s = Idle w /\ TLInvP (U s) w.

  (** As in [TicketTowerLock], with the overlay's moves those of [VLP]. *)
  Definition G (t : tid) : rg_relation :=
    fun s1 s2 =>
      (forall t', t' <> t -> TMap.find t' (π s2) = TMap.find t' (π s1)) /\
      HWMove t (state (σ s1)) (state (σ s2)) (pv TLC (state (ρ s1))) /\
      PMove TLC tl_probe t (state (ρ s1)) (state (ρ s2)).

  Definition R (t : tid) : rg_relation :=
    fun s1 s2 =>
      (exists t1, t1 <> t /\ (G t1 s1 s2 \/ GINV t1 s1 s2 \/ GRET t1 s1 s2)) \/ s1 = s2.

  Lemma R_cases t s1 s2 :
    R t s1 s2 ->
    TMap.find t (π s2) = TMap.find t (π s1) /\
    exists t1, t1 <> t /\ HWMove t1 (U s1) (U s2) (pv TLC (O s1)) /\ PMove TLC tl_probe t1 (O s1) (O s2).
  Proof.
    unfold U, O.
    intros [(t1 & Hne & [(Hpi & Hu & Ho) | [(f & Hs & Hr & _ & Hp) | (f & ret & Hs & Hr & _ & Hp)]]) | <-].
    - split; [apply Hpi; congruence|]. exists t1. auto.
    - split; [rewrite Hp, TMap.gso by congruence; reflexivity|].
      exists t1. rewrite Hs, Hr. split; [exact Hne | split; [left; reflexivity | apply pmove_refl]].
    - split; [rewrite Hp, TMap.gro by congruence; reflexivity|].
      exists t1. rewrite Hs, Hr. split; [exact Hne | split; [left; reflexivity | apply pmove_refl]].
    - split; [reflexivity|]. exists (Pos.succ t).
      split; [apply succ_neq | split; [left; reflexivity | apply pmove_refl]].
  Qed.

  (** Another thread's move leaves the memory below the horizon alone. *)
  Lemma move_hw_old t1 u0 u w0 h' :
    HWMove t1 u0 u w0 -> Pos.le h' (vs_hor MemHWg u0) -> hw u h' = hw u0 h'.
  Proof.
    intros Hm Hle. unfold hw.
    rewrite (vlmove_tl_old MemHWg t1 u0 u h' (hwmove_vlmove _ _ _ _ Hm) Hle). reflexivity.
  Qed.

  Section Rely.
    Context (t : tid) (s0 s : @ProofState _ _ VE VF).
    Context (HR : R t s0 s) (HI0 : I s0).

    Lemma I_TLInv : TLInv (U s0) (pv TLC (O s0)).
    Proof using HI0. destruct HI0 as (w & Hw & HT & _). unfold O. rewrite Hw. exact HT. Qed.

    Lemma rely_past : vs_past MemHWg (U s) t = vs_past MemHWg (U s0) t.
    Proof using HR.
      destruct (R_cases _ _ _ HR) as (_ & t1 & Hne & Hu & _).
      exact (vlmove_past MemHWg t1 t _ _ Hne (hwmove_vlmove _ _ _ _ Hu)).
    Qed.

    Lemma rely_hw h' : Pos.le h' (vs_hor MemHWg (U s0)) -> hw (U s) h' = hw (U s0) h'.
    Proof using HR.
      destruct (R_cases _ _ _ HR) as (_ & t1 & _ & Hu & _). exact (move_hw_old t1 _ _ _ h' Hu).
    Qed.

    Lemma rely_tk j t' : tkc (U s0) j = Some t' -> tkc (U s) j = Some t'.
    Proof using HR HI0.
      destruct (R_cases _ _ _ HR) as (_ & t1 & Hne & Hu & _).
      exact (move_tk t1 _ _ _ j t' I_TLInv Hu).
    Qed.

    Lemma rely_wait k : tkc (U s0) k = Some t -> hwc (U s0) l_own <= k -> hwc (U s) l_own <= k.
    Proof using HR HI0.
      intros Hk Hle. pose proof I_TLInv as HT.
      destruct (R_cases _ _ _ HR) as (_ & t1 & Hne & Hu & _).
      destruct (ti_tk _ _ HT k t Hk) as (_ & Hke).
      destruct (move_own t1 _ _ _ HT Hu) as [-> | [(k1 & Hk1 & Htk1 & ->) | (Hh & ->)]].
      - exact Hle.
      - destruct (ti_tk _ _ HT k1 t1 Htk1) as (_ & Hk1e).
        assert (Hne' : k1 <> k) by (intros ->; congruence).
        destruct (even_2 _ Hke) as (a & ->). destruct (even_2 _ Hk1e) as (b & ->). lia.
      - pose proof (holder_odd _ _ HT t1 Hh) as Hodd.
        destruct (even_2 _ Hke) as (a & ->). destruct (odd_2 _ Hodd) as (b & Hb). lia.
    Qed.

    Lemma rely_turn k : tkc (U s0) k = Some t -> hwc (U s0) l_own = k -> hwc (U s) l_own = k.
    Proof using HR HI0.
      intros Hk Heq. pose proof I_TLInv as HT.
      destruct (R_cases _ _ _ HR) as (_ & t1 & Hne & Hu & _).
      destruct (ti_tk _ _ HT k t Hk) as (_ & Hke).
      destruct (move_own t1 _ _ _ HT Hu) as [-> | [(k1 & Hk1 & Htk1 & ->) | (Hh & ->)]].
      - exact Heq.
      - exfalso. subst. congruence.
      - exfalso. pose proof (holder_odd _ _ HT t1 Hh) as Hodd. subst. congruence.
    Qed.

    Lemma rely_hold : th (cur TLC (pv TLC (O s0))) = Some t ->
      th (cur TLC (pv TLC (O s))) = Some t /\ hwc (U s) l_own = hwc (U s0) l_own.
    Proof using HR HI0.
      intros Hh. pose proof I_TLInv as HT.
      destruct (R_cases _ _ _ HR) as (_ & t1 & Hne & Hu & Ho).
      split; [exact (move_th t1 t _ _ Hne (ti_invw _ _ HT) (pmove_vlmove TLC tl_probe _ _ _ Ho) Hh)|].
      pose proof (holder_odd _ _ HT t Hh) as Hodd.
      destruct (move_own t1 _ _ _ HT Hu) as [-> | [(k1 & Hk1 & Htk1 & ->) | (Hh1 & ->)]].
      - reflexivity.
      - exfalso. destruct (ti_tk _ _ HT k1 t1 Htk1) as (_ & Hk1e). congruence.
      - exfalso. congruence.
    Qed.
  End Rely.

  (** ** Assertions and their stability *)

  Open Scope rg_relation_scope.
  Open Scope assertion_scope.

  Definition Pre (t : tid) (f : TOp) : assertion := ALin t (Semantics.ls_inv f).

  (** Waiting with ticket [k]. *)
  Definition Wt (t : tid) (k : nat) : assertion :=
    fun s => tkc (U s) k = Some t /\ hwc (U s) l_own <= k.

  (** [t] has read [k] from [l_own]: the probe of its acquire. *)
  Definition Seen (t : tid) (k : nat) : assertion :=
    fun s => exists r1, In (hR l_own, r1) (vs_past MemHWg (U s) t) /\ hw (U s) r1 l_own = k.

  (** Waiting, after a read of [v]. *)
  Definition Sp (t : tid) (k v : nat) : assertion :=
    fun s => tkc (U s) k = Some t /\ hwc (U s) l_own <= k /\ (v = k -> hwc (U s) l_own = k /\ Seen t k s).

  (** The turn of ticket [k], seen by a read. *)
  Definition Tn (t : tid) (k : nat) : assertion :=
    fun s => tkc (U s) k = Some t /\ hwc (U s) l_own = k /\ Seen t k s.

  Definition Ho (t : tid) : assertion := fun s => th (cur TLC (pv TLC (O s))) = Some t.

  Definition Hrd (t : tid) (v : nat) : assertion :=
    fun s => th (cur TLC (pv TLC (O s))) = Some t /\ hwc (U s) l_own = v.

  Definition SI (t : tid) (X : assertion) : Prop :=
    forall s0 s, I s0 -> X s0 -> R t s0 s -> I s -> X s.

  Lemma stable_I t X : SI t X -> Stable (R t) I (I //\\ X).
  Proof. intros HX s [(s0 & (HI0 & HX0) & HR) HI]. split; [exact HI | exact (HX s0 s HI0 HX0 HR HI)]. Qed.

  Lemma SI_conj t X Y : SI t X -> SI t Y -> SI t (X //\\ Y).
  Proof. intros HX HY s0 s HI0 [Hx Hy] HR HI. split; [exact (HX _ _ HI0 Hx HR HI) | exact (HY _ _ HI0 Hy HR HI)]. Qed.

  Lemma SI_ALin t ls : SI t (ALin t ls).
  Proof. intros s0 s _ H HR _. unfold ALin in *. destruct (R_cases _ _ _ HR) as [-> _]. exact H. Qed.

  Lemma SI_Wt t k : SI t (Wt t k).
  Proof.
    intros s0 s HI0 (Hk & Hle) HR _. split; [exact (rely_tk t s0 s HR HI0 k t Hk)|].
    exact (rely_wait t s0 s HR HI0 k Hk Hle).
  Qed.

  Lemma SI_Seen t k : SI t (Seen t k).
  Proof.
    intros s0 s HI0 (r1 & Hin & Hv) HR _. exists r1. rewrite (rely_past t s0 s HR). split; [exact Hin|].
    rewrite (rely_hw t s0 s HR r1); [exact Hv|].
    exact (past_le_hor MemHWg _ t _ _ (ti_invu _ _ (I_TLInv s0 HI0)) Hin).
  Qed.

  Lemma SI_Sp t k v : SI t (Sp t k v).
  Proof.
    intros s0 s HI0 (Hk & Hle & Hv') HR HI. split; [exact (rely_tk t s0 s HR HI0 k t Hk)|].
    split; [exact (rely_wait t s0 s HR HI0 k Hk Hle)|].
    intros Hvk. destruct (Hv' Hvk) as (Heq & Hseen).
    split; [exact (rely_turn t s0 s HR HI0 k Hk Heq) | exact (SI_Seen t k s0 s HI0 Hseen HR HI)].
  Qed.

  Lemma SI_Tn t k : SI t (Tn t k).
  Proof.
    intros s0 s HI0 (Hk & Heq & Hseen) HR HI. split; [exact (rely_tk t s0 s HR HI0 k t Hk)|].
    split; [exact (rely_turn t s0 s HR HI0 k Hk Heq) | exact (SI_Seen t k s0 s HI0 Hseen HR HI)].
  Qed.

  Lemma SI_Ho t : SI t (Ho t).
  Proof. intros s0 s HI0 Hh HR _. exact (proj1 (rely_hold t s0 s HR HI0 Hh)). Qed.

  Lemma SI_Hrd t v : SI t (Hrd t v).
  Proof.
    intros s0 s HI0 (Hh & Heq) HR _. destruct (rely_hold t s0 s HR HI0 Hh) as (Hh' & Hc).
    split; [exact Hh' | rewrite Hc; exact Heq].
  Qed.

  (** ** Possibility updates *)

  Definition SOnly (X : assertion) : Prop :=
    forall (σ1 σ2 : State VE) (ρ0 : State VF) (π0 : tmap (@Semantics.LinState ETL)),
      state σ2 = state σ1 -> X (σ1, ρ0, π0) -> X (σ2, ρ0, π0).

  Ltac sonly :=
    let Heqs := fresh "Heqs" in let HX := fresh "HX" in
    intros ? ? ? ? Heqs HX;
    unfold Conj, ALin, Pre, Wt, Sp, Tn, Seen, Ho, Hrd, U, O in *; cbn [σ ρ π] in *;
    rewrite ?Heqs; exact HX.

  Lemma pupdate_inv t m X :
    SOnly X -> PUpdate (G t) (Build_ThreadEvent t (InvEv m)) (I //\\ X) (I //\\ X).
  Proof.
    intros HX σ0 ρ0 π0 [HI Hx] σ1 Hs.
    destruct (astep_inv_cases MemHWg t m σ0 σ1 Hs) as (v & -> & ->).
    exists ρ0, π0. split; [apply rt_refl|]. split.
    - split; [exact HI | exact (HX (Idle v) (Pending v t m) ρ0 π0 eq_refl Hx)].
    - split; [intros; reflexivity | split; [left; reflexivity | apply pmove_refl]].
  Qed.

  Lemma noerror t (m : HOp) (s : @ProofState _ _ VE VF) :
    ANoError (VE := VE) (VF := VF) (Build_ThreadEvent t (InvEv m)) s.
  Proof.
    intros He. destruct s as [σ0 ρ0 π0]. simpl in *.
    inversion He as [ev v Herr]; subst. exact Herr.
  Qed.

  Lemma I_step (ρ0 : State VF) (π0 : tmap (@Semantics.LinState ETL)) w u' :
    ρ0 = Idle w -> TLInvP u' w -> I ((Idle u' : State VE), ρ0, π0).
  Proof. intros -> HT. exists w. split; [reflexivity | exact HT]. Qed.

  Lemma I_lp (π0 : tmap (@Semantics.LinState ETL)) w' u' :
    TLInvP u' w' -> I ((Idle u' : State VE), (Idle w' : State VF), π0).
  Proof. intros HT. exists w'. split; [reflexivity | exact HT]. Qed.

  Lemma G_mem t (σ0 σ1 : State VE) (ρ0 : State VF) π0 u u' w m (r : Sig.ar m) :
    state σ0 = u -> state σ1 = u' -> pv TLC (state ρ0) = w ->
    VStep MemHWg (Build_ThreadEvent t (ResEv m r)) u u' -> HWOK t m u w ->
    G t (σ0, ρ0, π0) (σ1, ρ0, π0).
  Proof.
    intros H0 H1 Hw Hs Hok. split; [intros; reflexivity|]. cbn [σ ρ π]. rewrite H0, H1, Hw.
    split; [right; exists m, r; auto | apply pmove_refl].
  Qed.

  Lemma G_lp t (σ0 σ1 : State VE) (w w' : PState TLC) π0 u u' m (r : Sig.ar m) f (rf : Sig.ar f) :
    state σ0 = u -> state σ1 = u' ->
    VStep MemHWg (Build_ThreadEvent t (ResEv m r)) u u' -> HWOK t m u (pv TLC w) ->
    PStep TLC tl_probe (Build_ThreadEvent t (ResEv f rf)) w w' ->
    G t (σ0, (Idle w : State VF), π0)
        (σ1, (Idle w' : State VF), TMap.add t (Semantics.ls_linr f rf) (TMap.add t (Semantics.ls_lini f) π0)).
  Proof.
    intros H0 H1 Hs Hok Hw. split; [intros t' Hne; apply vl_lp_find_other; exact Hne|].
    cbn [σ ρ π state]. rewrite H0, H1.
    split; [right; exists m, r; auto | exact (pmove_step TLC tl_probe t f rf w w' Hw)].
  Qed.

  (** *** Acquire *)

  Lemma acq_faa t k :
    PUpdate (G t) (Build_ThreadEvent t (ResEv (hFAA l_nxt 2) k))
      (I //\\ Pre t tacq) (I //\\ (Pre t tacq //\\ Wt t k)).
  Proof.
    intros σ0 ρ0 π0 [(w & Hρ & HT & HPR & HS) Hlin] σ1 Hs.
    destruct (astep_res_cases MemHWg t _ k σ0 σ1 Hs) as (u & u' & -> & -> & Hv).
    unfold U in HT, HPR. cbn [σ ρ state] in HT, HPR, Hρ.
    destruct (hw_faa_inv u t l_nxt 2 k u' (ti_invu _ _ HT) Hv) as (h & Hhor & Hk & ->).
    pose proof (TLInv_faa u (pv TLC w) t h HT Hhor (VStep_Inv MemHWg _ _ _ Hv (ti_invu _ _ HT))) as HT'.
    exists ρ0, π0. split; [apply rt_refl|]. split.
    - split; [exact (I_step _ _ w _ Hρ (TLInvP_mem _ _ _ HPR HS HT' (past_app_mono _ _ _ _ _))) | split; [exact Hlin|]].
      unfold Wt, U, tkc, hwc. cbn [σ state]. rewrite cur_app. cbn [fst snd tk_up].
      rewrite Hk, Nat.eqb_refl, hupd_other by discriminate. split; [reflexivity|].
      exact (ti_own _ _ HT).
    - eapply G_mem; [reflexivity | reflexivity | rewrite Hρ; reflexivity | exact Hv | reflexivity].
  Qed.

  Lemma acq_spin t k v :
    PUpdate (G t) (Build_ThreadEvent t (ResEv (hR l_own) v))
      (I //\\ (Pre t tacq //\\ Wt t k)) (I //\\ (Pre t tacq //\\ Sp t k v)).
  Proof.
    intros σ0 ρ0 π0 [(w & Hρ & HT & HPR & HS) (Hlin & Hk & Hle)] σ1 Hs.
    destruct (astep_res_cases MemHWg t _ v σ0 σ1 Hs) as (u & u' & -> & -> & Hv).
    unfold U, Wt in *. cbn [σ ρ state] in *.
    destruct (hw_read_inv u t l_own v u' Hv) as (h & _ & _ & Hval & ->).
    pose proof (TLInv_read u (pv TLC w) t l_own h HT (VStep_Inv MemHWg _ _ _ Hv (ti_invu _ _ HT))) as HT'.
    pose proof (ti_mono _ _ HT h) as Hm.
    exists ρ0, π0. split; [apply rt_refl|]. split.
    - split; [exact (I_step _ _ w _ Hρ (TLInvP_mem _ _ _ HPR HS HT' (past_retro_mono _ _ _ _))) | split; [exact Hlin|]].
      unfold Sp, Seen, U. cbn [σ state].
      rewrite (tkc_retro u t (hR l_own) h (ti_invu _ _ HT)), (hwc_retro u t (hR l_own) h (ti_invu _ _ HT)).
      split; [exact Hk | split; [exact Hle |]].
      intros Hvk. rewrite Hvk in Hval. split; [lia|]. exists h. split.
      + cbn [vs_past upd_retro]. rewrite push_past_self. left. reflexivity.
      + rewrite hw_retro. symmetry. exact Hval.
    - eapply G_mem; [reflexivity | reflexivity | rewrite Hρ; reflexivity | exact Hv | exact Logic.I].
  Qed.

  (** The linearization point of [tacq], with the spin read that saw the
      turn as its probe. *)
  Lemma acq_write t k r :
    PUpdate (G t) (Build_ThreadEvent t (ResEv (hW l_own (S k)) r))
      (I //\\ (Pre t tacq //\\ Tn t k)) (I //\\ ALin t (Semantics.ls_linr tacq tt)).
  Proof.
    intros σ0 ρ0 π0 [(w & Hρ & HT & HPR & HS) (Hlin & Hk & Heq & r1 & Hin1 & Hv1)] σ1 Hs.
    destruct (astep_res_cases MemHWg t _ r σ0 σ1 Hs) as (u & u' & -> & -> & Hv).
    unfold U, Tn in *. cbn [σ ρ state] in *.
    destruct (hw_write_inv u t l_own (S k) r u' (ti_invu _ _ HT) Hv) as (h & Hhor & Hdep & ->).
    destruct (ti_tk _ _ HT k t Hk) as (_ & Hke).
    destruct (pt_cur u (pv TLC w) HT) as (Hcv & _ & _).
    assert (Hfree : th (cur TLC (pv TLC w)) = None) by (apply (ti_par _ _ HT); rewrite Heq; exact Hke).
    set (ws := mkTS (S (tv (cur TLC (pv TLC w)))) (Some t) (tx (cur TLC (pv TLC w))) (ty (cur TLC (pv TLC w)))).
    assert (Hhw : Pos.lt (vs_hor TLC (pv TLC w)) h)
      by (eapply Pos.le_lt_trans; [exact (ti_hor _ _ HT) | exact Hhor]).
    assert (Hr1 : Pos.le r1 (vs_hor MemHWg u)) by exact (past_le_hor MemHWg u t _ _ (ti_invu _ _ HT) Hin1).
    (* The window of the probe: from the spin read on, the lock is free at the turn of [k]. *)
    assert (Hwin : window TLC (pv TLC w) r1 h).
    { split; [eapply Pos.le_lt_trans; [exact Hr1 | exact Hhor]|].
      intros h' Hle _. apply (TLSpec_const (pv TLC w) r1 (ti_invw _ _ HT) HS); [| | exact Hle].
      - rewrite Hcv, (proj1 (ti_pt _ _ HT r1)), Hv1, Heq. reflexivity.
      - rewrite Hcv, Heq. exact Hke. }
    set (w' := mkPS TLC (upd_app TLC (pv TLC w) t tacq h ws) (probe_upd TLC w t tacq h (Some r1))).
    assert (Hpw : PStep TLC tl_probe (Build_ThreadEvent t (ResEv tacq tt)) w w').
    { refine (pstep_app TLC tl_probe t tacq tt h ws (Some r1) w w' _ eq_refl eq_refl Hhw
                (lp_dep u (pv TLC w) t tacq _ h HT (acc_acq _) Hdep)
                (probe_ok_app u w t tacq h HPR (ti_invu _ _ HT) Hhor) _ Hwin eq_refl).
      rewrite (tl_above TLC (pv TLC w) h (ti_invw _ _ HT) (Pos.lt_le_incl _ _ Hhw)). simpl.
      split; [exact Hfree | reflexivity]. }
    pose proof (TLInv_acq u (pv TLC w) t k h HT Heq Hk Hhor (VStep_Inv MemHWg _ _ _ Hv (ti_invu _ _ HT))
                  (PStep_Inv TLC tl_probe _ _ _ Hpw (ti_invw _ _ HT))) as HT'.
    assert (HTP' : TLInvP (upd_app MemHWg u t (hW l_own (S k)) h (hupd (hwc u) l_own (S k), tkc u)) w').
    { split; [exact HT'|]. split.
      - apply (ProbeRel_upd u _ w t tacq h (Some r1) _ HPR (past_app_mono _ _ _ _ _)).
        intros e He. injection He as <-. exact (past_app_mono _ _ _ _ _ _ _ Hin1).
      - exact (TLSpec_vstep _ _ _ (pstep_vstep TLC tl_probe _ _ _ Hpw) (ti_invw _ _ HT) HS). }
    exists (Idle w'), (TMap.add t (Semantics.ls_linr tacq tt) (TMap.add t (Semantics.ls_lini tacq) π0)).
    split; [rewrite Hρ; exact (vp_lp TLC tl_probe w w' t tacq tt π0 Hlin Hpw)|]. split.
    - split; [exact (I_lp _ _ _ HTP') | apply vl_lp_find].
    - rewrite Hρ. eapply G_lp; [reflexivity | reflexivity | exact Hv | | exact Hpw].
      left. exists k. auto.
  Qed.

  (** *** Release *)

  Lemma rel_read t v :
    PUpdate (G t) (Build_ThreadEvent t (ResEv (hR l_own) v))
      (I //\\ (Pre t trel //\\ Ho t)) (I //\\ (Pre t trel //\\ Hrd t v)).
  Proof.
    intros σ0 ρ0 π0 [(w & Hρ & HT & HPR & HS) (Hlin & Hh)] σ1 Hs.
    destruct (astep_res_cases MemHWg t _ v σ0 σ1 Hs) as (u & u' & -> & -> & Hv).
    unfold U, Ho, O in *. cbn [σ ρ state] in *. rewrite Hρ in Hh. cbn [state] in Hh.
    destruct (hw_read_inv u t l_own v u' Hv) as (h & _ & Hdep & Hval & ->).
    destruct (ti_hold _ _ HT t Hh) as (ha & v0 & Hin & Hc).
    pose proof (Hdep _ _ Hin eq_refl) as Hlt.
    pose proof (TLInv_read u (pv TLC w) t l_own h HT (VStep_Inv MemHWg _ _ _ Hv (ti_invu _ _ HT))) as HT'.
    exists ρ0, π0. split; [apply rt_refl|]. split.
    - split; [exact (I_step _ _ w _ Hρ (TLInvP_mem _ _ _ HPR HS HT' (past_retro_mono _ _ _ _))) | split; [exact Hlin|]].
      unfold Hrd, U, O. cbn [σ ρ state]. rewrite Hρ. cbn [state].
      rewrite (hwc_retro u t (hR l_own) h (ti_invu _ _ HT)).
      split; [exact Hh | rewrite Hval; symmetry; apply Hc; apply Pos.lt_le_incl; exact Hlt].
    - eapply G_mem; [reflexivity | reflexivity | rewrite Hρ; reflexivity | exact Hv | exact Logic.I].
  Qed.

  Lemma rel_write t v r :
    PUpdate (G t) (Build_ThreadEvent t (ResEv (hW l_own (S v)) r))
      (I //\\ (Pre t trel //\\ Hrd t v)) (I //\\ ALin t (Semantics.ls_linr trel tt)).
  Proof.
    intros σ0 ρ0 π0 [(w & Hρ & HT & HPR & HS) (Hlin & Hh & Heq)] σ1 Hs.
    destruct (astep_res_cases MemHWg t _ r σ0 σ1 Hs) as (u & u' & -> & -> & Hv).
    unfold U, O in *. cbn [σ ρ state] in *. rewrite Hρ in Hh. cbn [state] in Hh.
    destruct (hw_write_inv u t l_own (S v) r u' (ti_invu _ _ HT) Hv) as (h & Hhor & Hdep & ->).
    subst v.
    set (ws := mkTS (S (tv (cur TLC (pv TLC w)))) None (tx (cur TLC (pv TLC w))) (ty (cur TLC (pv TLC w)))).
    assert (Hhw : Pos.lt (vs_hor TLC (pv TLC w)) h)
      by (eapply Pos.le_lt_trans; [exact (ti_hor _ _ HT) | exact Hhor]).
    set (w' := mkPS TLC (upd_app TLC (pv TLC w) t trel h ws) (probe_upd TLC w t trel h None)).
    assert (Hpw : PStep TLC tl_probe (Build_ThreadEvent t (ResEv trel tt)) w w').
    { refine (pstep_app TLC tl_probe t trel tt h ws None w w' _ eq_refl eq_refl Hhw
                (lp_dep u (pv TLC w) t trel _ h HT (acc_rel _) Hdep)
                (probe_ok_app u w t trel h HPR (ti_invu _ _ HT) Hhor) _ Logic.I eq_refl).
      rewrite (tl_above TLC (pv TLC w) h (ti_invw _ _ HT) (Pos.lt_le_incl _ _ Hhw)). simpl.
      split; [exact Hh | reflexivity]. }
    pose proof (TLInv_rel u (pv TLC w) t h HT Hh Hhor (VStep_Inv MemHWg _ _ _ Hv (ti_invu _ _ HT))
                  (PStep_Inv TLC tl_probe _ _ _ Hpw (ti_invw _ _ HT))) as HT'.
    assert (HTP' : TLInvP (upd_app MemHWg u t (hW l_own (S (hwc u l_own))) h
                             (hupd (hwc u) l_own (S (hwc u l_own)), tkc u)) w').
    { split; [exact HT'|]. split.
      - apply (ProbeRel_upd u _ w t trel h None _ HPR (past_app_mono _ _ _ _ _)). intros e He. discriminate.
      - exact (TLSpec_vstep _ _ _ (pstep_vstep TLC tl_probe _ _ _ Hpw) (ti_invw _ _ HT) HS). }
    exists (Idle w'), (TMap.add t (Semantics.ls_linr trel tt) (TMap.add t (Semantics.ls_lini trel) π0)).
    split; [rewrite Hρ; exact (vp_lp TLC tl_probe w w' t trel tt π0 Hlin Hpw)|]. split.
    - split; [exact (I_lp _ _ _ HTP') | apply vl_lp_find].
    - rewrite Hρ. eapply G_lp; [reflexivity | reflexivity | exact Hv | | exact Hpw].
      right. auto.
  Qed.

  (** *** Reads of the version and of the data *)

  Lemma read_lp t (f : TOp) l (v : nat) (rf : TAr f) :
    acc f (hR l) -> vl_retro TLC f = true ->
    (forall w u h, TLInv u w -> v = hw u h l -> vl_spec TLC (vs_tl TLC w h) t f rf (vs_tl TLC w h)) ->
    PUpdate (G t) (Build_ThreadEvent t (ResEv (hR l) v))
      (I //\\ Pre t f) (I //\\ ALin t (Semantics.ls_linr f rf)).
  Proof.
    intros Hacc Hr Hspec σ0 ρ0 π0 [(w & Hρ & HT & HPR & HS) Hlin] σ1 Hs.
    destruct (astep_res_cases MemHWg t (hR l) v σ0 σ1 Hs) as (u & u' & -> & -> & Hv).
    unfold U in *. cbn [σ ρ state] in *.
    destruct (hw_read_inv u t l v u' Hv) as (h & Hfl & Hdep & Hval & ->).
    set (w' := mkPS TLC (upd_retro TLC (pv TLC w) t f h) (pp TLC w)).
    assert (Hpw : PStep TLC tl_probe (Build_ThreadEvent t (ResEv f rf)) w w').
    { refine (pstep_retro TLC tl_probe t f rf h w w' _ eq_refl Hr _
                (lp_dep u (pv TLC w) t f _ h HT Hacc Hdep) (probe_ok_read u w t l h f HPR Hdep)
                (Hspec (pv TLC w) u h HT Hval) eq_refl).
      rewrite (ti_flw _ _ HT). rewrite (ti_flu _ _ HT) in Hfl. exact Hfl. }
    pose proof (TLInv_read_lp u (pv TLC w) t l h f HT Hacc (VStep_Inv MemHWg _ _ _ Hv (ti_invu _ _ HT))
                  (PStep_Inv TLC tl_probe _ _ _ Hpw (ti_invw _ _ HT))) as HT'.
    assert (HTP' : TLInvP (upd_retro MemHWg u t (hR l) h) w').
    { split; [exact HT'|]. split.
      - intros t' o w0 e Hin. exact (past_retro_mono _ _ _ _ _ _ (HPR _ _ _ _ Hin)).
      - exact (TLSpec_retro _ t f h HS). }
    exists (Idle w'), (TMap.add t (Semantics.ls_linr f rf) (TMap.add t (Semantics.ls_lini f) π0)).
    split; [rewrite Hρ; exact (vp_lp TLC tl_probe w w' t f rf π0 Hlin Hpw)|]. split.
    - split; [exact (I_lp _ _ _ HTP') | apply vl_lp_find].
    - rewrite Hρ. eapply G_lp; [reflexivity | reflexivity | exact Hv | exact Logic.I | exact Hpw].
  Qed.

  Lemma gt_read t v :
    PUpdate (G t) (Build_ThreadEvent t (ResEv (hR l_own) v))
      (I //\\ Pre t tgt) (I //\\ ALin t (Semantics.ls_linr tgt v)).
  Proof.
    apply (read_lp t tgt l_own v v); [constructor | reflexivity |].
    intros w u h HT ->. simpl. split; [|reflexivity]. symmetry. exact (proj1 (ti_pt _ _ HT h)).
  Qed.

  Lemma dr_read t l v :
    PUpdate (G t) (Build_ThreadEvent t (ResEv (hR (dloc l)) v))
      (I //\\ Pre t (tdr l)) (I //\\ ALin t (Semantics.ls_linr (tdr l) v)).
  Proof.
    apply (read_lp t (tdr l) (dloc l) v v); [constructor | reflexivity |].
    intros w u h HT ->. simpl. split; [|reflexivity].
    destruct (ti_pt _ _ HT h) as (_ & Hx & Hy). destruct l; simpl; symmetry; assumption.
  Qed.

  (** *** Data write *)

  Lemma dw_write t l a r :
    PUpdate (G t) (Build_ThreadEvent t (ResEv (hW (dloc l) a) r))
      (I //\\ (Pre t (tdw l a) //\\ Ho t)) (I //\\ ALin t (Semantics.ls_linr (tdw l a) tt)).
  Proof.
    intros σ0 ρ0 π0 [(w & Hρ & HT & HPR & HS) (Hlin & Hh)] σ1 Hs.
    destruct (astep_res_cases MemHWg t _ r σ0 σ1 Hs) as (u & u' & -> & -> & Hv).
    unfold U, Ho, O in *. cbn [σ ρ state] in *. rewrite Hρ in Hh. cbn [state] in Hh.
    destruct (hw_write_inv u t (dloc l) a r u' (ti_invu _ _ HT) Hv) as (h & Hhor & Hdep & ->).
    set (ws := tset (cur TLC (pv TLC w)) l a).
    assert (Hhw : Pos.lt (vs_hor TLC (pv TLC w)) h)
      by (eapply Pos.le_lt_trans; [exact (ti_hor _ _ HT) | exact Hhor]).
    set (w' := mkPS TLC (upd_app TLC (pv TLC w) t (tdw l a) h ws) (probe_upd TLC w t (tdw l a) h None)).
    assert (Hpw : PStep TLC tl_probe (Build_ThreadEvent t (ResEv (tdw l a) tt)) w w').
    { refine (pstep_app TLC tl_probe t (tdw l a) tt h ws None w w' _ eq_refl eq_refl Hhw
                (lp_dep u (pv TLC w) t (tdw l a) _ h HT (acc_dw _ _) Hdep)
                (probe_ok_app u w t (tdw l a) h HPR (ti_invu _ _ HT) Hhor) _ Logic.I eq_refl).
      rewrite (tl_above TLC (pv TLC w) h (ti_invw _ _ HT) (Pos.lt_le_incl _ _ Hhw)). simpl.
      split; [exact Hh | reflexivity]. }
    pose proof (TLInv_dw u (pv TLC w) t l a h HT Hh Hhor (VStep_Inv MemHWg _ _ _ Hv (ti_invu _ _ HT))
                  (PStep_Inv TLC tl_probe _ _ _ Hpw (ti_invw _ _ HT))) as HT'.
    assert (HTP' : TLInvP (upd_app MemHWg u t (hW (dloc l) a) h (hupd (hwc u) (dloc l) a, tkc u)) w').
    { split; [exact HT'|]. split.
      - apply (ProbeRel_upd u _ w t (tdw l a) h None _ HPR (past_app_mono _ _ _ _ _)). intros e He. discriminate.
      - exact (TLSpec_vstep _ _ _ (pstep_vstep TLC tl_probe _ _ _ Hpw) (ti_invw _ _ HT) HS). }
    exists (Idle w'), (TMap.add t (Semantics.ls_linr (tdw l a) tt) (TMap.add t (Semantics.ls_lini (tdw l a)) π0)).
    split; [rewrite Hρ; exact (vp_lp TLC tl_probe w w' t (tdw l a) tt π0 Hlin Hpw)|]. split.
    - split; [exact (I_lp _ _ _ HTP') | apply vl_lp_find].
    - rewrite Hρ. eapply G_lp; [reflexivity | reflexivity | exact Hv | | exact Hpw].
      destruct l; exact Hh.
  Qed.

  (** ** The methods *)

  Lemma Pinv_gen t f : ⊨ Ginv t f ⊚ I ==>> I //\\ Pre t f.
  Proof.
    intros s (s0 & HI0 & (Hσ & Hρ & _ & Hπ)). split.
    - destruct HI0 as (w & Hw & HT). exists w. unfold U in *. rewrite <- Hσ, <- Hρ. auto.
    - unfold Pre, ALin. rewrite Hπ. apply TMap.gss.
  Qed.

  Lemma Qret_gen t f ret (X : assertion) : ⊨ Gret t f ret ⊚ (I //\\ X) ==>> I.
  Proof.
    intros s (s0 & (HI0 & _) & (Hσ & Hρ & _)).
    destruct HI0 as (w & Hw & HT). exists w. unfold U in *. rewrite <- Hσ, <- Hρ. auto.
  Qed.

  Lemma vis_step {A} t (m : HOp) (k : HAr m -> Prog EHW A) (X : assertion) (Y : HAr m -> assertion) Q :
    SOnly X -> SI t X -> (forall ret, SI t (Y ret)) ->
    (forall ret, PUpdate (G t) (Build_ThreadEvent t (ResEv m ret)) (I //\\ X) (I //\\ Y ret)) ->
    (forall ret, [VE, VF, R t, G t, I, t] ⊢ {{ I //\\ Y ret }} k ret {{ Q }}) ->
    [VE, VF, R t, G t, I, t] ⊢ {{ I //\\ X }} Vis m k {{ Q }}.
  Proof.
    intros Hso HsX HsY Hres Hk.
    apply provable_vis_safe with (P' := I //\\ X) (Q' := fun ret => I //\\ Y ret).
    - intros s _. apply noerror.
    - intros s [HI _]. exact HI.
    - intros ret s [HI _]. exact HI.
    - apply stable_I. exact HsX.
    - intros ret. apply stable_I. exact (HsY ret).
    - apply pupdate_inv. exact Hso.
    - exact Hres.
    - exact Hk.
  Qed.

  (** The first step of a method that is an error unless its caller
      holds the lock. *)
  Lemma vis_step_err {A} t (m : HOp) (k : HAr m -> Prog EHW A) (X X' : assertion) (Y : HAr m -> assertion) Q :
    (forall s, (I //\\ X) s -> (I //\\ X') s \/ APError s) ->
    SOnly X' -> SI t X' -> (forall ret, SI t (Y ret)) ->
    (forall ret, PUpdate (G t) (Build_ThreadEvent t (ResEv m ret)) (I //\\ X') (I //\\ Y ret)) ->
    (forall ret, [VE, VF, R t, G t, I, t] ⊢ {{ I //\\ Y ret }} k ret {{ Q }}) ->
    [VE, VF, R t, G t, I, t] ⊢ {{ I //\\ X }} Vis m k {{ Q }}.
  Proof.
    intros Hsplit Hso HsX HsY Hres Hk.
    apply provable_vis with (P := I //\\ X') (P' := I //\\ X') (Q' := fun ret => I //\\ Y ret).
    - exact Hsplit.
    - intros s _. apply noerror.
    - intros s [HI _]. exact HI.
    - intros ret s [HI _]. exact HI.
    - apply stable_I. exact HsX.
    - intros ret. apply stable_I. exact (HsY ret).
    - apply pupdate_inv. exact Hso.
    - exact Hres.
    - exact Hk.
  Qed.

  Lemma holder_split t f :
    (forall x : TS, th x <> Some t -> vl_err TLC t f x) ->
    forall s, (I //\\ Pre t f) s -> (I //\\ (Pre t f //\\ Ho t)) s \/ APError s.
  Proof.
    intros Herr s [HI Hlin]. destruct HI as (w & Hρ & HT).
    destruct (th (cur TLC (pv TLC w))) as [t'|] eqn:Hth.
    - destruct (Pos.eq_dec t' t) as [-> | Hne].
      + left. split; [exists w; split; assumption|]. split; [exact Hlin|].
        unfold Ho, O. rewrite Hρ. exact Hth.
      + right. unfold APError. rewrite Hρ. apply (vp_lp_error TLC tl_probe w t f); [exact Hlin|].
        apply Herr. rewrite Hth. congruence.
    - right. unfold APError. rewrite Hρ. apply (vp_lp_error TLC tl_probe w t f); [exact Hlin|].
      apply Herr. rewrite Hth. discriminate.
  Qed.

  Lemma ret_step {A} t (a : A) (X : assertion) (Q : A -> assertion) (Y : assertion) :
    (forall s, X s -> Y s) -> Q a = I //\\ Y -> SI t Y ->
    [VE, VF, R t, G t, I, t] ⊢ {{ I //\\ X }} Ret a {{ Q }}.
  Proof.
    intros HXY HQ HY. apply provable_ret_safe; rewrite HQ.
    - intros s [HI Hx]. exact (conj HI (HXY s Hx)).
    - intros s [HI _]. exact HI.
    - apply stable_I. exact HY.
  Qed.

  Definition Post (t : tid) (f : TOp) (ret : TAr f) : assertion :=
    I //\\ ALin t (Semantics.ls_linr f ret).

  Lemma acq_triple t :
    [VE, VF, R t, G t, I, t] ⊢ {{ I //\\ Pre t tacq }} acq_impl {{ Post t tacq }}.
  Proof.
    unfold acq_impl.
    apply vis_step with (Y := fun k => Pre t tacq //\\ Wt t k).
    { sonly. }
    { apply SI_ALin. }
    { intros k. apply SI_conj; [apply SI_ALin | apply SI_Wt]. }
    { apply acq_faa. }
    intros k.
    apply provable_seq with
      (Q' := fun a => (I //\\ (Pre t tacq //\\ Sp t k a)) //\\ ⌜negb (Nat.eqb a k) = false⌝).
    - apply provable_dowhile.
      + intros a s ((HI & Hlin & Hk & Hle & _) & _). split; [exact HI | split; [exact Hlin | split; assumption]].
      + intros a s [HI _]. exact HI.
      + intros a. apply stable_I, SI_conj; [apply SI_ALin | apply SI_Sp].
      + unfold spin_body. apply vis_step with (Y := fun v => Pre t tacq //\\ Sp t k v).
        { sonly. }
        { apply SI_conj; [apply SI_ALin | apply SI_Wt]. }
        { intros v. apply SI_conj; [apply SI_ALin | apply SI_Sp]. }
        { apply acq_spin. }
        intros v. apply ret_step with (Y := Pre t tacq //\\ Sp t k v).
        * intros s H. exact H.
        * reflexivity.
        * apply SI_conj; [apply SI_ALin | apply SI_Sp].
    - intros a.
      apply provable_conseq_weak_pre with (P' := I //\\ (Pre t tacq //\\ Tn t k)).
      { intros s ((HI & Hlin & Hk & _ & Heq) & Hb). unfold APure in Hb.
        destruct (Nat.eqb a k) eqn:Hak; [|discriminate]. apply Nat.eqb_eq in Hak.
        split; [exact HI | split; [exact Hlin | split; [exact Hk | exact (Heq Hak)]]]. }
      apply vis_step with (Y := fun _ => ALin t (Semantics.ls_linr tacq tt)).
      { sonly. }
      { apply SI_conj; [apply SI_ALin | apply SI_Tn]. }
      { intros _. apply SI_ALin. }
      { apply acq_write. }
      intros _. apply ret_step with (Y := ALin t (Semantics.ls_linr tacq tt)).
      + intros s H. exact H.
      + reflexivity.
      + apply SI_ALin.
  Qed.

  Lemma rel_triple t :
    [VE, VF, R t, G t, I, t] ⊢ {{ I //\\ Pre t trel }} rel_impl {{ Post t trel }}.
  Proof.
    unfold rel_impl.
    apply vis_step_err with (X' := Pre t trel //\\ Ho t) (Y := fun v => Pre t trel //\\ Hrd t v).
    { apply holder_split. intros x Hx. exact Hx. }
    { sonly. }
    { apply SI_conj; [apply SI_ALin | apply SI_Ho]. }
    { intros v. apply SI_conj; [apply SI_ALin | apply SI_Hrd]. }
    { apply rel_read. }
    intros v. apply vis_step with (Y := fun _ => ALin t (Semantics.ls_linr trel tt)).
    { sonly. }
    { apply SI_conj; [apply SI_ALin | apply SI_Hrd]. }
    { intros _. apply SI_ALin. }
    { apply rel_write. }
    intros _. apply ret_step with (Y := ALin t (Semantics.ls_linr trel tt)).
    - intros s H. exact H.
    - reflexivity.
    - apply SI_ALin.
  Qed.

  Lemma gt_triple t :
    [VE, VF, R t, G t, I, t] ⊢ {{ I //\\ Pre t tgt }} gt_impl {{ Post t tgt }}.
  Proof.
    unfold gt_impl.
    apply vis_step with (Y := fun v => ALin t (Semantics.ls_linr tgt v)).
    { sonly. }
    { apply SI_ALin. }
    { intros v. apply SI_ALin. }
    { apply gt_read. }
    intros v. apply ret_step with (Y := ALin t (Semantics.ls_linr tgt v)).
    - intros s H. exact H.
    - reflexivity.
    - apply SI_ALin.
  Qed.

  Lemma dr_triple t l :
    [VE, VF, R t, G t, I, t] ⊢ {{ I //\\ Pre t (tdr l) }} dr_impl l {{ Post t (tdr l) }}.
  Proof.
    unfold dr_impl.
    apply vis_step with (Y := fun v => ALin t (Semantics.ls_linr (tdr l) v)).
    { sonly. }
    { apply SI_ALin. }
    { intros v. apply SI_ALin. }
    { apply dr_read. }
    intros v. apply ret_step with (Y := ALin t (Semantics.ls_linr (tdr l) v)).
    - intros s H. exact H.
    - reflexivity.
    - apply SI_ALin.
  Qed.

  Lemma dw_triple t l a :
    [VE, VF, R t, G t, I, t] ⊢ {{ I //\\ Pre t (tdw l a) }} dw_impl l a {{ Post t (tdw l a) }}.
  Proof.
    unfold dw_impl.
    apply vis_step_err with (X' := Pre t (tdw l a) //\\ Ho t) (Y := fun _ => ALin t (Semantics.ls_linr (tdw l a) tt)).
    { apply holder_split. intros x Hx. exact Hx. }
    { sonly. }
    { apply SI_conj; [apply SI_ALin | apply SI_Ho]. }
    { intros _. apply SI_ALin. }
    { apply dw_write. }
    intros _. apply ret_step with (Y := ALin t (Semantics.ls_linr (tdw l a) tt)).
    - intros s H. exact H.
    - reflexivity.
    - apply SI_ALin.
  Qed.

  (** ** Correctness *)

  Lemma ValidRGI_TL t : RGISimulation.ValidRGI (R t) (G t) I t.
  Proof.
    constructor. intros s s' HR _. destruct (R_cases _ _ _ HR) as [Hf _]. rewrite Hf. tauto.
  Qed.

  Lemma RG_compat t1 t2 :
    t1 <> t2 -> (G t1 ∪ (GINV t1 ∪ GRET t1 ∪ GId) ⊆ R t2)%RGRelation.
  Proof.
    intros Hne s s' [HG | [[Hi | Hr] | Hid]].
    - left. exists t1. auto.
    - left. exists t1. auto.
    - left. exists t1. auto.
    - right. exact Hid.
  Qed.

  Lemma TLInvP_init : TLInvP (vinit MemHWg (hw_init, tk_init)) (pinit TLC tl_init).
  Proof.
    split; [exact TLInv_init|]. split; [|exact TLSpec_init].
    intros t o w0 e Hin. simpl in Hin. contradiction.
  Qed.

  Lemma method_provable t f :
    exists P Q, MethodProvable VE VF M_TL (R t) (G t) I t f P Q.
  Proof.
    exists (I //\\ Pre t f), (Post t f). constructor.
    - apply Pinv_gen.
    - intros s [HI _]. exact HI.
    - apply stable_I, SI_ALin.
    - intros ret. apply Qret_gen.
    - intros ret σ0 ρ0 π0 [_ H]. exact H.
    - destruct f as [ | | | l | l a].
      + exact (acq_triple t).
      + exact (rel_triple t).
      + exact (gt_triple t).
      + exact (dr_triple t l).
      + exact (dw_triple t l a).
  Qed.

  Theorem M_TL_probe_ghost :
    TPSimulation.cal (VE := VL MemHWg) (VF := VLP TLC tl_probe) M_TL
      (Idle (vinit MemHWg (hw_init, tk_init))) (Idle (pinit TLC tl_init)).
  Proof.
    eapply RGILogic.soundness with (R := R) (G := G) (I := I).
    - exact ValidRGI_TL.
    - exact RG_compat.
    - exact method_provable.
    - exists (pinit TLC tl_init). split; [reflexivity | exact TLInvP_init].
  Qed.

  (** ** The same proof over the plain memory *)

  Theorem M_TL_probe :
    TPSimulation.cal (VE := VL MemHW) (VF := VLP TLC tl_probe) M_TL
      (Idle (vinit MemHW hw_init)) (Idle (pinit TLC tl_init)).
  Proof.
    exact (ViewLiftGhost.cal_ghost_to_plain MemHW tk_up (VLP TLC tl_probe) M_TL hw_init tk_init
             (Idle (pinit TLC tl_init)) M_TL_probe_ghost).
  Qed.
End TicketTowerLockProbe.
