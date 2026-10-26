(** * The SeqLock with a read-modify-write writer, against presentation B of the lock

    [M_SLT] implements the record [RecT] ([TicketTowerProbeSpecs]: the
    record of [TicketTowerSpecs.RecP] with [ctick], which increments both
    fields) over the ticket lock with data, presented as [VL TLCp]:
    presentation B, where a data read is ordered after the reader's own
    [tacq].

    - [cwrite a b]: the writer of [TicketTowerSeqLock.M_SL];
    - [ctick]: [tacq; a <- tdr dx; b <- tdr dy; tdw dx (a+1); tdw dy (b+1);
      trel]: the writer reads the data under the lock and writes them
      back incremented;
    - [cread]: the reader of [TicketTowerSeqLock.M_SL].

    The proof is adapted from that of [TicketTowerSeqLock] (its invariant
    [SLInv] and lemmas are re-proved for [TLCpm] and [RecT]); it works
    over [VL TLCpm] ([TLCp] with the data of the last release as a
    ghost) and adds the ticker.  The
    ticker's data reads are timestamped above its [tacq]
    ([TLCp_dep_acq_dr]).  From the acquire on, only the holder changes
    the lock's timeline ([vlmove_holder_tl]), and the data are those of
    the last release ([TickV]).  So the ticker reads the current record,
    and its linearization point is its [trel], like the writer's.  The
    proof uses the plain dependency table of [TLCp] and no probe.

    Over [TLC] the ticker's data reads are not ordered after its [tacq]:
    a holder can read data from before the last release, even a torn
    state ([TicketTowerRMW.tlc_torn_holder_read]), and [tick_read] fails.
    Over presentation A the ticker's data reads are ordered only after
    the probe of its acquire, so a read may lie in the probe's window,
    below the acquire: an invariant over A would have to carry the
    windows of the probes.  Also, the ghost transfer of [ViewLiftGhost]
    (which supplies [TLCpm]) is stated for [VL] underlays only; the ghost
    is a convenience here (see [TicketTowerSeqLock]), not a necessity.
    [TicketTowerRMW.M_SLT_A] obtains the result over A from this proof,
    through the bridge [lock_A_sim_by_B].

    Results: [M_SLT_ghost] over [VL TLCpm], [M_SLT_B] over [VL TLCp]. *)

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
Require Import examples.View.TicketTowerSpecs.
Require Import examples.View.TicketTowerProbeSpecs.
Require Import examples.View.TicketTowerSeqLock.

Module TicketTowerSeqLockRMW.
  Import LinCCALBase.
  Import LTSSpec.
  Import Lang.
  Import AssertionsSingle.
  Import RGILogic.
  Import TPSimulation.
  Import AtomicLTS ViewLift ViewLiftRG TicketTowerSpecs TicketTowerProbeSpecs.
  Import (coercions, canonicals, notations) Sig.
  Import (notations) LinCCAL.
  Open Scope prog_scope.

  (** ** The implementation *)

  Definition tick_impl : Prog ETL unit :=
    tacq >= _ => tdr dx >= a => tdr dy >= b => tdw dx (S a) >= _ => tdw dy (S b) >= _ => trel >= _ => Ret tt.

  Definition M_SLT : ModuleImpl ETL ECRec :=
    fun m _ =>
      match m as m0 return Prog ETL (CAr m0) with
      | cwrite a b => TicketTowerSeqLock.write_impl a b
      | ctick => tick_impl
      | cread => TicketTowerSeqLock.read_impl
      end.

  (** ** Lifted states *)

  Notation VE := (VL TLCpm).
  Notation VF := (VL RecT).

  Definition assertion := @Assertion (@ProofState _ _ VE VF).
  Definition rg_relation := @RGRelation _ _ VE VF.

  Definition lk (v : VState TLCpm) (h : Time) : TS := fst (vs_tl TLCpm v h).
  Definition gh (v : VState TLCpm) (h : Time) : nat * nat := snd (vs_tl TLCpm v h).
  Definition lkc (v : VState TLCpm) : TS := fst (cur TLCpm v).
  Definition ghc (v : VState TLCpm) : nat * nat := snd (cur TLCpm v).

  (** The record operation and the lock operation at the same timestamp. *)
  Variant racc : COp -> TOp -> Prop :=
  | racc_w a b : racc (cwrite a b) trel
  | racc_t : racc ctick trel
  | racc_r : racc cread tgt.

  (** The invariant of [TicketTowerSeqLock]. *)
  Record SLInv (v : VState TLCpm) (r : VState RecT) : Prop := {
    si_invv : Inv TLCpm v;
    si_invr : Inv RecT r;
    si_flv : vs_floor TLCpm v = xH;
    si_flr : vs_floor RecT r = xH;
    si_hor : Pos.le (vs_hor RecT r) (vs_hor TLCpm v);
    si_rec : forall h, vs_tl RecT r h = gh v h;
    si_free : forall h, Nat.even (tv (lk v h)) = true -> (tx (lk v h), ty (lk v h)) = gh v h;
    si_mono : forall h h', Pos.le h h' -> tv (lk v h) <= tv (lk v h');
    si_epoch : forall h h', Pos.le h h' -> tv (lk v h) = tv (lk v h') -> gh v h = gh v h';
    si_par : th (lkc v) = None <-> Nat.even (tv (lkc v)) = true;
    si_past : PastRel TLCpm RecT racc v r;
  }.

  Definition U (s : @ProofState _ _ VE VF) : VState TLCpm := state (σ s).

  Definition I : assertion :=
    fun s => exists r, ρ s = Idle r /\ SLInv (U s) r.

  (** ** Guarantee and rely *)

  Definition G (t : tid) : rg_relation :=
    fun s1 s2 =>
      (forall t', t' <> t -> TMap.find t' (π s2) = TMap.find t' (π s1)) /\
      VLMove TLCpm t (state (σ s1)) (state (σ s2)) /\
      VLMove RecT t (state (ρ s1)) (state (ρ s2)).

  Definition R (t : tid) : rg_relation :=
    fun s1 s2 =>
      (exists t1, t1 <> t /\ (G t1 s1 s2 \/ GINV t1 s1 s2 \/ GRET t1 s1 s2)) \/ s1 = s2.

  Lemma succ_neq (t : tid) : Pos.succ t <> t.
  Proof. intros H. pose proof (Pos.lt_succ_diag_r t). rewrite H in H0. exact (Pos.lt_irrefl _ H0). Qed.

  Lemma R_cases t s1 s2 :
    R t s1 s2 ->
    TMap.find t (π s2) = TMap.find t (π s1) /\
    exists t1, t1 <> t /\
      VLMove TLCpm t1 (state (σ s1)) (state (σ s2)) /\
      VLMove RecT t1 (state (ρ s1)) (state (ρ s2)).
  Proof.
    intros [(t1 & Hne & [(Hpi & Hu & Ho) | [(f & Hs & Hr & _ & Hp) | (f & ret & Hs & Hr & _ & Hp)]]) | <-].
    - split; [apply Hpi; congruence|]. exists t1. auto.
    - split; [rewrite Hp, TMap.gso by congruence; reflexivity|].
      exists t1. rewrite Hs, Hr. split; [exact Hne | split; apply vlmove_refl].
    - split; [rewrite Hp, TMap.gro by congruence; reflexivity|].
      exists t1. rewrite Hs, Hr. split; [exact Hne | split; apply vlmove_refl].
    - split; [reflexivity|]. exists (Pos.succ t). split; [apply succ_neq | split; apply vlmove_refl].
  Qed.

  (** ** Steps of the lock *)

  Lemma tlcm_spec_acq (s : vl_state TLCpm) t r (st : vl_state TLCpm) :
    vl_spec TLCpm s t tacq r st ->
    th (fst s) = None /\ st = (mkTS (S (tv (fst s))) (Some t) (tx (fst s)) (ty (fst s)), snd s).
  Proof. destruct st as [st g]. intros ((H1 & H2) & H3). simpl in H2, H3. subst. auto. Qed.

  Lemma tlcm_spec_rel (s : vl_state TLCpm) t r (st : vl_state TLCpm) :
    vl_spec TLCpm s t trel r st ->
    th (fst s) = Some t /\ st = (mkTS (S (tv (fst s))) None (tx (fst s)) (ty (fst s)), (tx (fst s), ty (fst s))).
  Proof. destruct st as [st g]. intros ((H1 & H2) & H3). simpl in H2, H3. subst. auto. Qed.

  Lemma tlcm_spec_dw (s : vl_state TLCpm) t l a r (st : vl_state TLCpm) :
    vl_spec TLCpm s t (tdw l a) r st ->
    th (fst s) = Some t /\ st = (tset (fst s) l a, snd s).
  Proof. destruct st as [st g]. intros ((H1 & H2) & H3). simpl in H2, H3. subst. auto. Qed.

  Lemma tlcm_spec_gt (s : vl_state TLCpm) t (r : nat) (st : vl_state TLCpm) :
    vl_spec TLCpm s t tgt r st -> r = tv (fst s).
  Proof. destruct st as [st g]. intros ((H1 & H2) & H3). exact H1. Qed.

  Lemma tlcm_spec_dr (s : vl_state TLCpm) t l (r : nat) (st : vl_state TLCpm) :
    vl_spec TLCpm s t (tdr l) r st -> r = tdat (fst s) l.
  Proof. destruct st as [st g]. intros ((H1 & H2) & H3). exact H1. Qed.

  (** Another thread cannot take, release, or write under a lock held by
      [t]: it leaves the timeline alone. *)
  Lemma vlmove_holder_tl t1 t v v' :
    t1 <> t -> Inv TLCpm v -> VLMove TLCpm t1 v v' -> th (lkc v) = Some t ->
    forall h, vs_tl TLCpm v' h = vs_tl TLCpm v h.
  Proof.
    intros Hne HI [-> | (m & r & Hs)] Hh h; [reflexivity|].
    destruct (vstep_res_cases TLCpm t1 m r v v' Hs)
      as [ (_ & h' & _ & _ & _ & ->) | (Hretro & h' & st & Hhor & _ & Hspec & ->) ]; [reflexivity|].
    exfalso. apply (spec_app_cur TLCpm v t1 m r h' st HI Hhor) in Hspec.
    unfold lkc in Hh. destruct m as [ | | | l | l a]; simpl in Hretro; try discriminate.
    - apply tlcm_spec_acq in Hspec as (Hn & _). congruence.
    - apply tlcm_spec_rel in Hspec as (Hn & _). congruence.
    - apply tlcm_spec_dw in Hspec as (Hn & _). congruence.
  Qed.

  Lemma vlmove_holder t1 t v v' :
    t1 <> t -> Inv TLCpm v -> VLMove TLCpm t1 v v' -> th (lkc v) = Some t -> cur TLCpm v' = cur TLCpm v.
  Proof.
    intros Hne HI [-> | (m & r & Hs)] Hh; [reflexivity|].
    destruct (vstep_res_cur TLCpm t1 m r v v' HI Hs) as [(_ & Hc) | (Hretro & Hspec)]; [exact Hc|].
    unfold lkc in Hh. destruct m as [ | | | l | l a]; simpl in Hretro; try discriminate.
    - apply tlcm_spec_acq in Hspec as (Hn & _). congruence.
    - apply tlcm_spec_rel in Hspec as (Hn & _). congruence.
    - apply tlcm_spec_dw in Hspec as (Hn & _). congruence.
  Qed.

  (** ** Preservation of the invariant *)

  Lemma pos_le_gt (h1 h2 : positive) : Pos.le h1 h2 \/ Pos.lt h2 h1.
  Proof. lia. Qed.

  Section Facts.
    Context (v : VState TLCpm) (r : VState RecT) (HS : SLInv v r).

    Lemma lk_above h : Pos.le (vs_hor TLCpm v) h -> lk v h = lkc v.
    Proof. intros Hh. unfold lk, lkc. rewrite (tl_above TLCpm v h (si_invv _ _ HS) Hh). reflexivity. Qed.

    Lemma gh_above h : Pos.le (vs_hor TLCpm v) h -> gh v h = ghc v.
    Proof. intros Hh. unfold gh, ghc. rewrite (tl_above TLCpm v h (si_invv _ _ HS) Hh). reflexivity. Qed.

    Lemma mono_cur h : tv (lk v h) <= tv (lkc v).
    Proof.
      destruct (pos_le_gt h (vs_hor TLCpm v)) as [Hle | Hgt].
      - rewrite <- (lk_above (vs_hor TLCpm v)) by apply Pos.le_refl. exact (si_mono _ _ HS _ _ Hle).
      - rewrite lk_above by (apply Pos.lt_le_incl; exact Hgt). lia.
    Qed.

    Lemma epoch_cur h : tv (lk v h) = tv (lkc v) -> gh v h = ghc v.
    Proof.
      intros Heq. destruct (pos_le_gt h (vs_hor TLCpm v)) as [Hle | Hgt].
      - rewrite <- (gh_above (vs_hor TLCpm v)) by apply Pos.le_refl.
        apply (si_epoch _ _ HS _ _ Hle). rewrite (lk_above (vs_hor TLCpm v)) by apply Pos.le_refl. exact Heq.
      - apply gh_above. apply Pos.lt_le_incl. exact Hgt.
    Qed.

    Lemma rec_cur : cur RecT r = ghc v.
    Proof.
      rewrite <- (tl_above RecT r (vs_hor TLCpm v) (si_invr _ _ HS) (si_hor _ _ HS)).
      rewrite (si_rec _ _ HS). apply gh_above. apply Pos.le_refl.
    Qed.

    Lemma rec_above h : Pos.le (vs_hor TLCpm v) h -> vs_tl RecT r h = ghc v.
    Proof. intros Hh. rewrite (si_rec _ _ HS). apply gh_above. exact Hh. Qed.
  End Facts.

  (** A retroactive step of the lock, the record unchanged. *)
  Lemma SLInv_retro v r t m (ret : Sig.ar m) v' :
    SLInv v r -> VStep TLCpm (Build_ThreadEvent t (ResEv m ret)) v v' -> vl_retro TLCpm m = true ->
    SLInv v' r.
  Proof.
    intros HS Hs Hr.
    destruct (vstep_res_cases TLCpm t m ret v v' Hs)
      as [ (_ & h & Hfloor & Hdep & Hspec & ->) | (Hr' & _) ]; [|congruence].
    pose proof (VStep_Inv TLCpm _ _ _ Hs (si_invv _ _ HS)) as HI'.
    assert (Hcur : cur TLCpm (upd_retro TLCpm v t m h) = cur TLCpm v) by (apply cur_retro, (si_invv _ _ HS)).
    constructor; simpl; try exact HI'.
    - exact (si_invr _ _ HS).
    - exact (si_flv _ _ HS).
    - exact (si_flr _ _ HS).
    - eapply Pos.le_trans; [exact (si_hor _ _ HS) | apply Pos.le_max_l].
    - exact (si_rec _ _ HS).
    - exact (si_free _ _ HS).
    - exact (si_mono _ _ HS).
    - exact (si_epoch _ _ HS).
    - unfold lkc. rewrite Hcur. exact (si_par _ _ HS).
    - intros t' o h' Hin. destruct (si_past _ _ HS t' o h' Hin) as (o' & Hin' & Hacc).
      exists o'. split; [|exact Hacc]. simpl. unfold push_past.
      destruct (Pos.eqb t t'); [right|]; exact Hin'.
  Qed.

  (** A retroactive [tgt] at [h] with the record read at [h]. *)
  Lemma SLInv_read v r t h :
    SLInv v r -> Inv TLCpm (upd_retro TLCpm v t tgt h) -> Inv RecT (upd_retro RecT r t cread h) ->
    SLInv (upd_retro TLCpm v t tgt h) (upd_retro RecT r t cread h).
  Proof.
    intros HS HI HIr.
    assert (Hcur : cur TLCpm (upd_retro TLCpm v t tgt h) = cur TLCpm v) by (apply cur_retro, (si_invv _ _ HS)).
    constructor; simpl; try exact HI; try exact HIr.
    - exact (si_flv _ _ HS).
    - exact (si_flr _ _ HS).
    - apply Pos.max_le_compat; [exact (si_hor _ _ HS) | apply Pos.le_refl].
    - exact (si_rec _ _ HS).
    - exact (si_free _ _ HS).
    - exact (si_mono _ _ HS).
    - exact (si_epoch _ _ HS).
    - unfold lkc. rewrite Hcur. exact (si_par _ _ HS).
    - eapply (PastRel_push TLCpm RecT racc v r t cread tgt h (si_past _ _ HS) racc_r);
        intros; reflexivity.
  Qed.

  (** Appended steps of the lock.  [st] is the new current state. *)
  Section App.
    Context (v : VState TLCpm) (r : VState RecT) (HS : SLInv v r).
    Context (t : tid) (m : TOp) (h : Time) (st : vl_state TLCpm).
    Context (Hhor : Pos.lt (vs_hor TLCpm v) h).
    Context (HI' : Inv TLCpm (upd_app TLCpm v t m h st)).
    Context (Hmono : tv (lkc v) <= tv (fst st)).
    Context (Hepoch : tv (fst st) = tv (lkc v) -> snd st = ghc v).
    Context (Hfree : Nat.even (tv (fst st)) = true -> (tx (fst st), ty (fst st)) = snd st).
    Context (Hpar : th (fst st) = None <-> Nat.even (tv (fst st)) = true).

    Let v' := upd_app TLCpm v t m h st.

    Lemma lk_app h' : lk v' h' = if Pos.leb h h' then fst st else lk v h'.
    Proof using. unfold lk, v'. simpl. unfold tl_write. destruct (Pos.leb h h'); reflexivity. Qed.

    Lemma gh_app h' : gh v' h' = if Pos.leb h h' then snd st else gh v h'.
    Proof using. unfold gh, v'. simpl. unfold tl_write. destruct (Pos.leb h h'); reflexivity. Qed.

    Lemma app_mono : forall h1 h2, Pos.le h1 h2 -> tv (lk v' h1) <= tv (lk v' h2).
    Proof using HS Hmono.
      clear Hepoch Hfree Hpar.
      intros h1 h2 Hle. rewrite !lk_app.
      destruct (Pos.leb h h1) eqn:H1, (Pos.leb h h2) eqn:H2.
      - lia.
      - apply Pos.leb_le in H1. apply Pos.leb_nle in H2. exfalso. apply H2. eapply Pos.le_trans; eauto.
      - pose proof (mono_cur v r HS h1). lia.
      - exact (si_mono _ _ HS _ _ Hle).
    Qed.

    Lemma app_epoch : forall h1 h2, Pos.le h1 h2 -> tv (lk v' h1) = tv (lk v' h2) -> gh v' h1 = gh v' h2.
    Proof using HS Hmono Hepoch.
      clear Hfree Hpar.
      intros h1 h2 Hle Heq. rewrite !lk_app in Heq. rewrite !gh_app.
      destruct (Pos.leb h h1) eqn:H1, (Pos.leb h h2) eqn:H2.
      - reflexivity.
      - apply Pos.leb_le in H1. apply Pos.leb_nle in H2. exfalso. apply H2. eapply Pos.le_trans; eauto.
      - pose proof (mono_cur v r HS h1).
        assert (Hc : tv (fst st) = tv (lkc v)) by lia.
        rewrite (Hepoch Hc). apply (epoch_cur v r HS). lia.
      - exact (si_epoch _ _ HS _ _ Hle Heq).
    Qed.

    Lemma app_free : forall h', Nat.even (tv (lk v' h')) = true -> (tx (lk v' h'), ty (lk v' h')) = gh v' h'.
    Proof using HS Hfree.
      intros h'. rewrite lk_app, gh_app. destruct (Pos.leb h h'); [exact (Hfree) | exact (si_free _ _ HS h')].
    Qed.

    Lemma app_par : th (lkc v') = None <-> Nat.even (tv (lkc v')) = true.
    Proof using Hpar. unfold lkc, v'. rewrite cur_app. exact Hpar. Qed.
  End App.

  (** [tacq] or [tdw]: the record is unchanged. *)
  Lemma SLInv_app_same v r t m h st :
    SLInv v r -> Pos.lt (vs_hor TLCpm v) h -> Inv TLCpm (upd_app TLCpm v t m h st) ->
    tv (lkc v) <= tv (fst st) ->
    snd st = ghc v ->
    (Nat.even (tv (fst st)) = true -> (tx (fst st), ty (fst st)) = snd st) ->
    (th (fst st) = None <-> Nat.even (tv (fst st)) = true) ->
    SLInv (upd_app TLCpm v t m h st) r.
  Proof.
    intros HS Hhor HI' Hmono Hg Hfree Hpar.
    constructor.
    - exact HI'.
    - exact (si_invr _ _ HS).
    - simpl. exact (si_flv _ _ HS).
    - exact (si_flr _ _ HS).
    - simpl. eapply Pos.le_trans; [exact (si_hor _ _ HS) | apply Pos.lt_le_incl; exact Hhor].
    - intros h'. rewrite (gh_app v t m h st). destruct (Pos.leb h h') eqn:Hb.
      + apply Pos.leb_le in Hb. rewrite Hg. apply (rec_above v r HS).
        apply Pos.lt_le_incl. eapply Pos.lt_le_trans; eauto.
      + exact (si_rec _ _ HS h').
    - exact (app_free v r HS t m h st Hfree).
    - exact (app_mono v r HS t m h st Hmono).
    - apply (app_epoch v r HS t m h st Hmono). intros _. exact Hg.
    - exact (app_par v t m h st Hpar).
    - intros t' o h' Hin. destruct (si_past _ _ HS t' o h' Hin) as (o' & Hin' & Hacc).
      exists o'. split; [|exact Hacc]. simpl. unfold push_past.
      destruct (Pos.eqb t t'); [right|]; exact Hin'.
  Qed.

  (** [trel] at [h], with the record operation [c] appended at [h] with
      new state [ab]. *)
  Lemma SLInv_app_rel v r t h st c ab :
    racc c trel ->
    SLInv v r -> Pos.lt (vs_hor TLCpm v) h -> Inv TLCpm (upd_app TLCpm v t trel h st) ->
    Inv RecT (upd_app RecT r t c h ab) ->
    tv (lkc v) < tv (fst st) ->
    snd st = ab ->
    (Nat.even (tv (fst st)) = true -> (tx (fst st), ty (fst st)) = snd st) ->
    (th (fst st) = None <-> Nat.even (tv (fst st)) = true) ->
    SLInv (upd_app TLCpm v t trel h st) (upd_app RecT r t c h ab).
  Proof.
    intros Hc HS Hhor HI' HIr Hlt Hg Hfree Hpar.
    assert (Hmono : tv (lkc v) <= tv (fst st)) by lia.
    constructor.
    - exact HI'.
    - exact HIr.
    - simpl. exact (si_flv _ _ HS).
    - simpl. exact (si_flr _ _ HS).
    - simpl. apply Pos.le_refl.
    - intros h'. rewrite (gh_app v t trel h st). simpl. unfold tl_write.
      destruct (Pos.leb h h'); [symmetry; exact Hg | exact (si_rec _ _ HS h')].
    - exact (app_free v r HS t trel h st Hfree).
    - exact (app_mono v r HS t trel h st Hmono).
    - apply (app_epoch v r HS t trel h st Hmono). intros Heq. lia.
    - exact (app_par v t trel h st Hpar).
    - eapply (PastRel_push TLCpm RecT racc v r t c trel h (si_past _ _ HS) Hc);
        intros; reflexivity.
  Qed.

  (** ** Assertions *)

  Open Scope rg_relation_scope.
  Open Scope assertion_scope.

  Definition Hold (t : tid) : assertion := fun s => th (lkc (U s)) = Some t.
  Definition WX (a : nat) : assertion := fun s => tx (lkc (U s)) = a.
  Definition WY (b : nat) : assertion := fun s => ty (lkc (U s)) = b.

  (** The ticker's view since its acquire: its [tacq] is in its past, the
      timeline from there on is the current state, and the data are those
      of the last release. *)
  Definition TickV (t : tid) (v : VState TLCpm) : Prop :=
    exists wa, In (tacq, wa) (vs_past TLCpm v t) /\
      (forall h, Pos.le wa h -> vs_tl TLCpm v h = cur TLCpm v) /\
      (tx (lkc v), ty (lkc v)) = ghc v.

  Definition Tick (t : tid) : assertion := fun s => TickV t (U s).

  (** The data of the last release. *)
  Definition GX (a : nat) : assertion := fun s => fst (ghc (U s)) = a.
  Definition GH (a b : nat) : assertion := fun s => ghc (U s) = (a, b).

  (** The reader read the version [s1] at [h1] and the data at [h2], [h3]. *)
  Definition RG1 (t : tid) (s1 : nat) : assertion :=
    fun s => exists h1, In (tgt, h1) (vs_past TLCpm (U s) t) /\ tv (lk (U s) h1) = s1.

  Definition RG2 (t : tid) (s1 a : nat) : assertion :=
    fun s => exists h1 h2, In (tdr dx, h2) (vs_past TLCpm (U s) t) /\ Pos.lt h1 h2 /\
      tv (lk (U s) h1) = s1 /\ tx (lk (U s) h2) = a.

  Definition RG3 (t : tid) (s1 a b : nat) : assertion :=
    fun s => exists h1 h2 h3, In (tdr dy, h3) (vs_past TLCpm (U s) t) /\ Pos.lt h1 h2 /\ Pos.lt h2 h3 /\
      tv (lk (U s) h1) = s1 /\ tx (lk (U s) h2) = a /\ ty (lk (U s) h3) = b.

  (** Stability of a fact in the presence of the invariant. *)
  Definition SI (t : tid) (X : assertion) : Prop :=
    forall s0 s, I s0 -> X s0 -> R t s0 s -> I s -> X s.

  Lemma stable_I t X : SI t X -> Stable (R t) I (I //\\ X).
  Proof. intros HX s [(s0 & (HI0 & HX0) & HR) HI]. split; [exact HI | exact (HX s0 s HI0 HX0 HR HI)]. Qed.

  Lemma SI_conj t X Y : SI t X -> SI t Y -> SI t (X //\\ Y).
  Proof. intros HX HY s0 s HI0 [Hx Hy] HR HI. split; [exact (HX _ _ HI0 Hx HR HI) | exact (HY _ _ HI0 Hy HR HI)]. Qed.

  Lemma SI_ALin t ls : SI t (ALin t ls).
  Proof. intros s0 s _ H HR _. unfold ALin in *. destruct (R_cases _ _ _ HR) as [-> _]. exact H. Qed.

  Lemma I_inv s : I s -> Inv TLCpm (U s).
  Proof. intros (r & _ & HS). exact (si_invv _ _ HS). Qed.

  (** The past of [t] and the timeline below the horizon are kept. *)
  Lemma R_keep t s0 s :
    R t s0 s -> I s0 ->
    vs_past TLCpm (U s) t = vs_past TLCpm (U s0) t /\
    (forall h, Pos.le h (vs_hor TLCpm (U s0)) -> vs_tl TLCpm (U s) h = vs_tl TLCpm (U s0) h).
  Proof.
    intros HR HI0. destruct (R_cases _ _ _ HR) as (_ & t1 & Hne & Hu & _).
    split; [exact (vlmove_past TLCpm t1 t _ _ Hne Hu) | intros h Hh; exact (vlmove_tl_old TLCpm t1 _ _ h Hu Hh)].
  Qed.

  Lemma R_hold t s0 s : R t s0 s -> I s0 -> Hold t s0 -> cur TLCpm (U s) = cur TLCpm (U s0).
  Proof.
    intros HR HI0 Hh. destruct (R_cases _ _ _ HR) as (_ & t1 & Hne & Hu & _).
    exact (vlmove_holder t1 t _ _ Hne (I_inv _ HI0) Hu Hh).
  Qed.

  Lemma R_hold_tl t s0 s : R t s0 s -> I s0 -> Hold t s0 -> forall h, vs_tl TLCpm (U s) h = vs_tl TLCpm (U s0) h.
  Proof.
    intros HR HI0 Hh. destruct (R_cases _ _ _ HR) as (_ & t1 & Hne & Hu & _).
    exact (vlmove_holder_tl t1 t _ _ Hne (I_inv _ HI0) Hu Hh).
  Qed.

  Lemma SI_Hold t : SI t (Hold t).
  Proof. intros s0 s HI0 Hh HR _. unfold Hold, lkc in *. rewrite (R_hold _ _ _ HR HI0 Hh). exact Hh. Qed.

  Lemma SI_HoldXY t a b : SI t (Hold t //\\ WX a //\\ WY b).
  Proof.
    intros s0 s HI0 (Hh & Hx & Hy) HR _. pose proof (R_hold _ _ _ HR HI0 Hh) as Hc.
    unfold Hold, WX, WY, lkc in *. split; [|split]; rewrite Hc; assumption.
  Qed.

  Lemma SI_HoldX t a : SI t (Hold t //\\ WX a).
  Proof.
    intros s0 s HI0 (Hh & Hx) HR _. pose proof (R_hold _ _ _ HR HI0 Hh) as Hc.
    unfold Hold, WX, lkc in *. split; rewrite Hc; assumption.
  Qed.

  (** Facts about the current state are kept while [t] holds the lock. *)
  Definition CurFact (X : assertion) : Prop :=
    forall s0 s, cur TLCpm (U s) = cur TLCpm (U s0) -> X s0 -> X s.

  Lemma SI_Hold_cur t X : CurFact X -> SI t (Hold t //\\ X).
  Proof.
    intros HX s0 s HI0 (Hh & Hx) HR _. pose proof (R_hold _ _ _ HR HI0 Hh) as Hc.
    split; [unfold Hold, lkc in *; rewrite Hc; exact Hh | exact (HX s0 s Hc Hx)].
  Qed.

  Lemma CurFact_conj X Y : CurFact X -> CurFact Y -> CurFact (X //\\ Y).
  Proof. intros HX HY s0 s Hc [Hx Hy]. split; [exact (HX _ _ Hc Hx) | exact (HY _ _ Hc Hy)]. Qed.

  Lemma CurFact_GH a b : CurFact (GH a b).
  Proof. intros s0 s Hc H. unfold GH, ghc in *. rewrite Hc. exact H. Qed.

  Lemma CurFact_WX a : CurFact (WX a).
  Proof. intros s0 s Hc H. unfold WX, lkc in *. rewrite Hc. exact H. Qed.

  Lemma CurFact_WY b : CurFact (WY b).
  Proof. intros s0 s Hc H. unfold WY, lkc in *. rewrite Hc. exact H. Qed.

  Lemma SI_HoldGH t a b : SI t (Hold t //\\ GH a b).
  Proof. apply SI_Hold_cur, CurFact_GH. Qed.

  Lemma SI_HoldGHX t a b x : SI t (Hold t //\\ GH a b //\\ WX x).
  Proof. apply SI_Hold_cur, CurFact_conj; [apply CurFact_GH | apply CurFact_WX]. Qed.

  Lemma SI_HoldGHXY t a b x y : SI t (Hold t //\\ GH a b //\\ WX x //\\ WY y).
  Proof.
    apply SI_Hold_cur, CurFact_conj; [apply CurFact_GH | apply CurFact_conj; [apply CurFact_WX | apply CurFact_WY]].
  Qed.

  Lemma SI_HoldTick t : SI t (Hold t //\\ Tick t).
  Proof.
    intros s0 s HI0 (Hh & wa & Hin & Htl & Hd) HR _.
    pose proof (R_hold _ _ _ HR HI0 Hh) as Hc.
    pose proof (R_hold_tl _ _ _ HR HI0 Hh) as Htl'.
    destruct (R_keep _ _ _ HR HI0) as (Hp & _).
    split; [unfold Hold, lkc in *; rewrite Hc; exact Hh|].
    exists wa. unfold lkc, ghc in *. rewrite Hp, Hc. split; [exact Hin|]. split; [|exact Hd].
    intros h Hh'. rewrite Htl'. exact (Htl h Hh').
  Qed.

  Lemma SI_HoldTickGX t a : SI t (Hold t //\\ Tick t //\\ GX a).
  Proof.
    intros s0 s HI0 (Hh & HT & Hg) HR HI.
    destruct (SI_HoldTick t s0 s HI0 (conj Hh HT) HR HI) as (Hh' & HT').
    split; [exact Hh'|]. split; [exact HT'|].
    unfold GX, ghc in *. rewrite (R_hold _ _ _ HR HI0 Hh). exact Hg.
  Qed.

  Lemma past_hor s t o h : I s -> In (o, h) (vs_past TLCpm (U s) t) -> Pos.le h (vs_hor TLCpm (U s)).
  Proof. intros HI Hin. exact (past_le_hor TLCpm _ _ _ _ (I_inv _ HI) Hin). Qed.

  Lemma SI_RG1 t s1 : SI t (RG1 t s1).
  Proof.
    intros s0 s HI0 (h1 & Hin & Hv) HR _. destruct (R_keep _ _ _ HR HI0) as (Hp & Htl).
    exists h1. rewrite Hp. split; [exact Hin|].
    unfold lk. rewrite Htl by exact (past_hor _ _ _ _ HI0 Hin). exact Hv.
  Qed.

  Lemma SI_RG2 t s1 a : SI t (RG2 t s1 a).
  Proof.
    intros s0 s HI0 (h1 & h2 & Hin & Hlt & Hv & Ha) HR _. destruct (R_keep _ _ _ HR HI0) as (Hp & Htl).
    pose proof (past_hor _ _ _ _ HI0 Hin) as H2.
    exists h1, h2. rewrite Hp. unfold lk in *.
    rewrite !Htl by (try exact H2; apply Pos.lt_le_incl; eapply Pos.lt_le_trans; eauto). auto.
  Qed.

  Lemma SI_RG3 t s1 a b : SI t (RG3 t s1 a b).
  Proof.
    intros s0 s HI0 (h1 & h2 & h3 & Hin & H12 & H23 & Hv & Ha & Hb) HR _.
    destruct (R_keep _ _ _ HR HI0) as (Hp & Htl).
    pose proof (past_hor _ _ _ _ HI0 Hin) as H3.
    assert (H2 : Pos.le h2 (vs_hor TLCpm (U s0))) by (apply Pos.lt_le_incl; eapply Pos.lt_le_trans; eauto).
    assert (H1 : Pos.le h1 (vs_hor TLCpm (U s0))) by (apply Pos.lt_le_incl; eapply Pos.lt_le_trans; eauto).
    exists h1, h2, h3. rewrite Hp. unfold lk in *. rewrite !Htl by assumption. auto 7.
  Qed.

  (** ** Generic possibility updates *)

  (** An invocation leaves every assertion of this file true. *)
  Definition SOnly (X : assertion) : Prop :=
    forall (σ1 σ2 : State VE) (ρ0 : State VF) (π0 : tmap (@Semantics.LinState ECRec)),
      state σ2 = state σ1 -> X (σ1, ρ0, π0) -> X (σ2, ρ0, π0).

  Lemma pupdate_inv t m X :
    SOnly X -> PUpdate (G t) (Build_ThreadEvent t (InvEv m)) (I //\\ X) (I //\\ X).
  Proof.
    intros HX σ0 ρ0 π0 [HI Hx] σ1 Hs.
    destruct (astep_inv_cases TLCpm t m σ0 σ1 Hs) as (v & -> & ->).
    exists ρ0, π0. split; [apply rt_refl|]. split.
    - split; [exact HI | exact (HX (Idle v) (Pending v t m) ρ0 π0 eq_refl Hx)].
    - split; [intros; reflexivity | split; apply vlmove_refl].
  Qed.

  Ltac sonly :=
    let Heqs := fresh "Heqs" in let HX := fresh "HX" in
    intros ? ? ? ? Heqs HX;
    unfold Conj, ALin, Hold, WX, WY, Tick, GX, GH, RG1, RG2, RG3, U in *; cbn [σ ρ π] in *;
    rewrite ?Heqs; exact HX.

  Lemma noerror t m s : ~ vl_err TLCpm t m (cur TLCpm (U s)) -> ANoError (Build_ThreadEvent t (InvEv m)) s.
  Proof.
    intros Hne He. unfold U in Hne. destruct s as [σ0 ρ0 π0]. simpl in *.
    inversion He as [ev v Herr]; subst. simpl in Hne. exact (Hne Herr).
  Qed.

  (** ** The steps of the lock, on the invariant *)

  Lemma tv_tset (x : TS) l c : tv (tset x l c) = tv x.
  Proof. destruct l; reflexivity. Qed.

  Lemma th_tset (x : TS) l c : th (tset x l c) = th x.
  Proof. destruct l; reflexivity. Qed.

  Lemma holder_odd v r t : SLInv v r -> th (lkc v) = Some t -> Nat.even (tv (lkc v)) = false.
  Proof.
    intros HS Hh. destruct (Nat.even (tv (lkc v))) eqn:He; [|reflexivity].
    apply (si_par _ _ HS) in He. congruence.
  Qed.

  (** An acquire: the acquirer holds the lock, and the timeline from its
      acquire on is the new current state, whose data are those of the
      last release. *)
  Lemma acq_post v r t ret v' :
    SLInv v r -> VStep TLCpm (Build_ThreadEvent t (ResEv tacq ret)) v v' ->
    SLInv v' r /\ th (lkc v') = Some t /\ TickV t v'.
  Proof.
    intros HS Hv.
    destruct (vstep_res_cases TLCpm t tacq ret v v' Hv)
      as [ (Hr & _) | (_ & h & st & Hhor & Hdep & Hspec & ->) ]; [discriminate|].
    apply (spec_app_cur TLCpm v t tacq ret h st (si_invv _ _ HS) Hhor) in Hspec.
    destruct (tlcm_spec_acq _ _ _ _ Hspec) as (Hfree & ->).
    pose proof (proj1 (si_par _ _ HS) Hfree) as Hev.
    split; [|split].
    - apply SLInv_app_same; [exact HS | exact Hhor | exact (VStep_Inv TLCpm _ _ _ Hv (si_invv _ _ HS))
                            | unfold lkc; cbn [fst snd tv th tx ty]; lia | reflexivity | | ]; cbn [fst snd tv th tx ty].
      + rewrite even_odd_succ. unfold lkc in Hev. rewrite Hev. discriminate.
      + rewrite even_odd_succ. unfold lkc in Hev. rewrite Hev. split; discriminate.
    - unfold lkc. rewrite cur_app. reflexivity.
    - exists h. split; [cbn [vs_past upd_app]; rewrite push_past_self; left; reflexivity|].
      split.
      + intros h' Hh'. rewrite cur_app. cbn [vs_tl upd_app]. apply tl_write_ge. exact Hh'.
      + unfold lkc, ghc. rewrite cur_app. cbn [fst snd tx ty].
        exact (si_free _ _ HS (vs_hor TLCpm v) Hev).
  Qed.

  Lemma dw_post v r t l c ret v' :
    SLInv v r -> th (lkc v) = Some t -> VStep TLCpm (Build_ThreadEvent t (ResEv (tdw l c) ret)) v v' ->
    SLInv v' r /\ lkc v' = tset (lkc v) l c /\ ghc v' = ghc v.
  Proof.
    intros HS Hh Hv. pose proof (holder_odd _ _ _ HS Hh) as Hodd.
    destruct (vstep_res_cases TLCpm t (tdw l c) ret v v' Hv)
      as [ (Hr & _) | (_ & h & st & Hhor & Hdep & Hspec & ->) ]; [discriminate|].
    apply (spec_app_cur TLCpm v t (tdw l c) ret h st (si_invv _ _ HS) Hhor) in Hspec.
    destruct (tlcm_spec_dw _ _ _ _ _ _ Hspec) as (_ & ->).
    split; [|split].
    - unfold lkc in Hodd, Hh.
      apply SLInv_app_same; [exact HS | exact Hhor | exact (VStep_Inv TLCpm _ _ _ Hv (si_invv _ _ HS))
                            | unfold lkc; cbn [fst snd]; rewrite tv_tset; lia | reflexivity | | ];
        cbn [fst snd]; rewrite tv_tset, Hodd.
      + discriminate.
      + rewrite th_tset, Hh. split; discriminate.
    - unfold lkc. rewrite cur_app. reflexivity.
    - unfold ghc. rewrite cur_app. reflexivity.
  Qed.

  (** A data read of the ticker returns the current data. *)
  Lemma tick_read v t l h (ret : nat) :
    TickV t v -> dep_ok TLCpm v t (tdr l) h ->
    vl_spec TLCpm (vs_tl TLCpm v h) t (tdr l) ret (vs_tl TLCpm v h) -> ret = tdat (lkc v) l.
  Proof.
    intros (wa & Hin & Htl & _) Hdep Hspec. apply tlcm_spec_dr in Hspec.
    rewrite (Htl h (Pos.lt_le_incl _ _ (Hdep tacq wa Hin eq_refl))) in Hspec. exact Hspec.
  Qed.

  Lemma TickV_retro t v t' m h : Inv TLCpm v -> TickV t v -> TickV t (upd_retro TLCpm v t' m h).
  Proof.
    intros HI (wa & Hin & Htl & Hd).
    assert (Hcur : cur TLCpm (upd_retro TLCpm v t' m h) = cur TLCpm v) by (apply cur_retro; exact HI).
    exists wa. unfold lkc, ghc in *. rewrite Hcur. split; [|split; [exact Htl | exact Hd]].
    cbn [vs_past upd_retro]. unfold push_past. destruct (Pos.eqb t' t); [right|]; exact Hin.
  Qed.

  Lemma rel_dep r v t c h :
    SLInv v r -> dep_ok TLCpm v t trel h -> dep_ok RecT r t c h.
  Proof.
    intros HS Hd. eapply (dep_ok_transfer TLCpm RecT racc v r t c trel h (si_past _ _ HS)); [|exact Hd].
    intros o o' _ _. destruct o'; reflexivity.
  Qed.

  Lemma read_dep r v t h :
    SLInv v r -> dep_ok TLCpm v t tgt h -> dep_ok RecT r t cread h.
  Proof.
    intros HS Hd. eapply (dep_ok_transfer TLCpm RecT racc v r t cread tgt h (si_past _ _ HS)); [|exact Hd].
    intros o o' Hacc _. destruct Hacc; reflexivity.
  Qed.

  Lemma I_step (ρ0 : State VF) (π0 : tmap (@Semantics.LinState ECRec)) r v' :
    ρ0 = Idle r -> SLInv v' r -> I ((Idle v' : State VE), ρ0, π0).
  Proof. intros -> HS. exists r. split; [reflexivity | exact HS]. Qed.

  Lemma G_under t (σ0 σ1 : State VE) (ρ0 : State VF) π0 v v' m (ret : Sig.ar m) :
    state σ0 = v -> state σ1 = v' -> VStep TLCpm (Build_ThreadEvent t (ResEv m ret)) v v' ->
    G t (σ0, ρ0, π0) (σ1, ρ0, π0).
  Proof.
    intros H0 H1 Hv. split; [intros; reflexivity|]. simpl. rewrite H0, H1.
    split; [exact (vlmove_step TLCpm t m ret v v' Hv) | apply vlmove_refl].
  Qed.

  (** The linearization point of a writer: its [trel], with the record
      operation [c] whose new state is the released data. *)
  Lemma rel_lp t c (rc : Sig.ar c) ab (ret : unit) (σ0 : State VE) (ρ0 : State VF) π0 r (v v' : VState TLCpm) :
    racc c trel -> vl_retro RecT c = false -> σ0 = Pending v t trel -> ρ0 = Idle r -> SLInv v r ->
    TMap.find t π0 = Some (Semantics.ls_inv c) ->
    th (lkc v) = Some t -> (tx (lkc v), ty (lkc v)) = ab ->
    vl_spec RecT (cur RecT r) t c rc ab ->
    VStep TLCpm (Build_ThreadEvent t (ResEv trel ret)) v v' ->
    exists ρ1 π1,
      Semantics.poss_steps (Semantics.PossOk ρ0 π0) (Semantics.PossOk ρ1 π1) /\
      (I //\\ ALin t (Semantics.ls_linr c rc)) ((Idle v' : State VE), ρ1, π1) /\
      G t (σ0, ρ0, π0) ((Idle v' : State VE), ρ1, π1).
  Proof.
    intros Hc Hrc -> -> HS Hlin Hh Hab Hsp Hv.
    pose proof (holder_odd _ _ _ HS Hh) as Hodd.
    unfold lkc in Hh, Hab, Hodd.
    destruct (vstep_res_cases TLCpm t trel ret v v' Hv)
      as [ (Hr & _) | (_ & h & st & Hhor & Hdep & Hspec & ->) ]; [discriminate|].
    apply (spec_app_cur TLCpm v t trel ret h st (si_invv _ _ HS) Hhor) in Hspec.
    destruct (tlcm_spec_rel _ _ _ _ Hspec) as (_ & ->).
    assert (Hhr : Pos.lt (vs_hor RecT r) h) by (eapply Pos.le_lt_trans; [exact (si_hor _ _ HS) | exact Hhor]).
    assert (Hvr : VStep RecT (Build_ThreadEvent t (ResEv c rc)) r (upd_app RecT r t c h ab)).
    { refine (vstep_app RecT t c rc h ab r _ _ eq_refl Hrc Hhr (rel_dep r v t c h HS Hdep) _ eq_refl).
      rewrite (tl_above RecT r h (si_invr _ _ HS) (Pos.lt_le_incl _ _ Hhr)). exact Hsp. }
    exists (Idle (upd_app RecT r t c h ab)),
      (TMap.add t (Semantics.ls_linr c rc) (TMap.add t (Semantics.ls_lini c) π0)).
    split; [exact (vl_lp RecT r _ t c rc π0 Hlin Hvr)|]. split.
    - split; [|apply vl_lp_find].
      exists (upd_app RecT r t c h ab). split; [reflexivity|]. unfold U. cbn [σ state].
      apply (SLInv_app_rel v r t h _ c ab Hc);
        [exact HS | exact Hhor | exact (VStep_Inv TLCpm _ _ _ Hv (si_invv _ _ HS))
        | exact (VStep_Inv RecT _ _ _ Hvr (si_invr _ _ HS))
        | unfold lkc; cbn [fst snd tv]; lia
        | cbn [fst snd]; exact Hab | cbn [fst snd tx ty]; reflexivity | ].
      cbn [fst snd tv th]. rewrite even_odd_succ, Hodd. split; reflexivity.
    - split; [intros t' Hne; apply vl_lp_find_other; exact Hne|]. simpl.
      split; [exact (vlmove_step TLCpm t trel ret v _ Hv) | exact (vlmove_step RecT t c rc r _ Hvr)].
  Qed.

  (** ** Possibility updates of the writer *)

  Definition WPre (t : tid) (a b : nat) : assertion := ALin t (Semantics.ls_inv (cwrite a b)).

  Lemma wr_acq t a b ret :
    PUpdate (G t) (Build_ThreadEvent t (ResEv tacq ret))
      (I //\\ WPre t a b) (I //\\ (WPre t a b //\\ Hold t)).
  Proof.
    intros σ0 ρ0 π0 [(r & Hρ & HS) Hlin] σ1 Hs.
    destruct (astep_res_cases TLCpm t tacq ret σ0 σ1 Hs) as (v & v' & -> & -> & Hv).
    unfold U in HS; simpl in HS.
    destruct (acq_post v r t ret v' HS Hv) as (HS' & Hh & _).
    exists ρ0, π0. split; [apply rt_refl|]. split.
    - split; [exact (I_step _ _ r v' Hρ HS') | split; [exact Hlin | exact Hh]].
    - exact (G_under t (Pending v t tacq) (Idle v') ρ0 π0 v v' tacq ret eq_refl eq_refl Hv).
  Qed.

  Lemma wr_dwx t a b ret :
    PUpdate (G t) (Build_ThreadEvent t (ResEv (tdw dx a) ret))
      (I //\\ (WPre t a b //\\ Hold t)) (I //\\ (WPre t a b //\\ (Hold t //\\ WX a))).
  Proof.
    intros σ0 ρ0 π0 [(r & Hρ & HS) (Hlin & Hh)] σ1 Hs.
    destruct (astep_res_cases TLCpm t (tdw dx a) ret σ0 σ1 Hs) as (v & v' & -> & -> & Hv).
    unfold U, Hold in *; simpl in *.
    destruct (dw_post v r t dx a ret v' HS Hh Hv) as (HS' & Hc & _).
    exists ρ0, π0. split; [apply rt_refl|]. split.
    - split; [exact (I_step _ _ r v' Hρ HS') | split; [exact Hlin|]].
      split; unfold Hold, WX, U; cbn [σ state]; rewrite Hc; [rewrite th_tset; exact Hh | reflexivity].
    - exact (G_under t (Pending v t (tdw dx a)) (Idle v') ρ0 π0 v v' (tdw dx a) ret eq_refl eq_refl Hv).
  Qed.

  Lemma wr_dwy t a b ret :
    PUpdate (G t) (Build_ThreadEvent t (ResEv (tdw dy b) ret))
      (I //\\ (WPre t a b //\\ (Hold t //\\ WX a)))
      (I //\\ (WPre t a b //\\ (Hold t //\\ WX a //\\ WY b))).
  Proof.
    intros σ0 ρ0 π0 [(r & Hρ & HS) (Hlin & Hh & Hx)] σ1 Hs.
    destruct (astep_res_cases TLCpm t (tdw dy b) ret σ0 σ1 Hs) as (v & v' & -> & -> & Hv).
    unfold U, Hold, WX in *; simpl in *.
    destruct (dw_post v r t dy b ret v' HS Hh Hv) as (HS' & Hc & _).
    exists ρ0, π0. split; [apply rt_refl|]. split.
    - split; [exact (I_step _ _ r v' Hρ HS') | split; [exact Hlin|]].
      split; [|split]; unfold Hold, WX, WY, U; cbn [σ state]; rewrite Hc;
        [rewrite th_tset; exact Hh | exact Hx | reflexivity].
    - exact (G_under t (Pending v t (tdw dy b)) (Idle v') ρ0 π0 v v' (tdw dy b) ret eq_refl eq_refl Hv).
  Qed.

  Lemma wr_rel t a b ret :
    PUpdate (G t) (Build_ThreadEvent t (ResEv trel ret))
      (I //\\ (WPre t a b //\\ (Hold t //\\ WX a //\\ WY b)))
      (I //\\ ALin t (Semantics.ls_linr (cwrite a b) tt)).
  Proof.
    intros σ0 ρ0 π0 [(r & Hρ & HS) (Hlin & Hh & Hx & Hy)] σ1 Hs.
    destruct (astep_res_cases TLCpm t trel ret σ0 σ1 Hs) as (v & v' & -> & -> & Hv).
    unfold Hold, WX, WY, U in Hh, Hx, Hy, HS. cbn [σ ρ state] in Hh, Hx, Hy, HS, Hρ.
    apply (rel_lp t (cwrite a b) tt (a, b) ret _ ρ0 π0 r v v' (racc_w a b) eq_refl eq_refl Hρ HS Hlin Hh);
      [rewrite Hx, Hy; reflexivity | reflexivity | exact Hv].
  Qed.

  (** ** Possibility updates of the ticker *)

  Definition TPre (t : tid) : assertion := ALin t (Semantics.ls_inv ctick).

  Lemma tk_acq t ret :
    PUpdate (G t) (Build_ThreadEvent t (ResEv tacq ret))
      (I //\\ TPre t) (I //\\ (TPre t //\\ (Hold t //\\ Tick t))).
  Proof.
    intros σ0 ρ0 π0 [(r & Hρ & HS) Hlin] σ1 Hs.
    destruct (astep_res_cases TLCpm t tacq ret σ0 σ1 Hs) as (v & v' & -> & -> & Hv).
    unfold U in HS; simpl in HS.
    destruct (acq_post v r t ret v' HS Hv) as (HS' & Hh & HT).
    exists ρ0, π0. split; [apply rt_refl|]. split.
    - split; [exact (I_step _ _ r v' Hρ HS') | split; [exact Hlin | split; [exact Hh | exact HT]]].
    - exact (G_under t (Pending v t tacq) (Idle v') ρ0 π0 v v' tacq ret eq_refl eq_refl Hv).
  Qed.

  Lemma retro_post v r t m ret v' :
    SLInv v r -> VStep TLCpm (Build_ThreadEvent t (ResEv m ret)) v v' -> vl_retro TLCpm m = true ->
    exists h, Pos.lt xH h /\ dep_ok TLCpm v t m h /\ vl_spec TLCpm (vs_tl TLCpm v h) t m ret (vs_tl TLCpm v h) /\
      v' = upd_retro TLCpm v t m h /\ SLInv v' r.
  Proof.
    intros HS Hv Hr. pose proof (SLInv_retro v r t m ret v' HS Hv Hr) as HS'.
    destruct (vstep_res_cases TLCpm t m ret v v' Hv)
      as [ (_ & h & Hfloor & Hdep & Hspec & ->) | (Hr' & _) ]; [|congruence].
    exists h. rewrite (si_flv _ _ HS) in Hfloor. auto.
  Qed.

  Lemma tk_rdx t ret :
    PUpdate (G t) (Build_ThreadEvent t (ResEv (tdr dx) ret))
      (I //\\ (TPre t //\\ (Hold t //\\ Tick t)))
      (I //\\ (TPre t //\\ (Hold t //\\ Tick t //\\ GX ret))).
  Proof.
    intros σ0 ρ0 π0 [(r & Hρ & HS) (Hlin & Hh & HT)] σ1 Hs.
    destruct (astep_res_cases TLCpm t (tdr dx) ret σ0 σ1 Hs) as (v & v' & -> & -> & Hv).
    unfold Hold, Tick, U in *. cbn [σ ρ state] in *.
    destruct (retro_post v r t (tdr dx) ret v' HS Hv eq_refl) as (h & _ & Hdep & Hspec & -> & HS').
    pose proof (tick_read v t dx h ret HT Hdep Hspec) as Hret.
    assert (Hcur : cur TLCpm (upd_retro TLCpm v t (tdr dx) h) = cur TLCpm v) by (apply cur_retro, (si_invv _ _ HS)).
    exists ρ0, π0. split; [apply rt_refl|]. split.
    - split; [exact (I_step _ _ r _ Hρ HS') | split; [exact Hlin|]].
      unfold Conj, Hold, Tick, GX, U. cbn [σ state].
      split; [unfold lkc; rewrite Hcur; exact Hh|].
      split; [exact (TickV_retro t v t (tdr dx) h (si_invv _ _ HS) HT)|].
      destruct HT as (_ & _ & _ & Hd). unfold ghc, lkc in *. rewrite Hcur, <- Hd. cbn [fst].
      symmetry. exact Hret.
    - exact (G_under t (Pending v t (tdr dx)) (Idle _) ρ0 π0 v _ (tdr dx) ret eq_refl eq_refl Hv).
  Qed.

  Lemma tk_rdy t a ret :
    PUpdate (G t) (Build_ThreadEvent t (ResEv (tdr dy) ret))
      (I //\\ (TPre t //\\ (Hold t //\\ Tick t //\\ GX a)))
      (I //\\ (TPre t //\\ (Hold t //\\ GH a ret))).
  Proof.
    intros σ0 ρ0 π0 [(r & Hρ & HS) (Hlin & Hh & HT & Hg)] σ1 Hs.
    destruct (astep_res_cases TLCpm t (tdr dy) ret σ0 σ1 Hs) as (v & v' & -> & -> & Hv).
    unfold Hold, Tick, GX, U in *. cbn [σ ρ state] in *.
    destruct (retro_post v r t (tdr dy) ret v' HS Hv eq_refl) as (h & _ & Hdep & Hspec & -> & HS').
    pose proof (tick_read v t dy h ret HT Hdep Hspec) as Hret.
    assert (Hcur : cur TLCpm (upd_retro TLCpm v t (tdr dy) h) = cur TLCpm v) by (apply cur_retro, (si_invv _ _ HS)).
    exists ρ0, π0. split; [apply rt_refl|]. split.
    - split; [exact (I_step _ _ r _ Hρ HS') | split; [exact Hlin|]].
      unfold Conj, Hold, GH, U. cbn [σ state].
      split; [unfold lkc; rewrite Hcur; exact Hh|].
      destruct HT as (_ & _ & _ & Hd). unfold ghc, lkc in *. rewrite Hcur.
      rewrite <- Hd in Hg |- *. cbn [fst] in Hg. rewrite Hg. f_equal. symmetry. exact Hret.
    - exact (G_under t (Pending v t (tdr dy)) (Idle _) ρ0 π0 v _ (tdr dy) ret eq_refl eq_refl Hv).
  Qed.

  Lemma tk_dwx t a b ret :
    PUpdate (G t) (Build_ThreadEvent t (ResEv (tdw dx (S a)) ret))
      (I //\\ (TPre t //\\ (Hold t //\\ GH a b)))
      (I //\\ (TPre t //\\ (Hold t //\\ GH a b //\\ WX (S a)))).
  Proof.
    intros σ0 ρ0 π0 [(r & Hρ & HS) (Hlin & Hh & Hg)] σ1 Hs.
    destruct (astep_res_cases TLCpm t (tdw dx (S a)) ret σ0 σ1 Hs) as (v & v' & -> & -> & Hv).
    unfold Hold, GH, U in *. cbn [σ ρ state] in *.
    destruct (dw_post v r t dx (S a) ret v' HS Hh Hv) as (HS' & Hc & Hgc).
    exists ρ0, π0. split; [apply rt_refl|]. split.
    - split; [exact (I_step _ _ r v' Hρ HS') | split; [exact Hlin|]].
      unfold Conj, Hold, GH, WX, U. cbn [σ state]. rewrite Hc, Hgc.
      split; [rewrite th_tset; exact Hh | split; [exact Hg | reflexivity]].
    - exact (G_under t (Pending v t (tdw dx (S a))) (Idle v') ρ0 π0 v v' (tdw dx (S a)) ret eq_refl eq_refl Hv).
  Qed.

  Lemma tk_dwy t a b ret :
    PUpdate (G t) (Build_ThreadEvent t (ResEv (tdw dy (S b)) ret))
      (I //\\ (TPre t //\\ (Hold t //\\ GH a b //\\ WX (S a))))
      (I //\\ (TPre t //\\ (Hold t //\\ GH a b //\\ WX (S a) //\\ WY (S b)))).
  Proof.
    intros σ0 ρ0 π0 [(r & Hρ & HS) (Hlin & Hh & Hg & Hx)] σ1 Hs.
    destruct (astep_res_cases TLCpm t (tdw dy (S b)) ret σ0 σ1 Hs) as (v & v' & -> & -> & Hv).
    unfold Hold, GH, WX, U in *. cbn [σ ρ state] in *.
    destruct (dw_post v r t dy (S b) ret v' HS Hh Hv) as (HS' & Hc & Hgc).
    exists ρ0, π0. split; [apply rt_refl|]. split.
    - split; [exact (I_step _ _ r v' Hρ HS') | split; [exact Hlin|]].
      unfold Conj, Hold, GH, WX, WY, U. cbn [σ state]. rewrite Hc, Hgc.
      split; [rewrite th_tset; exact Hh | split; [exact Hg | split; [exact Hx | reflexivity]]].
    - exact (G_under t (Pending v t (tdw dy (S b))) (Idle v') ρ0 π0 v v' (tdw dy (S b)) ret eq_refl eq_refl Hv).
  Qed.

  (** The ticker's linearization point: its [trel], a [ctick] of the
      record, whose current state is the data the ticker read. *)
  Lemma tk_rel t a b ret :
    PUpdate (G t) (Build_ThreadEvent t (ResEv trel ret))
      (I //\\ (TPre t //\\ (Hold t //\\ GH a b //\\ WX (S a) //\\ WY (S b))))
      (I //\\ ALin t (Semantics.ls_linr ctick tt)).
  Proof.
    intros σ0 ρ0 π0 [(r & Hρ & HS) (Hlin & Hh & Hg & Hx & Hy)] σ1 Hs.
    destruct (astep_res_cases TLCpm t trel ret σ0 σ1 Hs) as (v & v' & -> & -> & Hv).
    unfold Hold, GH, WX, WY, U in Hh, Hg, Hx, Hy, HS. cbn [σ ρ state] in Hh, Hg, Hx, Hy, HS, Hρ.
    apply (rel_lp t ctick tt (S a, S b) ret _ ρ0 π0 r v v' racc_t eq_refl eq_refl Hρ HS Hlin Hh);
      [rewrite Hx, Hy; reflexivity | | exact Hv].
    rewrite (rec_cur v r HS), Hg. reflexivity.
  Qed.

  (** ** Possibility updates of the reader *)

  Definition RPre (t : tid) : assertion := ALin t (Semantics.ls_inv cread).

  Lemma rd_gt1 t ret :
    PUpdate (G t) (Build_ThreadEvent t (ResEv tgt ret))
      (I //\\ RPre t) (I //\\ (RPre t //\\ RG1 t ret)).
  Proof.
    intros σ0 ρ0 π0 [(r & Hρ & HS) Hlin] σ1 Hs.
    destruct (astep_res_cases TLCpm t tgt ret σ0 σ1 Hs) as (v & v' & -> & -> & Hv).
    unfold U in HS; simpl in HS.
    destruct (retro_post v r t tgt ret v' HS Hv eq_refl) as (h & _ & _ & Hspec & -> & HS').
    apply tlcm_spec_gt in Hspec.
    exists ρ0, π0. split; [apply rt_refl|]. split.
    - split; [exact (I_step _ _ r _ Hρ HS') | split; [exact Hlin|]].
      exists h. unfold U. simpl. split; [rewrite push_past_self; left; reflexivity | symmetry; exact Hspec].
    - exact (G_under t (Pending v t tgt) (Idle _) ρ0 π0 v _ tgt ret eq_refl eq_refl Hv).
  Qed.

  Lemma rd_dx t s1 ret :
    PUpdate (G t) (Build_ThreadEvent t (ResEv (tdr dx) ret))
      (I //\\ (RPre t //\\ RG1 t s1)) (I //\\ (RPre t //\\ RG2 t s1 ret)).
  Proof.
    intros σ0 ρ0 π0 [(r & Hρ & HS) (Hlin & (h1 & Hin & Hv1))] σ1 Hs.
    destruct (astep_res_cases TLCpm t (tdr dx) ret σ0 σ1 Hs) as (v & v' & -> & -> & Hv).
    unfold U in *; simpl in *.
    destruct (retro_post v r t (tdr dx) ret v' HS Hv eq_refl) as (h & _ & Hdep & Hspec & -> & HS').
    apply tlcm_spec_dr in Hspec.
    pose proof (Hdep tgt h1 Hin eq_refl) as H12.
    exists ρ0, π0. split; [apply rt_refl|]. split.
    - split; [exact (I_step _ _ r _ Hρ HS') | split; [exact Hlin|]].
      exists h1, h. unfold U. simpl. split; [rewrite push_past_self; left; reflexivity|].
      split; [exact H12 | split; [exact Hv1 | symmetry; exact Hspec]].
    - exact (G_under t (Pending v t (tdr dx)) (Idle _) ρ0 π0 v _ (tdr dx) ret eq_refl eq_refl Hv).
  Qed.

  Lemma rd_dy t s1 a ret :
    PUpdate (G t) (Build_ThreadEvent t (ResEv (tdr dy) ret))
      (I //\\ (RPre t //\\ RG2 t s1 a)) (I //\\ (RPre t //\\ RG3 t s1 a ret)).
  Proof.
    intros σ0 ρ0 π0 [(r & Hρ & HS) (Hlin & (h1 & h2 & Hin & H12 & Hv1 & Ha))] σ1 Hs.
    destruct (astep_res_cases TLCpm t (tdr dy) ret σ0 σ1 Hs) as (v & v' & -> & -> & Hv).
    unfold U in *; simpl in *.
    destruct (retro_post v r t (tdr dy) ret v' HS Hv eq_refl) as (h & _ & Hdep & Hspec & -> & HS').
    apply tlcm_spec_dr in Hspec.
    pose proof (Hdep (tdr dx) h2 Hin eq_refl) as H23.
    exists ρ0, π0. split; [apply rt_refl|]. split.
    - split; [exact (I_step _ _ r _ Hρ HS') | split; [exact Hlin|]].
      exists h1, h2, h. unfold U. simpl. split; [rewrite push_past_self; left; reflexivity|].
      auto 6.
    - exact (G_under t (Pending v t (tdr dy)) (Idle _) ρ0 π0 v _ (tdr dy) ret eq_refl eq_refl Hv).
  Qed.

  (** The epoch argument. *)
  Lemma epoch v r s1 a b h1 h2 h3 h4 :
    SLInv v r -> Nat.even s1 = true ->
    Pos.lt h1 h2 -> Pos.lt h2 h3 -> Pos.lt h3 h4 ->
    tv (lk v h1) = s1 -> tx (lk v h2) = a -> ty (lk v h3) = b -> tv (lk v h4) = s1 ->
    (a, b) = gh v h4.
  Proof.
    intros HS Hev H12 H23 H34 Hv1 Ha Hb Hv4.
    assert (Hm12 := si_mono _ _ HS h1 h2 (Pos.lt_le_incl _ _ H12)).
    assert (Hm24 := si_mono _ _ HS h2 h4 (Pos.lt_le_incl _ _ (Pos.lt_trans _ _ _ H23 H34))).
    assert (Hm13 := si_mono _ _ HS h1 h3 (Pos.lt_le_incl _ _ (Pos.lt_trans _ _ _ H12 H23))).
    assert (Hm34 := si_mono _ _ HS h3 h4 (Pos.lt_le_incl _ _ H34)).
    assert (Hv2 : tv (lk v h2) = s1) by lia.
    assert (Hv3 : tv (lk v h3) = s1) by lia.
    pose proof (si_free _ _ HS h2 ltac:(rewrite Hv2; exact Hev)) as Hf2.
    pose proof (si_free _ _ HS h3 ltac:(rewrite Hv3; exact Hev)) as Hf3.
    pose proof (si_epoch _ _ HS h2 h4 (Pos.lt_le_incl _ _ (Pos.lt_trans _ _ _ H23 H34)) ltac:(lia)) as He2.
    pose proof (si_epoch _ _ HS h3 h4 (Pos.lt_le_incl _ _ H34) ltac:(lia)) as He3.
    rewrite He2 in Hf2. rewrite He3 in Hf3.
    destruct (gh v h4) as [g1 g2]. injection Hf2 as Hf2 _. injection Hf3 as _ Hf3. congruence.
  Qed.

  Definition RPost (t : tid) (s1 a b s2 : nat) : assertion :=
    if Nat.eqb s1 s2 then ALin t (Semantics.ls_linr cread (a, b)) else RPre t.

  Lemma rd_gt2 t s1 a b ret :
    Nat.even s1 = true ->
    PUpdate (G t) (Build_ThreadEvent t (ResEv tgt ret))
      (I //\\ (RPre t //\\ RG3 t s1 a b)) (I //\\ RPost t s1 a b ret).
  Proof.
    intros Hev σ0 ρ0 π0 [(r & Hρ & HS) (Hlin & (h1 & h2 & h3 & Hin & H12 & H23 & Hv1 & Ha & Hb))] σ1 Hs.
    destruct (astep_res_cases TLCpm t tgt ret σ0 σ1 Hs) as (v & v' & -> & -> & Hv).
    unfold U in *. cbn [σ ρ state] in *.
    destruct (retro_post v r t tgt ret v' HS Hv eq_refl) as (h & Hfl & Hdep & Hspec & -> & HS').
    pose proof (tlcm_spec_gt _ _ _ _ Hspec) as Hv4.
    pose proof (Hdep (tdr dy) h3 Hin eq_refl) as H34.
    unfold RPost. destruct (Nat.eqb s1 ret) eqn:Heq.
    - apply Nat.eqb_eq in Heq. rewrite <- Heq in Hv4.
      assert (Hab : (a, b) = vs_tl RecT r h).
      { rewrite (si_rec _ _ HS). apply (epoch v r s1 a b h1 h2 h3 h HS Hev H12 H23 H34 Hv1 Ha Hb).
        unfold lk. symmetry. exact Hv4. }
      assert (Hvr : VStep RecT (Build_ThreadEvent t (ResEv cread (a, b))) r (upd_retro RecT r t cread h)).
      { refine (vstep_retro RecT t cread (a, b) h r _ _ eq_refl eq_refl _ (read_dep r v t h HS Hdep) _ eq_refl).
        - rewrite (si_flr _ _ HS). exact Hfl.
        - simpl. split; [exact Hab | reflexivity]. }
      exists (Idle (upd_retro RecT r t cread h)),
        (TMap.add t (Semantics.ls_linr cread (a, b)) (TMap.add t (Semantics.ls_lini cread) π0)).
      split; [rewrite Hρ; exact (vl_lp RecT r _ t cread (a, b) π0 Hlin Hvr)|]. split.
      + split; [|apply vl_lp_find].
        exists (upd_retro RecT r t cread h). split; [reflexivity|]. unfold U. simpl.
        apply SLInv_read; [exact HS | exact (VStep_Inv TLCpm _ _ _ Hv (si_invv _ _ HS))
                          | exact (VStep_Inv RecT _ _ _ Hvr (si_invr _ _ HS))].
      + split; [intros t' Hne; apply vl_lp_find_other; exact Hne|]. simpl.
        split; [exact (vlmove_step TLCpm t tgt ret v _ Hv) | rewrite Hρ; exact (vlmove_step RecT t cread (a, b) r _ Hvr)].
    - exists ρ0, π0. split; [apply rt_refl|]. split.
      + split; [exact (I_step _ _ r _ Hρ HS') | exact Hlin].
      + exact (G_under t (Pending v t tgt) (Idle _) ρ0 π0 v _ tgt ret eq_refl eq_refl Hv).
  Qed.

  (** ** The methods *)

  Lemma Pinv_gen t f : ⊨ Ginv t f ⊚ I ==>> I //\\ ALin t (Semantics.ls_inv f).
  Proof.
    intros s (s0 & HI0 & (Hσ & Hρ & _ & Hπ)). split.
    - destruct HI0 as (r & Hr & HS). exists r. unfold U in *. rewrite <- Hσ, <- Hρ. auto.
    - unfold ALin. rewrite Hπ. apply TMap.gss.
  Qed.

  Lemma Qret_gen t f ret (X : assertion) : ⊨ Gret t f ret ⊚ (I //\\ X) ==>> I.
  Proof.
    intros s (s0 & (HI0 & _) & (Hσ & Hρ & _)).
    destruct HI0 as (r & Hr & HS). exists r. unfold U in *. rewrite <- Hσ, <- Hρ. auto.
  Qed.

  Lemma vis_step {A} t (m : TOp) (k : TAr m -> Prog ETL A) (X : assertion) (Y : TAr m -> assertion) Q :
    (forall s, X s -> ~ vl_err TLCpm t m (cur TLCpm (U s))) ->
    SOnly X -> SI t X -> (forall ret, SI t (Y ret)) ->
    (forall ret, PUpdate (G t) (Build_ThreadEvent t (ResEv m ret)) (I //\\ X) (I //\\ Y ret)) ->
    (forall ret, [VE, VF, R t, G t, I, t] ⊢ {{ I //\\ Y ret }} k ret {{ Q }}) ->
    [VE, VF, R t, G t, I, t] ⊢ {{ I //\\ X }} Vis m k {{ Q }}.
  Proof.
    intros Herr Hso HsX HsY Hres Hk.
    apply provable_vis_safe with (P' := I //\\ X) (Q' := fun ret => I //\\ Y ret).
    - intros s [_ Hx]. apply noerror. exact (Herr s Hx).
    - intros s [HI _]. exact HI.
    - intros ret s [HI _]. exact HI.
    - apply stable_I. exact HsX.
    - intros ret. apply stable_I. exact (HsY ret).
    - apply pupdate_inv. exact Hso.
    - exact Hres.
    - exact Hk.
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

  Definition WPost (t : tid) (a b : nat) (ret : unit) : assertion :=
    I //\\ ALin t (Semantics.ls_linr (cwrite a b) ret).

  Lemma write_triple t a b :
    [VE, VF, R t, G t, I, t] ⊢ {{ I //\\ WPre t a b }} TicketTowerSeqLock.write_impl a b {{ WPost t a b }}.
  Proof.
    unfold TicketTowerSeqLock.write_impl.
    apply vis_step with (Y := fun _ => WPre t a b //\\ Hold t).
    { intros s _ H. exact H. }
    { sonly. }
    { apply SI_ALin. }
    { intros _. apply SI_conj; [apply SI_ALin | apply SI_Hold]. }
    { apply wr_acq. }
    intros _. apply vis_step with (Y := fun _ => WPre t a b //\\ (Hold t //\\ WX a)).
    { intros s (_ & Hh) H. exact (H Hh). }
    { sonly. }
    { apply SI_conj; [apply SI_ALin | apply SI_Hold]. }
    { intros _. apply SI_conj; [apply SI_ALin | apply SI_HoldX]. }
    { apply wr_dwx. }
    intros _. apply vis_step with (Y := fun _ => WPre t a b //\\ (Hold t //\\ WX a //\\ WY b)).
    { intros s (_ & Hh & _) H. exact (H Hh). }
    { sonly. }
    { apply SI_conj; [apply SI_ALin | apply SI_HoldX]. }
    { intros _. apply SI_conj; [apply SI_ALin | apply SI_HoldXY]. }
    { apply wr_dwy. }
    intros _. apply vis_step with (Y := fun _ => ALin t (Semantics.ls_linr (cwrite a b) tt)).
    { intros s (_ & Hh & _) H. exact (H Hh). }
    { sonly. }
    { apply SI_conj; [apply SI_ALin | apply SI_HoldXY]. }
    { intros _. apply SI_ALin. }
    { apply wr_rel. }
    intros _. apply ret_step with (Y := ALin t (Semantics.ls_linr (cwrite a b) tt)).
    - intros s H. exact H.
    - reflexivity.
    - apply SI_ALin.
  Qed.

  Definition TPost (t : tid) (ret : unit) : assertion :=
    I //\\ ALin t (Semantics.ls_linr ctick ret).

  Lemma tick_triple t :
    [VE, VF, R t, G t, I, t] ⊢ {{ I //\\ TPre t }} tick_impl {{ TPost t }}.
  Proof.
    unfold tick_impl.
    apply vis_step with (Y := fun _ => TPre t //\\ (Hold t //\\ Tick t)).
    { intros s _ H. exact H. }
    { sonly. }
    { apply SI_ALin. }
    { intros _. apply SI_conj; [apply SI_ALin | apply SI_HoldTick]. }
    { apply tk_acq. }
    intros _. apply vis_step with (Y := fun a => TPre t //\\ (Hold t //\\ Tick t //\\ GX a)).
    { intros s _ H. exact H. }
    { sonly. }
    { apply SI_conj; [apply SI_ALin | apply SI_HoldTick]. }
    { intros a. apply SI_conj; [apply SI_ALin | apply SI_HoldTickGX]. }
    { apply tk_rdx. }
    intros a. apply vis_step with (Y := fun b => TPre t //\\ (Hold t //\\ GH a b)).
    { intros s _ H. exact H. }
    { sonly. }
    { apply SI_conj; [apply SI_ALin | apply SI_HoldTickGX]. }
    { intros b. apply SI_conj; [apply SI_ALin | apply SI_HoldGH]. }
    { apply tk_rdy. }
    intros b. apply vis_step with (Y := fun _ => TPre t //\\ (Hold t //\\ GH a b //\\ WX (S a))).
    { intros s (_ & Hh & _) H. exact (H Hh). }
    { sonly. }
    { apply SI_conj; [apply SI_ALin | apply SI_HoldGH]. }
    { intros _. apply SI_conj; [apply SI_ALin | apply SI_HoldGHX]. }
    { apply tk_dwx. }
    intros _. apply vis_step with (Y := fun _ => TPre t //\\ (Hold t //\\ GH a b //\\ WX (S a) //\\ WY (S b))).
    { intros s (_ & Hh & _) H. exact (H Hh). }
    { sonly. }
    { apply SI_conj; [apply SI_ALin | apply SI_HoldGHX]. }
    { intros _. apply SI_conj; [apply SI_ALin | apply SI_HoldGHXY]. }
    { apply tk_dwy. }
    intros _. apply vis_step with (Y := fun _ => ALin t (Semantics.ls_linr ctick tt)).
    { intros s (_ & Hh & _) H. exact (H Hh). }
    { sonly. }
    { apply SI_conj; [apply SI_ALin | apply SI_HoldGHXY]. }
    { intros _. apply SI_ALin. }
    { apply tk_rel. }
    intros _. apply ret_step with (Y := ALin t (Semantics.ls_linr ctick tt)).
    - intros s H. exact H.
    - reflexivity.
    - apply SI_ALin.
  Qed.

  Definition RLoop (t : tid) (x : unit + (nat * nat)) : assertion :=
    match x with
    | inl _ => I //\\ RPre t
    | inr v => I //\\ ALin t (Semantics.ls_linr cread v)
    end.

  Lemma read_tail_triple t s1 :
    Nat.even s1 = true ->
    [VE, VF, R t, G t, I, t] ⊢ {{ I //\\ (RPre t //\\ RG1 t s1) }} TicketTowerSeqLock.read_tail s1 {{ RLoop t }}.
  Proof.
    intros Hev. unfold TicketTowerSeqLock.read_tail.
    apply vis_step with (Y := fun a => RPre t //\\ RG2 t s1 a).
    { intros s _ H. exact H. }
    { sonly. }
    { apply SI_conj; [apply SI_ALin | apply SI_RG1]. }
    { intros a. apply SI_conj; [apply SI_ALin | apply SI_RG2]. }
    { apply rd_dx. }
    intros a. apply vis_step with (Y := fun b => RPre t //\\ RG3 t s1 a b).
    { intros s _ H. exact H. }
    { sonly. }
    { apply SI_conj; [apply SI_ALin | apply SI_RG2]. }
    { intros b. apply SI_conj; [apply SI_ALin | apply SI_RG3]. }
    { apply rd_dy. }
    intros b. apply vis_step with (Y := fun s2 => RPost t s1 a b s2).
    { intros s _ H. exact H. }
    { sonly. }
    { apply SI_conj; [apply SI_ALin | apply SI_RG3]. }
    { intros s2. unfold RPost. destruct (Nat.eqb s1 s2); apply SI_ALin. }
    { intros ret. apply rd_gt2. exact Hev. }
    intros s2. unfold RPost. destruct (Nat.eqb s1 s2).
    - apply ret_step with (Y := ALin t (Semantics.ls_linr cread (a, b))).
      + intros s H. exact H.
      + reflexivity.
      + apply SI_ALin.
    - apply ret_step with (Y := RPre t).
      + intros s H. exact H.
      + reflexivity.
      + apply SI_ALin.
  Qed.

  Lemma read_body_triple t :
    [VE, VF, R t, G t, I, t] ⊢ {{ I //\\ RPre t }} TicketTowerSeqLock.read_body {{ RLoop t }}.
  Proof.
    unfold TicketTowerSeqLock.read_body.
    apply vis_step with (Y := fun s1 => RPre t //\\ RG1 t s1).
    { intros s _ H. exact H. }
    { sonly. }
    { apply SI_ALin. }
    { intros s1. apply SI_conj; [apply SI_ALin | apply SI_RG1]. }
    { apply rd_gt1. }
    intros s1. destruct (Nat.even s1) eqn:Hev.
    - apply read_tail_triple. exact Hev.
    - apply ret_step with (Y := RPre t).
      + intros s (H & _). exact H.
      + reflexivity.
      + apply SI_ALin.
  Qed.

  Definition RPostM (t : tid) (v : nat * nat) : assertion :=
    I //\\ ALin t (Semantics.ls_linr cread v).

  Lemma read_triple t :
    [VE, VF, R t, G t, I, t] ⊢ {{ I //\\ RPre t }} TicketTowerSeqLock.read_impl {{ RPostM t }}.
  Proof.
    unfold TicketTowerSeqLock.read_impl.
    apply provable_doloop with (Iloop := I //\\ RPre t) (Q := RPostM t) (p := TicketTowerSeqLock.read_body).
    - intros v s [HI _]. exact HI.
    - intros v. apply stable_I, SI_ALin.
    - eapply provable_conseq_weak_post; [| | | exact (read_body_triple t)].
      + intros [x | v] s [HI _]; exact HI.
      + intros [x | v]; apply stable_I, SI_ALin.
      + intros [x | v] s H; exact H.
  Qed.

  (** ** Correctness *)

  Lemma ValidRGI_SL t : RGISimulation.ValidRGI (R t) (G t) I t.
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

  Lemma SLInv_init : SLInv (vinit TLCpm (tl_init, rel_init)) (vinit RecT crec_init).
  Proof.
    constructor; simpl.
    - apply Inv_init.
    - apply Inv_init.
    - reflexivity.
    - reflexivity.
    - apply Pos.le_refl.
    - intros h. reflexivity.
    - intros h _. reflexivity.
    - intros h h' _. apply le_n.
    - intros h h' _ _. reflexivity.
    - split; reflexivity.
    - intros t o h [].
  Qed.

  Theorem M_SLT_ghost :
    TPSimulation.cal (VE := VL TLCpm) (VF := VL RecT) M_SLT
      (Idle (vinit TLCpm (tl_init, rel_init))) (Idle (vinit RecT crec_init)).
  Proof.
    eapply RGILogic.soundness with (R := R) (G := G) (I := I).
    - exact ValidRGI_SL.
    - exact RG_compat.
    - intros t [a b | | ].
      + exists (I //\\ WPre t a b), (WPost t a b). constructor.
        * apply Pinv_gen.
        * intros s [HI _]. exact HI.
        * apply stable_I, SI_ALin.
        * intros ret. apply Qret_gen.
        * intros ret σ0 ρ0 π0 [_ H]. exact H.
        * exact (write_triple t a b).
      + exists (I //\\ TPre t), (TPost t). constructor.
        * apply Pinv_gen.
        * intros s [HI _]. exact HI.
        * apply stable_I, SI_ALin.
        * intros ret. apply Qret_gen.
        * intros ret σ0 ρ0 π0 [_ H]. exact H.
        * exact (tick_triple t).
      + exists (I //\\ RPre t), (RPostM t). constructor.
        * apply Pinv_gen.
        * intros s [HI _]. exact HI.
        * apply stable_I, SI_ALin.
        * intros ret. apply Qret_gen.
        * intros ret σ0 ρ0 π0 [_ H]. exact H.
        * exact (read_triple t).
    - exists (vinit RecT crec_init). split; [reflexivity | exact SLInv_init].
  Qed.

  (** ** The same proof over presentation B without the ghost *)

  Theorem M_SLT_B :
    TPSimulation.cal (VE := VL TLCp) (VF := VL RecT) M_SLT
      (Idle (vinit TLCp tl_init)) (Idle (vinit RecT crec_init)).
  Proof.
    exact (ViewLiftGhost.cal_ghost_to_plain TLCp rel_up (VL RecT) M_SLT tl_init rel_init
             (Idle (vinit RecT crec_init)) M_SLT_ghost).
  Qed.
End TicketTowerSeqLockRMW.
