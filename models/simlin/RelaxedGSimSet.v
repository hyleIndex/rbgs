(** * RLHL with possibility sets: the global simulation, its soundness and its completeness

    This file generalizes the global simulation [RelaxedGSim.GSimRel],
    which relates a module configuration to one possibility, to *sets*
    of possibilities, as the thread-pool simulation of the original RG
    simulation does ([RGISimulationSet], [TPSimulationSet]: the abstract
    configuration is a set of possibilities).  Everything is generic in
    the underlay LTS [VE], the overlay LTS [VF], the module [M] and the
    semi-independence relation of the signature.  [VE] and [VF] are
    arbitrary LTSs with separate invocation and response events, so
    non-atomic underlay objects and non-atomic specifications are
    covered; no clause assumes that a specification takes effect at the
    abstract invocation.

    ** Part 1: the possibility realizer

    [pweak o p p'] is one weak transition of the possibility LTS of
    [RelaxedPossibility]: abstract linearization steps ([poss_steps]),
    and, for an overlay event [o = Some e], the bookkeeping step of [e]
    ([poss_invoke] or [poss_return]) between two blocks of linearization
    steps.  [pweaks p s p'] iterates it along an overlay trace [s].
    [PReach VF v0 s] is the set of possibilities reachable from
    [PossOk v0 []] along [s]; [PTraces VF v0 s] says that it is nonempty.
    [PTraces] is the trace set of the relaxed linearizability realizer:
    the possibility LTS read as an LTS on overlay events.

    ** Part 2: the global simulation with possibility sets

    [GSimSetRel VE VF M S]: [S] relates a tagged module configuration to a
    set [D] of possibilities.  [D] is nonempty, all its elements are
    [PossOk], and every module step [c --ev--> c'] is matched by a set
    [D'] with [S c' D'] whose every element is reached from an element
    of [D] by one weak transition labelled by the overlay part of [ev]
    ([ov_label]).  The set may grow (several speculative linearizations
    of the same execution) and shrink (speculations refuted by the
    execution); this is the possibility reasoning of the original RG
    simulation.

    ** Results

    - [gsim_gsimset]: every single-possibility simulation
      [RelaxedGSim.GSimRel] is a set simulation of singletons.  So every
      RLHL proof ([RelaxedHoareGSim.rlhl_gsim]) yields a [GSimSetRel]
      ([rlhl_gsimset]).
    - [gsimset_complin]: a set simulation from [PossOk v0 []] gives
      copy-cat trace inclusion [RelaxedHoareCompLin.RCompLin], for every
      execution, complete or not.  The proof keeps, for every
      possibility of the current set, a run with the invariant
      [RelaxedGSim.RInv] ([RIS], [ris_exec]) and reifies the run of one
      element of the final set into a copy-cat execution
      ([RelaxedHoareCompLin.rinv_reify]).
    - [gsimset_rel_lin]: every complete overlay trace of a simulated
      execution is relaxed-linearizable to [nu] when every complete
      well-formed trace of [VF] is ([RelaxedGSim.gsim_rel_lin] for sets).
    - [gsimset_rlinp] (soundness) and [rlinp_gsimset] (completeness):
      a set simulation from [PossOk v0 []] exists iff every overlay
      trace of the module is a realizer trace ([RLinP]); [gsimset_iff_rlinp]
      packages both.  The relation of the completeness proof is
      [SC]: the configuration is reached by an execution whose overlay
      trace [s] satisfies [D = PReach VF v0 s].
    - [rlinp_complin]: [RLinP] implies [RCompLin], for every [VF].
    - [CCSim VF v0]: the copy-cat over [VF] is simulated by the
      possibilities over [VF] (a single-possibility [GSimRel] for
      [idF]).  Under [CCSim], [RCompLin] implies [RLinP]
      ([complin_rlinp]), so the set simulation is sound and complete for
      copy-cat inclusion ([gsimset_iff_complin]).  This is the relaxed
      counterpart of the equivalence between the thread-pool simulation
      and compositional linearizability in the original RG simulation.  Every
      specification LTS [EI δ] of a sequential specification satisfies
      [CCSim] ([ei_ccsim], from [RelaxedHoareCompLinSpec.cc_gsim]),
      so for [VF := EI δ] the set simulation characterizes copy-cat
      inclusion ([gsimset_iff_complin_ei]).

    ** K / S

    - K ([Print Assumptions]): [gsim_gsimset], [gsimset_iff_rlinp] and
      [rlhl_gsimset] are closed; [gsimset_complin],
      [gsimset_iff_complin] and [gsimset_iff_complin_ei] use [classic];
      [gsimset_rel_lin] uses [eq_rect_eq], through
      [RelaxedGSim.gsim_rel_lin]'s lemmas.
    - S: generic in [VE], [VF], [M], the initial states and the
      semi-independence relation; every execution, complete or not
      (except [gsimset_rel_lin], which is about complete executions,
      like [RelaxedGSim.gsim_rel_lin]).  Partial correctness: as in
      [GSimRel], the possibilities of a simulation are [PossOk]. *)

Require Import Stdlib.Lists.List.
Require Import Stdlib.Relations.Relation_Operators.
Require Import Stdlib.Relations.Operators_Properties.

Require Import models.EffectSignatures.
Require Import models.RelaxedSignature.
Require Import models.LinCCAL.
Require Import models.simlin.RelaxedLTS.
Require Import models.simlin.RelaxedLang.
Require Import models.simlin.RelaxedSemantics.
Require Import models.simlin.RelaxedPossibility.
Require Import models.simlin.RelaxedModuleSemantics.
Require Import models.simlin.RelaxedTraceLin.
Require Import models.view.PrefixView.
Require Import models.view.ViewPossibility.
Require Import models.simlin.RelaxedGSim.
Require Import models.simlin.RelaxedHoareBase.
Require Import models.simlin.RelaxedHoareSpec.
Require Import models.simlin.RelaxedHoareGSim.
Require Import models.simlin.RelaxedHoareCompLin.
Require Import models.simlin.RelaxedHoareCompLinSpec.

Import ListNotations.

Module RelaxedGSimSet.
  Import LinCCALBase RelaxedSig RelaxedLTSSpec RelaxedTraceLin.
  Import ViewPossibility.
  Import RelaxedPossibility RelaxedModuleSemantics.
  Import RelaxedGSim RelaxedHoareCompLin.

  (** ** Part 1: the possibility realizer *)

  Section Realizer.
    Context {F : RelaxedSig.t} (VF : LTS F).

    Definition PSet : Type := Poss VF -> Prop.

    Definition is_ok (p : Poss VF) : Prop := exists v pool, p = PossOk v pool.

    (** The bookkeeping step of an overlay event. *)
    Definition poss_overlay (e : ThreadEvent F) (p p' : Poss VF) : Prop :=
      match te_ev F e with
      | InvEv h op => poss_invoke VF (te_tid F e) h op p p'
      | ResEv h op ret => poss_return VF (te_tid F e) h op ret p p'
      end.

    (** One weak transition, labelled by an overlay event or by none. *)
    Definition pweak (o : option (ThreadEvent F)) (p p' : Poss VF) : Prop :=
      match o with
      | None => poss_steps VF p p'
      | Some e => exists p1 p2, poss_steps VF p p1 /\ poss_overlay e p1 p2 /\ poss_steps VF p2 p'
      end.

    Inductive pweaks : Poss VF -> list (ThreadEvent F) -> Poss VF -> Prop :=
    | pweaks_nil p p' : poss_steps VF p p' -> pweaks p [] p'
    | pweaks_cons p e p1 s p' : pweak (Some e) p p1 -> pweaks p1 s p' -> pweaks p (e :: s) p'.

    (** The possibilities reachable from [PossOk v0 []] along [s]. *)
    Definition PReach (v0 : State VF) (s : list (ThreadEvent F)) (p : Poss VF) : Prop :=
      pweaks (PossOk v0 []) s p /\ is_ok p.

    (** The realizer traces. *)
    Definition PTraces (v0 : State VF) (s : list (ThreadEvent F)) : Prop :=
      exists p, PReach v0 s p.

    Lemma steps_trans p q r : poss_steps VF p q -> poss_steps VF q r -> poss_steps VF p r.
    Proof. intros H1 H2. eapply rt_trans; eauto. Qed.

    Lemma pweak_steps_l o p q r : poss_steps VF p q -> pweak o q r -> pweak o p r.
    Proof.
      destruct o as [e |]; cbn.
      - intros H (p1 & p2 & H1 & H2 & H3). exists p1, p2. split; [eapply steps_trans; eauto | auto].
      - intros H1 H2. eapply steps_trans; eauto.
    Qed.

    Lemma pweak_steps_r o p q r : pweak o p q -> poss_steps VF q r -> pweak o p r.
    Proof.
      destruct o as [e |]; cbn.
      - intros (p1 & p2 & H1 & H2 & H3) H. exists p1, p2. split; [auto | split; [auto | eapply steps_trans; eauto]].
      - intros H1 H2. eapply steps_trans; eauto.
    Qed.

    Lemma pweaks_steps_l p q s r : poss_steps VF p q -> pweaks q s r -> pweaks p s r.
    Proof.
      intros H Hq. destruct Hq as [q r Hqr | q e q1 s r Hw Hr].
      - constructor. eapply steps_trans; eauto.
      - econstructor; [eapply pweak_steps_l; eauto | exact Hr].
    Qed.

    Lemma pweaks_snoc p s p1 e p' : pweaks p s p1 -> pweak (Some e) p1 p' -> pweaks p (s ++ [e]) p'.
    Proof.
      induction 1 as [p p1 Hs | p e0 q s p1 Hw Hr IH]; intros He.
      - cbn. econstructor; [eapply pweak_steps_l; eauto | constructor; apply rt_refl].
      - cbn. econstructor; [exact Hw | exact (IH He)].
    Qed.

    Lemma pweaks_cons_inv p e s p' : pweaks p (e :: s) p' -> exists p1, pweak (Some e) p p1 /\ pweaks p1 s p'.
    Proof. intros H. inversion H; subst. eexists; split; eassumption. Qed.

    Lemma pweaks_nil_inv p p' : pweaks p [] p' -> poss_steps VF p p'.
    Proof. intros H. inversion H; subst. assumption. Qed.

    Lemma pweaks_snoc_inv p s e p' : pweaks p (s ++ [e]) p' -> exists p1, pweaks p s p1 /\ pweak (Some e) p1 p'.
    Proof.
      revert p. induction s as [| e0 s IH]; intros p H; cbn in H.
      - destruct (pweaks_cons_inv _ _ _ _ H) as (p1 & Hw & Hr). apply pweaks_nil_inv in Hr.
        exists p. split; [constructor; apply rt_refl | eapply pweak_steps_r; eauto].
      - destruct (pweaks_cons_inv _ _ _ _ H) as (p1 & Hw & Hr).
        destruct (IH _ Hr) as (p2 & H1 & H2). exists p2. split; [econstructor; eauto | exact H2].
    Qed.

    Lemma poss_overlay_ok e p p' : poss_overlay e p p' -> is_ok p.
    Proof.
      unfold poss_overlay. destruct (te_ev F e); intros H; inversion H; subst; do 2 eexists; reflexivity.
    Qed.

    Lemma pweak_some_ok e p p' : pweak (Some e) p p' -> is_ok p.
    Proof.
      intros (p1 & p2 & H1 & H2 & _). apply poss_overlay_ok in H2.
      destruct p as [v pool |]; [do 2 eexists; reflexivity |].
      apply poss_steps_from_error in H1. subst p1. destruct H2 as (v & pool & H). discriminate.
    Qed.

    (** No linearization step leaves an empty pool. *)
    Lemma poss_step_empty v p : ~ poss_step VF (PossOk v []) p.
    Proof.
      intros (owner & H). inversion H; subst.
      - match goal with Hl : lin_invoke_update _ _ _ [] _ |- _ => inversion Hl end.
      - match goal with Hl : lin_update _ _ _ [] _ |- _ => inversion Hl end.
      - match goal with Hl : lin_invocation_enabled _ _ _ [] |- _ => inversion Hl end.
      - match goal with Hl : lin_lookup _ _ [] |- _ => exact Hl end.
    Qed.

    Lemma poss_steps_empty v p : poss_steps VF (PossOk v []) p -> p = PossOk v [].
    Proof.
      intros H. apply clos_rt_rt1n in H. destruct H as [| y z Hy _]; [reflexivity |].
      exfalso. exact (poss_step_empty v y Hy).
    Qed.

    Lemma preach_nil v0 p : PReach v0 [] p <-> p = PossOk v0 [].
    Proof.
      split.
      - intros (H & _). inversion H; subst. apply poss_steps_empty. assumption.
      - intros ->. split; [constructor; apply rt_refl | do 2 eexists; reflexivity].
    Qed.

    Lemma preach_snoc v0 s e p' :
      PReach v0 (s ++ [e]) p' <-> is_ok p' /\ exists p, PReach v0 s p /\ pweak (Some e) p p'.
    Proof.
      split.
      - intros (H & Hok). destruct (pweaks_snoc_inv _ _ _ _ H) as (p & H1 & H2).
        split; [exact Hok |]. exists p. split; [split; [exact H1 | exact (pweak_some_ok _ _ _ H2)] | exact H2].
      - intros (Hok & p & (H1 & _) & H2). split; [exact (pweaks_snoc _ _ _ _ _ H1 H2) | exact Hok].
    Qed.
  End Realizer.

  Arguments PSet {F} VF.
  Arguments is_ok {F VF} p.
  Arguments pweak {F} VF o p p'.
  Arguments pweaks {F} VF _ _ _.
  Arguments PReach {F} VF v0 s p.
  Arguments PTraces {F} VF v0 s.

  (** The overlay label of a module event. *)
  Definition ov_label {E F : RelaxedSig.t} (ev : ModuleEvent E F) : option (ThreadEvent F) :=
    match ev with
    | UnderlayEvent _ => None
    | OverlayEvent e => Some e
    end.

  Lemma ov_one_u {E F : RelaxedSig.t} (u : ThreadEvent E) :
    overlay_events [@UnderlayEvent E F u] = [].
  Proof. reflexivity. Qed.

  Lemma ov_one_o {E F : RelaxedSig.t} (e : ThreadEvent F) :
    overlay_events [@OverlayEvent E F e] = [e].
  Proof. reflexivity. Qed.

  (** ** Part 2: the global simulation with possibility sets *)

  Section GSimSet.
    Context {E F : RelaxedSig.t}.
    Context (VE : LTS E) (VF : LTS F) (M : RelaxedModuleImpl E F).

    Abbreviation Cfg := (@TaggedModuleConfig E F VE).

    Definition gsims_step (S : Cfg -> PSet VF -> Prop) (c : Cfg) (D : PSet VF) : Prop :=
      (exists p, D p) /\
      (forall p, D p -> is_ok p) /\
      (forall ev c', module_step_tagged VE M ev c c' ->
         exists D', S c' D' /\ forall p', D' p' -> exists p, D p /\ pweak VF (ov_label ev) p p').

    Definition GSimSetRel (S : Cfg -> PSet VF -> Prop) : Prop :=
      forall c D, S c D -> gsims_step S c D.

    Definition GSimSet (c : Cfg) (D : PSet VF) : Prop := exists S, GSimSetRel S /\ S c D.

    (** *** Singletons: the single-possibility simulation is a special case *)

    Definition singleton_rel (S : Cfg -> Poss VF -> Prop) : Cfg -> PSet VF -> Prop :=
      fun c D => exists p, S c p /\ forall q, D q <-> q = p.

    Theorem gsim_gsimset S : GSimRel VE VF M S -> GSimSetRel (singleton_rel S).
    Proof.
      intros HS c D (p & Hp & HD).
      destruct (HS _ _ Hp) as ((v & pool & Hok) & Hinv & Hund & Hret).
      split; [exists p; apply HD; reflexivity |]. split.
      { intros q Hq. apply HD in Hq. subst q p. do 2 eexists; reflexivity. }
      intros ev c' Hst. destruct ev as [ue | [t [h op | h op ret]]].
      - destruct (Hund _ _ Hst) as (p' & Hps & HS').
        exists (fun q => q = p'). split; [exists p'; split; [exact HS' | tauto] |].
        intros q ->. exists p. split; [apply HD; reflexivity | exact Hps].
      - destruct (Hinv _ _ _ _ Hst) as (p' & Hpi & HS').
        exists (fun q => q = p'). split; [exists p'; split; [exact HS' | tauto] |].
        intros q ->. exists p. split; [apply HD; reflexivity |]. cbn [pweak ov_label].
        exists p, p'. split; [apply rt_refl |]. split; [exact Hpi | apply rt_refl].
      - destruct (Hret _ _ _ _ _ Hst) as (p' & p'' & Hps & Hpr & HS').
        exists (fun q => q = p''). split; [exists p''; split; [exact HS' | tauto] |].
        intros q ->. exists p. split; [apply HD; reflexivity |]. cbn [pweak ov_label].
        exists p', p''. split; [exact Hps |]. split; [exact Hpr | apply rt_refl].
    Qed.

    Corollary gsim_gsimset_init S c p : GSimRel VE VF M S -> S c p -> GSimSet c (fun q => q = p).
    Proof.
      intros HS Hp. exists (singleton_rel S). split; [exact (gsim_gsimset S HS) |].
      exists p. split; [exact Hp | tauto].
    Qed.

    (** *** Possibility runs along an execution *)

    Lemma pset_exec S c evs c' :
      GSimSetRel S -> module_execution_tagged VE M c evs c' ->
      forall D, S c D ->
        exists D', S c' D' /\ forall p', D' p' -> exists p, D p /\ pweaks VF p (overlay_events evs) p'.
    Proof.
      intros HS Hex. induction Hex as [c | c1 c2 c3 ev rest Hstep Hexec IH]; intros D HD.
      - exists D. split; [exact HD |]. intros p' Hp'. exists p'. split; [exact Hp' | constructor; apply rt_refl].
      - destruct (HS _ _ HD) as (_ & _ & Hsim).
        destruct (Hsim _ _ Hstep) as (D2 & HD2 & Hback2).
        destruct (IH _ HD2) as (D3 & HD3 & Hback3).
        exists D3. split; [exact HD3 |]. intros p3 Hp3.
        destruct (Hback3 _ Hp3) as (p2 & Hp2 & Hw3).
        destruct (Hback2 _ Hp2) as (p1 & Hp1 & Hw2).
        exists p1. split; [exact Hp1 |].
        destruct ev as [ue | e]; cbn in Hw2 |- *.
        + exact (pweaks_steps_l VF _ _ _ _ Hw2 Hw3).
        + econstructor; [exact Hw2 | exact Hw3].
    Qed.

    (** *** Soundness for the realizer *)

    Definition RLinP (σ0 : State VE) (v0 : State VF) : Prop :=
      forall s, MTraces VE M σ0 s -> PTraces VF v0 s.

    Theorem gsimset_rlinp S (σ0 : State VE) (v0 : State VF) D0 :
      GSimSetRel S -> S (initial_tagged_module VE σ0) D0 -> (forall p, D0 p -> p = PossOk v0 []) ->
      RLinP σ0 v0.
    Proof.
      intros HS H0 Hinit s (evs & c & Hex & <-).
      destruct (pset_exec _ _ _ _ HS Hex _ H0) as (D' & HD' & Hback).
      destruct (HS _ _ HD') as ((p' & Hp') & Hok & _).
      destruct (Hback _ Hp') as (p & Hp & Hw). apply Hinit in Hp. subst p.
      exists p'. split; [exact Hw | exact (Hok _ Hp')].
    Qed.

    (** *** Completeness for the realizer *)

    Definition SC (σ0 : State VE) (v0 : State VF) (c : Cfg) (D : PSet VF) : Prop :=
      exists evs, module_execution_tagged VE M (initial_tagged_module VE σ0) evs c /\
                  forall p, D p <-> PReach VF v0 (overlay_events evs) p.

    Theorem rlinp_gsimset (σ0 : State VE) (v0 : State VF) :
      RLinP σ0 v0 -> GSimSetRel (SC σ0 v0).
    Proof.
      intros HR c D (evs & Hex & HD). split; [| split].
      - destruct (HR (overlay_events evs) (ex_intro _ evs (ex_intro _ c (conj Hex eq_refl)))) as (p & Hp).
        exists p. apply HD. exact Hp.
      - intros p Hp. apply HD in Hp. exact (proj2 Hp).
      - intros ev c' Hst.
        exists (PReach VF v0 (overlay_events (evs ++ [ev]))). split.
        + exists (evs ++ [ev]). split; [exact (exec_snoc VE M _ _ _ _ _ Hex Hst) | tauto].
        + intros p' Hp'. rewrite overlay_events_app in Hp'.
          destruct ev as [ue | e].
          * rewrite ov_one_u, app_nil_r in Hp'. exists p'. split; [apply HD; exact Hp' | cbn [pweak ov_label]; apply rt_refl].
          * rewrite ov_one_o in Hp'.
            apply (preach_snoc VF) in Hp' as (_ & p & Hp & Hw). exists p. split; [apply HD; exact Hp | exact Hw].
    Qed.

    Lemma sc_init (σ0 : State VE) (v0 : State VF) :
      SC σ0 v0 (initial_tagged_module VE σ0) (fun p => p = PossOk v0 []).
    Proof.
      exists []. split; [constructor |]. intros p. cbn. symmetry. apply preach_nil.
    Qed.

    Theorem gsimset_iff_rlinp (σ0 : State VE) (v0 : State VF) :
      (exists S, GSimSetRel S /\ S (initial_tagged_module VE σ0) (fun p => p = PossOk v0 [])) <->
      RLinP σ0 v0.
    Proof.
      split.
      - intros (S & HS & H0). exact (gsimset_rlinp S σ0 v0 _ HS H0 (fun p Hp => Hp)).
      - intros HR. exists (SC σ0 v0). split; [exact (rlinp_gsimset σ0 v0 HR) | exact (sc_init σ0 v0)].
    Qed.

    (** *** Soundness for the copy-cat criterion *)

    Context (v0 : State VF).

    (** Every possibility of the set carries a run with [RInv]. *)
    Definition RIS (c : Cfg) (D : PSet VF) (s : list (ThreadEvent F)) : Prop :=
      forall p, D p -> exists run v pool,
        p = PossOk v pool /\ RInv VF v0 run (tm_calls c) v pool /\ conc run = s.

    Lemma rinv_steps run calls v pool p' :
      RInv VF v0 run calls v pool -> poss_steps VF (PossOk v pool) p' -> is_ok p' ->
      exists run' v' pool', p' = PossOk v' pool' /\ RInv VF v0 run' calls v' pool' /\ conc run' = conc run.
    Proof.
      intros HI Hps (v1 & pool1 & ->).
      destruct (poss_steps_prun VF _ _ Hps ltac:(discriminate)) as (evs & Hpr).
      destruct (rinv_prun VF v0 _ _ _ _ _ _ HI Hpr) as (v' & pool' & Heq & HI' & Hc).
      exists (run ++ evs), v', pool'. split; [exact Heq |]. split; [exact HI' |].
      rewrite conc_app, Hc, app_nil_r. reflexivity.
    Qed.

    Lemma ris_step S c D s ev c' :
      GSimSetRel S -> S c D -> RIS c D s -> module_step_tagged VE M ev c c' ->
      exists D', S c' D' /\ RIS c' D' (s ++ overlay_events [ev]).
    Proof.
      intros HS HD HI Hst.
      destruct (HS _ _ HD) as (_ & _ & Hsim).
      destruct (Hsim _ _ Hst) as (D' & HD' & Hback).
      destruct (HS _ _ HD') as (_ & Hok' & _).
      exists D'. split; [exact HD' |]. intros p' Hp'.
      destruct (Hback _ Hp') as (p & Hp & Hw). pose proof (Hok' _ Hp') as Hokp'.
      destruct (HI _ Hp) as (run & v & pool & -> & HIr & Hc).
      destruct Hst as [t h op q calls queue used trace ret Hfresh Hmeth Hft
                      | cand q q' calls queue queue' used Hsel Hlts
                      | t h op ret q calls calls' queue used Hfin Hdone]; cbn in Hw, HIr |- *.
      - destruct Hw as (p1 & p2 & H1 & H2 & H3). hnf in H2. cbn in H2.
        assert (Hok1 : is_ok p1) by (inversion H2; subst; do 2 eexists; reflexivity).
        destruct (rinv_steps _ _ _ _ _ HIr H1 Hok1) as (run1 & v1 & pool1 & -> & HI1 & Hc1).
        destruct (poss_invoke_ok_inv VF _ _ _ _ _ _ H2) as (Hlf & ->).
        pose proof (rinv_cinv VF v0 _ _ _ _ _ _ _ ret HI1 Hfresh Hlf) as HI2.
        destruct (rinv_steps _ _ _ _ _ HI2 H3 Hokp') as (run3 & v3 & pool3 & -> & HI3 & Hc3).
        exists run3, v3, pool3. split; [reflexivity |]. split; [exact HI3 |].
        rewrite Hc3, conc_app, Hc1, Hc. reflexivity.
      - destruct (rinv_steps _ _ _ _ _ HIr Hw Hokp') as (run1 & v1 & pool1 & -> & HI1 & Hc1).
        exists run1, v1, pool1. split; [reflexivity |]. split; [exact HI1 |].
        rewrite Hc1, Hc, app_nil_r. reflexivity.
      - destruct Hw as (p1 & p2 & H1 & H2 & H3). hnf in H2. cbn in H2.
        destruct (poss_return_inv VF _ _ _ _ _ _ H2) as (v1 & pool1 & pool2 & -> & -> & Hrem).
        destruct (rinv_steps _ _ _ _ _ HIr H1 ltac:(eexists _, _; reflexivity))
          as (run1 & v1' & pool1' & Heq & HI1 & Hc1).
        injection Heq as <- <-.
        pose proof (rinv_cret VF v0 _ _ _ _ _ _ _ _ _ _ HI1 Hfin Hrem) as HI2.
        destruct (rinv_steps _ _ _ _ _ HI2 H3 Hokp') as (run3 & v3 & pool3 & -> & HI3 & Hc3).
        exists run3, v3, pool3. split; [reflexivity |]. split; [exact HI3 |].
        rewrite Hc3, conc_app, Hc1, Hc. reflexivity.
    Qed.

    Lemma ris_exec S c evs c' :
      GSimSetRel S -> module_execution_tagged VE M c evs c' ->
      forall D s, S c D -> RIS c D s -> exists D', S c' D' /\ RIS c' D' (s ++ overlay_events evs).
    Proof.
      intros HS Hex. induction Hex as [c | c1 c2 c3 ev rest Hstep Hexec IH]; intros D s HD HI.
      - exists D. rewrite app_nil_r. split; assumption.
      - destruct (ris_step _ _ _ _ _ _ HS HD HI Hstep) as (D2 & HD2 & HI2).
        destruct (IH _ _ HD2 HI2) as (D3 & HD3 & HI3).
        exists D3. split; [exact HD3 |].
        rewrite (overlay_events_cons ev rest), app_assoc. exact HI3.
    Qed.

    Lemma ris_init D0 σ0 :
      (forall p, D0 p -> p = PossOk v0 []) -> RIS (initial_tagged_module VE σ0) D0 [].
    Proof.
      intros H0 p Hp. apply H0 in Hp. subst p.
      exists [], v0, []. split; [reflexivity |]. split; [exact (RInv_init VF v0) | reflexivity].
    Qed.

    (** The run of one possibility of the final set, for an execution
        from the initial configuration. *)
    Lemma gsimset_run S σ0 D0 evs c :
      GSimSetRel S -> S (initial_tagged_module VE σ0) D0 -> (forall p, D0 p -> p = PossOk v0 []) ->
      module_execution_tagged VE M (initial_tagged_module VE σ0) evs c ->
      exists run v pool, RInv VF v0 run (tm_calls c) v pool /\ conc run = overlay_events evs.
    Proof.
      intros HS H0 Hinit Hex.
      destruct (ris_exec _ _ _ _ HS Hex _ _ H0 (ris_init _ σ0 Hinit)) as (D' & HD' & HI').
      destruct (HS _ _ HD') as ((p & Hp) & _ & _).
      destruct (HI' _ Hp) as (run & v & pool & _ & HI & Hc).
      exists run, v, pool. split; [exact HI | exact Hc].
    Qed.

    Theorem gsimset_complin S σ0 D0 :
      GSimSetRel S -> S (initial_tagged_module VE σ0) D0 -> (forall p, D0 p -> p = PossOk v0 []) ->
      RCompLin M VE σ0 VF v0.
    Proof.
      intros HS H0 Hinit s (evs & c & Hex & <-).
      destruct (gsimset_run _ _ _ _ _ HS H0 Hinit Hex) as (run & v & pool & HI & Hc).
      destruct (rinv_reify VF v0 run _ _ _ HI) as (evs' & cf & Hex' & Hov).
      exists evs', cf. split; [exact Hex' |]. rewrite Hov. exact Hc.
    Qed.

    (** *** Soundness for relaxed linearizability of complete traces *)

    Theorem gsimset_rel_lin (nu : list (Op F) -> Prop) S σ0 D0 evs c :
      GSimSetRel S -> S (initial_tagged_module VE σ0) D0 -> (forall p, D0 p -> p = PossOk v0 []) ->
      module_execution_tagged VE M (initial_tagged_module VE σ0) evs c ->
      (forall e, In e (tm_calls c) -> ce_cell F e = DeadCall) ->
      (forall T v, vf_path VF v0 T v -> PrefixView.wf T -> PrefixView.complete T ->
         rel_lin (@PrefixView.sel F) T (RelaxedSig.semi_independent F) nu) ->
      rel_lin (@PrefixView.sel F) (overlay_events evs) (RelaxedSig.semi_independent F) nu.
    Proof.
      intros HS H0 Hinit Hex Hdead HVF.
      destruct (gsimset_run _ _ _ _ _ HS H0 Hinit Hex) as (run & v & pool & HI & Hc).
      rewrite <- Hc.
      assert (Hwf := ri_lwf _ _ _ _ _ _ HI).
      assert (Hcomp : PrefixView.complete (conc run)).
      { intros i k m Hi. pose proof (ri_cin _ _ _ _ _ _ HI _ _ _ Hi) as Hk.
        apply in_map_iff in Hk as (e & Hke & He). pose proof (Hdead _ He) as Hd.
        destruct e as [t' h' cell]. simpl in Hd, Hke. subst cell k.
        destruct (ri_cdead _ _ _ _ _ _ HI _ _ He) as (j & m' & r' & Hj).
        pose proof (res_op_inv _ _ _ _ _ _ _ Hwf Hj Hi) as Heq. subst m'.
        exists j, r'. exact Hj. }
      assert (Hawf : PrefixView.wf (abs run)).
      { split; [exact (ri_auinv _ _ _ _ _ _ HI) | split; [exact (ri_aures _ _ _ _ _ _ HI) | exact (ri_ares _ _ _ _ _ _ HI)]]. }
      assert (Hacomp : PrefixView.complete (abs run)).
      { intros a k m Ha. destruct (ri_ainv _ _ _ _ _ _ HI _ _ _ Ha) as (i & Hi).
        destruct (Hcomp _ _ _ Hi) as (j & r & Hj).
        destruct (ri_dead _ _ _ _ _ _ HI _ _ _ _ Hj) as (_ & b & Hb). exists b, r. exact Hb. }
      exact (transfer _ nu run (ri_valid _ _ _ _ _ _ HI) Hwf Hcomp (ri_aures _ _ _ _ _ _ HI)
               (HVF _ _ (ri_path _ _ _ _ _ _ HI) Hawf Hacomp)).
    Qed.

    (** *** The realizer criterion implies the copy-cat criterion *)

    Corollary rlinp_complin (σ0 : State VE) : RLinP σ0 v0 -> RCompLin M VE σ0 VF v0.
    Proof.
      intros HR. exact (gsimset_complin (SC σ0 v0) σ0 _ (rlinp_gsimset σ0 v0 HR) (sc_init σ0 v0) (fun p Hp => Hp)).
    Qed.
  End GSimSet.

  (** ** Part 3: copy-cat simulable specifications *)

  (** The copy-cat over [VF] is simulated by the possibilities over
      [VF]. *)
  Definition CCSim {F : RelaxedSig.t} (VF : LTS F) (v0 : State VF) : Prop :=
    exists S, GSimRel VF VF idF S /\ S (initial_tagged_module VF v0) (PossOk v0 []).

  Lemma ccsim_rtraces {F : RelaxedSig.t} (VF : LTS F) (v0 : State VF) :
    CCSim VF v0 -> forall s, RTraces VF v0 s -> PTraces VF v0 s.
  Proof.
    intros (S & HS & H0).
    exact (gsimset_rlinp VF VF idF (singleton_rel VF VF S) v0 v0 _ (gsim_gsimset VF VF idF S HS)
             (ex_intro _ (PossOk v0 []) (conj H0 (fun q => iff_refl _))) (fun p Hp => Hp)).
  Qed.

  Theorem complin_rlinp {E F : RelaxedSig.t} (VE : LTS E) (VF : LTS F) (M : RelaxedModuleImpl E F)
      (σ0 : State VE) (v0 : State VF) :
    CCSim VF v0 -> RCompLin M VE σ0 VF v0 -> RLinP VE VF M σ0 v0.
  Proof.
    intros Hcc HC s Hs. exact (ccsim_rtraces VF v0 Hcc s (HC s Hs)).
  Qed.

  (** The set simulation is sound and complete for copy-cat inclusion
      over copy-cat simulable specifications. *)
  Theorem gsimset_iff_complin {E F : RelaxedSig.t} (VE : LTS E) (VF : LTS F) (M : RelaxedModuleImpl E F)
      (σ0 : State VE) (v0 : State VF) :
    CCSim VF v0 ->
    ((exists S, GSimSetRel VE VF M S /\ S (initial_tagged_module VE σ0) (fun p => p = PossOk v0 [])) <->
     RCompLin M VE σ0 VF v0).
  Proof.
    intros Hcc. split.
    - intros H. apply (rlinp_complin VE VF M v0 σ0). exact (proj1 (gsimset_iff_rlinp VE VF M σ0 v0) H).
    - intros H. apply (proj2 (gsimset_iff_rlinp VE VF M σ0 v0)). exact (complin_rlinp VE VF M σ0 v0 Hcc H).
  Qed.

  (** Every effect-at-invocation specification LTS is copy-cat simulable. *)
  Lemma ei_ccsim {F : RelaxedSig.t} {St : Type}
      (δ : St -> forall o : Sig.op (RelaxedSig.effect F), Sig.ar o -> St -> Prop) (s0 : St) :
    CCSim (RelaxedHoareSpec.EI δ) (s0, []).
  Proof.
    exists (RelaxedHoareCompLinSpec.SCC δ). split; [exact (RelaxedHoareCompLinSpec.cc_gsim δ) |].
    exact (RelaxedHoareCompLinSpec.cc_init δ s0).
  Qed.

  Corollary gsimset_iff_complin_ei {E F : RelaxedSig.t} {St : Type} (VE : LTS E)
      (δ : St -> forall o : Sig.op (RelaxedSig.effect F), Sig.ar o -> St -> Prop) (s0 : St)
      (M : RelaxedModuleImpl E F) (σ0 : State VE) :
    (exists S, GSimSetRel VE (RelaxedHoareSpec.EI δ) M S /\
       S (initial_tagged_module VE σ0) (fun p => p = @PossOk F (RelaxedHoareSpec.EI δ) (s0, []) [])) <->
    RCompLin M VE σ0 (RelaxedHoareSpec.EI δ) (s0, []).
  Proof. exact (gsimset_iff_complin VE (RelaxedHoareSpec.EI δ) M σ0 (s0, []) (ei_ccsim δ s0)). Qed.

  (** ** Part 4: the existing RLHL route lands in the set simulation *)

  Section RLHL.
    Import RelaxedHoareBase.

    (** Every proof of the single-possibility RLHL hypotheses gives a set
        simulation from [{PossOk v0 []}]. *)
    Theorem rlhl_gsimset {E F : RelaxedSig.t} {VE : LTS E} {VF : LTS F}
        (I : Assn VE VF) (R G : CallKey F -> PRel VE VF) (M : RelaxedModuleImpl E F)
        (σ0 : State VE) (v0 : State VF) :
      RLHL2Hyps I R G M σ0 v0 ->
      exists S, GSimSetRel VE VF M S /\ S (initial_tagged_module VE σ0) (fun p => p = PossOk v0 []).
    Proof.
      intros HH. destruct (RelaxedHoareGSim.rlhl_gsim I R G M σ0 v0 HH) as (S & HS & H0).
      exists (singleton_rel VE VF S). split; [exact (gsim_gsimset VE VF M S HS) |].
      exists (PossOk v0 []). split; [exact H0 | tauto].
    Qed.

    Corollary rlhl_rlinp {E F : RelaxedSig.t} {VE : LTS E} {VF : LTS F}
        (I : Assn VE VF) (R G : CallKey F -> PRel VE VF) (M : RelaxedModuleImpl E F)
        (σ0 : State VE) (v0 : State VF) :
      RLHL2Hyps I R G M σ0 v0 -> RLinP VE VF M σ0 v0.
    Proof.
      intros HH. apply (proj1 (gsimset_iff_rlinp VE VF M σ0 v0)). exact (rlhl_gsimset I R G M σ0 v0 HH).
    Qed.
  End RLHL.
End RelaxedGSimSet.
