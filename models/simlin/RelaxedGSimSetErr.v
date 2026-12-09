(** * The error-aware set simulation [GSimSetRelErr]: soundness for
      [RCompLinErr], the error-aware realizer, and the exact completeness
      condition [RsubPE]

    This file adds the error clause to the set simulation
    [RelaxedGSimSet.GSimSetRel], as [RelaxedGSimErr] does for the
    single-possibility simulation [RelaxedGSim.GSimRel].  The results of
    Parts 1 to 4 hold for every underlay LTS [VE], every overlay LTS
    [VF], every module [M] and all initial states; the two corollaries
    for [EI δ] fix the overlay to [VF := EI δ].  Trace sets range over
    every execution, complete or with pending calls.  The definitions of
    [RelaxedModuleSemantics], [RelaxedGSimSet] and [RelaxedHoareErrSpec]
    are used as they are; the error-free set simulation
    [RelaxedGSimSet.gsims_step] occurs verbatim as the second disjunct of
    the error-aware one.

    ** Part 1: possibility licences and closed realizer traces

    - [PLic VF v0 s]: some possibility reachable from [PossOk v0 []] along
      [s] ([RelaxedGSimSet.PReach]) reaches [PossError] by abstract steps.
      [PLicensed VF v0 s]: [s] extends a trace with [PLic].
    - [PTracesClosed VF v0]: the realizer traces [RelaxedGSimSet.PTraces]
      as [TItem] lists, together with every continuation (error markers
      included) of a trace with [PLic].  It is the realizer counterpart
      of the closed copy-cat traces [RelaxedHoareErrSpec.RTracesClosed].

    ** Part 2: the set simulation with errors

    - [ErrCoreR VF D]: some possibility of [D] reaches [PossError].
    - [gsims_err_step S c D]: every possibility of [D] is [PossOk], and
      either [ErrCoreR VF D] holds, or no module error is enabled at [c]
      ([RelaxedGSimErr.NoModErr]) and [RelaxedGSimSet.gsims_step S c D]
      holds.  [GSimSetRelErr S]: every pair of [S] satisfies it.
    - [gsimset_gsimseterr]: a [GSimSetRel] whose configurations satisfy
      [NoModErr] is a [GSimSetRelErr]; [gsimset_gsimseterr_noerr]: over
      an underlay without [Error], every [GSimSetRel] is a
      [GSimSetRelErr].
    - [gsimerr_gsimseterr]: for every single-possibility
      [RelaxedGSimErr.GSimRelErr] [S], the singleton relation
      [RelaxedGSimSet.singleton_rel S] is a [GSimSetRelErr].

    ** Part 3: the realizer criterion and soundness

    - [RLinPE VE VF M σ0 v0]: every trace of [MTracesE VE M σ0] is in
      [PTracesClosed VF v0]; the realizer counterpart of [RCompLinErr].
      [rlinpe_iff]: [RLinPE] holds iff (a) every overlay trace of [M] is
      a realizer trace or [PLicensed], and (b) every error trace
      [RelaxedGSimErr.MErr] is [PLicensed], in the shape of
      [RelaxedGSimErr.rcomplin_err_iff].
    - [gsimseterr_rlinpe], [rlinpe_gsimseterr], [gsimseterr_iff_rlinpe]:
      a [GSimSetRelErr] relating the initial configuration to
      [{PossOk v0 []}] exists iff [RLinPE VE VF M σ0 v0].  The relation of
      the completeness direction, [SCE], relates every reachable
      configuration whose overlay trace has no strict prefix with [PLic]
      to the set of possibilities reachable along that trace.
    - [gsimseterr_complin_err] (soundness): [GSimSetRelErr VE VF M S] and
      [S (initial_tagged_module VE σ0) D0] with every element of [D0]
      equal to [PossOk v0 []] give [RCompLinErr M VE σ0 VF v0].  Every
      possibility of the current set carries a run with the invariant
      [RelaxedGSim.RInv] ([RelaxedGSimSet.RIS]); at a set with
      [ErrCoreR], [RelaxedGSimErr.rinv_reify_err] licenses the overlay
      trace so far, and the licence covers every continuation.
    - [rlinpe_complin_err]: [RLinPE] implies [RCompLinErr].

    ** Part 4: the exact completeness condition

    - [RsubPE VF v0]: [RTracesClosed VF v0 ⊆ PTracesClosed VF v0], the
      inclusion of the closed copy-cat traces in the closed realizer
      traces.  [rsubpe_iff_rlinpe]: [RsubPE VF v0] iff [RLinPE VF VF idF
      v0 v0].  [rsubpe_noerr]: for [VF] without [Error], [RsubPE VF v0]
      iff every copy-cat trace [RTraces VF v0] is a realizer trace
      [PTraces VF v0].
    - [rsubpe_boundary]: [RsubPE VF v0] iff, for every [VE], [M] and
      [σ0], [RCompLinErr M VE σ0 VF v0] implies [RLinPE VE VF M σ0 v0].
    - [gsimseterr_iff_complin_err]: under [RsubPE VF v0], a
      [GSimSetRelErr] from [{PossOk v0 []}] exists iff [RCompLinErr M VE
      σ0 VF v0], for every [VE], [M] and [σ0].
    - [gsimseterr_complete_iff_rsubpe]: completeness of [GSimSetRelErr]
      for [RCompLinErr], for every [VE], [M] and [σ0], holds exactly when
      [RsubPE VF v0] holds.  The right-to-left direction uses the single
      instance [M := idF] over [VE := VF] from [v0].
    - [CCSimE VF v0]: the copy-cat over [VF] has a [GSimRelErr] from
      [PossOk v0 []].  [ccsime_rsubpe]: [CCSimE] gives [RsubPE].
      [ccsim_ccsime]: for [VF] without [Error], [RelaxedGSimSet.CCSim]
      gives [CCSimE].  [ei_rsubpe]: every specification LTS [EI δ] of a
      sequential specification satisfies [RsubPE], and
      [gsimseterr_iff_complin_err_ei]: for [VF := EI δ] and every
      underlay [VE], with or without [Error], the set simulation with
      errors characterizes [RCompLinErr].

    ** Assumptions

    [Print Assumptions]: the definitions, the results of Parts 1 and 2,
    [rlinpe_iff], [gsimseterr_rlinpe], [rsubpe_iff_rlinpe],
    [rsubpe_boundary], [rsubpe_noerr], [ccsime_rsubpe] and [ccsim_ccsime]
    are closed under the global context.  [Classical_Prop.classic] is
    used by [rlinpe_gsimseterr] and [gsimseterr_iff_rlinpe] (the case
    split on [ErrCoreR]); by [ris_step_err], [ris_exec_err],
    [gsimseterr_complin_err] and [rlinpe_complin_err] (through
    [RelaxedGSimErr.rinv_reify_err] and [RelaxedHoareCompLin.rinv_reify]);
    by [gsimseterr_iff_complin_err] and [gsimseterr_complete_iff_rsubpe];
    and by [ei_rsubpe] and [gsimseterr_iff_complin_err_ei] (through
    [RelaxedHoareCompLinSpec.cc_gsim]). *)

Require Import Stdlib.Lists.List.
Require Import Stdlib.Relations.Relation_Operators.
Require Import Stdlib.Relations.Operators_Properties.
Require Import Stdlib.Logic.Classical_Prop.

Require Import models.EffectSignatures.
Require Import models.RelaxedSignature.
Require Import models.LinCCAL.
Require Import models.simlin.RelaxedLTS.
Require Import models.simlin.RelaxedLang.
Require Import models.simlin.RelaxedSemantics.
Require Import models.simlin.RelaxedPossibility.
Require Import models.simlin.RelaxedModuleSemantics.
Require Import models.view.ViewPossibility.
Require Import models.simlin.RelaxedGSim.
Require Import models.simlin.RelaxedHoareSpec.
Require Import models.simlin.RelaxedHoareCompLin.
Require Import models.simlin.RelaxedGSimSet.
Require Import models.simlin.RelaxedHoareErrSpec.
Require Import models.simlin.RelaxedGSimErr.

Import ListNotations.

Module RelaxedGSimSetErr.
  Import LinCCALBase.
  Import RelaxedSig.
  Import RelaxedLTSSpec.
  Import RelaxedLang.
  Import RelaxedSemantics.
  Import RelaxedPossibility.
  Import RelaxedModuleSemantics.
  Import ViewPossibility.
  Import RelaxedGSim.
  Import RelaxedHoareCompLin.
  Import RelaxedGSimSet.
  Import RelaxedHoareErrSpec.
  Import RelaxedGSimErr.

  (** ** Part 1: the error-aware realizer *)

  (** *** Prefixes of [TItem] lists *)

  Section Items.
    Context {F : RelaxedSig.t}.

    Lemma map_TEv_prefix (s : list (ThreadEvent F)) p tl :
      map TEv s = p ++ tl -> exists s1 s2, s = s1 ++ s2 /\ p = map TEv s1.
    Proof.
      revert p. induction s as [| e s IH]; intros p H.
      - destruct p; [| discriminate H]. exists [], []. auto.
      - destruct p as [| x p]; [exists [], (e :: s); auto |].
        cbn in H. injection H as Hx H. destruct (IH p H) as (s1 & s2 & -> & ->).
        exists (e :: s1), s2. subst x. auto.
    Qed.

    Lemma map_TEv_app_prefix (ov s1 : list (ThreadEvent F)) tl :
      map TEv ov = map TEv s1 ++ tl -> exists s2, ov = s1 ++ s2.
    Proof.
      intros H. destruct (map_TEv_prefix ov _ _ H) as (a & b & -> & Hm).
      apply map_TEv_inj in Hm. subst a. eauto.
    Qed.

    Lemma marker_prefix (ov s1 : list (ThreadEvent F)) k op tl :
      map TEv ov ++ [TErr k op] = map TEv s1 ++ tl -> exists s2, ov = s1 ++ s2.
    Proof.
      revert ov. induction s1 as [| e s1 IH]; intros ov H; [exists ov; reflexivity |].
      destruct ov as [| e' ov]; cbn in H; [discriminate H |].
      injection H as He H. subst e'. destruct (IH ov H) as (s2 & ->). exists s2. reflexivity.
    Qed.
  End Items.

  (** *** Possibility licences and the closed realizer traces *)

  Section Realizer.
    Context {F : RelaxedSig.t} (VF : LTS F) (v0 : State VF).

    (** Some possibility reachable along [s] reaches [PossError]. *)
    Definition PLic (s : list (ThreadEvent F)) : Prop :=
      exists p, PReach VF v0 s p /\ poss_steps VF p PossError.

    (** [s] extends a trace with a possibility licence. *)
    Definition PLicensed (s : list (ThreadEvent F)) : Prop :=
      exists s1 s2, s = s1 ++ s2 /\ PLic s1.

    (** The realizer traces, closed under undefined behaviour of the
        specification: the analogue of [RTracesClosed]. *)
    Definition PTracesClosed (x : list (TItem F)) : Prop :=
      (exists s, x = map TEv s /\ PTraces VF v0 s) \/
      (exists s tl, PLic s /\ x = map TEv s ++ tl).

    Lemma plicensed_app s t : PLicensed s -> PLicensed (s ++ t).
    Proof. intros (s1 & s2 & -> & H). exists s1, (s2 ++ t). rewrite app_assoc. auto. Qed.

    Lemma ptraces_closed_of_ptraces s : PTraces VF v0 s -> PTracesClosed (map TEv s).
    Proof. intros H. left. exists s. auto. Qed.

    Lemma ptraces_closed_of_plicensed s tl : PLicensed s -> PTracesClosed (map TEv s ++ tl).
    Proof.
      intros (s1 & s2 & -> & H). right. exists s1, (map TEv s2 ++ tl). split; [exact H |].
      rewrite map_app, app_assoc. reflexivity.
    Qed.
  End Realizer.

  Lemma pweaks_steps_r {F : RelaxedSig.t} (VF : LTS F) p s q r :
    pweaks VF p s q -> poss_steps VF q r -> pweaks VF p s r.
  Proof.
    induction 1 as [p q Hs | p e p1 s q Hw Hr IH]; intros Hqr.
    - constructor. eapply rt_trans; eauto.
    - econstructor; [exact Hw | exact (IH Hqr)].
  Qed.

  (** ** Part 2: the set simulation with errors *)

  (** Some possibility of [D] reaches [PossError]. *)
  Definition ErrCoreR {F : RelaxedSig.t} (VF : LTS F) (D : PSet VF) : Prop :=
    exists p, D p /\ poss_steps VF p PossError.

  Section SetSim.
    Context {E F : RelaxedSig.t} (VE : LTS E) (VF : LTS F) (M : RelaxedModuleImpl E F).
    Abbreviation Cfg := (@TaggedModuleConfig E F VE).

    (** Every possibility of [D] is [PossOk]; either one of them reaches
        [PossError] (every continuation of the execution is then
        undefined behaviour of the specification), or no module error is
        enabled at [c] and every step of [c] is matched as in
        [gsims_step]. *)
    Definition gsims_err_step (S : Cfg -> PSet VF -> Prop) (c : Cfg) (D : PSet VF) : Prop :=
      (forall p, D p -> is_ok p) /\
      (ErrCoreR VF D \/ (NoModErr VE c /\ gsims_step VE VF M S c D)).

    Definition GSimSetRelErr (S : Cfg -> PSet VF -> Prop) : Prop :=
      forall c D, S c D -> gsims_err_step S c D.

    Lemma gsimseterr_ok S c D p : GSimSetRelErr S -> S c D -> D p -> is_ok p.
    Proof. intros HS HD Hp. exact (proj1 (HS c D HD) p Hp). Qed.

    Lemma gsimseterr_nonempty S c D : GSimSetRelErr S -> S c D -> exists p, D p.
    Proof.
      intros HS HD. destruct (HS c D HD) as (_ & [(p & Hp & _) | (_ & Hne & _)]); [exists p; exact Hp | exact Hne].
    Qed.

    (** *** The error-free set simulation embeds *)

    Lemma gsimset_gsimseterr S :
      GSimSetRel VE VF M S -> (forall c D, S c D -> NoModErr VE c) -> GSimSetRelErr S.
    Proof.
      intros HS Hne c D HD. pose proof (HS c D HD) as Hs. split; [exact (proj1 (proj2 Hs)) |].
      right. split; [exact (Hne c D HD) | exact Hs].
    Qed.

    Corollary gsimset_gsimseterr_noerr S :
      (forall ev q, ~ Error VE ev q) -> GSimSetRel VE VF M S -> GSimSetRelErr S.
    Proof.
      intros Hne HS. apply (gsimset_gsimseterr S HS). intros c D _. exact (nomoderr_noerr VE c Hne).
    Qed.

    (** *** Singletons: the single-possibility simulation with errors *)

    (** One step of [gsim_step] at [p] is one step of [gsims_step] of the
        singleton relation at [{p}]. *)
    Lemma gsim_step_singleton S c p D :
      gsim_step VE VF M S c p -> (forall q, D q <-> q = p) ->
      gsims_step VE VF M (singleton_rel VE VF S) c D.
    Proof.
      intros ((v & pool & Hok) & Hinv & Hund & Hret) HD.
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

    Theorem gsimerr_gsimseterr S : GSimRelErr VE VF M S -> GSimSetRelErr (singleton_rel VE VF S).
    Proof.
      intros HS c D (p & Hp & HD). split.
      { intros q Hq. apply HD in Hq. subst q. exact (gsimerr_ok VE VF M S c p HS Hp). }
      destruct (HS _ _ Hp) as [[_ Herr] | [Hne Hst]].
      - left. exists p. split; [apply HD; reflexivity | exact Herr].
      - right. split; [exact Hne | exact (gsim_step_singleton S c p D Hst HD)].
    Qed.
  End SetSim.

  (** ** Part 3: the realizer characterization and soundness *)

  (** *** The realizer criterion with errors *)

  Section Realize.
    Context {E F : RelaxedSig.t} (VE : LTS E) (VF : LTS F) (M : RelaxedModuleImpl E F).
    Context (σ0 : State VE) (v0 : State VF).
    Abbreviation Cfg := (@TaggedModuleConfig E F VE).

    (** Every trace of [M] over [VE], with its error marker, is a closed
        realizer trace. *)
    Definition RLinPE : Prop := forall x, MTracesE VE M σ0 x -> PTracesClosed VF v0 x.

    (** [RLinPE] by its error-free part and its error obligation. *)
    Theorem rlinpe_iff :
      RLinPE <->
      (forall s, MTraces VE M σ0 s -> PTraces VF v0 s \/ PLicensed VF v0 s) /\
      (forall s, MErr VE M σ0 s -> PLicensed VF v0 s).
    Proof.
      split.
      - intros HR. split.
        + intros s Hs.
          destruct (HR _ (mtraces_in_mtracesE VE M σ0 s Hs)) as [(s' & Heq & Hp) | (s1 & tl & Hl & Heq)].
          * left. apply map_TEv_inj in Heq. subst s'. exact Hp.
          * right. destruct (map_TEv_app_prefix s s1 tl Heq) as (s2 & ->). exists s1, s2. auto.
        + intros s (evs & c & k & op & Hex & Hov & Herr).
          assert (Hx : MTracesE VE M σ0 (map TEv s ++ [TErr k op])).
          { exists evs, c. split; [exact Hex |]. right. exists k, op. subst s. auto. }
          destruct (HR _ Hx) as [(s' & Heq & _) | (s1 & tl & Hl & Heq)].
          * exfalso. exact (map_TEv_ne_err s' _ _ _ (eq_sym Heq)).
          * destruct (marker_prefix s s1 k op tl Heq) as (s2 & ->). exists s1, s2. auto.
      - intros [H1 H2] x (evs & c & Hex & [-> | (k & op & Herr & ->)]).
        + destruct (H1 (overlay_events evs) (ex_intro _ evs (ex_intro _ c (conj Hex eq_refl)))) as [Hp | Hl].
          * exact (ptraces_closed_of_ptraces VF v0 _ Hp).
          * rewrite <- (app_nil_r (map TEv (overlay_events evs))). exact (ptraces_closed_of_plicensed VF v0 _ [] Hl).
        + apply (ptraces_closed_of_plicensed VF v0). apply H2. exists evs, c, k, op. auto.
    Qed.

    (** Every possibility of the set is reachable along [s]. *)
    Definition PIS (D : PSet VF) (s : list (ThreadEvent F)) : Prop := forall p, D p -> PReach VF v0 s p.

    Lemma pis_exec_err S c evs c' :
      GSimSetRelErr VE VF M S -> module_execution_tagged VE M c evs c' ->
      forall D s, S c D -> PIS D s ->
        (exists D', S c' D' /\ PIS D' (s ++ overlay_events evs)) \/
        (exists evs1 evs2, evs = evs1 ++ evs2 /\ PLic VF v0 (s ++ overlay_events evs1)).
    Proof.
      intros HS Hex. induction Hex as [c | c1 c2 c3 ev rest Hstep Hexec IH]; intros D s HD HP.
      - left. exists D. rewrite app_nil_r. split; assumption.
      - destruct (HS _ _ HD) as (Hok & [(p & Hp & Herr) | (_ & _ & _ & Hsim)]).
        + right. exists [], (ev :: rest). rewrite app_nil_r. split; [reflexivity |]. exists p. auto.
        + destruct (Hsim _ _ Hstep) as (D2 & HD2 & Hback).
          assert (HP2 : PIS D2 (s ++ overlay_events [ev])).
          { intros p' Hp'. destruct (Hback _ Hp') as (p & Hp & Hw).
            pose proof (gsimseterr_ok VE VF M S _ _ _ HS HD2 Hp') as Hok'.
            destruct (HP _ Hp) as (Hpw & _). split; [| exact Hok'].
            destruct ev as [ue | e]; cbn in Hw |- *.
            - rewrite app_nil_r. exact (pweaks_steps_r VF _ _ _ _ Hpw Hw).
            - exact (pweaks_snoc VF _ _ _ _ _ Hpw Hw). }
          destruct (IH _ _ HD2 HP2) as [(D3 & HD3 & HP3) | (evs1 & evs2 & Heq & Herr)].
          * left. exists D3. split; [exact HD3 |]. rewrite (overlay_events_cons ev rest), app_assoc. exact HP3.
          * right. exists (ev :: evs1), evs2. split; [rewrite Heq; reflexivity |].
            rewrite (overlay_events_cons ev evs1), app_assoc. exact Herr.
    Qed.

    Lemma ptc_of_plic_prefix s1 tl x :
      PLic VF v0 s1 ->
      (x = map TEv (s1 ++ tl) \/ exists k op, x = map TEv (s1 ++ tl) ++ [TErr k op]) ->
      PTracesClosed VF v0 x.
    Proof.
      intros He Hx. right. exists s1. destruct Hx as [-> | (k & op & ->)].
      - exists (map TEv tl). split; [exact He | apply map_app].
      - exists (map TEv tl ++ [TErr k op]). split; [exact He |]. rewrite map_app, app_assoc. reflexivity.
    Qed.

    (** Soundness for the realizer criterion. *)
    Theorem gsimseterr_rlinpe S D0 :
      GSimSetRelErr VE VF M S -> S (initial_tagged_module VE σ0) D0 -> (forall p, D0 p -> p = PossOk v0 []) ->
      RLinPE.
    Proof.
      intros HS H0 Hinit x (evs & c & Hex & Hx).
      assert (Hx' : x = map TEv (overlay_events evs ++ []) \/
                    exists k op, x = map TEv (overlay_events evs ++ []) ++ [TErr k op]).
      { rewrite app_nil_r. destruct Hx as [-> | (k & op & _ & ->)]; [left; reflexivity | right; eauto]. }
      assert (HP0 : PIS D0 []).
      { intros p Hp. apply Hinit in Hp. subst p. apply (preach_nil VF). reflexivity. }
      destruct (pis_exec_err S _ _ _ HS Hex D0 [] H0 HP0) as [(D' & HD' & HP') | (evs1 & evs2 & Heq & Herr)].
      - destruct (HS _ _ HD') as (Hok & [(p & Hp & Herr) | (Hne & (p & Hp) & _ & _)]).
        + apply (ptc_of_plic_prefix (overlay_events evs) []); [| exact Hx'].
          exists p. split; [exact (HP' _ Hp) | exact Herr].
        + destruct Hx as [-> | (k & op & Herr & _)]; [| exfalso; exact (Hne k op Herr)].
          left. exists (overlay_events evs). split; [reflexivity |]. exists p. exact (HP' _ Hp).
      - apply (ptc_of_plic_prefix (overlay_events evs1) (overlay_events evs2)); [exact Herr |].
        rewrite <- overlay_events_app, <- Heq. rewrite app_nil_r in Hx'. exact Hx'.
    Qed.

    (** *** Completeness for the realizer criterion *)

    (** No strict prefix of [s] has a possibility licence. *)
    Definition NoEarlier (s : list (ThreadEvent F)) : Prop :=
      forall s1 tl, s = s1 ++ tl -> tl <> [] -> ~ PLic VF v0 s1.

    (** The reachable configurations whose overlay trace has no licensed
        strict prefix, each with the set of possibilities reachable along
        its overlay trace. *)
    Definition SCE (c : Cfg) (D : PSet VF) : Prop :=
      exists evs, module_execution_tagged VE M (initial_tagged_module VE σ0) evs c /\
        (forall p, D p <-> PReach VF v0 (overlay_events evs) p) /\ NoEarlier (overlay_events evs).

    Lemma noearlier_snoc s e : NoEarlier s -> ~ PLic VF v0 s -> NoEarlier (s ++ [e]).
    Proof.
      intros Hn Hs s1 tl Heq Htl. destruct tl as [| y tl] using rev_ind; [contradiction |].
      rewrite app_assoc in Heq. apply app_inj_tail in Heq as (Heq & _).
      destruct tl as [| z tl'] eqn:Htl'.
      - rewrite app_nil_r in Heq. subst s. exact Hs.
      - apply (Hn s1 (z :: tl') Heq). discriminate.
    Qed.

    Theorem rlinpe_gsimseterr : RLinPE -> GSimSetRelErr VE VF M SCE.
    Proof.
      intros HR c D (evs & Hex & HD & Hne). split.
      { intros p Hp. apply HD in Hp. exact (proj2 Hp). }
      destruct (classic (ErrCoreR VF D)) as [Hc | Hnc]; [left; exact Hc |].
      assert (Hnp : ~ PLic VF v0 (overlay_events evs)).
      { intros (p & Hp & Herr). apply Hnc. exists p. split; [apply HD; exact Hp | exact Herr]. }
      (* A closed realizer trace of this execution is no licence. *)
      assert (Hnolic : forall s1 tl, PLic VF v0 s1 ->
                (map TEv (overlay_events evs) = map TEv s1 ++ tl \/
                 exists k op, map TEv (overlay_events evs) ++ [TErr k op] = map TEv s1 ++ tl) -> False).
      { intros s1 tl Hs1 Hx.
        assert (Hpre : exists s2, overlay_events evs = s1 ++ s2).
        { destruct Hx as [Hx | (k & op & Hx)];
            [exact (map_TEv_app_prefix _ _ _ Hx) | exact (marker_prefix _ _ _ _ _ Hx)]. }
        destruct Hpre as ([| y s2] & Hsplit).
        - rewrite app_nil_r in Hsplit. rewrite Hsplit in Hnp. exact (Hnp Hs1).
        - exact (Hne s1 (y :: s2) Hsplit ltac:(discriminate) Hs1). }
      right. split; [| split; [| split]].
      - intros k op Herr.
        assert (Hx : MTracesE VE M σ0 (map TEv (overlay_events evs) ++ [TErr k op])).
        { exists evs, c. split; [exact Hex |]. right. exists k, op. auto. }
        destruct (HR _ Hx) as [(s & Hs & _) | (s1 & tl & Hs1 & Hs)].
        + exact (map_TEv_ne_err s _ _ _ (eq_sym Hs)).
        + apply (Hnolic s1 tl Hs1). right. eauto.
      - assert (Hx : MTracesE VE M σ0 (map TEv (overlay_events evs))).
        { exists evs, c. split; [exact Hex | left; reflexivity]. }
        destruct (HR _ Hx) as [(s & Hs & (p & Hp)) | (s1 & tl & Hs1 & Hs)].
        + apply map_TEv_inj in Hs. subst s. exists p. apply HD. exact Hp.
        + exfalso. apply (Hnolic s1 tl Hs1). left. exact Hs.
      - intros p Hp. apply HD in Hp. exact (proj2 Hp).
      - intros ev c' Hst.
        exists (PReach VF v0 (overlay_events (evs ++ [ev]))). split.
        + exists (evs ++ [ev]). split; [exact (exec_snoc VE M _ _ _ _ _ Hex Hst) |]. split; [tauto |].
          rewrite overlay_events_app. destruct ev as [ue | e].
          * rewrite ov_one_u, app_nil_r. exact Hne.
          * rewrite ov_one_o. exact (noearlier_snoc _ e Hne Hnp).
        + intros p' Hp'. rewrite overlay_events_app in Hp'.
          destruct ev as [ue | e].
          * rewrite ov_one_u, app_nil_r in Hp'. exists p'.
            split; [apply HD; exact Hp' | cbn [pweak ov_label]; apply rt_refl].
          * rewrite ov_one_o in Hp'.
            apply (preach_snoc VF) in Hp' as (_ & p & Hp & Hw). exists p. split; [apply HD; exact Hp | exact Hw].
    Qed.

    Lemma sce_init : SCE (initial_tagged_module VE σ0) (fun p => p = PossOk v0 []).
    Proof.
      exists []. split; [constructor |]. split.
      - intros p. cbn. symmetry. apply preach_nil.
      - intros s1 tl Heq Htl. cbn in Heq. destruct s1, tl; try discriminate Heq. contradiction.
    Qed.

    (** A set simulation with errors from [{PossOk v0 []}] exists iff the
        realizer criterion with errors holds. *)
    Theorem gsimseterr_iff_rlinpe :
      (exists S, GSimSetRelErr VE VF M S /\ S (initial_tagged_module VE σ0) (fun p => p = PossOk v0 [])) <->
      RLinPE.
    Proof.
      split.
      - intros (S & HS & H0). exact (gsimseterr_rlinpe S _ HS H0 (fun p Hp => Hp)).
      - intros HR. exists SCE. split; [exact (rlinpe_gsimseterr HR) | exact sce_init].
    Qed.
  End Realize.

  (** *** Soundness for [RCompLinErr] *)

  Section Sound.
    Context {E F : RelaxedSig.t} (VE : LTS E) (VF : LTS F) (M : RelaxedModuleImpl E F).
    Context (v0 : State VF).

    Lemma ris_step_err S c D s ev c' :
      GSimSetRelErr VE VF M S -> S c D -> RIS VE VF v0 c D s -> module_step_tagged VE M ev c c' ->
      Licensed VF v0 s \/ exists D', S c' D' /\ RIS VE VF v0 c' D' (s ++ overlay_events [ev]).
    Proof.
      intros HS HD HI Hst.
      destruct (HS _ _ HD) as (_ & [(p & Hp & Herr) | (_ & _ & _ & Hsim)]).
      { left. destruct (HI _ Hp) as (run & v & pool & -> & HIr & <-).
        exact (rinv_reify_err VF v0 _ _ _ _ HIr Herr). }
      right.
      destruct (Hsim _ _ Hst) as (D' & HD' & Hback).
      exists D'. split; [exact HD' |]. intros p' Hp'.
      destruct (Hback _ Hp') as (p & Hp & Hw). pose proof (gsimseterr_ok VE VF M S _ _ _ HS HD' Hp') as Hokp'.
      destruct (HI _ Hp) as (run & v & pool & -> & HIr & Hc).
      destruct Hst as [t h op q calls queue used trace ret Hfresh Hmeth Hft
                      | cand q q' calls queue queue' used Hsel Hlts
                      | t h op ret q calls calls' queue used Hfin Hdone]; cbn in Hw, HIr |- *.
      - destruct Hw as (p1 & p2 & H1 & H2 & H3). hnf in H2. cbn in H2.
        assert (Hok1 : is_ok p1) by (inversion H2; subst; do 2 eexists; reflexivity).
        destruct (RelaxedGSimSet.rinv_steps VF v0 _ _ _ _ _ HIr H1 Hok1) as (run1 & v1 & pool1 & -> & HI1 & Hc1).
        destruct (poss_invoke_ok_inv VF _ _ _ _ _ _ H2) as (Hlf & ->).
        pose proof (rinv_cinv VF v0 _ _ _ _ _ _ _ ret HI1 Hfresh Hlf) as HI2.
        destruct (RelaxedGSimSet.rinv_steps VF v0 _ _ _ _ _ HI2 H3 Hokp') as (run3 & v3 & pool3 & -> & HI3 & Hc3).
        exists run3, v3, pool3. split; [reflexivity |]. split; [exact HI3 |].
        rewrite Hc3, conc_app, Hc1, Hc. reflexivity.
      - destruct (RelaxedGSimSet.rinv_steps VF v0 _ _ _ _ _ HIr Hw Hokp') as (run1 & v1 & pool1 & -> & HI1 & Hc1).
        exists run1, v1, pool1. split; [reflexivity |]. split; [exact HI1 |].
        rewrite Hc1, Hc, app_nil_r. reflexivity.
      - destruct Hw as (p1 & p2 & H1 & H2 & H3). hnf in H2. cbn in H2.
        destruct (poss_return_inv VF _ _ _ _ _ _ H2) as (v1 & pool1 & pool2 & -> & -> & Hrem).
        destruct (RelaxedGSimSet.rinv_steps VF v0 _ _ _ _ _ HIr H1 ltac:(eexists _, _; reflexivity))
          as (run1 & v1' & pool1' & Heq & HI1 & Hc1).
        injection Heq as <- <-.
        pose proof (rinv_cret VF v0 _ _ _ _ _ _ _ _ _ _ HI1 Hfin Hrem) as HI2.
        destruct (RelaxedGSimSet.rinv_steps VF v0 _ _ _ _ _ HI2 H3 Hokp') as (run3 & v3 & pool3 & -> & HI3 & Hc3).
        exists run3, v3, pool3. split; [reflexivity |]. split; [exact HI3 |].
        rewrite Hc3, conc_app, Hc1, Hc. reflexivity.
    Qed.

    Lemma ris_exec_err S c evs c' :
      GSimSetRelErr VE VF M S -> module_execution_tagged VE M c evs c' ->
      forall D s, S c D -> RIS VE VF v0 c D s ->
        Licensed VF v0 (s ++ overlay_events evs) \/
        exists D', S c' D' /\ RIS VE VF v0 c' D' (s ++ overlay_events evs).
    Proof.
      intros HS Hex. induction Hex as [c | c1 c2 c3 ev rest Hstep Hexec IH]; intros D s HD HI.
      - right. exists D. rewrite app_nil_r. split; assumption.
      - rewrite (overlay_events_cons ev rest), app_assoc.
        destruct (ris_step_err _ _ _ _ _ _ HS HD HI Hstep) as [Hl | (D2 & HD2 & HI2)].
        + left. rewrite <- app_assoc. exact (licensed_app VF v0 _ _ Hl).
        + exact (IH _ _ HD2 HI2).
    Qed.

    (** Soundness: a set simulation with errors relating the initial
        configuration to a subset of [{PossOk v0 []}] gives
        [RCompLinErr], for every execution. *)
    Theorem gsimseterr_complin_err S σ0 D0 :
      GSimSetRelErr VE VF M S -> S (initial_tagged_module VE σ0) D0 -> (forall p, D0 p -> p = PossOk v0 []) ->
      RCompLinErr M VE σ0 VF v0.
    Proof.
      intros HS H0 Hinit. apply rcomplin_err_iff. split.
      - intros s (evs & c & Hex & <-).
        destruct (ris_exec_err _ _ _ _ HS Hex _ _ H0 (ris_init VE VF v0 _ σ0 Hinit)) as [Hl | (D' & HD' & HI')];
          [right; exact Hl |].
        left. destruct (gsimseterr_nonempty VE VF M S _ _ HS HD') as (p & Hp).
        destruct (HI' _ Hp) as (run & v & pool & _ & HI & Hc).
        destruct (rinv_reify VF v0 run _ _ _ HI) as (evs' & cf & Hex' & Hov).
        exists evs', cf. split; [exact Hex' |]. rewrite Hov. exact Hc.
      - intros s (evs & c & k & op & Hex & <- & Hme).
        destruct (ris_exec_err _ _ _ _ HS Hex _ _ H0 (ris_init VE VF v0 _ σ0 Hinit)) as [Hl | (D' & HD' & HI')];
          [exact Hl |].
        destruct (HS _ _ HD') as (_ & [(p & Hp & Herr) | (Hne & _)]); [| exfalso; exact (Hne k op Hme)].
        destruct (HI' _ Hp) as (run & v & pool & -> & HI & Hc).
        cbn [app] in Hc. rewrite <- Hc. exact (rinv_reify_err VF v0 _ _ _ _ HI Herr).
    Qed.

    Corollary rlinpe_complin_err σ0 : RLinPE VE VF M σ0 v0 -> RCompLinErr M VE σ0 VF v0.
    Proof.
      intros HR.
      exact (gsimseterr_complin_err (SCE VE VF M σ0 v0) σ0 _ (rlinpe_gsimseterr VE VF M σ0 v0 HR)
               (sce_init VE VF M σ0 v0) (fun p Hp => Hp)).
    Qed.
  End Sound.

  (** ** Part 4: the exact completeness condition *)

  (** The closed copy-cat traces over [VF] are closed realizer traces. *)
  Definition RsubPE {F : RelaxedSig.t} (VF : LTS F) (v0 : State VF) : Prop :=
    forall x, RTracesClosed VF v0 x -> PTracesClosed VF v0 x.

  (** The realizer criterion for the copy-cat extends to the licensed
      continuations. *)
  Lemma rtc_ptc {F : RelaxedSig.t} (VF : LTS F) (v0 : State VF) :
    RLinPE VF VF idF v0 v0 -> forall x, RTracesClosed VF v0 x -> PTracesClosed VF v0 x.
  Proof.
    intros Hr x [H | (p & k & op & tl & H & ->)]; [exact (Hr x H) |].
    destruct (mtracesE_err_shape VF idF v0 p k op H) as (ov & ->).
    destruct (Hr _ H) as [(s & Hs & _) | (s1 & tl1 & Hs1 & Hs)].
    - exfalso. exact (map_TEv_ne_err s _ _ _ (eq_sym Hs)).
    - destruct (marker_prefix ov s1 k op tl1 Hs) as (s2 & ->).
      right. exists s1, (map TEv s2 ++ tl). split; [exact Hs1 |]. rewrite map_app, app_assoc. reflexivity.
  Qed.

  (** [RsubPE] is the realizer criterion with errors for the copy-cat. *)
  Theorem rsubpe_iff_rlinpe {F : RelaxedSig.t} (VF : LTS F) (v0 : State VF) :
    RsubPE VF v0 <-> RLinPE VF VF idF v0 v0.
  Proof.
    split.
    - intros Hs x Hx. apply Hs. left. exact Hx.
    - exact (rtc_ptc VF v0).
  Qed.

  (** [RsubPE] holds iff [RCompLinErr] implies the realizer criterion,
      for every underlay, module and initial state. *)
  Theorem rsubpe_boundary {F : RelaxedSig.t} (VF : LTS F) (v0 : State VF) :
    RsubPE VF v0 <->
    (forall (E : RelaxedSig.t) (VE : LTS E) (M : RelaxedModuleImpl E F) (σ0 : State VE),
       RCompLinErr M VE σ0 VF v0 -> RLinPE VE VF M σ0 v0).
  Proof.
    split.
    - intros Hs E VE M σ0 HC x Hx. exact (Hs x (HC x Hx)).
    - intros H. apply rsubpe_iff_rlinpe. exact (H F VF idF v0 (rcomplin_err_refl VF v0)).
  Qed.

  (** Under [RsubPE] the set simulation with errors is sound and complete
      for [RCompLinErr]. *)
  Theorem gsimseterr_iff_complin_err {E F : RelaxedSig.t} (VE : LTS E) (VF : LTS F)
      (M : RelaxedModuleImpl E F) (σ0 : State VE) (v0 : State VF) :
    RsubPE VF v0 ->
    ((exists S, GSimSetRelErr VE VF M S /\ S (initial_tagged_module VE σ0) (fun p => p = PossOk v0 [])) <->
     RCompLinErr M VE σ0 VF v0).
  Proof.
    intros Hsub. split.
    - intros (S & HS & H0). exact (gsimseterr_complin_err VE VF M v0 S σ0 _ HS H0 (fun p Hp => Hp)).
    - intros HC. apply (proj2 (gsimseterr_iff_rlinpe VE VF M σ0 v0)).
      exact (proj1 (rsubpe_boundary VF v0) Hsub E VE M σ0 HC).
  Qed.

  (** Completeness for every underlay, module and initial state holds
      exactly under [RsubPE]. *)
  Theorem gsimseterr_complete_iff_rsubpe {F : RelaxedSig.t} (VF : LTS F) (v0 : State VF) :
    RsubPE VF v0 <->
    (forall (E : RelaxedSig.t) (VE : LTS E) (M : RelaxedModuleImpl E F) (σ0 : State VE),
       RCompLinErr M VE σ0 VF v0 ->
       exists S, GSimSetRelErr VE VF M S /\ S (initial_tagged_module VE σ0) (fun p => p = PossOk v0 [])).
  Proof.
    split.
    - intros Hsub E VE M σ0 HC. exact (proj2 (gsimseterr_iff_complin_err VE VF M σ0 v0 Hsub) HC).
    - intros H. apply rsubpe_iff_rlinpe. apply (proj1 (gsimseterr_iff_rlinpe VF VF idF v0 v0)).
      exact (H F VF idF v0 (rcomplin_err_refl VF v0)).
  Qed.

  (** *** Specifications without errors *)

  Lemma poss_steps_error_noerr {F : RelaxedSig.t} (VF : LTS F) v pool :
    (forall ev q, ~ Error VF ev q) -> ~ poss_steps VF (PossOk v pool) PossError.
  Proof.
    intros Hne H. apply clos_rt_rtn1 in H. inversion H as [| y z Hy Hrt]; subst.
    destruct Hy as (o & Hy). inversion Hy; subst; eapply Hne; eassumption.
  Qed.

  Lemma plic_noerr {F : RelaxedSig.t} (VF : LTS F) (v0 : State VF) s :
    (forall ev q, ~ Error VF ev q) -> ~ PLic VF v0 s.
  Proof.
    intros Hne (p & (_ & (v & pool & ->)) & Herr). exact (poss_steps_error_noerr VF v pool Hne Herr).
  Qed.

  (** Over a specification without [Error], [RsubPE] is the inclusion of
      the copy-cat traces in the realizer traces. *)
  Theorem rsubpe_noerr {F : RelaxedSig.t} (VF : LTS F) (v0 : State VF) :
    (forall ev q, ~ Error VF ev q) ->
    (RsubPE VF v0 <-> forall s, RTraces VF v0 s -> PTraces VF v0 s).
  Proof.
    intros Hne. split.
    - intros Hs s Hr.
      destruct (Hs _ (rtraces_closed_of_rtraces VF v0 s Hr)) as [(s' & Heq & Hp) | (s1 & tl & Hl & _)].
      + apply map_TEv_inj in Heq. subst s'. exact Hp.
      + exfalso. exact (plic_noerr VF v0 s1 Hne Hl).
    - intros H x Hx. destruct (rtraces_closed_noerr VF v0 x Hne Hx) as (s & -> & Hr).
      exact (ptraces_closed_of_ptraces VF v0 s (H s Hr)).
  Qed.

  (** *** Copy-cat simulable specifications *)

  (** The copy-cat over [VF] is simulated, with errors, by the
      possibilities over [VF]. *)
  Definition CCSimE {F : RelaxedSig.t} (VF : LTS F) (v0 : State VF) : Prop :=
    exists S, GSimRelErr VF VF idF S /\ S (initial_tagged_module VF v0) (PossOk v0 []).

  Theorem ccsime_rsubpe {F : RelaxedSig.t} (VF : LTS F) (v0 : State VF) : CCSimE VF v0 -> RsubPE VF v0.
  Proof.
    intros (S & HS & H0). apply rsubpe_iff_rlinpe.
    exact (gsimseterr_rlinpe VF VF idF v0 v0 (singleton_rel VF VF S) _ (gsimerr_gsimseterr VF VF idF S HS)
             (ex_intro _ (PossOk v0 []) (conj H0 (fun q => iff_refl _))) (fun p Hp => Hp)).
  Qed.

  (** Over a specification without [Error], [CCSim] gives [CCSimE]. *)
  Lemma ccsim_ccsime {F : RelaxedSig.t} (VF : LTS F) (v0 : State VF) :
    (forall ev q, ~ Error VF ev q) -> CCSim VF v0 -> CCSimE VF v0.
  Proof.
    intros Hne (S & HS & H0). exists S. split; [exact (gsim_gsimerr_noerr VF VF idF S Hne HS) | exact H0].
  Qed.

  (** Every effect-at-invocation specification LTS satisfies [RsubPE]. *)
  Corollary ei_rsubpe {F : RelaxedSig.t} {St : Type}
      (δ : St -> forall o : Sig.op (RelaxedSig.effect F), Sig.ar o -> St -> Prop) (s0 : St) :
    RsubPE (RelaxedHoareSpec.EI δ) (s0, []).
  Proof.
    apply ccsime_rsubpe. apply ccsim_ccsime; [intros ev q H; exact H | exact (ei_ccsim δ s0)].
  Qed.

  (** For [VF := EI δ] and every underlay [VE], the set simulation with
      errors characterizes [RCompLinErr]. *)
  Corollary gsimseterr_iff_complin_err_ei {E F : RelaxedSig.t} {St : Type} (VE : LTS E)
      (δ : St -> forall o : Sig.op (RelaxedSig.effect F), Sig.ar o -> St -> Prop) (s0 : St)
      (M : RelaxedModuleImpl E F) (σ0 : State VE) :
    (exists S, GSimSetRelErr VE (RelaxedHoareSpec.EI δ) M S /\
       S (initial_tagged_module VE σ0) (fun p => p = @PossOk F (RelaxedHoareSpec.EI δ) (s0, []) [])) <->
    RCompLinErr M VE σ0 (RelaxedHoareSpec.EI δ) (s0, []).
  Proof. exact (gsimseterr_iff_complin_err VE (RelaxedHoareSpec.EI δ) M σ0 (s0, []) (ei_rsubpe δ s0)). Qed.
End RelaxedGSimSetErr.
