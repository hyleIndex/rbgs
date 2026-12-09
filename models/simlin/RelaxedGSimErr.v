(** * The error-aware global simulation [GSimRelErr] and its soundness
      for [RCompLinErr]

    This file adds the error clause of the thread-pool simulation to the
    global simulation [RelaxedGSim.GSimRel] and proves the result sound
    for the error-aware copy-cat criterion
    [RelaxedHoareErrSpec.RCompLinErr], for every execution (complete or
    with pending calls), every underlay LTS [VE], every overlay LTS [VF]
    and every module [M].  It uses the definitions of
    [RelaxedModuleSemantics], [RelaxedGSim] and [RelaxedHoareErrSpec]
    as they are; the error-free simulation [gsim_step] occurs verbatim as
    the second disjunct of the error-aware one.

    ** Part 1: error traces

    - [MErr VE M σ0 s]: some execution of [M] over [VE] with overlay trace
      [s] ends in a configuration at which a module error
      ([RelaxedHoareErrSpec.module_error_tagged]) is enabled.
    - [rtraces_closed_err]: [RTracesClosed VF v (map TEv s ++ [TErr k
      op])] holds iff [Licensed VF v s]; the tag [(k, op)] of the marker
      plays no role.
    - [rcomplin_err_iff]: [RCompLinErr M VE σ0 VF v0] holds iff (a) every
      overlay trace of [M] over [VE] is a copy-cat trace over [VF] or is
      licensed, and (b) every error trace [MErr VE M σ0 s] is licensed.
    - [rtraces_closed_absorb]: a closed trace [q ++ [TErr k op]] makes
      every continuation [q ++ tl] closed.
    - [licensed_of_merr], [licensed_prefix], [licensed_iff_merr_prefix]:
      [Licensed VF v s] holds iff [s] extends an error trace of the
      copy-cat over [VF].  With [RelaxedHoareErrSpec.licensed_app], a
      licence extends to every continuation.
    - [rcomplin_err_refl]: [RCompLinErr idF VF v0 VF v0].

    ** Part 2: module errors and invocation errors

    - [NoModErr VE c]: no module error is enabled at [c].
      [nomoderr_noerr]: every configuration over an LTS without [Error]
      satisfies it.
    - [InvOnlyErr V]: every [Error] of [V] is at an invocation event.
      [invonlyerr_noerr]: an LTS without [Error] satisfies it;
      [invonlyerr_eie]: [EIe δ bad] satisfies it for every [δ] and [bad].
      [module_error_invocation]: over an underlay with [InvOnlyErr], a
      module error is raised by an underlay invocation on the dependency
      frontier.

    ** Part 3: reifying an abstract error

    - [exec_transport_full]: an execution of [M] over [U] is an execution
      over [V], with the same call pools, queues and used keys, from every
      [V]-state that has a [V]-path along its underlay events.
    - [rinv_reify_merr]: if a run with invariant [RInv VF v0 run calls v
      pool] reaches [PossError] from [PossOk v pool] by abstract steps,
      then the copy-cat over [VF] has the error trace [MErr VF idF v0
      (conc run)].  Both error steps of the possibility LTS are covered:
      an abstract invocation that is an [Error] of [VF] ([psa_inv_error])
      and an abstract response that is one ([psa_ret_error]).
      [rinv_reify_err]: hence [Licensed VF v0 (conc run)].
    - Proof.  The flagged LTS [VFx VF] has the steps of [VF] with the flag
      [false], and turns each [Error] of [VF] into a step that sets the
      flag ([err_step_prun]).  The run extended by the final error step is
      a run over [VFx VF]; [RelaxedHoareCompLin.reify_step] replays it as
      an execution of the copy-cat over [VFx VF].  The last replayed step
      sets the flag, so it is the copy-cat's underlay emission of the
      erring event: a [tagged_error] of the copy-cat over [VF] at the
      configuration before it, whose execution is transported back to
      [VF] by [exec_transport_full].

    ** Part 4: the simulation and its soundness

    - [gsim_err_step S c p]: either [p] is a [PossOk] possibility that
      reaches [PossError] by abstract steps (the overlay trace up to [c]
      is then licensed, and so is every continuation of it), or no module
      error is enabled at [c] ([NoModErr]) and [RelaxedGSim.gsim_step S c
      p] holds.
      [GSimRelErr S]: every pair of [S] satisfies [gsim_err_step S].
    - [gsim_gsimerr]: a [GSimRel] whose configurations satisfy [NoModErr]
      is a [GSimRelErr].  [gsim_gsimerr_noerr]: over an underlay without
      [Error], every [GSimRel] is a [GSimRelErr].
    - [gsim_err_complin] (soundness): [GSimRelErr VE VF M S] and [S
      (initial_tagged_module VE σ0) (PossOk v0 [])] give [RCompLinErr M
      VE σ0 VF v0].  The run invariant [RelaxedGSim.RInv] is carried along
      the execution; at a pair whose possibility reaches [PossError],
      [rinv_reify_err] licenses the trace so far, and the licence covers
      every continuation.
    - [gsim_complin_err_noerr]: over an underlay without [Error],
      [GSimRel] and the initial pair give [RCompLinErr], through
      [gsim_gsimerr_noerr]; this is the conclusion of
      [RelaxedHoareErrSpec.rcomplin_err_of_rcomplin] applied to
      [RelaxedHoareCompLin.gsim_complin].

    ** Relation to the error-free results

    - [gsim_err_step] reuses [RelaxedGSim.gsim_step] verbatim, so the
      error-free global simulation embeds by [gsim_gsimerr_noerr].
    - [RCompLinErr] follows from [RelaxedHoareCompLin.RCompLin] when [VE]
      has no [Error] ([RelaxedHoareErrSpec.rcomplin_err_of_rcomplin]) and
      gives [RCompLin] when [VF] has no [Error]
      ([RelaxedHoareErrSpec.rcomplin_of_err]).
    - For RGSimLin modules with completable bodies, [RCompLinErr] of the
      translation over every client gives RGSimLin's [CompLin.CompLin]
      ([RelaxedEmbedRG.rcomplin_err_complin]).

    ** Assumptions

    [Print Assumptions]: the results of Parts 1 and 2, the lemmas of the
    flagged LTS, [exec_transport_full], [reify_upto], [gsim_gsimerr] and
    [gsim_gsimerr_noerr] are closed under the global context;
    [rinv_reify_merr], [rinv_reify_err], [rinv_step_err],
    [rinv_exec_err], [gsim_err_complin] and [gsim_complin_err_noerr] use
    [Classical_Prop.classic], through [RelaxedHoareCompLin.rinv_val]. *)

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
Require Import models.view.ViewLHL.
Require Import models.simlin.RelaxedHoareGSim.
Require Import models.simlin.RelaxedHoareCompLin.
Require Import models.simlin.RelaxedGSimSet.
Require Import models.simlin.RelaxedHoareErrSpec.

Import ListNotations.

Module RelaxedGSimErr.
  Import LinCCALBase.
  Import RelaxedSig.
  Import RelaxedLTSSpec.
  Import RelaxedLang.
  Import RelaxedSemantics.
  Import RelaxedPossibility.
  Import RelaxedModuleSemantics.
  Import RelaxedGSim.
  Import ViewPossibility.
  Import RelaxedHoareCompLin.
  Import RelaxedGSimSet.
  Import RelaxedHoareErrSpec.

  (** ** Part 1: error traces *)

  (** The module errs after overlay trace [s]. *)
  Definition MErr {E F : RelaxedSig.t} (VE : LTS E) (M : RelaxedModuleImpl E F) (σ0 : State VE)
      (s : list (ThreadEvent F)) : Prop :=
    exists evs c k op, module_execution_tagged VE M (initial_tagged_module VE σ0) evs c /\
      overlay_events evs = s /\ module_error_tagged VE k op c.

  Lemma app_snoc_TEv {F : RelaxedSig.t} (s : list (ThreadEvent F)) x p tl :
    map TEv s ++ [x] = p ++ tl -> tl <> [] -> exists tl', tl = tl' ++ [x] /\ map TEv s = p ++ tl'.
  Proof.
    intros Heq Hne. destruct tl as [| y tl] using rev_ind; [congruence |].
    rewrite app_assoc in Heq. apply app_inj_tail in Heq as [Heq Hx]. subst y.
    exists tl. split; [reflexivity | exact Heq].
  Qed.

  Lemma app_snoc_prefix {A : Type} (p tl q : list A) (x : A) :
    tl <> [] -> p ++ tl = q ++ [x] -> exists r, q = p ++ r.
  Proof.
    revert tl q. induction p as [| a p IH]; intros tl q Hne Heq.
    - exists q. reflexivity.
    - destruct q as [| b q].
      + cbn in Heq. injection Heq as -> Heq.
        apply app_eq_nil in Heq as [_ ->]. contradiction.
      + cbn in Heq. injection Heq as -> Heq.
        destruct (IH tl q Hne Heq) as [r ->]. exists r. reflexivity.
  Qed.

  (** An error trace of [MTracesE] is an overlay trace followed by one
      marker. *)
  Lemma mtracesE_err_shape {E F : RelaxedSig.t} (VE : LTS E) (M : RelaxedModuleImpl E F) σ0 p k op :
    MTracesE VE M σ0 (p ++ [TErr k op]) -> exists s, p = map TEv s.
  Proof.
    intros (evs & c & _ & [Heq | (k' & op' & _ & Heq)]).
    - exfalso. exact (map_TEv_ne_err _ _ _ _ (eq_sym Heq)).
    - apply app_inj_tail in Heq as [-> _]. eexists; reflexivity.
  Qed.

  (** An error marker after [s] is closed iff [s] is licensed; the tag
      of the marker does not matter. *)
  Theorem rtraces_closed_err {F : RelaxedSig.t} (VF : LTS F) (v : State VF) s k op :
    RTracesClosed VF v (map TEv s ++ [TErr k op]) <-> Licensed VF v s.
  Proof.
    split.
    - intros [H | (p & k' & op' & tl & H & Heq)].
      + exists (map TEv s), k, op, []. rewrite app_nil_r. split; [exact H | reflexivity].
      + destruct (mtracesE_err_shape VF idF v p k' op' H) as (s1 & Hs1).
        destruct tl as [| y tl].
        * rewrite app_nil_r, Hs1 in Heq.
          exfalso. exact (map_TEv_ne_err s1 (map TEv s) k op (eq_sym Heq)).
        * destruct (app_snoc_TEv s _ p (y :: tl) Heq ltac:(discriminate)) as (tl' & _ & Hs).
          exists p, k', op', tl'. split; [exact H | exact Hs].
    - intros (p & k' & op' & tl & H & Heq). right. exists p, k', op', (tl ++ [TErr k op]).
      split; [exact H |]. rewrite Heq, app_assoc. reflexivity.
  Qed.

  (** The characterization of [RCompLinErr] by its error-free part and
      its implementation-side error obligation. *)
  Theorem rcomplin_err_iff {E F : RelaxedSig.t} (M : RelaxedModuleImpl E F) (VE : LTS E) (σ0 : State VE)
      (VF : LTS F) (v0 : State VF) :
    RCompLinErr M VE σ0 VF v0 <->
    (forall s, MTraces VE M σ0 s -> RTraces VF v0 s \/ Licensed VF v0 s) /\
    (forall s, MErr VE M σ0 s -> Licensed VF v0 s).
  Proof.
    split.
    - intros HC. split.
      + intros s Hs. apply rtraces_closed_split. apply HC. exact (mtraces_in_mtracesE VE M σ0 s Hs).
      + intros s (evs & c & k & op & Hex & <- & Herr).
        apply (proj1 (rtraces_closed_err VF v0 _ k op)). apply HC.
        exists evs, c. split; [exact Hex | right; exists k, op; auto].
    - intros [H1 H2] s (evs & c & Hex & [-> | (k & op & Herr & ->)]).
      + destruct (H1 _ (ex_intro _ evs (ex_intro _ c (conj Hex eq_refl)))) as [H | H].
        * exact (rtraces_closed_of_rtraces VF v0 _ H).
        * exact (rtraces_closed_of_licensed VF v0 _ H).
      + apply (proj2 (rtraces_closed_err VF v0 _ k op)). apply H2.
        exists evs, c, k, op. auto.
  Qed.

  (** A closed error trace closes every continuation of the trace before
      its marker. *)
  Theorem rtraces_closed_absorb {F : RelaxedSig.t} (VF : LTS F) (v : State VF) q k op tl :
    RTracesClosed VF v (q ++ [TErr k op]) -> RTracesClosed VF v (q ++ tl).
  Proof.
    intros [H | (p & k' & op' & tl1 & H & Heq)].
    - right. exists q, k, op, tl. auto.
    - destruct (mtracesE_err_shape VF idF v p k' op' H) as [s Hs].
      destruct tl1 as [| x tl1].
      + exfalso. rewrite app_nil_r in Heq. rewrite <- Heq in Hs.
        exact (map_TEv_ne_err s q k op (eq_sym Hs)).
      + destruct (app_snoc_prefix p (x :: tl1) q (TErr k op) ltac:(discriminate) (eq_sym Heq)) as [r ->].
        right. exists p, k', op', (r ++ tl). split; [exact H | now rewrite app_assoc].
  Qed.

  (** An error trace of the copy-cat is licensed. *)
  Lemma licensed_of_merr {F : RelaxedSig.t} (VF : LTS F) (v0 : State VF) s :
    MErr VF idF v0 s -> Licensed VF v0 s.
  Proof.
    intros (evs & c & k & op & Hex & Hov & Herr). exists (map TEv s), k, op, [].
    rewrite app_nil_r. split; [| reflexivity].
    exists evs, c. split; [exact Hex |]. right. exists k, op. subst s. auto.
  Qed.

  (** A licensed trace extends an error trace of the copy-cat. *)
  Lemma licensed_prefix {F : RelaxedSig.t} (VF : LTS F) (v0 : State VF) s :
    Licensed VF v0 s -> exists s1 s2, s = s1 ++ s2 /\ MErr VF idF v0 s1.
  Proof.
    intros (p & k & op & tl & HE & Heq).
    destruct (mtracesE_err_shape VF idF v0 p k op HE) as (s1 & ->).
    destruct HE as (evs & c & Hex & [Habs | (k' & op' & Hme & Heq')]).
    { exfalso. exact (map_TEv_ne_err _ _ _ _ (eq_sym Habs)). }
    apply app_inj_tail in Heq' as [Heq' _]. apply map_TEv_inj in Heq'.
    apply map_eq_app in Heq as (l1 & l2 & -> & H1 & _). apply map_TEv_inj in H1. subst l1.
    exists s1, l2. split; [reflexivity |]. exists evs, c, k', op'. auto.
  Qed.

  Corollary licensed_iff_merr_prefix {F : RelaxedSig.t} (VF : LTS F) (v0 : State VF) s :
    Licensed VF v0 s <-> exists s1 s2, s = s1 ++ s2 /\ MErr VF idF v0 s1.
  Proof.
    split; [exact (licensed_prefix VF v0 s) |].
    intros (s1 & s2 & -> & Hm). exact (licensed_app VF v0 s1 s2 (licensed_of_merr VF v0 s1 Hm)).
  Qed.

  (** The copy-cat over [VF] meets the error-aware criterion against
      [VF]. *)
  Theorem rcomplin_err_refl {F : RelaxedSig.t} (VF : LTS F) (v0 : State VF) : RCompLinErr idF VF v0 VF v0.
  Proof.
    apply rcomplin_err_iff. split; [intros s Hs; left; exact Hs |].
    exact (licensed_of_merr VF v0).
  Qed.

  (** ** Part 2: module errors and invocation errors *)

  (** No module error is enabled at [c]. *)
  Definition NoModErr {E F : RelaxedSig.t} (VE : LTS E) (c : @TaggedModuleConfig E F VE) : Prop :=
    forall (k : CallKey F) (op : Sig.op (RelaxedSig.effect F)), ~ module_error_tagged VE k op c.

  Lemma nomoderr_noerr {E F : RelaxedSig.t} (VE : LTS E) (c : @TaggedModuleConfig E F VE) :
    (forall ev q, ~ Error VE ev q) -> NoModErr VE c.
  Proof. intros Hne k op. exact (module_error_tagged_noerr VE k op c Hne). Qed.

  (** Every [Error] of [V] is at an invocation event. *)
  Definition InvOnlyErr {F : RelaxedSig.t} (V : LTS F) : Prop :=
    forall ev q, Error V ev q -> is_invocation ev.

  Lemma invonlyerr_noerr {F : RelaxedSig.t} (V : LTS F) : (forall ev q, ~ Error V ev q) -> InvOnlyErr V.
  Proof. intros Hne ev q Herr. destruct (Hne ev q Herr). Qed.

  Lemma invonlyerr_eie {F : RelaxedSig.t} {St : Type}
      (δ : St -> forall o : Sig.op (RelaxedSig.effect F), Sig.ar o -> St -> Prop)
      (bad : St * list (RelaxedTraceLin.Op F) -> tid -> Sig.op (RelaxedSig.effect F) -> Prop) :
    InvOnlyErr (EIe δ bad).
  Proof.
    intros [t [h o | h o r]] q Herr; cbn in Herr |- *; [exact Logic.I | destruct Herr].
  Qed.

  (** Over an underlay whose errors occur at invocations, a module error
      is raised by an underlay invocation on the dependency frontier. *)
  Lemma module_error_invocation {E F : RelaxedSig.t} (VE : LTS E) (k : CallKey F) op c :
    InvOnlyErr VE -> module_error_tagged VE k op c ->
    exists cand queue', select_frontier_tagged cand (tm_queue c) queue' /\ ts_owner cand = k /\
      is_invocation (untag (ts_event cand)) /\ Error VE (untag (ts_event cand)) (tm_lts_state c).
  Proof.
    intros Hio Herr. destruct Herr as [cand op ret q pool queue queue' used Hsel Hact Herr].
    exists cand, queue'. cbn. split; [exact Hsel |]. split; [reflexivity |].
    split; [exact (Hio _ _ Herr) | exact Herr].
  Qed.

  (** ** Part 3: reifying an abstract error *)

  (** *** The flagged LTS *)

  Section Flag.
    Context {F : RelaxedSig.t} (VF : LTS F).

    (** A step of [VF] with the flag [false], or an [Error] of [VF] that
        sets the flag. *)
    Definition fx_step (e : ThreadEvent F) (x y : State VF * bool) : Prop :=
      (snd x = false /\ snd y = false /\ Step VF e (fst x) (fst y)) \/
      (snd x = false /\ y = (fst x, true) /\ Error VF e (fst x)).

    Definition VFx : LTS F :=
      {| State := (State VF * bool)%type; Step := fx_step; Error := fun _ _ => False |}.

    Lemma path_lift q u q' : vf_path VF q u q' -> vf_path VFx (q, false) u (q', false).
    Proof.
      induction 1 as [q | q e q1 u q' Hs Hp IH]; [constructor |].
      refine (vf_cons VFx (q, false) e (q1, false) u (q', false) _ IH).
      left. split; [reflexivity | split; [reflexivity | exact Hs]].
    Qed.

    Lemma path_proj x u y : vf_path VFx x u y -> snd y = false -> vf_path VF (fst x) u (fst y) /\ snd x = false.
    Proof.
      induction 1 as [x | x e x1 u y Hs Hp IH]; intros Hy.
      - split; [constructor | exact Hy].
      - destruct (IH Hy) as [Hp' Hx1]. destruct Hs as [(Hx & _ & Hs) | (Hx & Heq & _)].
        + split; [econstructor; [exact Hs | exact Hp'] | exact Hx].
        + subst x1. cbn in Hx1. discriminate Hx1.
    Qed.

    Lemma rinv_lift v0 run calls v pool :
      RInv VF v0 run calls v pool -> RInv VFx (v0, false) run calls (v, false) pool.
    Proof. intros HI. destruct HI. constructor; auto. apply path_lift. assumption. Qed.

    Lemma liu_of_enabled t h op (pool : LinPool F) :
      lin_invocation_enabled t h op pool -> exists pool', lin_invoke_update t h op pool pool'.
    Proof.
      induction 1 as [older Hready | entry pool Hneq Hen IH].
      - eexists. apply lin_invoke_update_here. exact Hready.
      - destruct IH as (pool' & H). exists (entry :: pool'). apply lin_invoke_update_next; assumption.
    Qed.

    Lemma lu_of_lookup k b a (pool : LinPool F) :
      lin_pool_well_formed pool -> lin_lookup k b pool -> exists pool', lin_update k b a pool pool'.
    Proof.
      induction pool as [| e pool IH]; intros Hwf Hl; [destruct Hl |].
      unfold lin_pool_well_formed, lin_domain in Hwf. cbn in Hwf. apply NoDup_cons_iff in Hwf as [Hnin Hwf].
      destruct Hl as [He | Hl].
      - subst e. eexists. apply lin_update_here.
      - destruct (IH Hwf Hl) as (pool' & Hu). exists (e :: pool'). apply lin_update_next; [| exact Hu].
        intros Hk. apply Hnin. rewrite Hk. apply in_map_iff. exists (make_lin_entry k b).
        split; [apply lin_key_make_lin_entry | exact Hl].
    Qed.

    (** The final error step of a possibility, an erring abstract
        invocation or response, is one abstract step of [VFx] that sets
        the flag. *)
    Lemma err_step_prun v pool owner :
      poss_step_at VF owner (PossOk v pool) PossError -> lin_pool_well_formed pool ->
      exists st pool', conc [st] = [] /\
        prun VFx (@PossOk F VFx (v, false) pool) [st] (@PossOk F VFx (v, true) pool').
    Proof.
      intros Hs Hwf. inversion Hs as [| | t h op state pool0 Hlin Herr | t h op ret state pool0 Hlin Herr]; subst.
      - destruct (liu_of_enabled _ _ _ _ Hlin) as (pool' & Hu).
        exists (AInv (t, h) op), pool'. split; [reflexivity |].
        eapply prun_inv; [exact Hu | | constructor].
        right. split; [reflexivity | split; [reflexivity | exact Herr]].
      - destruct (lu_of_lookup (t, h) (ls_lini op) (ls_linr op ret) pool Hwf Hlin) as (pool' & Hu).
        exists (ARet (t, h) op ret), pool'. split; [reflexivity |].
        eapply prun_ret; [exact Hu | | constructor].
        right. split; [reflexivity | split; [reflexivity | exact Herr]].
    Qed.
  End Flag.

  (** *** Transport keeping the whole configuration *)

  Lemma exec_transport_full {E F : RelaxedSig.t} (M : RelaxedModuleImpl E F) (U V : LTS E) c evs c' :
    module_execution_tagged U M c evs c' ->
    forall q q', vf_path V q (ViewLHL.underlay_events evs) q' ->
    module_execution_tagged V M (Build_TaggedModuleConfig q (tm_calls c) (tm_queue c) (tm_used_underlay c)) evs
      (Build_TaggedModuleConfig q' (tm_calls c') (tm_queue c') (tm_used_underlay c')).
  Proof.
    induction 1 as [c | c1 c2 c3 ev trace Hstep Hexec IH]; intros q q' Hp.
    - cbn in Hp. inversion Hp; subst. constructor.
    - revert IH Hp. destruct Hstep as [t h op qq pool queue used tr ret Hfresh Hmeth Hft
                                     | cand qq qq' pool queue queue' used Hsel Hlts
                                     | t h op ret qq pool pool' queue used Hfin Hdone];
        intros IH Hp; simpl in Hp |- *.
      + econstructor; [eapply tagged_invoke; eauto | exact (IH q q' Hp)].
      + destruct (ViewLHL.vf_path_cons_inv V _ _ _ _ Hp) as (q1 & Hs & Hp').
        econstructor; [eapply tagged_underlay; [exact Hsel | exact Hs] | exact (IH q1 q' Hp')].
      + econstructor; [eapply tagged_return; eauto | exact (IH q q' Hp)].
  Qed.

  (** *** Replaying a prefix of a run *)

  Section Upto.
    Context {F : RelaxedSig.t} (V : LTS F) (v0 : State V).
    Abbreviation inv L := (RelaxedTraceLin.inv_at (@PrefixView.sel F) L).
    Abbreviation res L := (RelaxedTraceLin.res_at (@PrefixView.sel F) L).
    Context (R : list (PStep F)) (vfin : State V).
    Context (HP : vf_path V v0 (abs R) vfin).
    Context (HV : RelaxedGSim.TValid (RelaxedSig.semi_independent F) R).
    Context (Hwf : PrefixView.wf (conc R)).
    Context (Hauinv : forall a a' k m m', inv (abs R) a k m -> inv (abs R) a' k m' -> a = a').
    Context (Hau : RelaxedGSim.AUniq R).
    Context (Hval : forall i k m, inv (conc R) i k m ->
               exists ret : Sig.ar m, forall b r, res (abs R) b k m r ->
                 Build_ThreadEvent (fst k) (@ResEv F (snd k) m r) = Build_ThreadEvent (fst k) (@ResEv F (snd k) m ret)).

    Lemma reify_upto : forall R2 R1 R3 evs cf, R = R1 ++ R2 ++ R3 ->
      module_execution_tagged V idF (initial_tagged_module V v0) evs cf ->
      overlay_events evs = conc R1 -> CInv V R vfin R1 (R2 ++ R3) cf ->
      exists evs' cf', module_execution_tagged V idF (initial_tagged_module V v0) evs' cf' /\
        overlay_events evs' = conc (R1 ++ R2) /\ CInv V R vfin (R1 ++ R2) R3 cf'.
    Proof.
      induction R2 as [| st R2 IH]; intros R1 R3 evs cf HR Hex Hov HI.
      - exists evs, cf. rewrite app_nil_r. auto.
      - destruct (reify_step V v0 R vfin HP HV Hwf Hauinv Hau Hval R1 st (R2 ++ R3) cf HR HI)
          as (ev & cf' & Hst & Hev & HI').
        destruct (IH (R1 ++ [st]) R3 (evs ++ [ev]) cf') as (evs' & cf'' & Hex' & Hov' & HI'').
        + rewrite HR, <- app_assoc. reflexivity.
        + exact (exec_snoc V idF _ _ _ _ _ Hex Hst).
        + rewrite overlay_events_app, conc_app, Hov, Hev. reflexivity.
        + exact HI'.
        + exists evs', cf''. rewrite <- app_assoc in Hov', HI''. auto.
    Qed.
  End Upto.

  (** *** The reify extension *)

  (** A run whose possibility can reach [PossError] gives an error trace
      of the copy-cat at the run's concrete trace. *)
  Theorem rinv_reify_merr {F : RelaxedSig.t} (VF : LTS F) (v0 : State VF) run calls v pool :
    RInv VF v0 run calls v pool -> poss_steps VF (PossOk v pool) PossError -> MErr VF idF v0 (conc run).
  Proof.
    intros HI Hps.
    apply clos_rt_rtn1 in Hps.
    inversion Hps as [| y z Hy Hrest]; subst.
    apply clos_rtn1_rt in Hrest.
    destruct Hy as (owner & Hy).
    assert (Hyok : exists v1 pool1, y = PossOk v1 pool1) by (destruct Hy; eauto).
    destruct Hyok as (v1 & pool1 & ->).
    destruct (poss_steps_prun VF _ _ Hrest ltac:(discriminate)) as (evs & Hpr).
    destruct (rinv_prun VF v0 _ _ _ _ _ _ HI Hpr) as (v1' & pool1' & Heq & HI1 & Hcevs).
    injection Heq as <- <-.
    pose proof (rinv_lift VF _ _ _ _ _ HI1) as HIx.
    destruct (err_step_prun VF v1 pool1 owner Hy (ri_pwf _ _ _ _ _ _ HI1)) as (st & pool2 & Hcst & Hpst).
    destruct (rinv_prun (VFx VF) _ _ _ _ _ _ _ HIx Hpst) as (vx & poolx & Heqx & HI2 & _).
    injection Heqx as <- <-.
    set (R := (run ++ evs) ++ [st]) in HI2.
    pose proof (ri_path _ _ _ _ _ _ HI2) as HP.
    pose proof (ri_valid _ _ _ _ _ _ HI2) as HV.
    pose proof (ri_lwf _ _ _ _ _ _ HI2) as Hwf.
    pose proof (ri_auinv _ _ _ _ _ _ HI2) as Hauinv.
    pose proof (ri_aures _ _ _ _ _ _ HI2) as Hau.
    pose proof (rinv_val _ _ _ _ _ _ HI2) as Hval.
    destruct (reify_upto (VFx VF) (v0, false) R (v1, true) HP HV Hwf Hauinv Hau Hval (run ++ evs) [] [st]
                [] (initial_tagged_module (VFx VF) (v0, false)) eq_refl
                (tagged_module_execution_refl _ _ _) eq_refl
                (cinv_init (VFx VF) (v0, false) R (v1, true) HP))
      as (evs1 & cf & Hex1 & Hov1 & HIcf).
    cbn [app] in Hov1, HIcf.
    destruct (reify_step (VFx VF) (v0, false) R (v1, true) HP HV Hwf Hauinv Hau Hval (run ++ evs) st [] cf
                eq_refl HIcf) as (ev & cf' & Hst & Hev & HI').
    pose proof (ci_path _ _ _ _ _ _ HI') as Hpath'. cbn in Hpath'.
    assert (Hend : tm_lts_state cf' = (v1, true)) by (inversion Hpath'; subst; reflexivity). clear Hpath'.
    rewrite Hcst in Hev.
    pose proof (RelaxedHoareGSim.owners_active_reachable (VFx VF) idF (v0, false) evs1 cf Hex1) as [_ Hown].
    pose proof (ViewLHL.exec_underlay_path idF (VFx VF) _ _ _ Hex1) as Hu.
    inversion Hst as [t h op q cpool Q used tr ret Hcf Hprod Hft Hev0 Hc Hc'
                     | cand q q' cpool Q Q' used Hsel Hlts Hev0 Hc Hc'
                     | t h op ret q cpool cpool' Q used Hfin Hdone Hev0 Hc Hc']; subst ev cf cf'.
    - cbn in Hev; discriminate Hev.
    - cbn [tm_lts_state] in Hend. subst q'.
      destruct Hlts as [(_ & Hf & _) | (Hq & Hq' & Herr)]; [cbn in Hf; discriminate Hf |].
      destruct q as [q b]. cbn in Hq, Hq', Herr. subst b. injection Hq' as <-.
      cbn [tm_lts_state] in Hu.
      destruct (path_proj VF _ _ _ Hu eq_refl) as [Hu' _]. cbn in Hu'.
      pose proof (exec_transport_full idF (VFx VF) VF _ _ _ Hex1 v0 v1 Hu') as Hexv. cbn in Hexv.
      destruct (Hown cand (select_frontier_tagged_member _ _ _ Hsel)) as (e & He & Hke & Ha).
      destruct e as [te he [op ret |]]; [| destruct Ha].
      unfold call_key in Hke. cbn in Hke.
      exists evs1, (Build_TaggedModuleConfig v1 cpool Q used), (ts_owner cand), op.
      split; [exact Hexv |]. split.
      + rewrite Hov1, conc_app, Hcevs, app_nil_r. reflexivity.
      + apply (tagged_error VF cand op ret v1 cpool Q Q' used Hsel); [| exact Herr].
        rewrite <- Hke. exact He.
    - cbn in Hev; discriminate Hev.
  Qed.

  Corollary rinv_reify_err {F : RelaxedSig.t} (VF : LTS F) (v0 : State VF) run calls v pool :
    RInv VF v0 run calls v pool -> poss_steps VF (PossOk v pool) PossError -> Licensed VF v0 (conc run).
  Proof. intros HI Hps. exact (licensed_of_merr VF v0 _ (rinv_reify_merr VF v0 run calls v pool HI Hps)). Qed.

  (** ** Part 4: the simulation and its soundness *)

  Section GSimErr.
    Context {E F : RelaxedSig.t} (VE : LTS E) (VF : LTS F) (M : RelaxedModuleImpl E F).
    Abbreviation Cfg := (@TaggedModuleConfig E F VE).

    (** Either the possibility is [PossOk] and reaches [PossError] by
        abstract steps, or no module error is enabled and the three step
        clauses of [gsim_step] hold. *)
    Definition gsim_err_step (S : Cfg -> Poss VF -> Prop) (c : Cfg) (p : Poss VF) : Prop :=
      (is_ok p /\ poss_steps VF p PossError) \/
      (NoModErr VE c /\ gsim_step VE VF M S c p).

    Definition GSimRelErr (S : Cfg -> Poss VF -> Prop) : Prop :=
      forall c p, S c p -> gsim_err_step S c p.

    Lemma gsimerr_ok S c p : GSimRelErr S -> S c p -> is_ok p.
    Proof. intros HS Hc. destruct (HS c p Hc) as [[H _] | [_ [H _]]]; exact H. Qed.

    (** The error-free simulation embeds. *)
    Lemma gsim_gsimerr S : GSimRel VE VF M S -> (forall c p, S c p -> NoModErr VE c) -> GSimRelErr S.
    Proof. intros HS Hne c p Hc. right. split; [exact (Hne c p Hc) | exact (HS c p Hc)]. Qed.

    Corollary gsim_gsimerr_noerr S : (forall ev q, ~ Error VE ev q) -> GSimRel VE VF M S -> GSimRelErr S.
    Proof.
      intros Hne HS. apply gsim_gsimerr; [exact HS |]. intros c p _. exact (nomoderr_noerr VE c Hne).
    Qed.

    Context (v0 : State VF).

    Abbreviation iev k m := (Build_ThreadEvent (fst k) (@InvEv F (snd k) m)).
    Abbreviation rev_ k m r := (Build_ThreadEvent (fst k) (@ResEv F (snd k) m r)).

    Lemma rinv_step_err S c v pool run ev c' :
      GSimRelErr S -> S c (PossOk v pool) -> RInv VF v0 run (tm_calls c) v pool ->
      module_step_tagged VE M ev c c' ->
      Licensed VF v0 (conc run) \/
      exists ext v' pool', S c' (PossOk v' pool') /\ RInv VF v0 (run ++ ext) (tm_calls c') v' pool' /\
        conc ext = overlay_events [ev].
    Proof.
      intros HS Hc HI Hst.
      destruct (HS _ _ Hc) as [[_ Herr] | [_ (_ & Hinv & Hund & Hret)]].
      { left. exact (rinv_reify_err VF v0 _ _ _ _ HI Herr). }
      right.
      pose proof Hst as Hst0. revert Hc HI Hinv Hund Hret Hst0.
      destruct Hst as [t h op q calls queue used trace ret Hfresh Hmeth Hft
                      | cand q q' calls queue queue' used Hsel Hlts
                      | t h op ret q calls calls' queue used Hfin Hdone];
        intros Hc HI Hinv Hund Hret Hst0; simpl in HI.
      - destruct (Hinv _ _ _ _ Hst0) as (p' & Hpi & HS').
        destruct (poss_invoke_ok_inv VF _ _ _ _ _ _ Hpi) as (Hlf & ->).
        exists [CEv (iev (t, h) op)], v, (make_lin_entry (t, h) (ls_inv op) :: pool).
        split; [exact HS' |]. split; [exact (rinv_cinv VF v0 _ _ _ _ _ _ _ ret HI Hfresh Hlf) |]. reflexivity.
      - destruct (Hund _ _ Hst0) as (p' & Hps & HS').
        destruct (gsimerr_ok _ _ _ HS HS') as (v' & pool' & ->).
        destruct (poss_steps_prun VF _ _ Hps ltac:(discriminate)) as (evs & Hpr).
        destruct (rinv_prun VF v0 _ _ _ _ _ _ HI Hpr) as (v'' & pool'' & Heq & HI' & Hc').
        injection Heq as <- <-.
        exists evs, v', pool'. split; [exact HS' |]. split; [exact HI' |]. exact Hc'.
      - destruct (Hret _ _ _ _ _ Hst0) as (p' & p'' & Hps & Hpr & HS').
        destruct (poss_return_inv VF _ _ _ _ _ _ Hpr) as (v1 & pool1 & pool2 & -> & -> & Hrem).
        destruct (poss_steps_prun VF _ _ Hps ltac:(discriminate)) as (evs & Hpn).
        destruct (rinv_prun VF v0 _ _ _ _ _ _ HI Hpn) as (v'' & pool'' & Heq & HI' & Hc').
        injection Heq as <- <-.
        exists (evs ++ [CEv (rev_ (t, h) op ret)]), v1, pool2.
        split; [exact HS' |]. split.
        + rewrite app_assoc. exact (rinv_cret VF v0 _ _ _ _ _ _ _ _ _ _ HI' Hfin Hrem).
        + rewrite conc_app, Hc'. reflexivity.
    Qed.

    Lemma rinv_exec_err S c evs c' :
      GSimRelErr S -> module_execution_tagged VE M c evs c' ->
      forall run v pool, S c (PossOk v pool) -> RInv VF v0 run (tm_calls c) v pool ->
      Licensed VF v0 (conc run ++ overlay_events evs) \/
      exists ext v' pool', S c' (PossOk v' pool') /\ RInv VF v0 (run ++ ext) (tm_calls c') v' pool' /\
        conc ext = overlay_events evs.
    Proof.
      intros HS Hex. induction Hex as [c | c1 c2 c3 ev trace Hstep Hexec IH]; intros run v pool Hc HI.
      - right. exists [], v, pool. rewrite app_nil_r. split; [exact Hc | split; [exact HI | reflexivity]].
      - destruct (rinv_step_err _ _ _ _ _ _ _ HS Hc HI Hstep) as [Hl | (e1 & v1 & pool1 & Hc1 & HI1 & He1)].
        + left. exact (licensed_app VF v0 _ _ Hl).
        + destruct (IH _ _ _ Hc1 HI1) as [Hl | (e2 & v2 & pool2 & Hc2 & HI2 & He2)].
          * left. rewrite conc_app, He1, <- app_assoc in Hl.
            rewrite (overlay_events_cons ev trace). exact Hl.
          * right. exists (e1 ++ e2), v2, pool2. rewrite app_assoc. split; [exact Hc2 |]. split; [exact HI2 |].
            rewrite conc_app, He1, He2, (overlay_events_cons ev trace). reflexivity.
    Qed.
  End GSimErr.

  (** Soundness: an error-aware global simulation relating the initial
      configuration to [PossOk v0 []] gives [RCompLinErr], for every
      execution. *)
  Theorem gsim_err_complin {E F : RelaxedSig.t} (VE : LTS E) (VF : LTS F) (M : RelaxedModuleImpl E F)
      (S : TaggedModuleConfig VE -> Poss VF -> Prop) (σ0 : State VE) (v0 : State VF) :
    GSimRelErr VE VF M S -> S (initial_tagged_module VE σ0) (PossOk v0 []) ->
    RCompLinErr M VE σ0 VF v0.
  Proof.
    intros HS H0. apply rcomplin_err_iff. split.
    - intros s (evs & c & Hex & <-).
      destruct (rinv_exec_err VE VF M v0 S _ _ _ HS Hex [] v0 [] H0 (RInv_init VF v0))
        as [Hl | (run & v & pool & _ & HI & Hc)]; [right; exact Hl |].
      left. cbn [app] in HI.
      destruct (rinv_reify VF v0 run _ _ _ HI) as (evs' & cf & Hex' & Hov).
      exists evs', cf. split; [exact Hex' |]. rewrite Hov. exact Hc.
    - intros s (evs & c & k & op & Hex & <- & Herr).
      destruct (rinv_exec_err VE VF M v0 S _ _ _ HS Hex [] v0 [] H0 (RInv_init VF v0))
        as [Hl | (run & v & pool & Hc & HI & Hcv)]; [exact Hl |].
      cbn [app] in HI. rewrite <- Hcv.
      destruct (HS _ _ Hc) as [[_ Hpe] | [Hne _]].
      + exact (rinv_reify_err VF v0 _ _ _ _ HI Hpe).
      + exfalso. exact (Hne k op Herr).
  Qed.

  (** Over an underlay without [Error], the error-free simulation gives
      [RCompLinErr] through the embedding. *)
  Corollary gsim_complin_err_noerr {E F : RelaxedSig.t} (VE : LTS E) (VF : LTS F) (M : RelaxedModuleImpl E F)
      (S : TaggedModuleConfig VE -> Poss VF -> Prop) (σ0 : State VE) (v0 : State VF) :
    (forall ev q, ~ Error VE ev q) ->
    GSimRel VE VF M S -> S (initial_tagged_module VE σ0) (PossOk v0 []) ->
    RCompLinErr M VE σ0 VF v0.
  Proof.
    intros Hne HS H0. exact (gsim_err_complin VE VF M S σ0 v0 (gsim_gsimerr_noerr VE VF M S Hne HS) H0).
  Qed.
End RelaxedGSimErr.
