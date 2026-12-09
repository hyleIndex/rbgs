(** * RLHL soundness for [RCompLinErr]: the per-call error clause

    This file extends the soundness of RLHL
    ([RelaxedHoareGSim.rlhl_rsim]) from the error-free criterion to the
    error-aware copy-cat criterion [RelaxedHoareErrSpec.RCompLinErr],
    for every execution (complete or with pending calls), every
    underlay LTS [VE], every overlay LTS [VF] and every module [M].  The
    certificates are those of [RelaxedHoareBase.RLHL2Hyps] with one more
    clause per call, the error clause; the simulation is the
    error-aware global simulation [RelaxedGSimErr.GSimRelErr].

    ** Results

    - Part 1.  [CallTripleE I R G k op ret A]: a certificate
      [RelaxedHoareBase.CallTriple] together with the error clause
      [cte_noerr].  The clause has the premises of [ct_emit] (the event
      [m] is on the local frontier of the remaining trace [pre ++ m ::
      post], the proof state [(σ, p, γ)] satisfies [A (pre ++ m ::
      post)] and [I], and the ghost takes [ghost_emit k (untag m) γ γ'])
      with the step of [VE] replaced by [Error VE (untag m) σ]; its
      conclusion is [poss_steps VF p PossError].  [MethodSemE]:
      [RelaxedHoareBase.MethodSem] with [CallTripleE];
      [methodsemE_sem] forgets the clause.  [CallSafeE]: the coinductive
      call safety [RelaxedHoareBase.CallSafe] with the error clause
      [Herr] at every reachable remaining trace; [tripleE_callsafeE],
      [callsafeE_callsafe], [methodsemE_safe] and [callsafeE_inv].
    - Part 2.  [RLHL2HypsE I R G M σ0 v0]: [RLHL2Hyps I R G M σ0 v0]
      and [MethodSemE] for every thread and operation.
      [rlhl2hypsE_intro] builds it from [MethodSemE] and the fields of
      [RLHL2Hyps] other than [h_sem].
    - Part 3.  [RSimE I R G]: [RelaxedHoareGSim.RSim] with [CallSafeE]
      in the call states.  [rsimE_error]: at a pair of [RSimE], a module
      error ([RelaxedHoareErrSpec.module_error_tagged]) gives
      [poss_steps VF p PossError].  [rsimE_gsim]: [RSimE I R G] is a
      [GSimRel]; [rsimE_init]: it relates the initial pair.
    - Part 4.  [rlhlE_gsimerr]: [RLHL2HypsE I R G M σ0 v0] gives
      [GSimRelErr VE VF M (RSimE I R G)] and [RSimE I R G
      (initial_tagged_module VE σ0) (PossOk v0 [])].
      [rlhlE_complinerr]: [RLHL2HypsE I R G M σ0 v0] gives [RCompLinErr
      M VE σ0 VF v0], through [RelaxedGSimErr.gsim_err_complin].
      [rlhl2hypsE_noerr]: over an underlay without [Error],
      [RLHL2Hyps] gives [RLHL2HypsE].
    - Part 5.  [RLHLErrObl I]: a state-level condition on the
      invariant, one field [he_noerr]: in every proof state [(σ, p, γ)]
      satisfying [I], a ghost entry [e] of [γ = g1 ++ e :: g2] that no
      older entry of [g1] blocks ([RelaxedHoareBase.inv_blocks]) and
      whose event is an [Error] of [VE] at [σ] forces [poss_steps VF p
      PossError].  For an underlay whose errors occur at invocations
      ([RelaxedGSimErr.InvOnlyErr VE], as for every
      [RelaxedHoareErrSpec.EIe δ bad] by [RelaxedGSimErr.invonlyerr_eie]):
      [errobl_tripleE] and [errobl_rlhl2e] derive the error clause of
      every certificate from [RLHLErrObl I], so [RLHL2Hyps] and
      [RLHLErrObl I] give [RLHL2HypsE]; [rlhl_gsimerr]: the relation
      [RelaxedHoareGSim.RSim I R G] of the error-free proof is a
      [GSimRelErr] relating the initial pair; [rlhl_complinerr] gives
      [RCompLinErr].  [rlhlerrobl_noerr] and [rlhl_complinerr_noerr]:
      over an underlay without [Error], every [I] satisfies
      [RLHLErrObl I], and [RLHL2Hyps] gives [RCompLinErr].

    ** The two forms of the error obligation

    The ghost of a proof state holds the pending invocations of the
    scheduled method traces without their dependency tags, and
    [he_noerr] covers every ghost invocation that no older ghost
    invocation blocks.  The error clause [cte_noerr] is stated for the
    local-frontier events of a call's remaining trace, where an
    invocation whose tag depends on a pending response is not on the
    frontier.  [RelaxedErrInstances.mtk_percall_not_statelevel] gives a
    module over an [EIe] underlay that meets [RLHL2HypsE] and
    [RCompLinErr], while the invariant of every [RLHL2Hyps] proof of it
    violates [RLHLErrObl].

    ** Proof of [rlhlE_gsimerr]

    [rsimE_gsim] follows [RelaxedHoareGSim.rsim_gsim] with [CallSafeE]
    in place of [CallSafe].  At a pair [RSimE I R G c p], the proof
    splits on [poss_steps VF p PossError] ([Classical_Prop.classic]).
    If it holds, [p] is [PossOk] (the first clause of [gsim_step]) and
    the first disjunct of [RelaxedGSimErr.gsim_err_step] holds.
    Otherwise the second disjunct holds: no module error is enabled at
    [c], by [rsimE_error].  A module error selects a frontier candidate
    of an active call [k] whose event is an [Error] of [VE] at
    [tm_lts_state c]; [RelaxedHoareBase.select_project] places the
    candidate on the local frontier of [k]'s remaining trace,
    [RelaxedHoareBase.ghost_of_select] gives the ghost transition, and
    the clause [Herr] of [k]'s [CallSafeE] gives [poss_steps VF p
    PossError].

    ** Assumptions

    [Print Assumptions]: [rsimE_error], [rsimE_gsim],
    [rlhl2hypsE_intro], [rlhl2hypsE_noerr], [errobl_rlhl2e],
    [tripleE_callsafeE] and [callsafeE_callsafe] are closed under the
    global context.
    [rlhlE_gsimerr], [rlhlE_complinerr], [rlhl_gsimerr],
    [rlhl_complinerr] and [rlhl_complinerr_noerr] use
    [Classical_Prop.classic] (the case split on [poss_steps VF p
    PossError], and [RelaxedGSimErr.gsim_err_complin]). *)

Require Import Stdlib.Lists.List.
Require Import Stdlib.Relations.Relation_Operators.
Require Import Stdlib.Logic.Classical_Prop.

Require Import models.EffectSignatures.
Require Import models.RelaxedSignature.
Require Import models.LinCCAL.
Require Import models.simlin.RelaxedLTS.
Require Import models.simlin.RelaxedLang.
Require Import models.simlin.RelaxedSemantics.
Require Import models.simlin.RelaxedPossibility.
Require Import models.simlin.RelaxedModuleSemantics.
Require Import models.simlin.RelaxedGSim.
Require Import models.simlin.RelaxedHoareBase.
Require Import models.simlin.RelaxedHoareGSim.
Require Import models.simlin.RelaxedGSimSet.
Require Import models.simlin.RelaxedHoareErrSpec.
Require Import models.simlin.RelaxedGSimErr.

Import ListNotations.

Module RelaxedHoareErr.
  Import LinCCALBase.
  Import RelaxedSig.
  Import RelaxedLTSSpec.
  Import RelaxedLang.
  Import RelaxedSemantics.
  Import RelaxedPossibility.
  Import RelaxedModuleSemantics.
  Import RelaxedGSim.
  Import RelaxedHoareBase.
  Import RelaxedGSimSet.
  Import RelaxedHoareErrSpec.
  Import RelaxedGSimErr.

  (** ** Part 1: the per-call triple with the error clause *)

  Section TripleE.
    Context {E F : RelaxedSig.t} {VE : LTS E} {VF : LTS F}.
    Context (I : Assn VE VF) (R G : CallKey F -> PRel VE VF).

    (** [CallTriple] and the error clause [cte_noerr]: an event [m] on
        the call's local frontier, with a ghost transition, that is an
        [Error] of [VE] in the current memory forces the possibility to
        reach [PossError].  The premises of [cte_noerr] are those of
        [ct_emit], with the underlay error in place of the underlay
        step. *)
    Record CallTripleE (k : CallKey F) (op : Sig.op (RelaxedSig.effect F))
        (ret : Sig.ar op) (A : list (TaggedEvent E) -> Assn VE VF) : Prop := {
      cte_triple : CallTriple I R G k op ret A;
      cte_noerr : forall pre m post, local_frontier pre m ->
        forall σ p γ γ', ghost_emit k (untag m) γ γ' ->
        A (pre ++ m :: post) (σ, p, γ) -> I (σ, p, γ) ->
        Error VE (untag m) σ -> poss_steps VF p PossError
    }.

    Context (M : RelaxedModuleImpl E F).

    (** [MethodSem] with [CallTripleE] in place of [CallTriple]. *)
    Definition MethodSemE (t : tid) (op : Sig.op (RelaxedSig.effect F)) : Prop :=
      forall (h : RelaxedSig.handle F) tr ret,
        program_produces_tagged t (M op t) tr ret ->
        exists A, CallTripleE (t, h) op ret A /\
          (forall σ p γ p', I (σ, p, γ) -> poss_invoke VF t h op p p' ->
             I (σ, p', γ ++ ghost_new (t, h) tr) /\ A tr (σ, p', γ ++ ghost_new (t, h) tr)).

    Lemma methodsemE_sem t op : MethodSemE t op -> MethodSem I R G M t op.
    Proof.
      intros Hs h tr ret Hp. destruct (Hs h tr ret Hp) as (A & [Htr _] & Hinit).
      exists A. split; [exact Htr | exact Hinit].
    Qed.

    (** [CallSafe] with the error clause [Herr]. *)
    CoInductive CallSafeE (k : CallKey F) (op : Sig.op (RelaxedSig.effect F))
        (ret : Sig.ar op) : list (TaggedEvent E) -> PState VE VF -> Prop :=
    | cse_intro l s
        (Hinv : I s)
        (Hemit : forall pre m post, l = pre ++ m :: post -> local_frontier pre m ->
           forall γ' σ', ghost_emit k (untag m) (ps_ghost s) γ' ->
             Step VE (untag m) (ps_mem s) σ' ->
             exists p', poss_steps VF (ps_poss s) p' /\ I (σ', p', γ') /\
                        G k s (σ', p', γ') /\ CallSafeE k op ret (pre ++ post) (σ', p', γ'))
        (Hrely : forall s', R k s s' -> I s' -> CallSafeE k op ret l s')
        (Hret : l = [] -> NoOwn k (ps_ghost s) -> RetCond I G k op ret s)
        (Herr : forall pre m post, l = pre ++ m :: post -> local_frontier pre m ->
           forall γ', ghost_emit k (untag m) (ps_ghost s) γ' ->
             Error VE (untag m) (ps_mem s) -> poss_steps VF (ps_poss s) PossError) :
      CallSafeE k op ret l s.

    Lemma tripleE_callsafeE k op ret A :
      CallTripleE k op ret A -> forall l s, I s -> A l s -> CallSafeE k op ret l s.
    Proof.
      intros [[Hemit Hstab Hret] Hne]. cofix CIH. intros l s HI HA.
      constructor.
      - exact HI.
      - intros pre m post -> Hfr γ' σ' Hge Hstep. destruct s as [[σ p] γ].
        destruct (Hemit pre m post Hfr σ p γ γ' Hge HA HI σ' Hstep)
          as (p' & Hps & HA' & HI' & HG).
        exists p'. split; [exact Hps |]. split; [exact HI' |]. split; [exact HG |].
        apply CIH; assumption.
      - intros s' HR HI'. apply CIH; [exact HI' |]. eapply Hstab; eauto.
      - intros -> Hno. apply Hret; assumption.
      - intros pre m post -> Hfr γ' Hge Herr. destruct s as [[σ p] γ].
        exact (Hne pre m post Hfr σ p γ γ' Hge HA HI Herr).
    Qed.

    (** Forgetting the error clause gives [CallSafe]. *)
    Lemma callsafeE_callsafe k op ret : forall l s, CallSafeE k op ret l s -> CallSafe I R G k op ret l s.
    Proof.
      cofix CIH. intros l s Hcs. destruct Hcs as [l s HI Hemit Hrely Hret _].
      constructor.
      - exact HI.
      - intros pre m post Hl Hfr γ' σ' Hge Hstep.
        destruct (Hemit pre m post Hl Hfr γ' σ' Hge Hstep) as (p' & Hps & HI' & HG & Hcs').
        exists p'. split; [exact Hps |]. split; [exact HI' |]. split; [exact HG |].
        apply CIH. exact Hcs'.
      - intros s' HR HI'. apply CIH. exact (Hrely s' HR HI').
      - exact Hret.
    Qed.

    Definition MethodSafeE (t : tid) (op : Sig.op (RelaxedSig.effect F)) : Prop :=
      forall (h : RelaxedSig.handle F) tr ret,
        program_produces_tagged t (M op t) tr ret ->
        forall σ p γ p', I (σ, p, γ) -> poss_invoke VF t h op p p' ->
          I (σ, p', γ ++ ghost_new (t, h) tr) /\
          CallSafeE (t, h) op ret tr (σ, p', γ ++ ghost_new (t, h) tr).

    Corollary methodsemE_safe t op : MethodSemE t op -> MethodSafeE t op.
    Proof.
      intros Hsem h tr ret Hprod σ p γ p' HI Hinv.
      destruct (Hsem h tr ret Hprod) as (A & Htriple & Hinit).
      destruct (Hinit σ p γ p' HI Hinv) as [HI' HA].
      split; [exact HI' |]. eapply tripleE_callsafeE; eauto.
    Qed.

    Lemma callsafeE_inv k op ret l s :
      CallSafeE k op ret l s ->
      I s /\
      (forall pre m post, l = pre ++ m :: post -> local_frontier pre m ->
         forall γ' σ', ghost_emit k (untag m) (ps_ghost s) γ' -> Step VE (untag m) (ps_mem s) σ' ->
           exists p', poss_steps VF (ps_poss s) p' /\ I (σ', p', γ') /\
                      G k s (σ', p', γ') /\ CallSafeE k op ret (pre ++ post) (σ', p', γ')) /\
      (forall s', R k s s' -> I s' -> CallSafeE k op ret l s') /\
      (l = [] -> NoOwn k (ps_ghost s) -> RetCond I G k op ret s) /\
      (forall pre m post, l = pre ++ m :: post -> local_frontier pre m ->
         forall γ', ghost_emit k (untag m) (ps_ghost s) γ' ->
           Error VE (untag m) (ps_mem s) -> poss_steps VF (ps_poss s) PossError).
    Proof. intros Hcs. destruct Hcs as [l s HI Hemit Hrely Hret Herr]. auto. Qed.
  End TripleE.

  (** ** Part 2: the hypotheses with the error clause *)

  Section HypsE.
    Context {E F : RelaxedSig.t} {VE : LTS E} {VF : LTS F}.

    (** [RLHL2Hyps], and every method satisfies [MethodSemE].  The
        field [h_sem] of [hE_hyps] follows from [hE_sem]
        ([methodsemE_sem]). *)
    Record RLHL2HypsE (I : Assn VE VF) (R G : CallKey F -> PRel VE VF)
        (M : RelaxedModuleImpl E F) (σ0 : State VE) (v0 : State VF) : Prop := {
      hE_hyps : RLHL2Hyps I R G M σ0 v0;
      hE_sem : forall t op, MethodSemE I R G M t op
    }.

    (** [RLHL2HypsE] from [MethodSemE] and the fields of [RLHL2Hyps]
        other than [h_sem]; [h_sem] is [methodsemE_sem]. *)
    Lemma rlhl2hypsE_intro (I : Assn VE VF) (R G : CallKey F -> PRel VE VF)
        (M : RelaxedModuleImpl E F) (σ0 : State VE) (v0 : State VF) :
      (forall t op, MethodSemE I R G M t op) ->
      (forall k k' s s', k <> k' -> G k s s' -> R k' s s') ->
      (forall k k' op tr ret s p', k <> k' ->
         program_produces_tagged (fst k) (M op (fst k)) tr ret -> I s ->
         poss_invoke VF (fst k) (snd k) op (ps_poss s) p' ->
         R k' s (ps_mem s, p', ps_ghost s ++ ghost_new k tr)) ->
      (forall k k' op r s p2, k <> k' -> I s ->
         poss_return VF (fst k) (snd k) op r (ps_poss s) p2 -> NoOwn k (ps_ghost s) ->
         R k' s (ps_mem s, p2, ps_ghost s)) ->
      (forall s, I s -> exists v pool, ps_poss s = PossOk v pool /\ lin_pool_well_formed pool) ->
      I (σ0, PossOk v0 [], []) ->
      RLHL2HypsE I R G M σ0 v0.
    Proof.
      intros Hsem Hgr Hinv Hret Hok Hinit. split; [| exact Hsem].
      constructor; [| exact Hgr | exact Hinv | exact Hret | exact Hok | exact Hinit].
      intros t op. exact (methodsemE_sem I R G M t op (Hsem t op)).
    Qed.
  End HypsE.

  (** ** Part 3: the simulation relation [RSimE] *)

  Section BridgeE.
    Context {E F : RelaxedSig.t} {VE : LTS E} {VF : LTS F}.
    Context (I : Assn VE VF) (R G : CallKey F -> PRel VE VF).

    Local Abbreviation Cfg := (@TaggedModuleConfig E F VE).
    Local Abbreviation proj := (@RelaxedHoareGSim.proj E F VE VF).
    Local Abbreviation active_key := (@RelaxedHoareGSim.active_key F).

    (** [RelaxedHoareGSim.CallSt] with [CallSafeE]. *)
    Definition CallStE (k : CallKey F) (cell : CallCell F) (c : Cfg) (p : Poss VF) : Prop :=
      match cell with
      | ActiveCall op ret =>
          exists l, owner_subqueue k (tm_queue c) l /\
            Forall (fun m => te_tid E (untag m) = fst k) l /\
            CallSafeE I R G k op ret l (proj c p)
      | DeadCall => owner_done_tagged k (tm_queue c)
      end.

    (** [RelaxedHoareGSim.RSim] with [CallStE]. *)
    Record RSimE (c : Cfg) (p : Poss VF) : Prop := {
      rse_inv : I (proj c p);
      rse_owners : RelaxedHoareGSim.OwnersActive VE c;
      rse_dom : pool_dom_sub (active_key (tm_calls c)) p;
      rse_calls : forall e, In e (tm_calls c) -> CallStE (call_key e) (ce_cell F e) c p
    }.

    (** A module error at a configuration of [RSimE]: the possibility
        reaches [PossError].  The erring candidate is a local-frontier
        event of its owner ([select_project]) with the ghost transition
        [ghost_of_select]; the owner's [Herr] answers. *)
    Lemma rsimE_error c p k op :
      RSimE c p -> module_error_tagged VE k op c -> poss_steps VF p PossError.
    Proof.
      intros HS Herr. destruct Herr as [cand op' ret q pool queue queue' used Hsel Hact Herr].
      destruct HS as [HI Hoa Hdom Hcalls]. cbn [tm_calls tm_queue tm_lts_state] in *.
      destruct cand as [[t h] m]. cbn [ts_owner ts_event fst snd] in *.
      pose proof (Hcalls _ Hact) as Hst. cbn [CallStE call_key ce_tid ce_handle ce_cell] in Hst.
      destruct Hst as (l & Hosq & Htid & Hcs).
      destruct (select_project (t, h) queue l _ queue' Hosq Htid Hsel)
        as [(_ & pre & post & -> & Hfr & _) | (Hne & _)]; [| exfalso; exact (Hne eq_refl)].
      cbn [ts_event] in Hfr.
      destruct (callsafeE_inv I R G _ _ _ _ _ Hcs) as (_ & _ & _ & _ & Hne).
      pose proof (ghost_of_select _ _ _ Hsel) as Hge. cbn [ts_owner ts_event] in Hge.
      exact (Hne pre m post eq_refl Hfr (ghost_of queue') Hge Herr).
    Qed.

    Context (M : RelaxedModuleImpl E F) (σ0 : State VE) (v0 : State VF).
    Context (HH : RLHL2HypsE I R G M σ0 v0).

    Local Abbreviation HB := (hE_hyps I R G M σ0 v0 HH).

    Lemma callsafeE_refl_rely k op ret l k' s s' :
      k' <> k -> clos_refl _ (G k') s s' -> I s' ->
      CallSafeE I R G k op ret l s -> CallSafeE I R G k op ret l s'.
    Proof.
      intros Hne HG HI Hcs. destruct HG as [s'' HG |]; [| exact Hcs].
      destruct (callsafeE_inv I R G _ _ _ _ _ Hcs) as (_ & _ & Hrely & _).
      apply Hrely; [| exact HI]. exact (h_guar_rely _ _ _ _ _ _ HB k' k _ _ Hne HG).
    Qed.

    Lemma rsimE_invoke t h op q pool queue used trace ret p :
      RSimE (Build_TaggedModuleConfig q pool queue used) p ->
      call_fresh (t, h) pool ->
      program_produces_tagged t (M op t) trace ret ->
      RelaxedHoareGSim.OwnersActive VE
        (Build_TaggedModuleConfig (F := F) q (Build_CallEntry t h (ActiveCall op ret) :: pool)
           (queue ++ schedule_trace_tagged (t, h) trace) (used ++ invocation_keys (map untag trace))) ->
      exists p', poss_invoke VF t h op p p' /\
        RSimE (Build_TaggedModuleConfig q (Build_CallEntry t h (ActiveCall op ret) :: pool)
                 (queue ++ schedule_trace_tagged (t, h) trace) (used ++ invocation_keys (map untag trace))) p'.
    Proof.
      intros [HI [Hcwf Hown] Hdom Hcalls] Hfresh Hprod Hoa'.
      cbn [tm_calls tm_queue tm_lts_state] in *.
      destruct Hdom as (v & lpool & -> & Hd).
      assert (Hnact : ~ active_key pool (t, h))
        by (intros Ha; exact (Hfresh (RelaxedHoareGSim.active_key_in _ _ Ha))).
      assert (Hlf : lin_fresh (t, h) lpool).
      { apply (lin_fresh_of_dom (VF := VF) (active_key pool) (t, h) v lpool); [| exact Hnact].
        exists v, lpool. split; [reflexivity | exact Hd]. }
      destruct (poss_invoke_exists (VF := VF) t h op v lpool Hlf) as (p' & Hpi).
      destruct (methodsemE_safe I R G M t op (hE_sem _ _ _ _ _ _ HH t op) h trace ret Hprod
                  q (PossOk v lpool) (ghost_of queue) p' HI Hpi) as [HI' Hcs].
      assert (Hg : ghost_of (queue ++ schedule_trace_tagged (t, h) trace) = ghost_of queue ++ ghost_new (t, h) trace)
        by (rewrite ghost_of_app, ghost_of_schedule; reflexivity).
      assert (Hnown : forall x, In x queue -> ts_owner x <> (t, h))
        by (intros x Hx Heq; apply Hnact; rewrite <- Heq; exact (Hown x Hx)).
      exists p'. split; [exact Hpi |].
      constructor; cbn [tm_calls tm_queue tm_lts_state].
      - unfold RelaxedHoareGSim.proj. cbn [tm_lts_state tm_queue]. rewrite Hg. exact HI'.
      - exact Hoa'.
      - apply (RelaxedHoareGSim.pool_dom_mono (fun k => active_key pool k \/ k = (t, h))).
        + intros k [(e & He & Hk & Ha) | ->].
          * exists e. split; [right; exact He | auto].
          * exists (Build_CallEntry t h (ActiveCall op ret)). split; [left; reflexivity |].
            split; [reflexivity | exact Logic.I].
        + apply (pool_dom_invoke (VF := VF) (active_key pool) t h op (PossOk v lpool) p' Hpi).
          exists v, lpool. split; [reflexivity | exact Hd].
      - intros e [<- | He].
        + cbn [CallStE call_key ce_tid ce_handle ce_cell fst]. exists trace. split.
          * exact (osq_app _ _ _ _ _ (osq_none _ _ Hnown) (osq_schedule_own _ _)).
          * split; [exact (program_produces_tagged_trace_tid _ _ _ _ Hprod) |].
            unfold RelaxedHoareGSim.proj. cbn [tm_lts_state tm_queue]. rewrite Hg. exact Hcs.
        + assert (Hne : (t, h) <> call_key e)
            by (intros Heq; apply Hfresh; rewrite Heq; apply in_map; exact He).
          pose proof (Hcalls e He) as Hst. destruct e as [te he [op' ret' |]].
          * cbn [CallStE call_key ce_tid ce_handle ce_cell fst] in Hst, Hne |- *.
            destruct Hst as (l & Hosq & Htid & Hcs0). exists (l ++ []). split.
            -- exact (osq_app _ _ _ _ _ Hosq (osq_schedule_other _ _ _ Hne)).
            -- rewrite app_nil_r. split; [exact Htid |].
               destruct (callsafeE_inv I R G _ _ _ _ _ Hcs0) as (_ & _ & Hrely & _).
               unfold RelaxedHoareGSim.proj. cbn [tm_lts_state tm_queue]. rewrite Hg.
               apply Hrely; [| exact HI'].
               exact (h_invoke_rely _ _ _ _ _ _ HB (t, h) (te, he) op trace ret
                        (q, PossOk v lpool, ghost_of queue) p' Hne Hprod HI Hpi).
          * cbn [CallStE call_key ce_tid ce_handle ce_cell] in Hst, Hne |- *.
            exact (RelaxedHoareGSim.done_app_other _ _ _ _ Hst (fun Heq => Hne (eq_sym Heq))).
    Qed.

    Lemma rsimE_underlay cand q q' pool queue queue' used p :
      RSimE (Build_TaggedModuleConfig q pool queue used) p ->
      select_frontier_tagged cand queue queue' ->
      Step VE (untag (ts_event cand)) q q' ->
      exists p', poss_steps VF p p' /\ RSimE (Build_TaggedModuleConfig q' pool queue' used) p'.
    Proof.
      intros [HI [Hcwf Hown] Hdom Hcalls] Hsel Hlts. cbn [tm_calls tm_queue tm_lts_state] in *.
      destruct (Hown cand (select_frontier_tagged_member _ _ _ Hsel)) as (e0 & He0 & Hk0 & Ha0).
      pose proof (Hcalls e0 He0) as Hst0.
      destruct e0 as [t0 h0 [op0 ret0 |]]; [| destruct Ha0].
      cbn [CallStE call_key ce_tid ce_handle ce_cell] in Hst0.
      unfold call_key in Hk0. cbn [ce_tid ce_handle] in Hk0.
      destruct Hst0 as (l0 & Hosq0 & Htid0 & Hcs0).
      destruct (select_project (t0, h0) queue l0 cand queue' Hosq0 Htid0 Hsel)
        as [(_ & pre & post & -> & Hfr & Hosq0') | (Hne0 & _)]; [| contradiction (Hne0 (eq_sym Hk0))].
      destruct (callsafeE_inv I R G _ _ _ _ _ Hcs0) as (_ & Hemit & _ & _ & _).
      assert (Hge : ghost_emit (t0, h0) (untag (ts_event cand)) (ghost_of queue) (ghost_of queue')).
      { rewrite Hk0. exact (ghost_of_select _ _ _ Hsel). }
      destruct (Hemit pre (ts_event cand) post eq_refl Hfr (ghost_of queue') q' Hge Hlts)
        as (p' & Hps & HI' & HG & Hcs0').
      exists p'. split; [exact Hps |].
      constructor; cbn [tm_calls tm_queue tm_lts_state].
      - exact HI'.
      - split; [exact Hcwf | intros x Hx; exact (Hown x (RelaxedHoareGSim.select_sub _ _ _ _ Hsel Hx))].
      - apply (pool_dom_steps _ p p' Hps); [| exact Hdom].
        destruct (h_ok _ _ _ _ _ _ HB _ HI') as (v' & pool' & Hp' & _). cbn in Hp'. rewrite Hp'. discriminate.
      - intros e He. pose proof (Hcalls e He) as Hst.
        enough (Hc : e = Build_CallEntry t0 h0 (ActiveCall op0 ret0) \/
                     CallStE (call_key e) (ce_cell F e) (Build_TaggedModuleConfig q' pool queue' used) p').
        { destruct Hc as [-> | Hc]; [| exact Hc].
          cbn [CallStE call_key ce_tid ce_handle ce_cell]. exists (pre ++ post).
          split; [exact Hosq0' |]. split; [exact (RelaxedHoareGSim.forall_drop _ _ _ _ Htid0) | exact Hcs0']. }
        destruct e as [te he [op ret |]]; cbn [CallStE call_key ce_tid ce_handle ce_cell] in Hst |- *.
        + destruct Hst as (l & Hosq & Htid & Hcs).
          destruct (select_project (te, he) queue l cand queue' Hosq Htid Hsel)
            as [(Hown' & _) | (Hne & Hosq')].
          * left. apply (RelaxedHoareGSim.entry_key_unique pool _ _ Hcwf He He0). unfold call_key. cbn [ce_tid ce_handle].
            rewrite <- Hown', Hk0. reflexivity.
          * right. exists l. split; [exact Hosq' |]. split; [exact Htid |].
            destruct (callsafeE_inv I R G _ _ _ _ _ Hcs) as (_ & _ & Hrely & _).
            apply Hrely; [| exact HI'].
            apply (h_guar_rely _ _ _ _ _ _ HB (t0, h0) (te, he) _ _); [| exact HG].
            intros Heq. apply Hne. rewrite <- Hk0. exact Heq.
        + right. exact (RelaxedHoareGSim.done_select _ _ _ _ Hsel Hst).
    Qed.

    Lemma rsimE_return t h op (ret : Sig.ar op) q pool pool' queue used p :
      RSimE (Build_TaggedModuleConfig q pool queue used) p ->
      finish_call t h op ret pool pool' -> owner_done_tagged (t, h) queue ->
      exists p1 p2, poss_steps VF p p1 /\ poss_return VF t h op ret p1 p2 /\
        RSimE (Build_TaggedModuleConfig q pool' queue used) p2.
    Proof.
      intros [HI [Hcwf Hown] Hdom Hcalls] Hfin Hdone. cbn [tm_calls tm_queue tm_lts_state] in *.
      pose proof (Hcalls _ (RelaxedHoareGSim.finish_src _ _ _ _ _ _ Hfin)) as HstR.
      cbn [CallStE call_key ce_tid ce_handle ce_cell] in HstR.
      destruct HstR as (l & Hosq & _ & HcsR).
      pose proof (osq_done _ _ _ Hdone Hosq) as ->.
      destruct (callsafeE_inv I R G _ _ _ _ _ HcsR) as (_ & _ & _ & Hret & _).
      pose proof (ghost_of_done _ _ Hdone) as Hno.
      destruct (Hret eq_refl Hno) as (p1 & Hps & (v & lpool & -> & Hlk) & HI1 & HG & Hrm).
      destruct (h_ok _ _ _ _ _ _ HB _ HI1) as (v' & lpool' & Hp1 & Hwf1). cbn in Hp1.
      injection Hp1 as <- <-.
      destruct (lin_remove_exists (t, h) _ lpool Hwf1 Hlk) as (lpool2 & Hrem).
      assert (Hpr : poss_return VF t h op ret (PossOk v lpool) (PossOk v lpool2)) by (constructor; exact Hrem).
      pose proof (Hrm _ Hpr) as HI2.
      assert (Hcwf' := finish_call_well_formed _ _ _ _ _ _ Hfin Hcwf).
      exists (PossOk v lpool), (PossOk v lpool2). split; [exact Hps |]. split; [exact Hpr |].
      constructor; cbn [tm_calls tm_queue tm_lts_state].
      - exact HI2.
      - split; [exact Hcwf' |]. intros x Hx. destruct (Hown x Hx) as (e & He & Hk & Ha). exists e.
        split; [| auto]. apply (RelaxedHoareGSim.finish_other t h op ret pool pool' e Hfin He).
        intros Heq. apply Hdone. rewrite <- Heq, Hk. apply in_map. exact Hx.
      - apply (RelaxedHoareGSim.pool_dom_mono (fun k => active_key pool k /\ k <> (t, h))).
        + intros k ((e & He & Hk & Ha) & Hne). exists e.
          split; [apply (RelaxedHoareGSim.finish_other t h op ret pool pool' e Hfin He); rewrite Hk; exact Hne | auto].
        + apply (pool_dom_return (VF := VF) (active_key pool) t h op ret (PossOk v lpool) (PossOk v lpool2) Hpr).
          * intros v1 pool1 Heq. injection Heq as _ <-. exact Hwf1.
          * apply (pool_dom_steps _ p _ Hps); [discriminate | exact Hdom].
      - intros e He. destruct (RelaxedHoareGSim.finish_back _ _ _ _ _ _ _ Hfin He) as [Hin | ->].
        + pose proof (Hcalls e Hin) as Hst.
          destruct e as [te he [op' ret' |]]; cbn [CallStE call_key ce_tid ce_handle ce_cell] in Hst |- *.
          * assert (Hne : (t, h) <> (te, he)).
            { intros Heq.
              assert (Hx : Build_CallEntry te he (ActiveCall op' ret') = Build_CallEntry t h DeadCall).
              { apply (RelaxedHoareGSim.entry_key_unique pool' _ _ Hcwf' He (RelaxedHoareGSim.finish_tgt _ _ _ _ _ _ Hfin)).
                unfold call_key. cbn [ce_tid ce_handle]. rewrite Heq. reflexivity. }
              discriminate Hx. }
            destruct Hst as (l' & Hosq' & Htid' & Hcs'). exists l'. split; [exact Hosq' |]. split; [exact Htid' |].
            assert (Hcs1 : CallSafeE I R G (te, he) op' ret' l' (q, PossOk v lpool, ghost_of queue))
              by exact (callsafeE_refl_rely _ _ _ _ (t, h) _ _ Hne HG HI1 Hcs').
            destruct (callsafeE_inv I R G _ _ _ _ _ Hcs1) as (_ & _ & Hrely1 & _).
            apply Hrely1; [| exact HI2].
            exact (h_return_rely _ _ _ _ _ _ HB (t, h) (te, he) op ret
                     (q, PossOk v lpool, ghost_of queue) (PossOk v lpool2) Hne HI1 Hpr Hno).
          * exact Hst.
        + cbn [CallStE call_key ce_tid ce_handle ce_cell]. exact Hdone.
    Qed.

    Lemma rsimE_step ev c c' p :
      RSimE c p -> module_step_tagged VE M ev c c' ->
      exists p', RelaxedHoareGSim.StepMatch ev p p' /\ RSimE c' p'.
    Proof.
      intros HS Hst.
      pose proof (RelaxedHoareGSim.owners_active_step VE M ev c c' (rse_owners _ _ HS) Hst) as Hoa'.
      destruct Hst as [t h op q pool queue used trace ret Hfresh Hmeth Hft
                     | cand q q' pool queue queue' used Hsel Hlts
                     | t h op ret q pool pool' queue used Hfin Hdone].
      - destruct (rsimE_invoke t h op q pool queue used trace ret p HS Hfresh Hmeth Hoa') as (p' & Hpi & HS').
        exists p'. split; [exact Hpi | exact HS'].
      - destruct (rsimE_underlay cand q q' pool queue queue' used p HS Hsel Hlts) as (p' & Hps & HS').
        exists p'. split; [exact Hps | exact HS'].
      - destruct (rsimE_return t h op ret q pool pool' queue used p HS Hfin Hdone) as (p1 & p2 & Hps & Hpr & HS').
        exists p2. split; [exists p1; split; [exact Hps | exact Hpr] | exact HS'].
    Qed.

    Theorem rsimE_gsim : GSimRel VE VF M RSimE.
    Proof.
      intros c p HS. split; [| split; [| split]].
      - destruct (h_ok _ _ _ _ _ _ HB _ (rse_inv _ _ HS)) as (v & pool & Hp & _). exists v, pool. exact Hp.
      - intros t h op c' Hst. exact (rsimE_step _ _ _ _ HS Hst).
      - intros ev c' Hst. exact (rsimE_step _ _ _ _ HS Hst).
      - intros t h op ret c' Hst.
        destruct (rsimE_step _ _ _ _ HS Hst) as (p'' & (p' & Hps & Hpr) & HS').
        exists p', p''. split; [exact Hps | split; [exact Hpr | exact HS']].
    Qed.

    Lemma rsimE_init : RSimE (initial_tagged_module VE σ0) (PossOk v0 []).
    Proof.
      constructor; cbn [tm_calls tm_queue tm_lts_state initial_tagged_module].
      - exact (h_init _ _ _ _ _ _ HB).
      - split; [constructor | intros x []].
      - exists v0, []. split; [reflexivity | intros k []].
      - intros e [].
    Qed.
  End BridgeE.

  (** ** Part 4: soundness of the per-call error clause *)

  Section SoundE.
    Context {E F : RelaxedSig.t} {VE : LTS E} {VF : LTS F}.

    (** [RSimE I R G] is an error-aware global simulation from the
        initial pair. *)
    Theorem rlhlE_gsimerr (I : Assn VE VF) (R G : CallKey F -> PRel VE VF) (M : RelaxedModuleImpl E F)
        (σ0 : State VE) (v0 : State VF) :
      RLHL2HypsE I R G M σ0 v0 ->
      GSimRelErr VE VF M (RSimE I R G) /\ RSimE I R G (initial_tagged_module VE σ0) (PossOk v0 []).
    Proof.
      intros HH. split; [| exact (rsimE_init I R G M σ0 v0 HH)].
      intros c p Hc. pose proof (rsimE_gsim I R G M σ0 v0 HH c p Hc) as Hs.
      destruct (classic (poss_steps VF p PossError)) as [Herr | Hnerr].
      { left. split; [exact (proj1 Hs) | exact Herr]. }
      right. split; [| exact Hs].
      intros k op Herr. exact (Hnerr (rsimE_error I R G c p k op Hc Herr)).
    Qed.

    (** Soundness: RLHL with the per-call error clause gives
        [RCompLinErr], for every execution. *)
    Corollary rlhlE_complinerr (I : Assn VE VF) (R G : CallKey F -> PRel VE VF) (M : RelaxedModuleImpl E F)
        (σ0 : State VE) (v0 : State VF) :
      RLHL2HypsE I R G M σ0 v0 -> RCompLinErr M VE σ0 VF v0.
    Proof.
      intros HH. destruct (rlhlE_gsimerr I R G M σ0 v0 HH) as (HS & H0).
      exact (gsim_err_complin VE VF M (RSimE I R G) σ0 v0 HS H0).
    Qed.

    (** Over an underlay without [Error], every certificate satisfies
        the error clause. *)
    Lemma rlhl2hypsE_noerr (I : Assn VE VF) (R G : CallKey F -> PRel VE VF) (M : RelaxedModuleImpl E F)
        (σ0 : State VE) (v0 : State VF) :
      (forall ev q, ~ Error VE ev q) -> RLHL2Hyps I R G M σ0 v0 -> RLHL2HypsE I R G M σ0 v0.
    Proof.
      intros Hne HH. split; [exact HH |]. intros t op h tr ret Hp.
      destruct (h_sem _ _ _ _ _ _ HH t op h tr ret Hp) as (A & HA & Hinit).
      exists A. split; [| exact Hinit]. split; [exact HA |].
      intros pre m post _ σ p γ γ' _ _ _ Herr. destruct (Hne _ _ Herr).
    Qed.
  End SoundE.

  (** ** Part 5: the state-level obligation, a sufficient condition *)

  Section RLHLErr.
    Context {E F : RelaxedSig.t} {VE : LTS E} {VF : LTS F}.

    (** The state-level obligation on the invariant [I]: an unblocked
        ghost entry that is an [Error] of [VE] in the current memory
        forces the possibility to reach [PossError]. *)
    Record RLHLErrObl (I : Assn VE VF) : Prop := {
      he_noerr : forall σ p γ g1 (e : ScheduledEvent E F) g2,
        I (σ, p, γ) -> γ = g1 ++ e :: g2 ->
        Forall (fun x => ~ inv_blocks (se_event x) (se_event e)) g1 ->
        Error VE (se_event e) σ -> poss_steps VF p PossError
    }.

    (** Over an underlay without [Error], the obligation holds for every
        invariant. *)
    Lemma rlhlerrobl_noerr (I : Assn VE VF) : (forall ev q, ~ Error VE ev q) -> RLHLErrObl I.
    Proof. intros Hne. split. intros σ p γ g1 e g2 _ _ _ Herr. destruct (Hne _ _ Herr). Qed.

    (** For underlays whose errors occur at invocations, the state-level
        obligation gives the error clause of every certificate. *)
    Lemma errobl_tripleE (I : Assn VE VF) (R G : CallKey F -> PRel VE VF) k op ret A :
      InvOnlyErr VE -> RLHLErrObl I -> CallTriple I R G k op ret A -> CallTripleE I R G k op ret A.
    Proof.
      intros Hio HE HA. split; [exact HA |].
      intros pre m post _ σ p γ γ' Hge _ HI Herr.
      pose proof (Hio _ _ Herr) as Hiv. unfold ghost_emit in Hge. unfold is_invocation in Hiv.
      destruct (te_ev E (untag m)) eqn:Hev; [| destruct Hiv].
      destruct Hge as (g1 & g2 & Hg & _ & Hfr).
      exact (he_noerr _ HE σ p γ g1 (Build_ScheduledEvent k (untag m)) g2 HI Hg Hfr Herr).
    Qed.

    Lemma errobl_rlhl2e (I : Assn VE VF) (R G : CallKey F -> PRel VE VF) (M : RelaxedModuleImpl E F)
        (σ0 : State VE) (v0 : State VF) :
      InvOnlyErr VE -> RLHLErrObl I -> RLHL2Hyps I R G M σ0 v0 -> RLHL2HypsE I R G M σ0 v0.
    Proof.
      intros Hio HE HH. split; [exact HH |]. intros t op h tr ret Hp.
      destruct (h_sem _ _ _ _ _ _ HH t op h tr ret Hp) as (A & HA & Hinit).
      exists A. split; [exact (errobl_tripleE I R G _ _ _ A Hio HE HA) | exact Hinit].
    Qed.

    (** The relation [RSim I R G] of the error-free proof is an
        error-aware global simulation from the initial pair. *)
    Theorem rlhl_gsimerr (I : Assn VE VF) (R G : CallKey F -> PRel VE VF) (M : RelaxedModuleImpl E F)
        (σ0 : State VE) (v0 : State VF) :
      InvOnlyErr VE -> RLHL2Hyps I R G M σ0 v0 -> RLHLErrObl I ->
      GSimRelErr VE VF M (RelaxedHoareGSim.RSim I R G) /\
      RelaxedHoareGSim.RSim I R G (initial_tagged_module VE σ0) (PossOk v0 []).
    Proof.
      intros Hio HH HE. destruct (RelaxedHoareGSim.rlhl_rsim I R G M σ0 v0 HH) as (HS & H0).
      split; [| exact H0].
      intros c p Hc. pose proof (HS c p Hc) as Hs.
      destruct (classic (poss_steps VF p PossError)) as [Herr | Hnerr].
      { left. split; [exact (proj1 Hs) | exact Herr]. }
      right. split; [| exact Hs].
      intros k op Herr. apply Hnerr.
      destruct Herr as [cand op ret q pool queue queue' used Hsel Hact Herr].
      pose proof (RelaxedHoareGSim.rs_inv _ _ _ _ _ Hc) as HI.
      unfold RelaxedHoareGSim.proj in HI. cbn in HI.
      pose proof (Hio _ _ Herr) as Hiv.
      pose proof (ghost_of_select _ _ _ Hsel) as Hge. unfold ghost_emit in Hge.
      unfold is_invocation in Hiv. destruct (te_ev E (untag (ts_event cand))) eqn:Hev; [| destruct Hiv].
      destruct Hge as (g1 & g2 & Hg & _ & Hfr).
      exact (he_noerr _ HE q p (ghost_of queue) g1 _ g2 HI Hg Hfr Herr).
    Qed.

    (** Soundness of the state-level obligation, for underlays whose
        errors occur at invocations, through [errobl_rlhl2e] and
        [rlhlE_complinerr]. *)
    Corollary rlhl_complinerr (I : Assn VE VF) (R G : CallKey F -> PRel VE VF) (M : RelaxedModuleImpl E F)
        (σ0 : State VE) (v0 : State VF) :
      InvOnlyErr VE -> RLHL2Hyps I R G M σ0 v0 -> RLHLErrObl I -> RCompLinErr M VE σ0 VF v0.
    Proof.
      intros Hio HH HE. exact (rlhlE_complinerr I R G M σ0 v0 (errobl_rlhl2e I R G M σ0 v0 Hio HE HH)).
    Qed.

    (** Over an underlay without [Error], [RLHL2Hyps] alone gives
        [RCompLinErr]. *)
    Corollary rlhl_complinerr_noerr (I : Assn VE VF) (R G : CallKey F -> PRel VE VF)
        (M : RelaxedModuleImpl E F) (σ0 : State VE) (v0 : State VF) :
      (forall ev q, ~ Error VE ev q) -> RLHL2Hyps I R G M σ0 v0 -> RCompLinErr M VE σ0 VF v0.
    Proof.
      intros Hne HH. exact (rlhlE_complinerr I R G M σ0 v0 (rlhl2hypsE_noerr I R G M σ0 v0 Hne HH)).
    Qed.
  End RLHLErr.
End RelaxedHoareErr.
