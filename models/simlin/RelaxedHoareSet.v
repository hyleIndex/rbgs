(** * RLHL with possibility sets: the call-local simulation, parallel composition, and completeness

    The relaxed counterpart of the thread-local simulation of the
    original RG simulation ([RGISimulationSet.MethodSimulation]),
    together with parallel composition (compatible call-local
    simulations give a set simulation of the whole module) and
    completeness.  The unit of rely-guarantee reasoning
    is the overlay *call* [k = (t, h)], as in [RelaxedHoareBase]: one
    thread may have several active calls, and each call is checked
    against its own rely [R k] and guarantee [G k].

    ** Proof states

    A proof state is [(c, D)]: a tagged module configuration [c] and a
    set [D] of possibilities of the overlay [VF]
    ([RelaxedGSimSet.PSet]).  Assertions ([SAssn]) and relations
    ([SRel]) are predicates on proof states, so they may read the whole
    configuration: the underlay state, the call pool, the event queue
    (the pending events of every call, with their tags) and the used
    underlay keys.  The ghost thread frontier of [RelaxedHoareBase] (the
    pending underlay invocations of the queue) is one projection of the
    configuration; here every projection is available, as auxiliary
    variables are in the completeness of rely-guarantee and Owicki--Gries
    logics.

    ** The call-local simulation [CallSimS I R G k A]

    [A] is the certificate of the call [k].
    - [css_emit]: every underlay step of the module that emits an event
      of [k] ([call_emit k c c']: a dependency-frontier selection of an
      event owned by [k], with an underlay step) from a state in [A] and
      [I] is matched by a set [D'] of possibilities reached by abstract
      linearization steps from [D] ([back D D' None]), with [A], [I] and
      the guarantee [G k] after the step.
    - [css_stable]: [A] is stable under the rely [R k].
    - [css_return]: every overlay return of [k] from a state in [A] and
      [I] is matched by a set [D'] whose every element is reached from
      an element of [D] by linearization steps, the abstract return of
      [k] with the same result, and linearization steps; [I] and [G k]
      hold after.

    [InvokeSimS I R G]: every overlay invocation of a call [k] from a
    state in [I] is matched by a set [D'] reached by weak invocation
    steps, with [I] after it, the guarantee [G k], and a certificate [A]
    of [k] that holds after it.

    [RLHLSHyps I R G σ0 v0]: [InvokeSimS]; [G k ⊆ R k'] for [k <> k']
    (the compatibility condition); [I] gives a nonempty set of [PossOk]
    possibilities; [I] holds of the initial configuration with the
    possibility set [{PossOk v0 []}].

    ** Results

    - [rlhls_gsimset] (parallel composition): [RLHLSHyps I R G σ0 v0]
      gives a set simulation [RelaxedGSimSet.GSimSetRel] from the initial
      configuration and [{PossOk v0 []}].  The relation is [SComp]: [I],
      a well-formed call pool, every queued event owned by an active
      call, and a certificate for every active call.
    - [rlhls_rlinp], [rlhls_complin], [rlhls_rel_lin]: soundness for the
      realizer criterion [RelaxedGSimSet.RLinP], for copy-cat inclusion
      [RelaxedHoareCompLin.RCompLin], and for relaxed linearizability of
      complete executions (under the hypothesis on [VF] of
      [RelaxedGSim.gsim_rel_lin]).
    - [rlinp_rlhls] (completeness): if every overlay trace of [M] over
      [VE] is a realizer trace, the call-local simulation has an
      instance, [CI], [CR], [CG] with certificates [CA k].  [CI (c, D)]
      says that [c] is reached by an execution whose overlay trace [s]
      has [D = PReach VF v0 s]; the rely [CR k] keeps the active entries
      of [k]; the guarantee [CG k] keeps the active entries of every
      other call.
    - [rlhls_iff_rlinp]: the call-local simulation is sound and complete
      for [RLinP], for every [VE], [VF] and [M]; [rlhls_iff_complin]:
      for every copy-cat simulable specification
      ([RelaxedGSimSet.CCSim], e.g. every [EI δ]) it is sound and
      complete for copy-cat inclusion [RCompLin].
    - [rlhl_rlhls]: every proof of the single-possibility RLHL
      hypotheses [RelaxedHoareBase.RLHL2Hyps] yields an instance of
      [RLHLSHyps] (through [RelaxedGSimSet.rlhl_rlinp] and
      completeness).

    ** K / S

    - K ([Print Assumptions]): [rlhls_gsimset], [rlhls_rlinp],
      [rlhls_complin], [rlhls_iff_rlinp], [rlhls_iff_complin] and
      [rlhl_rlhls] use [classic] (a case split on the equality of two
      call keys; [RelaxedSig] gives handles no decidable equality);
      [rlhls_rel_lin] uses [classic] and [eq_rect_eq].
    - S: generic in [VE], [VF], [M], the initial states and the
      semi-independence relation; every execution, complete or not
      (except [rlhls_rel_lin]). *)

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
Require Import models.simlin.RelaxedTraceLin.
Require Import models.view.PrefixView.
Require Import models.simlin.RelaxedGSim.
Require Import models.simlin.RelaxedHoareBase.
Require Import models.simlin.RelaxedHoareCompLin.
Require Import models.simlin.RelaxedGSimSet.

Import ListNotations.

Module RelaxedHoareSet.
  Import LinCCALBase RelaxedSig RelaxedLTSSpec RelaxedTraceLin.
  Import RelaxedLang RelaxedSemantics RelaxedPossibility RelaxedModuleSemantics.
  Import RelaxedGSim RelaxedHoareCompLin RelaxedGSimSet.

  (** ** Call pools *)

  Section Pools.
    Context {F : RelaxedSig.t}.

    Lemma finish_no_active t h op (ret : Sig.ar op) (pool pool' : CallPool F) op' (ret' : Sig.ar op') :
      finish_call t h op ret pool pool' -> NoDup (map call_key pool) ->
      ~ In (Build_CallEntry t h (ActiveCall op' ret')) pool'.
    Proof.
      induction 1 as [tail | t' h' cell pool pool' Hneq Hf IH]; intros Hnd Hin.
      - cbn in Hnd. apply NoDup_cons_iff in Hnd as [Hnin _].
        destruct Hin as [Heq | Hin]; [discriminate |].
        apply Hnin. apply (in_map call_key) in Hin. exact Hin.
      - cbn in Hnd. apply NoDup_cons_iff in Hnd as [_ Hnd].
        destruct Hin as [Heq | Hin].
        + injection Heq as -> -> _. apply Hneq. reflexivity.
        + exact (IH Hnd Hin).
    Qed.

    Lemma select_in {E} (cand : TaggedScheduledEvent E F) queue queue' e :
      select_frontier_tagged cand queue queue' -> In e queue' -> In e queue.
    Proof.
      induction 1 as [suffix | earlier queue queue' Hcross Hsel IH]; intros Hin.
      - right. exact Hin.
      - destruct Hin as [<- | Hin]; [left; reflexivity | right; exact (IH Hin)].
    Qed.

    Lemma schedule_owner {E} (k : CallKey F) (tr : list (TaggedEvent E)) e :
      In e (schedule_trace_tagged k tr) -> ts_owner e = k.
    Proof.
      unfold schedule_trace_tagged. intros Hin. apply in_map_iff in Hin as (x & <- & _). reflexivity.
    Qed.
  End Pools.

  (** ** The call-local simulation *)

  Section CallLocal.
    Context {E F : RelaxedSig.t}.
    Context (VE : LTS E) (VF : LTS F) (M : RelaxedModuleImpl E F).

    Abbreviation Cfg := (@TaggedModuleConfig E F VE).
    Abbreviation iev k op := (Build_ThreadEvent (fst k) (@InvEv F (snd k) op)).
    Abbreviation rev_ k op r := (Build_ThreadEvent (fst k) (@ResEv F (snd k) op r)).

    Definition SState : Type := (Cfg * PSet VF)%type.
    Definition SAssn : Type := SState -> Prop.
    Definition SRel : Type := SState -> SState -> Prop.

    Definition SStable (I : SAssn) (r : SRel) (P : SAssn) : Prop :=
      forall s s', P s -> r s s' -> I s' -> P s'.

    (** Every element of [D'] is reached from an element of [D] by one
        weak transition labelled [o]. *)
    Definition back (D D' : PSet VF) (o : option (ThreadEvent F)) : Prop :=
      forall p', D' p' -> exists p, D p /\ pweak VF o p p'.

    (** The underlay steps of the module that emit an event of the call [k]. *)
    Inductive call_emit (k : CallKey F) : Cfg -> Cfg -> Prop :=
    | call_emit_intro cand q q' pool queue queue' used
        (Howner : ts_owner cand = k)
        (Hselect : select_frontier_tagged cand queue queue')
        (Hlts : Step VE (untag (ts_event cand)) q q') :
        call_emit k (Build_TaggedModuleConfig q pool queue used)
                    (Build_TaggedModuleConfig q' pool queue' used).

    Lemma call_emit_step k c c' :
      call_emit k c c' -> exists ev, module_step_tagged VE M (UnderlayEvent ev) c c'.
    Proof.
      intros [cand q q' pool queue queue' used _ Hsel Hlts]. eexists. eapply tagged_underlay; eauto.
    Qed.

    Lemma call_emit_calls k c c' : call_emit k c c' -> tm_calls c' = tm_calls c.
    Proof. intros []. reflexivity. Qed.

    Record CallSimS (I : SAssn) (R G : CallKey F -> SRel) (k : CallKey F) (A : SAssn) : Prop := {
      css_emit : forall c c' D, A (c, D) -> I (c, D) -> call_emit k c c' ->
        exists D', back D D' None /\ A (c', D') /\ I (c', D') /\ G k (c, D) (c', D');
      css_stable : SStable I (R k) A;
      css_return : forall op (ret : Sig.ar op) c c' D, A (c, D) -> I (c, D) ->
        module_step_tagged VE M (OverlayEvent (rev_ k op ret)) c c' ->
        exists D', back D D' (Some (rev_ k op ret)) /\ I (c', D') /\ G k (c, D) (c', D')
    }.

    Definition InvokeSimS (I : SAssn) (R G : CallKey F -> SRel) : Prop :=
      forall k op c c' D, I (c, D) ->
        module_step_tagged VE M (OverlayEvent (iev k op)) c c' ->
        exists D' A, back D D' (Some (iev k op)) /\ I (c', D') /\ A (c', D') /\
                     G k (c, D) (c', D') /\ CallSimS I R G k A.

    Record RLHLSHyps (I : SAssn) (R G : CallKey F -> SRel) (σ0 : State VE) (v0 : State VF) : Prop := {
      hs_invoke : InvokeSimS I R G;
      hs_guar_rely : forall k k' s s', k <> k' -> G k s s' -> R k' s s';
      hs_ok : forall c D, I (c, D) -> (exists p, D p) /\ (forall p, D p -> is_ok p);
      hs_init : I (initial_tagged_module VE σ0, fun p => p = PossOk v0 [])
    }.

    (** ** Parallel composition *)

    Definition ActiveIn (c : Cfg) (k : CallKey F) : Prop :=
      exists op (ret : Sig.ar op), In (Build_CallEntry (fst k) (snd k) (ActiveCall op ret)) (tm_calls c).

    Definition SComp (I : SAssn) (R G : CallKey F -> SRel) (c : Cfg) (D : PSet VF) : Prop :=
      I (c, D) /\ call_pool_well_formed (tm_calls c) /\
      (forall e, In e (tm_queue c) -> ActiveIn c (ts_owner e)) /\
      (forall k, ActiveIn c k -> exists A, CallSimS I R G k A /\ A (c, D)).

    Section Composition.
      Context (I : SAssn) (R G : CallKey F -> SRel) (σ0 : State VE) (v0 : State VF).
      Context (HH : RLHLSHyps I R G σ0 v0).

      Lemma active_key_in (c : Cfg) k : ActiveIn c k -> In k (map call_key (tm_calls c)).
      Proof.
        intros (op & ret & Hin). destruct k as [t h].
        change (t, h) with (call_key (Build_CallEntry t h (ActiveCall op ret))). apply in_map. exact Hin.
      Qed.

      (** Every other active call keeps its certificate across a
          transition of the call [k]. *)
      Lemma others_stable k (c c' : Cfg) D D' :
        SComp I R G c D -> I (c', D') -> G k (c, D) (c', D') ->
        forall k', k' <> k -> ActiveIn c k' -> exists A, CallSimS I R G k' A /\ A (c', D').
      Proof.
        intros (_ & _ & _ & Hcert) HI' HG k' Hne Hk'.
        destruct (Hcert _ Hk') as (A & Hcs & HA). exists A. split; [exact Hcs |].
        eapply (css_stable _ _ _ _ _ Hcs); [exact HA | | exact HI'].
        apply (hs_guar_rely _ _ _ _ _ HH k k'); [congruence | exact HG].
      Qed.

      Lemma comp_init : SComp I R G (initial_tagged_module VE σ0) (fun p => p = PossOk v0 []).
      Proof.
        split; [exact (hs_init _ _ _ _ _ HH) |]. split; [constructor |]. split.
        - intros e [].
        - intros k (op & ret & []).
      Qed.

      Theorem rlhls_gsimset_rel : GSimSetRel VE VF M (SComp I R G).
      Proof.
        intros c D HSc.
        destruct (hs_ok _ _ _ _ _ HH c D (proj1 HSc)) as (Hnonempty & Hok).
        split; [exact Hnonempty |]. split; [exact Hok |].
        intros ev c' Hst. pose proof Hst as Hst0. revert HSc Hst0.
        destruct Hst as [t h op q calls queue used trace ret Hfresh Hmeth Hft
                        | cand q q' calls queue queue' used Hsel Hlts
                        | t h op ret q calls calls' queue used Hfin Hdone]; intros HSc Hst0.
        - (* overlay invocation *)
          destruct (hs_invoke _ _ _ _ _ HH (t, h) op _ _ D (proj1 HSc) Hst0)
            as (D' & A & Hback & HI' & HA & HG & Hcs).
          destruct HSc as (HI & Hwf & Hown & Hcert).
          exists D'. split; [| exact Hback].
          split; [exact HI' |]. split.
          { cbn. constructor; [exact Hfresh | exact Hwf]. }
          split.
          + intros e Hin. cbn in Hin. apply in_app_or in Hin as [Hin | Hin].
            * destruct (Hown _ Hin) as (op' & ret' & Hin'). exists op', ret'. right. exact Hin'.
            * rewrite (schedule_owner _ _ _ Hin). exists op, ret. left. reflexivity.
          + intros k' (op' & ret' & Hin'). cbn in Hin'. destruct Hin' as [Heq | Hin'].
            * destruct k' as [t' h']. injection Heq as -> -> _. exists A. split; [exact Hcs | exact HA].
            * assert (Hk' : ActiveIn (Build_TaggedModuleConfig q calls queue used) k') by (exists op', ret'; exact Hin').
              apply (others_stable (t, h) _ _ D D' (conj HI (conj Hwf (conj Hown Hcert))) HI' HG k'); [| exact Hk'].
              intros ->. apply Hfresh. exact (active_key_in _ _ Hk').
        - (* underlay step *)
          set (k := ts_owner cand).
          destruct HSc as (HI & Hwf & Hown & Hcert).
          assert (Hk : ActiveIn (Build_TaggedModuleConfig q calls queue used) k)
            by exact (Hown _ (select_frontier_tagged_member _ _ _ Hsel)).
          destruct (Hcert _ Hk) as (A & Hcs & HA).
          assert (Hce : call_emit k (Build_TaggedModuleConfig q calls queue used)
                                    (Build_TaggedModuleConfig q' calls queue' used))
            by (econstructor; [reflexivity | exact Hsel | exact Hlts]).
          destruct (css_emit _ _ _ _ _ Hcs _ _ D HA HI Hce) as (D' & Hback & HA' & HI' & HG).
          exists D'. split; [| exact Hback].
          split; [exact HI' |]. split; [exact Hwf |]. split.
          + intros e Hin. exact (Hown _ (select_in _ _ _ _ Hsel Hin)).
          + intros k' Hk'. destruct (classic (k' = k)) as [-> | Hne].
            * exists A. split; [exact Hcs | exact HA'].
            * exact (others_stable k _ _ D D' (conj HI (conj Hwf (conj Hown Hcert))) HI' HG k' Hne Hk').
        - (* overlay return *)
          destruct HSc as (HI & Hwf & Hown & Hcert).
          assert (Hk : ActiveIn (Build_TaggedModuleConfig q calls queue used) (t, h))
            by (exists op, ret; exact (finish_src _ _ _ _ _ _ Hfin)).
          destruct (Hcert _ Hk) as (A & Hcs & HA).
          destruct (css_return _ _ _ _ _ Hcs op ret _ _ D HA HI Hst0) as (D' & Hback & HI' & HG).
          exists D'. split; [| exact Hback].
          split; [exact HI' |]. split; [exact (finish_call_well_formed _ _ _ _ _ _ Hfin Hwf) |]. split.
          + intros e Hin. cbn in Hin |- *.
            destruct (Hown _ Hin) as (op' & ret' & Hin').
            exists op', ret'. apply (finish_keep _ _ _ _ _ _ _ Hfin Hin'). cbn.
            intros Heq. apply Hdone. unfold owner_done_tagged.
            replace (t, h) with (ts_owner e); [apply in_map; exact Hin |].
            rewrite <- Heq. cbn. destruct (ts_owner e); reflexivity.
          + intros k' (op' & ret' & Hin'). cbn in Hin'.
            destruct (finish_back _ _ _ _ _ _ _ Hfin Hin') as [Hin0 | Heq]; [| discriminate].
            assert (Hne : k' <> (t, h)).
            { intros ->. exact (finish_no_active _ _ _ _ _ _ _ _ Hfin Hwf Hin'). }
            exact (others_stable (t, h) _ _ D D' (conj HI (conj Hwf (conj Hown Hcert))) HI' HG k' Hne
                     (ex_intro _ op' (ex_intro _ ret' Hin0))).
      Qed.

      Theorem rlhls_gsimset :
        GSimSetRel VE VF M (SComp I R G) /\
        SComp I R G (initial_tagged_module VE σ0) (fun p => p = PossOk v0 []).
      Proof. split; [exact rlhls_gsimset_rel | exact comp_init]. Qed.

      Corollary rlhls_rlinp : RLinP VE VF M σ0 v0.
      Proof. exact (gsimset_rlinp VE VF M _ σ0 v0 _ rlhls_gsimset_rel comp_init (fun p Hp => Hp)). Qed.

      Corollary rlhls_complin : RCompLin M VE σ0 VF v0.
      Proof. exact (gsimset_complin VE VF M v0 _ σ0 _ rlhls_gsimset_rel comp_init (fun p Hp => Hp)). Qed.

      Corollary rlhls_rel_lin (nu : list (Op F) -> Prop) evs c :
        module_execution_tagged VE M (initial_tagged_module VE σ0) evs c ->
        (forall e, In e (tm_calls c) -> ce_cell F e = DeadCall) ->
        (forall T v, vf_path VF v0 T v -> PrefixView.wf T -> PrefixView.complete T ->
           rel_lin (@PrefixView.sel F) T (RelaxedSig.semi_independent F) nu) ->
        rel_lin (@PrefixView.sel F) (overlay_events evs) (RelaxedSig.semi_independent F) nu.
      Proof.
        exact (gsimset_rel_lin VE VF M v0 nu _ σ0 _ evs c rlhls_gsimset_rel comp_init (fun p Hp => Hp)).
      Qed.
    End Composition.

    (** ** Completeness *)

    Section Completeness.
      Context (σ0 : State VE) (v0 : State VF).

      Definition CI : SAssn := fun s => SC VE VF M σ0 v0 (fst s) (snd s).

      Definition CR (k : CallKey F) : SRel := fun s s' =>
        forall op (ret : Sig.ar op),
          In (Build_CallEntry (fst k) (snd k) (ActiveCall op ret)) (tm_calls (fst s)) ->
          In (Build_CallEntry (fst k) (snd k) (ActiveCall op ret)) (tm_calls (fst s')).

      Definition CG (k : CallKey F) : SRel := fun s s' => forall k', k' <> k -> CR k' s s'.

      Definition CA (k : CallKey F) : SAssn := fun s => CI s /\ ActiveIn (fst s) k.

      (** The key of the call that an overlay step invokes or returns. *)
      Definition oev_key (k : CallKey F) (ev : ModuleEvent E F) : CallKey F :=
        match ev with OverlayEvent e => te_key e | UnderlayEvent _ => k end.

      Lemma return_keeps k op (ret : Sig.ar op) c c' :
        module_step_tagged VE M (OverlayEvent (rev_ k op ret)) c c' ->
        forall k', k' <> k -> CR k' (c, fun _ => True) (c', fun _ => True).
      Proof.
        intros Hst. remember (OverlayEvent (rev_ k op ret)) as ev eqn:Hev.
        destruct Hst as [t h op0 q calls queue used trace ret0 Hfresh Hmeth Hft
                        | cand q q' calls queue queue' used Hsel Hlts
                        | t h op0 ret0 q calls calls' queue used Hfin Hdone];
          [ discriminate | discriminate |].
        apply (f_equal (oev_key k)) in Hev. cbn in Hev. destruct k as [tk hk]. cbn in Hev.
        intros k' Hne op' ret' Hin. cbn in Hin |- *.
        apply (finish_keep _ _ _ _ _ _ _ Hfin Hin). cbn. destruct k' as [t' h']. cbn.
        intros Heq. apply Hne. unfold te_key, call_key in *. cbn in *. congruence.
      Qed.

      Lemma invoke_keeps k op c c' :
        module_step_tagged VE M (OverlayEvent (iev k op)) c c' ->
        ActiveIn c' k /\ forall k', CR k' (c, fun _ => True) (c', fun _ => True).
      Proof.
        intros Hst. remember (OverlayEvent (iev k op)) as ev eqn:Hev.
        destruct Hst as [t h op0 q calls queue used trace ret0 Hfresh Hmeth Hft
                        | cand q q' calls queue queue' used Hsel Hlts
                        | t h op0 ret0 q calls calls' queue used Hfin Hdone];
          [| discriminate | discriminate].
        apply (f_equal (oev_key k)) in Hev. cbn in Hev. destruct k as [tk hk]. cbn in Hev.
        split.
        - injection Hev as -> ->. exists op0, ret0. left. reflexivity.
        - intros k' op' ret' Hin. right. exact Hin.
      Qed.

      Section WithRLinP.
        Context (HR : RLinP VE VF M σ0 v0).

        Lemma ci_ok c D : CI (c, D) -> (exists p, D p) /\ (forall p, D p -> is_ok p).
        Proof.
          intros HI. destruct (rlinp_gsimset VE VF M σ0 v0 HR c D HI) as (Hne & Hok & _). auto.
        Qed.

        (** The next state of [CI] along a module step. *)
        Lemma ci_next c D ev c' :
          CI (c, D) -> module_step_tagged VE M ev c c' ->
          exists D', CI (c', D') /\ back D D' (ov_label ev) /\
                     (ov_label ev = None -> forall p, D' p <-> D p).
        Proof.
          intros (evs & Hex & HD) Hst.
          exists (PReach VF v0 (overlay_events (evs ++ [ev]))). split; [| split].
          - exists (evs ++ [ev]). split; [exact (exec_snoc VE M _ _ _ _ _ Hex Hst) | tauto].
          - intros p' Hp'. rewrite overlay_events_app in Hp'.
            destruct ev as [ue | e].
            + rewrite ov_one_u, app_nil_r in Hp'. exists p'. split; [apply HD; exact Hp' | cbn [pweak ov_label]; apply rt_refl].
            + rewrite ov_one_o in Hp'.
              apply (preach_snoc VF) in Hp' as (_ & p & Hp & Hw). exists p. split; [apply HD; exact Hp | exact Hw].
          - intros Hlab p. rewrite overlay_events_app.
            destruct ev as [ue | e]; [| discriminate].
            rewrite ov_one_u, app_nil_r. symmetry. apply HD.
        Qed.

        Lemma complete_callsim k : CallSimS CI CR CG k (CA k).
        Proof.
          constructor.
          - intros c c' D (HI & Hk) _ Hce.
            destruct (call_emit_step _ _ _ Hce) as (ev & Hst).
            destruct (ci_next _ _ _ _ HI Hst) as (D' & HI' & Hback & Heq).
            specialize (Heq eq_refl).
            exists D. split; [| split; [| split]].
            + intros p Hp. exists p. split; [exact Hp | apply rt_refl].
            + split.
              * destruct HI' as (evs' & Hex' & HD'). exists evs'. split; [exact Hex' |].
                intros p. cbn in HD' |- *. rewrite <- HD'. symmetry. apply Heq.
              * cbn in Hk |- *. unfold ActiveIn in Hk |- *. rewrite (call_emit_calls _ _ _ Hce). exact Hk.
            + destruct HI' as (evs' & Hex' & HD'). exists evs'. split; [exact Hex' |].
              intros p. cbn in HD' |- *. rewrite <- HD'. symmetry. apply Heq.
            + intros k' _ op ret Hin. cbn in Hin |- *. rewrite (call_emit_calls _ _ _ Hce). exact Hin.
          - intros s s' (_ & (op & ret & Hin)) Hr HI'. split; [exact HI' |].
            exists op, ret. exact (Hr op ret Hin).
          - intros op ret c c' D (HI & _) _ Hst.
            destruct (ci_next _ _ _ _ HI Hst) as (D' & HI' & Hback & _).
            exists D'. split; [exact Hback |]. split; [exact HI' |].
            intros k' Hne op' ret' Hin.
            exact (return_keeps _ _ _ _ _ Hst k' Hne op' ret' Hin).
        Qed.

        Lemma complete_invoke : InvokeSimS CI CR CG.
        Proof.
          intros k op c c' D HI Hst.
          destruct (ci_next _ _ _ _ HI Hst) as (D' & HI' & Hback & _).
          destruct (invoke_keeps _ _ _ _ Hst) as (Hk & Hkeep).
          exists D', (CA k). split; [exact Hback |]. split; [exact HI' |]. split; [split; [exact HI' | exact Hk] |].
          split; [intros k' _ op' ret' Hin; exact (Hkeep k' op' ret' Hin) | exact (complete_callsim k)].
        Qed.

        Theorem rlinp_rlhls : RLHLSHyps CI CR CG σ0 v0.
        Proof.
          constructor.
          - exact complete_invoke.
          - intros k k' s s' Hne HG. apply HG. congruence.
          - intros c D HI. exact (ci_ok c D HI).
          - exact (sc_init VE VF M σ0 v0).
        Qed.
      End WithRLinP.
    End Completeness.

    (** ** Soundness and completeness *)

    Theorem rlhls_iff_rlinp (σ0 : State VE) (v0 : State VF) :
      (exists I R G, RLHLSHyps I R G σ0 v0) <-> RLinP VE VF M σ0 v0.
    Proof.
      split.
      - intros (I & R & G & HH). exact (rlhls_rlinp I R G σ0 v0 HH).
      - intros HR. exists (CI σ0 v0), CR, CG. exact (rlinp_rlhls σ0 v0 HR).
    Qed.
  End CallLocal.

  Theorem rlhls_iff_complin {E F : RelaxedSig.t} (VE : LTS E) (VF : LTS F) (M : RelaxedModuleImpl E F)
      (σ0 : State VE) (v0 : State VF) :
    CCSim VF v0 -> ((exists I R G, RLHLSHyps VE VF M I R G σ0 v0) <-> RCompLin M VE σ0 VF v0).
  Proof.
    intros Hcc. split.
    - intros H. apply (rlinp_complin VE VF M v0 σ0). exact (proj1 (rlhls_iff_rlinp VE VF M σ0 v0) H).
    - intros H. apply (proj2 (rlhls_iff_rlinp VE VF M σ0 v0)). exact (complin_rlinp VE VF M σ0 v0 Hcc H).
  Qed.

  (** Every proof of the single-possibility RLHL hypotheses yields an
      instance of the call-local set simulation. *)
  Corollary rlhl_rlhls {E F : RelaxedSig.t} {VE : LTS E} {VF : LTS F}
      (I : RelaxedHoareBase.Assn VE VF) (R G : CallKey F -> RelaxedHoareBase.PRel VE VF)
      (M : RelaxedModuleImpl E F) (σ0 : State VE) (v0 : State VF) :
    RelaxedHoareBase.RLHL2Hyps I R G M σ0 v0 -> exists I' R' G', RLHLSHyps VE VF M I' R' G' σ0 v0.
  Proof.
    intros HH. apply (proj2 (rlhls_iff_rlinp VE VF M σ0 v0)). exact (rlhl_rlinp I R G M σ0 v0 HH).
  Qed.
End RelaxedHoareSet.
