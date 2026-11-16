(** * RelaxedHoareWSLRAComp: under the absorption inclusion, the
      write-snapshot (WS) client over the LRA SeqLock module meets the
      weak specification; over the SeqLock specification, with two
      threads, it does not meet the strong one

    The program ([RelaxedHoareWSLRAProg]), the invariant
    ([RelaxedHoareWSLRAInv]) and the derivation ([RelaxedHoareWSLRAProof])
    are used unchanged.

    ** Part 1. Composition with the SeqLock module, under the absorption
       inclusion
    - [ws_over_sllra_of_absorb si n]: if [absorb_hyp si n] holds, then
      [RCompLin (Mws slx si n) (ModLTS (EI δS) (M2w slx twn))
       (initial_tagged_module (EI δS) (regs0, [])) (VF_WS si) vws_init].
      In words: run the WS module over the SeqLock *module* [M2w slx twn],
      which itself runs over the per-instance LRA memory [EI δS] of
      [RelaxedHoareSLLRAProg].  Every overlay trace of this composite,
      complete or not, is a trace of the copy-cat over [VF_WS si].
      - Proof: [RelaxedHoareSLLRARead.sllra_complin] (at [si = slx],
        [tw = twn]) bounds the paths of the composite underlay
        ([RelaxedHoareLayer.modlts_paths]); [complin_mono_under] moves the
        WS module to the copy-cat over [EI δF]; [absorb_hyp] removes the
        copy-cat; [RelaxedHoareWSLRAProof.ws_complin] concludes.
      - The single hypothesis [absorb_hyp si n] is the E-side absorption
        for [EI δF]: [MTraces (ModLTS (EI δF) idF) (Mws slx si n)
        (initial_tagged_module (EI δF) (A0, [])) ⊆ MTraces (EI δF)
        (Mws slx si n) (A0, [])].  This is the first inclusion in the
        proof of Thm. [thm:ei-absorb] of the TR,
        [ν;cc_E;⟦N⟧ ⊆ OT(N, EI(ν))], for [ν = δF] from [A0] and
        [N = Mws slx si n].  In Rocq it is an
        instance of [absorb_stmt]:
        [CCClosed VF v0 ->
        MTraces (ModLTS VF idF) M (initial_tagged_module VF v0) s ->
        MTraces VF M v0 s], for every module [M] and underlay [VF];
        [absorb_hyp_of_absorb] derives [absorb_hyp] from it, discharging
        [CCClosed] by [RelaxedHoareAbsorb.ei_ccclosed].
        [ws_over_sllra_of_absorb_stmt] is the composition under
        [absorb_stmt].  The TR states Thm. [thm:ei-absorb] up to admissible
        renaming; [absorb_stmt] and [absorb_hyp] are exact trace inclusions.
        The converse inclusion is proved
        ([RelaxedHoareAbsorb.unabsorb]).
      - Layering is semantic: the composite is [Mws] run over the LTS
        [RelaxedHoareLayer.ModLTS (EI δS) (M2w slx twn)], whose states
        are configurations of the SeqLock module (choice D1 of
        [RelaxedHoareLayer]).  So this is the analogue of the paper's
        vertical composition (Prop. [prop:vertical-composition]) for these
        two layers, in copy-cat form.
    - Interface link ([ws_write_guard]): every write that the WS machine of
      thread [t] issues is [fW i _ _] with [i = Pos.to_nat t] and
      [twn i = t].  So it passes the guard [Pos.eqb t (twn i)] of
      [M2w slx twn].  This holds for every thread, from [wsnext_shape] and
      [twn_inst], as a fact about the step machine.  The guard removes
      traces of [M2w], so [ws_over_sllra_of_absorb] holds without the
      link; the link shows that every write of the WS client runs the
      SeqLock writer of its instance, not [div].

    ** Part 2. Copy-cat responses (generic)
    - [cc_res_emitted]: in every execution of the copy-cat [idF] over
      every LTS [V] from every state, each overlay response [(t, h, op, r)]
      has an underlay response [(t, h', op, r)] in the underlay trace of
      the execution, for some handle [h'] ([cc_rehandle]).  The invariant
      [CCRes] says that the committed response of every active call is
      queued or already emitted ([RelaxedHoareCompLin.cc_trace]).
      This is the pattern of [RelaxedHoareChecks.CCP], for any [V].

    ** Part 3. The strong specification and the negative
    - [VF_WS_strong si]: as [VF_WS si] ([RelaxedHoareWSLRAProg]), except
      that the response of [ws v] with result [r] needs [In v r /\
      incl r pub /\ incl pub r].  So it returns exactly the published set,
      as a set (Ex. [ex:write-snapshot] of the paper, the strong
      specification).
      [strong_rtraces_weak]: every strong copy-cat trace is a weak one.
      [ws_a_strong_rtraces]: the one-call trace [ws_a_trace] is a strong
      trace, so the strong specification is not empty.
    - [strong_path_chain]: along a path of [VF_WS_strong], the results of
      any two responses are comparable by [incl].  Each result equals, as
      a set, the published set at its step, and that set only grows.
    - [ws_b_not_strong]: for [a <> b], [ws_b_trace si a b] (thread 2
      returns [[b]], thread 1 returns [[a]]) is not a trace of the
      copy-cat over [VF_WS_strong si] from [[]].  By [cc_res_emitted], the
      underlay path has a response with result [[a]] and one with result
      [[b]]; by [strong_path_chain] they would be comparable.
    - [ws_not_strong]: the WS module over [EI δF] ([n = 2]) has the
      complete trace [ws_b_trace si a b]
      ([RelaxedHoareWSLRAProg.ws_exec_b]).  It is a [VF_WS] trace
      ([ws_b_rtraces]) and not a [VF_WS_strong] trace.
      [ws_not_strong_complin] and [ws_weak_not_strong]: at [n = 2],
      [RCompLin] into [VF_WS si] holds ([ws_complin]) and [RCompLin] into
      [VF_WS_strong si] fails.  So over this interface the client meets
      the weak but not the strong specification.  This mirrors
      [examples/View/WSSeqLockNotStrong] (view-based SeqLocks, [CompLin]).

    ** K / S / P / R
    - K ([Print Assumptions], Rocq 9.2.0, 2026-11-10): 16 of the 19
      [Lemma]/[Theorem]/[Corollary] results of this file are closed under
      the global context, among them [absorb_hyp_of_absorb],
      [ws_write_guard], [cc_res_emitted], [strong_path_chain],
      [ws_b_not_strong], [ws_not_strong] and [ws_not_strong_complin].
      [ws_over_sllra_of_absorb], [ws_over_sllra_of_absorb_stmt] and
      [ws_weak_not_strong] use [Classical_Prop.classic], inherited from
      [RelaxedHoareSLLRARead.sllra_complin] and
      [RelaxedHoareWSLRAProof.ws_complin].  No proof here uses an axiom
      directly.
    - S:
      - The composition holds under [absorb_hyp], the first inclusion in
        the proof of Thm. [thm:ei-absorb] of the TR for [ν = δF] as an
        exact trace inclusion, which [absorb_stmt] implies
        ([absorb_hyp_of_absorb]).  It is stated for every [si] and [n], at
        the SeqLock relation [slx] and writer map [twn].  The lowest layer is the sequential register file [EI δS] of
        [RelaxedHoareSLLRAProg].
      - The negative is for [n = 2] and the trace of [ws_exec_b], for every
        [si] and every [a <> b]; it refutes copy-cat inclusion into the
        strong LTS.
    - P: Thm. [thm:ei-absorb] of the TR (first inclusion),
      Prop. [prop:vertical-composition], Ex. [ex:write-snapshot] (strong
      and weak WS), Fig. [fig:overview-composition];
      §[app:rlhl-lra-ws] of the TR, which cites [ws_not_strong] of this
      file and composes the client with the ticket-lock SeqLock module
      ([RelaxedHoareSLTKOOTA.ws_over_sltk_of_absorb]).
    - R: under the first inclusion in the proof of Thm. [thm:ei-absorb]
      of the TR, the write-snapshot client composes vertically with
      the SeqLock module and meets the weak specification; over the
      SeqLock specification it has an outcome outside the strong one. *)

From Stdlib Require Import List PArith.PArith.
Require Import models.EffectSignatures.
Require Import models.RelaxedSignature.
Require Import models.LinCCAL.
Require Import models.simlin.RelaxedLTS.
Require Import models.simlin.RelaxedLang.
Require Import models.simlin.RelaxedSemantics.
Require Import models.simlin.RelaxedModuleSemantics.
Require Import models.simlin.RelaxedGSim.
Require Import models.view.PrefixView.
Require Import models.view.ViewLHL.
Require Import models.simlin.RelaxedHoareSpec.
Require Import models.simlin.RelaxedHoareCompLin.
Require Import models.simlin.RelaxedHoareLayer.
Require Import models.simlin.RelaxedHoareAbsorb.
Require Import models.simlin.RelaxedHoareRun.
Require Import examples.Relaxed.RelaxedHoareSL2Prog.
Require Import examples.Relaxed.RelaxedHoareSLLRAProg.
Require Import examples.Relaxed.RelaxedHoareSLLRAInvLog.
Require Import examples.Relaxed.RelaxedHoareSLLRARead.
Require Import examples.Relaxed.RelaxedHoareWSLRAProg.
Require Import examples.Relaxed.RelaxedHoareWSLRAInv.
Require Import examples.Relaxed.RelaxedHoareWSLRAProof.

Import ListNotations.

Module RelaxedHoareWSLRAComp.
  Import LinCCALBase.
  Import RelaxedSig.
  Import RelaxedLTSSpec.
  Import RelaxedLang.
  Import RelaxedSemantics.
  Import RelaxedModuleSemantics.
  Import RelaxedGSim.
  Import RelaxedHoareCompLin.
  Import RelaxedHoareRun.
  Import RelaxedHoareSLLRAProg.RelaxedHoareSLLRAProg.
  Import RelaxedHoareWSLRAProg.RelaxedHoareWSLRAProg.

  Local Abbreviation VEF := (RelaxedHoareSpec.EI (F := F2 slx) δF).
  Local Abbreviation VES := (RelaxedHoareSpec.EI (F := E_L) δS).

  (** ** Part 1. Composition with the SeqLock module *)

  (** The absorption inclusion, as a proposition: for an underlay [VF]
      closed under copy-cat images, running a module over the copy-cat
      over [VF] adds no trace. *)
  Definition absorb_stmt : Prop :=
    forall (F G : RelaxedSig.t) (VF : LTS F) (v0 : State VF) (M : RelaxedModuleImpl F G) s,
      RelaxedHoareAbsorb.CCClosed VF v0 ->
      MTraces (RelaxedHoareLayer.ModLTS VF (@idF F)) M (@initial_tagged_module F F VF v0) s ->
      MTraces VF M v0 s.

  (** The instance of [absorb_stmt] that the composition needs: [VF := EI δF]
      from [(A0, [])] and [M := Mws slx si n].  It is the first inclusion
      in the proof of Thm. [thm:ei-absorb] of the TR for [ν = δF]. *)
  Definition absorb_hyp (si : WSOp -> WSOp -> Prop) (n : nat) : Prop :=
    forall s,
      MTraces (RelaxedHoareLayer.ModLTS VEF (@idF (F2 slx))) (Mws slx si n)
        (@initial_tagged_module (F2 slx) (F2 slx) VEF (A0, [])) s ->
      MTraces VEF (Mws slx si n) (A0, []) s.

  (** [absorb_stmt] gives [absorb_hyp]: [EI δF] from an empty pending list is
      closed under copy-cat images ([RelaxedHoareAbsorb.ei_ccclosed]). *)
  Lemma absorb_hyp_of_absorb : absorb_stmt -> forall si n, absorb_hyp si n.
  Proof.
    intros Hab si n s. apply (Hab (F2 slx) (F_WS si) VEF (A0, []) (Mws slx si n) s).
    exact (@RelaxedHoareAbsorb.ei_ccclosed (F2 slx) _ δF A0).
  Qed.

  (** The WS client over the SeqLock module over per-instance LRA memory,
      under the absorption inclusion for [EI δF] (the first inclusion in
      the proof of Thm. [thm:ei-absorb] of the TR).  The composite underlay
      is the semantic layering [RelaxedHoareLayer.ModLTS (EI δS) (M2w slx
      twn)]: the SeqLock module [M2w slx twn] (writer of instance [i]:
      thread [twn i]), run over [EI δS] from [(regs0, [])].  The
      conclusion is copy-cat inclusion into the weak specification
      [VF_WS si], for every overlay trace, complete or not. *)
  Theorem ws_over_sllra_of_absorb si n :
    absorb_hyp si n ->
    RCompLin (Mws slx si n) (RelaxedHoareLayer.ModLTS VES (M2w slx twn))
      (@initial_tagged_module E_L (F2 slx) VES (regs0, [])) (VF_WS si) vws_init.
  Proof.
    intros Hab.
    apply (RelaxedHoareLayer.complin_mono_under (Mws slx si n) _
             (RelaxedHoareLayer.ModLTS VEF (@idF (F2 slx)))
             _ (@initial_tagged_module (F2 slx) (F2 slx) VEF (A0, []))).
    - intros u Hu. apply RelaxedHoareLayer.modlts_paths in Hu. apply RelaxedHoareLayer.modlts_paths.
      exact (RelaxedHoareSLLRARead.RelaxedHoareSLLRARead.sllra_complin slx twn (fun _ _ H => H) u Hu).
    - intros s Hs. apply (RelaxedHoareWSLRAProof.RelaxedHoareWSLRAProof.ws_complin si n). apply Hab. exact Hs.
  Qed.

  (** The same under the general statement [absorb_stmt]. *)
  Corollary ws_over_sllra_of_absorb_stmt :
    absorb_stmt -> forall si n,
    RCompLin (Mws slx si n) (RelaxedHoareLayer.ModLTS VES (M2w slx twn))
      (@initial_tagged_module E_L (F2 slx) VES (regs0, [])) (VF_WS si) vws_init.
  Proof. intros Hab si n. exact (ws_over_sllra_of_absorb si n (absorb_hyp_of_absorb Hab si n)). Qed.

  (** The interface link, at the level of the step machine: a write that
      the WS machine of thread [t] issues targets the caller's own
      instance [Pos.to_nat t], whose writer is [t], so it passes the guard
      [Pos.eqb t (twn i)] of [M2w slx twn].  (Reads are not guarded.) *)
  Lemma ws_write_guard n t v st :
    match wsnext n (Pos.to_nat t) v st with
    | SCall op _ _ => forall i vx vy, op = fW i vx vy -> i = Pos.to_nat t /\ twn i = t /\ Pos.eqb t (twn i) = true
    | SDone _ => True
    end.
  Proof.
    generalize (wsnext_shape n (Pos.to_nat t) v st).
    destruct (wsnext n (Pos.to_nat t) v st) as [r | op dix k]; [intros _; exact Logic.I |].
    intros [_ [-> | (j & ->)]] i vx vy Heq; [| discriminate Heq].
    injection Heq as <- _ _. rewrite twn_inst. split; [reflexivity | split; [reflexivity | apply Pos.eqb_refl]].
  Qed.

  (** ** Part 2. Copy-cat responses *)

  Section CopyCatResponses.
    Context {F : RelaxedSig.t} (V : LTS F).

    Definition cc_is_res (e : ThreadEvent F) : Prop :=
      match te_ev F e with ResEv _ _ _ => True | InvEv _ _ => False end.

    (** [e] with handle [h']. *)
    Definition cc_rehandle (h' : RelaxedSig.handle F) (e : ThreadEvent F) : ThreadEvent F :=
      Build_ThreadEvent (te_tid F e)
        (match te_ev F e with InvEv _ o => InvEv h' o | ResEv _ o r => ResEv h' o r end).

    (** The committed response of every active call is queued for that
        call, or is in the emitted underlay trace [U]. *)
    Definition CCRes (c : @TaggedModuleConfig F F V) (U : list (ThreadEvent F)) : Prop :=
      forall e, In e (tm_calls c) ->
        match ce_cell F e with
        | ActiveCall o r =>
            (exists h', In (Build_TaggedScheduledEvent (call_key e) (cc_res_ev (ce_tid F e) h' o r)) (tm_queue c)) \/
            (exists h', In (Build_ThreadEvent (ce_tid F e) (ResEv h' o r)) U)
        | DeadCall => True
        end.

    Lemma ccres_step ev c c' U :
      module_step_tagged V (@idF F) ev c c' -> CCRes c U ->
      CCRes c' (U ++ ViewLHL.underlay_events [ev]) /\
      (forall e, In e (overlay_events [ev]) -> cc_is_res e -> exists h', In (cc_rehandle h' e) U).
    Proof.
      destruct 1 as [t h op q calls Q used trace ret Hcf Hprod Hft
                    | cand q q' calls Q Q' used Hsel Hlts
                    | t h op ret q calls calls' Q used Hfin Hdone];
        intros Hc; unfold CCRes in *; cbn [tm_calls tm_queue ViewLHL.underlay_events flat_map app] in Hc |- *.
      - destruct (cc_trace t op trace ret Hprod) as (u & ->). rewrite app_nil_r. split.
        + intros e [<- | He].
          * cbn [ce_cell call_key ce_tid ce_handle]. left. exists u. apply in_or_app. right.
            unfold schedule_trace_tagged. cbn [map]. right. left. reflexivity.
          * generalize (Hc e He). destruct (ce_cell F e) as [o r |]; [| intros _; exact Logic.I].
            intros [(h' & Hq) | Hu]; [left; exists h'; apply in_or_app; left; exact Hq | right; exact Hu].
        + intros e [<- | []] Hr. destruct Hr.
      - destruct (select_frontier_tagged_split _ _ _ Hsel) as (pre & post & HQ & HQ' & _). split.
        + intros e He. generalize (Hc e He). destruct (ce_cell F e) as [o r |]; [| intros _; exact Logic.I].
          intros [(h' & Hq) | (h' & Hu)].
          * rewrite HQ in Hq. apply in_app_or in Hq as [Hq | [Heq | Hq]].
            -- left. exists h'. rewrite HQ'. apply in_or_app. left. exact Hq.
            -- right. exists h'. apply in_or_app. right. rewrite Heq. left. reflexivity.
            -- left. exists h'. rewrite HQ'. apply in_or_app. right. exact Hq.
          * right. exists h'. apply in_or_app. left. exact Hu.
        + intros e [].
      - rewrite app_nil_r. split.
        + intros e He. destruct (RelaxedGSim.finish_back _ _ _ _ _ _ _ Hfin He) as [He' | ->];
            [exact (Hc e He') | exact Logic.I].
        + intros e [<- | []] _. pose proof (RelaxedGSim.finish_src _ _ _ _ _ _ Hfin) as Hsrc.
          generalize (Hc _ Hsrc). cbn [ce_cell call_key ce_tid ce_handle].
          intros [(h' & Hq) | (h' & Hu)].
          * exfalso. apply Hdone.
            change (t, h) with (@ts_owner F F (Build_TaggedScheduledEvent (t, h) (cc_res_ev t h' op ret))).
            apply in_map. exact Hq.
          * exists h'. exact Hu.
    Qed.

    Lemma ccres_exec c evs c' U :
      module_execution_tagged V (@idF F) c evs c' -> CCRes c U ->
      forall e, In e (overlay_events evs) -> cc_is_res e ->
        exists h', In (cc_rehandle h' e) (U ++ ViewLHL.underlay_events evs).
    Proof.
      intros Hex. revert U.
      induction Hex as [c | c1 c2 c3 ev evs Hst Hex IH]; intros U Hc e He Hr; [destruct He |].
      destruct (ccres_step ev c1 c2 U Hst Hc) as [Hc2 Hev].
      rewrite overlay_events_cons in He. apply in_app_or in He as [He | He].
      - destruct (Hev e He Hr) as (h' & Hin). exists h'. apply in_or_app. left. exact Hin.
      - destruct (IH (U ++ ViewLHL.underlay_events [ev]) Hc2 e He Hr) as (h' & Hin).
        exists h'. rewrite <- app_assoc in Hin.
        replace (ViewLHL.underlay_events (ev :: evs))
          with (ViewLHL.underlay_events [ev] ++ ViewLHL.underlay_events evs) by (destruct ev; reflexivity).
        exact Hin.
    Qed.

    (** Every overlay response of a copy-cat execution repeats, up to its
        handle, a response of the execution's underlay trace. *)
    Theorem cc_res_emitted (v0 : State V) evs c :
      module_execution_tagged V (@idF F) (initial_tagged_module V v0) evs c ->
      forall e, In e (overlay_events evs) -> cc_is_res e ->
        exists h', In (cc_rehandle h' e) (ViewLHL.underlay_events evs).
    Proof.
      intros Hex e He Hr.
      assert (H0 : CCRes (initial_tagged_module V v0) []) by (intros e' []).
      exact (ccres_exec _ _ _ [] Hex H0 e He Hr).
    Qed.
  End CopyCatResponses.

  (** ** Part 3. The strong specification and the negative *)

  (** The strong specification: a response returns exactly the published
      set (as a set). *)
  Definition vws_strong_step {si : WSOp -> WSOp -> Prop} (ev : ThreadEvent (F_WS si)) (pub pub' : list nat) : Prop :=
    match te_ev _ ev with
    | InvEv _ o => pub' = ws_arg o :: pub
    | ResEv _ o r => In (ws_arg o) r /\ incl r pub /\ incl pub r /\ pub' = pub
    end.

  Definition VF_WS_strong (si : WSOp -> WSOp -> Prop) : LTS (F_WS si) :=
    {| State := list nat; Step := @vws_strong_step si; Error := fun _ _ => False |}.

  Lemma vws_strong_res_iff si t h v (r pub pub' : list nat) :
    Step (VF_WS_strong si) (Build_ThreadEvent t (@ResEv (F_WS si) h (ws v) r)) pub pub' <->
    In v r /\ incl r pub /\ incl pub r /\ pub' = pub.
  Proof. reflexivity. Qed.

  (** The strong specification refines the weak one. *)
  Lemma vws_strong_weak si ev (pub pub' : list nat) : Step (VF_WS_strong si) ev pub pub' -> Step (VF_WS si) ev pub pub'.
  Proof.
    destruct ev as [t [h o | h o r]]; cbn; [intros H; exact H |].
    intros (H1 & H2 & _ & H4). split; [exact H1 | split; [exact H2 | exact H4]].
  Qed.

  Lemma strong_path_weak si (p : list nat) u (p' : list nat) :
    vf_path (VF_WS_strong si) p u p' -> vf_path (VF_WS si) p u p'.
  Proof.
    induction 1 as [p | p ev p1 u p' Hs Hp IH]; [constructor |].
    econstructor; [exact (vws_strong_weak si ev p p1 Hs) | exact IH].
  Qed.

  Corollary strong_rtraces_weak si s : RTraces (VF_WS_strong si) vws_init s -> RTraces (VF_WS si) vws_init s.
  Proof.
    apply RelaxedHoareLayer.rtraces_mono. intros u (p' & Hp). exists p'. exact (strong_path_weak si _ _ _ Hp).
  Qed.

  (** The result of a response event. *)
  Definition ws_res {si : WSOp -> WSOp -> Prop} (e : ThreadEvent (F_WS si)) : option (list nat) :=
    match te_ev _ e with ResEv _ _ r => Some r | InvEv _ _ => None end.

  Lemma strong_step_mono si ev (p p' : list nat) : Step (VF_WS_strong si) ev p p' -> incl p p'.
  Proof.
    destruct ev as [t [h o | h o r]]; cbn.
    - intros -> x Hx. right. exact Hx.
    - intros (_ & _ & _ & ->) x Hx. exact Hx.
  Qed.

  (** Every response result on a path contains the state at its start. *)
  Lemma strong_path_ge si (p : list nat) u (p' : list nat) :
    vf_path (VF_WS_strong si) p u p' ->
    forall e r, In e u -> ws_res e = Some r -> incl p r.
  Proof.
    induction 1 as [p | p ev p1 u p' Hs Hp IH]; intros e r He Hr; [destruct He |].
    destruct He as [<- | He].
    - destruct ev as [t [h o | h o r']]; cbn in Hr; [discriminate Hr |]. injection Hr as <-.
      cbn in Hs. destruct Hs as (_ & _ & Hpr & _). exact Hpr.
    - intros x Hx. apply (IH e r He Hr). exact (strong_step_mono si ev p p1 Hs x Hx).
  Qed.

  (** Along a path of the strong specification, response results form a
      chain under [incl]. *)
  Lemma strong_path_chain si (p : list nat) u (p' : list nat) :
    vf_path (VF_WS_strong si) p u p' ->
    forall e1 e2 r1 r2, In e1 u -> In e2 u -> ws_res e1 = Some r1 -> ws_res e2 = Some r2 ->
      incl r1 r2 \/ incl r2 r1.
  Proof.
    induction 1 as [p | p ev p1 u p' Hs Hp IH]; intros e1 e2 r1 r2 He1 He2 Hr1 Hr2; [destruct He1 |].
    assert (Hhead : forall e r, ev = e -> ws_res e = Some r -> incl r p1).
    { intros e r <- Hr. destruct ev as [t [h o | h o r']]; cbn in Hr; [discriminate Hr |]. injection Hr as <-.
      cbn in Hs. destruct Hs as (_ & Hrp & _ & ->). exact Hrp. }
    destruct He1 as [E1 | He1]; destruct He2 as [E2 | He2].
    - left. subst e1 e2. rewrite Hr1 in Hr2. injection Hr2 as ->. intros x Hx. exact Hx.
    - left. intros x Hx. apply (strong_path_ge si p1 u p' Hp e2 r2 He2 Hr2). exact (Hhead e1 r1 E1 Hr1 x Hx).
    - right. intros x Hx. apply (strong_path_ge si p1 u p' Hp e1 r1 He1 Hr1). exact (Hhead e2 r2 E2 Hr2 x Hx).
    - exact (IH e1 e2 r1 r2 He1 He2 Hr1 Hr2).
  Qed.

  (** The weak outcome of [ws_exec_b] is not a copy-cat trace over the
      strong specification: the results [[a]] and [[b]] are not
      comparable. *)
  Theorem ws_b_not_strong si a b : a <> b -> ~ RTraces (VF_WS_strong si) vws_init (ws_b_trace si a b).
  Proof.
    intros Hab (evs & c & Hex & Hov).
    pose proof (ViewLHL.exec_underlay_path (@idF (F_WS si)) (VF_WS_strong si) _ _ _ Hex) as Hp.
    assert (He1 : In (Build_ThreadEvent 1%positive (@ResEv (F_WS si) 0 (ws a) [a])) (overlay_events evs))
      by (rewrite Hov; right; right; right; left; reflexivity).
    assert (He2 : In (Build_ThreadEvent 2%positive (@ResEv (F_WS si) 1 (ws b) [b])) (overlay_events evs))
      by (rewrite Hov; right; right; left; reflexivity).
    destruct (cc_res_emitted (VF_WS_strong si) vws_init evs c Hex _ He1 Logic.I) as (h1 & H1).
    destruct (cc_res_emitted (VF_WS_strong si) vws_init evs c Hex _ He2 Logic.I) as (h2 & H2).
    destruct (strong_path_chain si _ _ _ Hp _ _ [a] [b] H1 H2 eq_refl eq_refl) as [Hi | Hi].
    - exact (proj1 (ws_b_incomparable a b Hab) Hi).
    - exact (proj2 (ws_b_incomparable a b Hab) Hi).
  Qed.

  (** The WS module over [EI δF] has a complete trace that meets the weak
      specification but not the strong one. *)
  Theorem ws_not_strong si a b :
    a <> b ->
    MTraces VEF (Mws slx si 2) (A0, []) (ws_b_trace si a b) /\
    PrefixView.complete (ws_b_trace si a b) /\
    RTraces (VF_WS si) vws_init (ws_b_trace si a b) /\
    ~ RTraces (VF_WS_strong si) vws_init (ws_b_trace si a b).
  Proof.
    intros Hab. destruct (ws_exec_b si a b) as [Hm Hc].
    split; [exact Hm |]. split; [exact Hc |]. split; [exact (ws_b_rtraces si a b) |].
    exact (ws_b_not_strong si a b Hab).
  Qed.

  Corollary ws_not_strong_complin si :
    ~ RCompLin (Mws slx si 2) VEF (A0, []) (VF_WS_strong si) vws_init.
  Proof.
    intros HC. destruct (ws_not_strong si 0 1 ltac:(discriminate)) as (Hm & _ & _ & Hn).
    exact (Hn (HC _ Hm)).
  Qed.

  (** Side by side, at [n = 2]: copy-cat inclusion into the weak
      specification holds, into the strong one it fails. *)
  Corollary ws_weak_not_strong si :
    RCompLin (Mws slx si 2) VEF (A0, []) (VF_WS si) vws_init /\
    ~ RCompLin (Mws slx si 2) VEF (A0, []) (VF_WS_strong si) vws_init.
  Proof.
    split; [exact (RelaxedHoareWSLRAProof.RelaxedHoareWSLRAProof.ws_complin si 2) | exact (ws_not_strong_complin si)].
  Qed.

  (** Non-emptiness: one call that returns its own value is a strong
      trace. *)
  Local Ltac s_inv := cbn; reflexivity.
  Local Ltac s_res :=
    cbn; split; [left; reflexivity |
                 split; [let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; cbn in Hx |- *; tauto |
                         split; [let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; cbn in Hx |- *; tauto |
                                 reflexivity]]].

  Theorem ws_a_strong_rtraces si v : RTraces (VF_WS_strong si) vws_init (ws_a_trace si v).
  Proof.
    do 2 eexists. split.
    - eapply RelaxedModuleSemantics.tagged_module_execution_cons.
      { eapply RelaxedModuleSemantics.tagged_invoke with (t := 1%positive) (h := 0);
          [intros [] | exact (@RelaxedHoareCompLin.idF_produces (F_WS si) 1%positive 0 (ws v) [v]) |].
        split; [cbn; repeat constructor; cbn; intuition discriminate | intros key _ []]. }
      cbn [app RelaxedModuleSemantics.schedule_trace_tagged map].
      m_step (wk si 1%positive 0) (@RelaxedHoareCompLin.cc_inv_ev (F_WS si) 1%positive 0 (ws v)) m_here s_inv.
      m_step (wk si 1%positive 0) (@RelaxedHoareCompLin.cc_res_ev (F_WS si) 1%positive 0 (ws v) [v]) m_here s_res.
      m_return (ws v).
      apply RelaxedModuleSemantics.tagged_module_execution_refl.
    - reflexivity.
  Qed.
End RelaxedHoareWSLRAComp.
