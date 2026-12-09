(** * RelaxedHoareAbsorbUse: the absorption statement of
      [RelaxedHoareWSLRAComp] holds, the write-snapshot client composes
      with both SeqLock modules, the composition holds over every
      underlay implementation of the LRA memory presentation [EI δS],
      and the case studies of Prop. [prop:rlhl-case-paper] hold over
      every underlay implementation of their underlay presentations

    [RelaxedHoareWSLRAComp] and [RelaxedHoareSLTKOOTA] compose the
    write-snapshot (WS) client with the LRA SeqLock module and with the
    ticket-lock SeqLock module under the absorption statement
    [RelaxedHoareWSLRAComp.absorb_stmt].  This file proves that
    statement from the generic absorption theorem
    [RelaxedHoareAbsorbProof.absorb] (absorption holds for every
    [CCClosed] middle layer and every module), derives the two
    compositions with no hypothesis from
    [RelaxedHoareAbsorbProof.rcomplin_vcomp], and transfers the SeqLock
    modules, the WS client and their compositions to every underlay
    implementation ([RelaxedHoareAbsorbProof.VerImpl]).  It states the
    four items of Prop. [prop:rlhl-case-paper] (Counter_xy, the
    seqcount SeqLock, the WHW queue and the [SB] client) over every
    underlay implementation of their effect-at-invocation underlay
    presentations.

    ** Results

    - [absorb_stmt_holds : RelaxedHoareWSLRAComp.absorb_stmt]: for every
      [CCClosed] underlay [VF] and every module [M], running [M] over the
      copy-cat over [VF] adds no overlay trace.
      [absorb_hyp_holds si n]: its instance [RelaxedHoareWSLRAComp.absorb_hyp]
      ([VF := EI δF] from [(A0, [])], [M := Mws slx si n]), for every
      [si] and [n].
    - [ws_over_sllra si n]: [RCompLin] of the WS module [Mws slx si n]
      run over the LRA SeqLock module [M2w slx twn] over per-instance LRA
      memory [EI δS] from [(regs0, [])], into the weak write-snapshot
      specification [VF_WS si] from [vws_init], for every [si] and [n].
      It is [RelaxedHoareAbsorbProof.rcomplin_vcomp] applied to
      [RelaxedHoareAbsorb.ei_ccclosed] (the middle layer [EI δF] from
      [(A0, [])] is [CCClosed]),
      [RelaxedHoareSLLRARead.sllra_complin] and
      [RelaxedHoareWSLRAProof.ws_complin]; its statement is the
      conclusion of [RelaxedHoareWSLRAComp.ws_over_sllra_of_absorb].
    - [ws_over_sltk si n]: the same over the ticket-lock SeqLock module of
      [RelaxedHoareSLTKProg] ([RelaxedHoareSLTKRead.sltk_complin]); its
      statement is the conclusion of
      [RelaxedHoareSLTKOOTA.ws_over_sltk_of_absorb].
    - Every underlay implementation ([VerImpl]; an underlay
      implementation of [EI δ] from [(s0, [])] is an LTS [V] from [v]
      with [LPaths V v ⊆ RTraces (EI δ) (s0, [])]):
      - [sllra_verimpl si tw] and [sltk_verimpl si tw]: the LRA and the
        ticket-lock SeqLock modules [M2w si tw], for every [si ⊇ slx] and
        every writer assignment [tw], are verified from [EI δS] to
        [EI δF] over every underlay implementation of [EI δS].
        [ws_verimpl si n]: the WS module is verified from [EI δF] to
        [VF_WS si] over every underlay implementation of [EI δF].
      - [ws_over_sllra_impl si n V v] and [ws_over_sltk_impl si n V v]:
        for every underlay implementation [V] of the LRA memory [EI δS],
        the WS module run over the SeqLock module run over [V]
        copy-cat-refines [VF_WS si]
        ([RelaxedHoareAbsorbProof.verimpl_vcomp]).
        [ws_over_sllra_cc si n]: the instance [V := ModLTS (EI δS) idF],
        the copy-cat run over the LRA memory, which is the largest
        underlay implementation of [EI δS]
        ([RelaxedHoareAbsorbProof.cc_impl],
        [RelaxedHoareAbsorbProof.cc_impl_largest]).
    - [vf_ws_ccclosed si pub0]: the weak write-snapshot specification
      [VF_WS si] is [CCClosed] from every published set [pub0]
      ([RelaxedHoareAbsorbProof.blind_resloop_ccclosed]: it is
      handle-blind and its responses leave the state unchanged).  Its
      response chooses the returned view, so this middle layer is not
      effect-at-invocation.  [vf_ws_absorb] and [vf_ws_absorb_iff]:
      absorption over [VF_WS si], for every module.
    - The items of Prop. [prop:rlhl-case-paper], for every underlay
      implementation [V], [v] of the item's underlay presentation
      ([RelaxedHoareAbsorbProof.rcomplin_verimpl] and
      [RelaxedHoareAbsorbProof.obs_refinement_absorb], with
      [ei_ccclosed]):
      - (a) Counter_xy.  [cxy_verimpl]: [M_cxy] is verified from
        [EI δmem] to [EI δcxy], both from [(s00, [])]
        ([RelaxedHoareCounterXY.cxy_complin_ei]).  [cxy_rel_lin_impl]:
        every complete overlay trace of [M_cxy] over [V] is
        relaxed-linearizable to [seq_legal δcxy s00] under [by_counter]
        ([RelaxedHoareCounterXY.cxy_rel_lin]).
      - (b) The seqcount SeqLock of [RelaxedHoareSL2Prog].
        [sl2_verimpl rc si tw]: the writer-guarded module [M2w rc si tw]
        is verified from [EI δS] (from [(regs0, [])]) to [EI δF] (from
        [(A0, [])]), for every [si ⊇ slRA]
        ([RelaxedHoareSL2Read.sl2_complin]).
        [sl2_complin_unguarded_impl] and [sl2_rel_lin_unguarded_impl]:
        every overlay trace [s] of the unguarded module [M2 rc si] over
        [V] in which each [write_i] is invoked by [tw i] ([P1 tw s]) is a
        copy-cat trace over [EI δF] from [(A0, [])], and, when complete,
        is relaxed-linearizable to [seq_legal δF A0] under [si]
        ([RelaxedHoareSL2Read.sl2_complin_unguarded],
        [sl2_rel_lin_unguarded]).
      - (c) The WHW queue.  [whw_verimpl]: [Mwhw] is verified from
        [EI δRC] (from [(mem0, [])]) to [POQueueRD] from [poqr_init]
        ([WHWQTop.whw_complin]).  [whw_rel_lin_impl]: every complete
        overlay trace of [Mwhw] over [V] is relaxed-linearizable to [νQ]
        under the semi-independence relation [I(enq, deq)] of the queue
        ([WHWQTop.whw_rel_lin]).
      - (d) The client.  [sb_client_impl]: for every underlay
        implementation [V] of [EI δmem], no overlay trace of the waiting
        client [Mcl_si by_counter] run over [ModLTS V M_cxy] returns 0
        from both [SB CX] and [SB CY]
        ([RelaxedHoareAbsorbProof.verimpl_layer] with [cxy_verimpl], then
        [RelaxedHoareClientSB.sb_client_spec]).
      The hypothesis on [V] in each item is the conclusion of
      [RelaxedHoareAbsorbProof.rl_prefix_impl] for every [V] whose paths
      are [ViewLHL.rl_prefix] traces of the item's sequential underlay
      specification.

    ** K / S / P / R

    - K ([Print Assumptions], Rocq 9.3.0): every theorem of this file
      except [vf_ws_ccclosed] uses [Classical_Prop.classic] (from
      [RelaxedHoareAbsorbProof.absorb], and from the SeqLock, WS,
      Counter_xy and queue proofs); [cxy_rel_lin_impl],
      [sl2_rel_lin_unguarded_impl] and [whw_rel_lin_impl] also use
      [Eqdep.Eq_rect_eq.eq_rect_eq] (from the relaxed-linearizability
      theorems they apply); [vf_ws_ccclosed] is closed under the global
      context.
    - S: [ws_over_sllra] and [ws_over_sltk] hold for every [si] and
      [n]; [ws_over_sllra_impl] and [ws_over_sltk_impl] for every [si],
      [n] and every underlay implementation [V], [v] of [EI δS] from
      [(regs0, [])]; [sllra_verimpl] and [sltk_verimpl] for every
      [si ⊇ slx] and every [tw].  The items of
      Prop. [prop:rlhl-case-paper] hold for every underlay
      implementation [V], [v] of the item's presentation, of every
      state type, and every overlay trace (complete for the
      relaxed-linearizability conclusions); [sl2_verimpl],
      [sl2_complin_unguarded_impl] and [sl2_rel_lin_unguarded_impl] for
      every [rc], every [si ⊇ slRA] and every [tw]; [sb_client_impl] for
      all keys [k1], [k2].
    - P: [ws_over_sllra] and [ws_over_sltk] are the fixed-underlay
      copy-cat analogue of the first rule of Prop.
      [prop:vertical-composition] for the WS client over the SeqLock
      module (§[app:rlhl-lra-ws] of the TR): the WS client is verified
      over the presentation [EI δF] itself, and [CCClosed] lets it run
      over the SeqLock module.  [ws_over_sllra_impl] and
      [ws_over_sltk_impl] are the first rule in copy-cat form, over
      every underlay implementation of [EI δS].  [sllra_verimpl],
      [sltk_verimpl] and [ws_verimpl] transfer [RCompLin] results over
      [EI] to every underlay implementation, the step that Prop.
      [prop:rlhl-case-paper] takes for its case studies.  The items of
      that proposition: (a) [cxy_verimpl] and [cxy_rel_lin_impl];
      (b) [sl2_complin_unguarded_impl] and [sl2_rel_lin_unguarded_impl],
      with [P1 tw] as the guard of Thm. [thm:seqlock];
      (c) [whw_rel_lin_impl]; (d) [sb_client_impl].  The underlay
      contract ν' ⊑ ν_E is stated as copy-cat refinement of the
      presentation [EI δ] of ν_E ([RelaxedHoareAbsorbProof.rl_prefix_impl]
      derives it from [ViewLHL.rl_prefix]), and the copy-cat inclusions
      of (a) and (b) conclude in the copy-cat over the presentations
      [EI δcxy] and [EI δF], the form in which Rocq states
      Thm. [thm:cxy](1) and Thm. [thm:seqlock](a).
    - R: the write-snapshot client, verified against the SeqLock
      specification, meets the weak write-snapshot specification when it
      runs over either SeqLock module, over every underlay
      implementation of the LRA memory presentation; the case studies
      of Prop. [prop:rlhl-case-paper] hold over every underlay
      implementation of their underlay presentations. *)

From Stdlib Require Import List PArith.PArith.
Require Import models.EffectSignatures.
Require Import models.RelaxedSignature.
Require Import models.LinCCAL.
Require Import models.simlin.RelaxedLTS.
Require Import models.simlin.RelaxedLang.
Require Import models.simlin.RelaxedSemantics.
Require Import models.simlin.RelaxedModuleSemantics.
Require Import models.simlin.RelaxedHoareSpec.
Require Import models.simlin.RelaxedHoareCompLin.
Require Import models.simlin.RelaxedHoareLayer.
Require Import models.simlin.RelaxedHoareAbsorb.
Require Import models.simlin.RelaxedHoareAbsorbProof.
Require Import examples.Relaxed.RelaxedHoareSLLRAProg.
Require Import examples.Relaxed.RelaxedHoareSLTKProg.
Require Import examples.Relaxed.RelaxedHoareWSLRAProg.
Require Import examples.Relaxed.RelaxedHoareSLLRARead.
Require Import examples.Relaxed.RelaxedHoareSLTKRead.
Require Import examples.Relaxed.RelaxedHoareWSLRAProof.
Require Import examples.Relaxed.RelaxedHoareWSLRAComp.
Require Import examples.Relaxed.RelaxedHoareSLTKOOTA.
Require Import models.simlin.RelaxedTraceLin.
Require Import models.view.PrefixView.
Require Import examples.Relaxed.RelaxedHoareCounterXY.
Require Import examples.Relaxed.RelaxedHoareClientSB.
Require Import examples.Relaxed.RelaxedHoareSL2Prog.
Require Import examples.Relaxed.RelaxedHoareSL2Read.
Require Import examples.Relaxed.WHWQ.WHWQSpec.
Require Import examples.Relaxed.WHWQ.POQueueR.
Require Import examples.Relaxed.WHWQ.POQueueRD.
Require Import examples.Relaxed.WHWQ.WHWQProg.
Require Import examples.Relaxed.WHWQ.WHWQTop.

Import ListNotations.

Module RelaxedHoareAbsorbUse.
  Import LinCCALBase.
  Import RelaxedSig.
  Import RelaxedLTSSpec.
  Import RelaxedLang.
  Import RelaxedModuleSemantics.
  Import RelaxedHoareCompLin.
  Import RelaxedHoareLayer.
  Import RelaxedHoareAbsorb.

  Module AP := RelaxedHoareAbsorbProof.RelaxedHoareAbsorbProof.
  Module WSC := RelaxedHoareWSLRAComp.RelaxedHoareWSLRAComp.
  Module TKO := RelaxedHoareSLTKOOTA.RelaxedHoareSLTKOOTA.
  Module WSP := RelaxedHoareWSLRAProg.RelaxedHoareWSLRAProg.
  Module SLP := RelaxedHoareSLLRAProg.RelaxedHoareSLLRAProg.
  Module TKP := RelaxedHoareSLTKProg.RelaxedHoareSLTKProg.
  Module SLR := RelaxedHoareSLLRARead.RelaxedHoareSLLRARead.
  Module TKR := RelaxedHoareSLTKRead.RelaxedHoareSLTKRead.
  Module WSPf := RelaxedHoareWSLRAProof.RelaxedHoareWSLRAProof.
  Module CXY := RelaxedHoareCounterXY.RelaxedHoareCounterXY.
  Module CSB := RelaxedHoareClientSB.RelaxedHoareClientSB.
  Module S2P := RelaxedHoareSL2Prog.RelaxedHoareSL2Prog.
  Module S2R := RelaxedHoareSL2Read.RelaxedHoareSL2Read.
  Module WQS := WHWQSpec.WHWQSpec.
  Module WQR := POQueueR.POQueueR.
  Module WQD := POQueueRD.POQueueRD.
  Module WQP := WHWQProg.WHWQProg.
  Module WQT := WHWQTop.WHWQTop.

  (** ** The absorption statement *)

  Theorem absorb_stmt_holds : WSC.absorb_stmt.
  Proof. intros F G VF v0 M s Hcl Hs. exact (AP.absorb VF v0 M s Hcl Hs). Qed.

  Corollary absorb_hyp_holds si n : WSC.absorb_hyp si n.
  Proof. exact (WSC.absorb_hyp_of_absorb absorb_stmt_holds si n). Qed.

  (** ** The write-snapshot client over the two SeqLock modules

      Relaxed vertical composition over the [CCClosed] middle layer
      [EI δF] from [(A0, [])]. *)

  (** Over the LRA SeqLock module [M2w slx twn] of
      [RelaxedHoareSLLRAProg], run over [EI δS] from [(regs0, [])]. *)
  Theorem ws_over_sllra si n :
    RCompLin (WSP.Mws SLP.slx si n)
      (ModLTS (RelaxedHoareSpec.EI (F := SLP.E_L) SLP.δS) (SLP.M2w SLP.slx WSP.twn))
      (@initial_tagged_module SLP.E_L (SLP.F2 SLP.slx) (RelaxedHoareSpec.EI (F := SLP.E_L) SLP.δS)
         (SLP.regs0, []))
      (WSP.VF_WS si) WSP.vws_init.
  Proof.
    exact (AP.rcomplin_vcomp _ _ _ _ _ _ _ _ (ei_ccclosed (F := SLP.F2 SLP.slx) SLP.δF SLP.A0)
             (SLR.sllra_complin SLP.slx WSP.twn (fun _ _ H => H)) (WSPf.ws_complin si n)).
  Qed.

  (** Over the ticket-lock SeqLock module [M2w slx twn] of
      [RelaxedHoareSLTKProg], run over its [EI δS] from [(regs0, [])]. *)
  Theorem ws_over_sltk si n :
    RCompLin (WSP.Mws TKP.slx si n)
      (ModLTS (RelaxedHoareSpec.EI (F := TKP.E_L) TKP.δS) (TKP.M2w TKP.slx WSP.twn))
      (@initial_tagged_module TKP.E_L (TKP.F2 TKP.slx) (RelaxedHoareSpec.EI (F := TKP.E_L) TKP.δS)
         (TKP.regs0, []))
      (WSP.VF_WS si) WSP.vws_init.
  Proof.
    exact (AP.rcomplin_vcomp _ _ _ _ _ _ _ _ (ei_ccclosed (F := TKP.F2 TKP.slx) TKP.δF TKP.A0)
             (TKR.sltk_complin TKP.slx WSP.twn (fun _ _ H => H)) (WSPf.ws_complin si n)).
  Qed.

  (** ** Every underlay implementation

      The SeqLock modules and the WS module are verified over every
      underlay implementation of their effect-at-invocation interfaces
      ([AP.rcomplin_verimpl] with [ei_ccclosed]). *)

  Theorem sllra_verimpl si tw : (forall o o', SLP.slx o o' -> si o o') ->
    AP.VerImpl (SLP.M2w si tw) (RelaxedHoareSpec.EI (F := SLP.E_L) SLP.δS) (SLP.regs0, [])
      (RelaxedHoareSpec.EI (F := SLP.F2 si) SLP.δF) (SLP.A0, []).
  Proof.
    intros Hsi.
    exact (AP.rcomplin_verimpl _ _ _ _ _ (ei_ccclosed (F := SLP.E_L) SLP.δS SLP.regs0) (SLR.sllra_complin si tw Hsi)).
  Qed.

  Theorem sltk_verimpl si tw : (forall o o', TKP.slx o o' -> si o o') ->
    AP.VerImpl (TKP.M2w si tw) (RelaxedHoareSpec.EI (F := TKP.E_L) TKP.δS) (TKP.regs0, [])
      (RelaxedHoareSpec.EI (F := TKP.F2 si) TKP.δF) (TKP.A0, []).
  Proof.
    intros Hsi.
    exact (AP.rcomplin_verimpl _ _ _ _ _ (ei_ccclosed (F := TKP.E_L) TKP.δS TKP.regs0) (TKR.sltk_complin si tw Hsi)).
  Qed.

  Theorem ws_verimpl si n :
    AP.VerImpl (WSP.Mws SLP.slx si n) (RelaxedHoareSpec.EI (F := SLP.F2 SLP.slx) SLP.δF) (SLP.A0, [])
      (WSP.VF_WS si) WSP.vws_init.
  Proof.
    exact (AP.rcomplin_verimpl _ _ _ _ _ (ei_ccclosed (F := SLP.F2 SLP.slx) SLP.δF SLP.A0) (WSPf.ws_complin si n)).
  Qed.

  (** The WS module over the LRA SeqLock module over every underlay
      implementation [V] of the LRA memory [EI δS]. *)
  Theorem ws_over_sllra_impl si n (V : LTS SLP.E_L) (v : State V) :
    (forall u, LPaths V v u -> RTraces (RelaxedHoareSpec.EI (F := SLP.E_L) SLP.δS) (SLP.regs0, []) u) ->
    RCompLin (WSP.Mws SLP.slx si n) (ModLTS V (SLP.M2w SLP.slx WSP.twn)) (initial_tagged_module V v)
      (WSP.VF_WS si) WSP.vws_init.
  Proof.
    exact (AP.verimpl_vcomp _ _ _ _ _ _ _ _ (sllra_verimpl SLP.slx WSP.twn (fun _ _ H => H)) (ws_verimpl si n) V v).
  Qed.

  (** The WS module over the ticket-lock SeqLock module over every
      underlay implementation [V] of its [EI δS]. *)
  Theorem ws_over_sltk_impl si n (V : LTS TKP.E_L) (v : State V) :
    (forall u, LPaths V v u -> RTraces (RelaxedHoareSpec.EI (F := TKP.E_L) TKP.δS) (TKP.regs0, []) u) ->
    RCompLin (WSP.Mws TKP.slx si n) (ModLTS V (TKP.M2w TKP.slx WSP.twn)) (initial_tagged_module V v)
      (WSP.VF_WS si) WSP.vws_init.
  Proof.
    exact (AP.verimpl_vcomp _ _ _ _ _ _ _ _ (sltk_verimpl TKP.slx WSP.twn (fun _ _ H => H)) (ws_verimpl si n) V v).
  Qed.

  (** The instance [V := ModLTS (EI δS) idF]: the WS module over the LRA
      SeqLock module over the copy-cat run over the LRA memory. *)
  Corollary ws_over_sllra_cc si n :
    RCompLin (WSP.Mws SLP.slx si n)
      (ModLTS (ModLTS (RelaxedHoareSpec.EI (F := SLP.E_L) SLP.δS) idF) (SLP.M2w SLP.slx WSP.twn))
      (initial_tagged_module (ModLTS (RelaxedHoareSpec.EI (F := SLP.E_L) SLP.δS) idF)
         (initial_tagged_module (RelaxedHoareSpec.EI (F := SLP.E_L) SLP.δS) (SLP.regs0, [])))
      (WSP.VF_WS si) WSP.vws_init.
  Proof. exact (ws_over_sllra_impl si n _ _ (AP.cc_impl _ _)). Qed.

  (** ** The weak write-snapshot specification is [CCClosed]

      [VF_WS si] chooses the returned view at the response, so it is not
      an effect-at-invocation presentation; it is handle-blind and its
      responses leave the published set unchanged. *)

  Theorem vf_ws_ccclosed si (pub0 : list nat) : CCClosed (WSP.VF_WS si) pub0.
  Proof.
    apply AP.blind_resloop_ccclosed.
    - split; intros; exact H.
    - intros [t [h o | h o r]] v v' Hres Hs; [destruct Hres |]. cbn in Hs. destruct Hs as (_ & _ & ->). reflexivity.
  Qed.

  (** Absorption over the weak write-snapshot specification, for every
      module. *)
  Corollary vf_ws_absorb si (pub0 : list nat) {G : RelaxedSig.t} (M : RelaxedModuleImpl (WSP.F_WS si) G) s :
    MTraces (ModLTS (WSP.VF_WS si) idF) M (initial_tagged_module (WSP.VF_WS si) pub0) s ->
    MTraces (WSP.VF_WS si) M pub0 s.
  Proof. exact (AP.absorb (WSP.VF_WS si) pub0 M s (vf_ws_ccclosed si pub0)). Qed.

  Corollary vf_ws_absorb_iff si (pub0 : list nat) {G : RelaxedSig.t} (M : RelaxedModuleImpl (WSP.F_WS si) G) s :
    MTraces (ModLTS (WSP.VF_WS si) idF) M (initial_tagged_module (WSP.VF_WS si) pub0) s <->
    MTraces (WSP.VF_WS si) M pub0 s.
  Proof. exact (AP.absorb_iff (WSP.VF_WS si) pub0 M s (vf_ws_ccclosed si pub0)). Qed.

  (** ** The case studies of Prop. [prop:rlhl-case-paper] over every
      underlay implementation

      Each item is verified over an effect-at-invocation presentation
      [EI δ] from [(s0, [])]; [AP.rcomplin_verimpl] with [ei_ccclosed]
      carries the copy-cat inclusion to every underlay implementation of
      [EI δ], and [AP.obs_refinement_absorb] carries the
      relaxed-linearizability conclusions. *)

  (** (a) Counter_xy over the two-location cell [EI δmem]. *)
  Theorem cxy_verimpl :
    AP.VerImpl CXY.M_cxy (RelaxedHoareSpec.EI CXY.δmem) (CXY.s00, [])
      (@RelaxedHoareSpec.EI CXY.FC CXY.MSt CXY.δcxy) (CXY.s00, []).
  Proof. exact (AP.rcomplin_verimpl _ _ _ _ _ (ei_ccclosed (F := CXY.EM) CXY.δmem CXY.s00) CXY.cxy_complin_ei). Qed.

  Theorem cxy_rel_lin_impl (V : LTS CXY.EM) (v : State V) :
    (forall u, LPaths V v u -> RTraces (RelaxedHoareSpec.EI CXY.δmem) (CXY.s00, []) u) ->
    forall s, MTraces V CXY.M_cxy v s -> PrefixView.complete s ->
      RelaxedTraceLin.rel_lin (@PrefixView.sel CXY.FC) s CXY.by_counter
        (@RelaxedHoareSpec.seq_legal CXY.FC CXY.MSt CXY.δcxy CXY.s00).
  Proof.
    intros HV s Hs. apply CXY.cxy_rel_lin.
    exact (AP.obs_refinement_absorb _ _ _ _ _ (ei_ccclosed (F := CXY.EM) CXY.δmem CXY.s00) HV s Hs).
  Qed.

  (** (b) The seqcount SeqLock over [EI δS]: the writer-guarded module
      [M2w rc si tw], and the unguarded module [M2 rc si] on the traces
      in which only [tw i] writes instance [i] ([P1 tw]), for every
      [si ⊇ slRA]. *)
  Theorem sl2_verimpl rc si tw : (forall o o', S2P.slRA o o' -> si o o') ->
    AP.VerImpl (S2P.M2w rc si tw) (RelaxedHoareSpec.EI (F := S2P.E_S rc) S2P.δS) (S2P.regs0, [])
      (RelaxedHoareSpec.EI (F := S2P.F2 si) S2P.δF) (S2P.A0, []).
  Proof.
    intros Hsi.
    exact (AP.rcomplin_verimpl _ _ _ _ _ (ei_ccclosed (F := S2P.E_S rc) S2P.δS S2P.regs0) (S2R.sl2_complin rc si tw Hsi)).
  Qed.

  Theorem sl2_complin_unguarded_impl rc si tw (V : LTS (S2P.E_S rc)) (v : State V) :
    (forall o o', S2P.slRA o o' -> si o o') ->
    (forall u, LPaths V v u -> RTraces (RelaxedHoareSpec.EI (F := S2P.E_S rc) S2P.δS) (S2P.regs0, []) u) ->
    forall s, MTraces V (S2P.M2 rc si) v s -> S2P.P1 tw s ->
      RTraces (RelaxedHoareSpec.EI (F := S2P.F2 si) S2P.δF) (S2P.A0, []) s.
  Proof.
    intros Hsi HV s Hs. apply (S2R.sl2_complin_unguarded rc si tw s Hsi).
    exact (AP.obs_refinement_absorb _ _ _ _ _ (ei_ccclosed (F := S2P.E_S rc) S2P.δS S2P.regs0) HV s Hs).
  Qed.

  Theorem sl2_rel_lin_unguarded_impl rc si tw (V : LTS (S2P.E_S rc)) (v : State V) :
    (forall o o', S2P.slRA o o' -> si o o') ->
    (forall u, LPaths V v u -> RTraces (RelaxedHoareSpec.EI (F := S2P.E_S rc) S2P.δS) (S2P.regs0, []) u) ->
    forall s, MTraces V (S2P.M2 rc si) v s -> S2P.P1 tw s -> PrefixView.complete s ->
      RelaxedTraceLin.rel_lin (@PrefixView.sel (S2P.F2 si)) s si
        (RelaxedHoareSpec.seq_legal (F := S2P.F2 si) S2P.δF S2P.A0).
  Proof.
    intros Hsi HV s Hs. apply (S2R.sl2_rel_lin_unguarded rc si tw s Hsi).
    exact (AP.obs_refinement_absorb _ _ _ _ _ (ei_ccclosed (F := S2P.E_S rc) S2P.δS S2P.regs0) HV s Hs).
  Qed.

  (** (c) The weak Herlihy-Wing queue over the register file [EI δRC]. *)
  Theorem whw_verimpl :
    AP.VerImpl WQP.Mwhw (RelaxedHoareSpec.EI WQS.δRC) (WQS.mem0, [])
      (@WQD.POQueueRD positive) (@WQR.poqr_init positive).
  Proof. exact (AP.rcomplin_verimpl _ _ _ _ _ (ei_ccclosed (F := WQS.ERC) WQS.δRC WQS.mem0) WQT.whw_complin). Qed.

  Theorem whw_rel_lin_impl (V : LTS WQS.ERC) (v : State V) :
    (forall u, LPaths V v u -> RTraces (RelaxedHoareSpec.EI WQS.δRC) (WQS.mem0, []) u) ->
    forall s, MTraces V WQP.Mwhw v s -> PrefixView.complete s ->
      RelaxedTraceLin.rel_lin (@PrefixView.sel (WQS.FQ positive)) s
        (RelaxedSig.semi_independent (WQS.FQ positive)) (WQS.νQ positive).
  Proof.
    intros HV s Hs. apply WQT.whw_rel_lin.
    exact (AP.obs_refinement_absorb _ _ _ _ _ (ei_ccclosed (F := WQS.ERC) WQS.δRC WQS.mem0) HV s Hs).
  Qed.

  (** (d) The waiting [SB] client over Counter_xy over every underlay
      implementation [V] of [EI δmem]: no overlay trace of
      [Mcl_si by_counter] run over [ModLTS V M_cxy] returns 0 from both
      [SB CX] and [SB CY] ([AP.verimpl_layer], then
      [RelaxedHoareClientSB.sb_client_spec]). *)
  Theorem sb_client_impl (V : LTS CXY.EM) (v : State V) :
    (forall u, LPaths V v u -> RTraces (RelaxedHoareSpec.EI CXY.δmem) (CXY.s00, []) u) ->
    forall s (k1 k2 : CallKey CSB.GS),
      MTraces (ModLTS V CXY.M_cxy) (CSB.Mcl_si CXY.by_counter) (initial_tagged_module V v) s ->
      In (Build_ThreadEvent (fst k1) (@ResEv CSB.GS (snd k1) (CSB.SB CXY.CX) 0)) s ->
      In (Build_ThreadEvent (fst k2) (@ResEv CSB.GS (snd k2) (CSB.SB CXY.CY) 0)) s -> False.
  Proof.
    intros HV s k1 k2 Hs. apply (CSB.sb_client_spec s k1 k2).
    exact (AP.obs_refinement_absorb _ _ _ _ _ (ei_ccclosed (F := CXY.FC) CXY.δcxy CXY.s00)
             (AP.verimpl_layer _ _ _ _ _ cxy_verimpl V v HV) s Hs).
  Qed.

End RelaxedHoareAbsorbUse.
