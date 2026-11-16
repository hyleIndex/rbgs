(** * Artifact checks for "Relaxed Linearizability"

    This file loads the files of every result in the claim map of
    [ARTIFACT.md], which follows the paper and its technical report (TR).
    It prints the axioms of each result, in paper order: 258
    results in 300 checks.  A result cited in several places in the
    paper and the TR is checked at each of them.

    Build:  make examples/ArtifactChecks.vo

    Building the file checks that every result named in [ARTIFACT.md]
    exists under its fully qualified name.  For each check, the output
    gives the line [Constant <fully qualified name>] (from [Locate]) and
    then the result of [Print Assumptions]: either [Closed under the global
    context] or the list of axioms.  [ARTIFACT.md], at the root of the
    repository, maps the paper results checked here to their files and
    theorem names, with these axioms.

    Axiom baseline: [Classical_Prop.classic] and
    [Eqdep.Eq_rect_eq.eq_rect_eq].  141 of the 258 results are closed.
    Two further groups of results list more:
    - the exchanger, the try-stack and the EB stack are proved over an
      abstract element type [A : Type], declared as a [Parameter]
      ([ExchangerTSO.ExchangerImplParam.A], [TryStackTSO.TryStackTSOImplParam.A],
      [EBStackTSO.EBStackTSOImpl.A]);
    - [WSSeqLockTower.ws_over_tso_CompLin], the composed write-snapshot
      tower, also uses [RelationalChoice.relational_choice],
      [ClassicalUniqueChoice.dependent_unique_choice] and
      [FunctionalExtensionality.functional_extensionality_dep], from the
      family and composition infrastructure.

    Labels in brackets are the LaTeX labels of the paper and of the TR;
    section and result numbers are those of the TR. *)

(* Soundness and the Rocq form of the thread-pool simulation *)
Require models.simlin.RelaxedModuleSemantics.
Require models.simlin.RelaxedGSim.
Require models.simlin.RelaxedHoareRun.
Require models.simlin.RelaxedHoareSound.
Require models.simlin.RelaxedHoareGSim.
Require models.simlin.RelaxedHoareCompLin.
Require models.simlin.RelaxedHoareCompLinSpec.
Require models.simlin.RelaxedHoareSpec.
Require models.simlin.RelaxedHoareLayer.
Require models.simlin.RelaxedHoareAbsorb.
Require models.simlin.RelaxedHoareLog.
Require models.simlin.RGILogic.
Require models.simlin.RGILogicSet.
Require models.simlin.RelaxedHoareInherit.
(* Views, ViewLift and stamped possibilities *)
Require models.view.PrefixView.
Require models.view.ViewLift.
Require models.view.ViewLiftTensor.
Require models.view.ViewLiftAdequacy.
Require models.view.ViewPossibility.
Require models.view.ViewLHL.
Require models.view.UnderlayRefinement.
(* Horizontal composition *)
Require examples.Relaxed.WindowComposition.
Require examples.Relaxed.WindowLink.
Require examples.Relaxed.WindowLinkTable.
Require examples.Relaxed.BracketedComposition.
Require examples.Relaxed.BracketedLink.
Require examples.Relaxed.SeqLockModule.
(* RLHL case studies: counter, seqcount SeqLock, WHW queue *)
Require examples.Relaxed.RelaxedHoareCounterXY.
Require examples.Relaxed.RelaxedHoareClientSB.
Require examples.Relaxed.RelaxedHoareChecks.
Require examples.Relaxed.RelaxedHoareSL2Exec.
Require examples.Relaxed.RelaxedHoareSL2Write.
Require examples.Relaxed.RelaxedHoareSL2Read.
Require examples.Relaxed.WHWQ.POQueueRD.
Require examples.Relaxed.WHWQ.WHWQExec.
Require examples.Relaxed.WHWQ.WHWQProof.
Require examples.Relaxed.WHWQ.WHWQDeq.
Require examples.Relaxed.WHWQ.WHWQTop.
(* RLHL: the SeqLocks over local release-acquire memory and their client *)
Require examples.Relaxed.RelaxedHoareSLLRAMP.
Require examples.Relaxed.RelaxedHoareSLLRAOOTA.
Require examples.Relaxed.RelaxedHoareWSLRAProof.
Require examples.Relaxed.RelaxedHoareWSLRAComp.
Require examples.Relaxed.RelaxedHoareSLTKProg.
Require examples.Relaxed.RelaxedHoareSLTKExec.
Require examples.Relaxed.RelaxedHoareSLTKInv.
Require examples.Relaxed.RelaxedHoareSLTKWrite.
Require examples.Relaxed.RelaxedHoareSLTKRead.
Require examples.Relaxed.RelaxedHoareSLTKMP.
Require examples.Relaxed.RelaxedHoareSLTKOOTA.
(* VLHL case studies *)
Require examples.View.TicketTowerLock.
Require examples.View.TicketTowerSeqLock.
Require examples.View.TicketTower.
Require examples.View.TicketTowerProbeSpecs.
Require examples.View.TicketTowerRMW.
Require examples.View.WSSeqLockProof.
Require examples.View.WSSeqLockTower.
Require examples.View.WSSeqLockNotStrong.
Require examples.View.ViewLiftCAS.
Require examples.View.ViewLiftMem.
Require examples.View.ExchangerTSO.
Require examples.View.TryStackTSO.
Require examples.View.EBStackTSO.
Require examples.View.EBStackViewLift.
Require examples.View.SeqLockTSO.
Require examples.View.ViewLiftSeqLock.
Require examples.View.ViewLiftMultiWriter.
Require examples.View.ViewLiftOMCA.
(* Buffered memory *)
Require memory.Cell.
Require memory.Tensor.
Require memory.Declarative.
Require memory.Extraction.
Require memory.Realization.
Require memory.Equivalence.
Require memory.Consequences.
Require memory.RC11.
Require memory.ARM.
Require memory.TSO.
Require memory.ARMDecl.
Require memory.Litmus.

(* ===================================================================== *)
(** ** Main paper *)
(* ===================================================================== *)

(* §2.3 [sec:overview:composition], SeqLocks over local memories: the
   SeqLocks of Fig. 4, verified as one RLHL module, each over its own LRA
   memory; every complete trace is relaxed-linearizable under every
   I_F ⊇ I_× (§6.5). *)
Locate examples.Relaxed.RelaxedHoareSLTKRead.RelaxedHoareSLTKRead.sltk_main.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKRead.RelaxedHoareSLTKRead.sltk_main.
Locate examples.Relaxed.RelaxedHoareSLTKRead.RelaxedHoareSLTKRead.sltk_rel_lin.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKRead.RelaxedHoareSLTKRead.sltk_rel_lin.
(* §2.3: two SeqLocks side by side admit LB (Fig. 1) as a complete module execution. *)
Locate examples.Relaxed.RelaxedHoareSLTKExec.RelaxedHoareSLTKExec.lbx_exec.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKExec.RelaxedHoareSLTKExec.lbx_exec.
(* §2.3: the guarded LB client never yields the OOTA outcome over the SeqLock module. *)
Locate examples.Relaxed.RelaxedHoareSLTKOOTA.RelaxedHoareSLTKOOTA.oota_client_no_oota_tk.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKOOTA.RelaxedHoareSLTKOOTA.oota_client_no_oota_tk.
(* §2.3: the write-snapshot client of Fig. 4 composes vertically with the
   SeqLock module; the composition takes as hypothesis one inclusion,
   which matches the first inclusion in the proof of Thm. B.34 of the TR. *)
Locate examples.Relaxed.RelaxedHoareSLTKOOTA.RelaxedHoareSLTKOOTA.ws_over_sltk_of_absorb.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKOOTA.RelaxedHoareSLTKOOTA.ws_over_sltk_of_absorb.
(* §2.3: the VLHL layers of Fig. 4 (ticket lock, SeqLock, write-snapshot)
   compose over timeline memory (§6.2-§6.3). *)
Locate examples.View.TicketTower.TicketTower.tower_CompLin.
Print Assumptions examples.View.TicketTower.TicketTower.tower_CompLin.
Locate examples.View.WSSeqLockTower.WSSeqLockTower.ws_over_tso_CompLin.
Print Assumptions examples.View.WSSeqLockTower.WSSeqLockTower.ws_over_tso_CompLin.

(* §3, Ex. 3.12 [example:weaker-queue-spec]: every complete trace of the
   WHW queue over RC registers has a FIFO witness under I_Q (Thm. I.1). *)
Locate examples.Relaxed.WHWQ.WHWQTop.WHWQTop.whw_rel_lin.
Print Assumptions examples.Relaxed.WHWQ.WHWQTop.WHWQTop.whw_rel_lin.

(* §3, Ex. 3.15 [ex:local-ra]: the tensor of LRA memories, one per SeqLock,
   extended with fetch-and-add (§K.1) and encoded as one signature: its
   relation. *)
Locate examples.Relaxed.RelaxedHoareSLTKProg.RelaxedHoareSLTKProg.sindep_lra_tensor.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKProg.RelaxedHoareSLTKProg.sindep_lra_tensor.

(* §3.6 [sec:trace:general-memory]: the declarative characterization of
   buffered memory (Thm. F.32), the trace equality with the read/write
   x86-TSO machine (Prop. F.16), the containment in ARMv8 under the
   strengthened global test (Prop. F.40) and the containment in RC11's
   coherence axiom (Prop. F.41). *)
Locate memory.Equivalence.Equivalence.declarative_characterization.
Print Assumptions memory.Equivalence.Equivalence.declarative_characterization.
Locate memory.TSO.TSO.tso_traces.
Print Assumptions memory.TSO.TSO.tso_traces.
Locate memory.ARM.ARM.arm_containment.
Print Assumptions memory.ARM.ARM.arm_containment.
Locate memory.RC11.RC11.rc11_containment.
Print Assumptions memory.RC11.RC11.rc11_containment.

(* §4, Prop. 4.4 [prop:impl-dependencies]: emitted traces respect the
   dependencies (Lemmas D.2, D.3). *)
Locate models.simlin.RelaxedModuleSemantics.RelaxedModuleSemantics.module_dependency_soundness.
Print Assumptions models.simlin.RelaxedModuleSemantics.RelaxedModuleSemantics.module_dependency_soundness.
Locate models.simlin.RelaxedModuleSemantics.RelaxedModuleSemantics.select_frontier_tagged_split.
Print Assumptions models.simlin.RelaxedModuleSemantics.RelaxedModuleSemantics.select_frontier_tagged_split.

(* §5 [sec:rlx-lin]: horizontal composition by windows, for components
   with sequential specifications (Thm. C.4). *)
Locate examples.Relaxed.WindowLink.WindowLink.window_link.
Print Assumptions examples.Relaxed.WindowLink.WindowLink.window_link.

(* §6.1 [sec:view-models]: each ViewLift run yields a relaxed trace with
   the same completed operations and results, relaxed-linearizable under I
   (Thm. O.3). *)
Locate models.view.ViewLiftAdequacy.ViewLiftAdequacy.vl_exec_rel_lin.
Print Assumptions models.view.ViewLiftAdequacy.ViewLiftAdequacy.vl_exec_rel_lin.

(* §6.2 [sec:vlhl-writesnapshot]: LHL soundness (Thm. N.1); the
   write-snapshot client is compositionally linearizable to the weak
   specification; over independent SeqLocks, Rocq separates it from the
   strong specification.  The client proof uses LHL soundness over sets
   of possibilities. *)
Locate models.simlin.RGILogic.RGILogic.soundness.
Print Assumptions models.simlin.RGILogic.RGILogic.soundness.
Locate models.simlin.RGILogicSet.RGILogic.soundness.
Print Assumptions models.simlin.RGILogicSet.RGILogic.soundness.
Locate examples.View.WSSeqLockProof.WSSeqLockProof.MWSSeqLockLinearizable.
Print Assumptions examples.View.WSSeqLockProof.WSSeqLockProof.MWSSeqLockLinearizable.
Locate examples.View.WSSeqLockNotStrong.WSSeqLockNotStrong.ws_seqlock_not_strong.
Print Assumptions examples.View.WSSeqLockNotStrong.WSSeqLockNotStrong.ws_seqlock_not_strong.

(* §6.3 [sec:logic-cases]: the SeqLock and the ticket lock, and their
   composition from timeline memory to the view-based SeqLock record. *)
Locate examples.View.TicketTowerSeqLock.TicketTowerSeqLock.M_SL_plain.
Print Assumptions examples.View.TicketTowerSeqLock.TicketTowerSeqLock.M_SL_plain.
Locate examples.View.TicketTowerLock.TicketTowerLock.M_TL_plain.
Print Assumptions examples.View.TicketTowerLock.TicketTowerLock.M_TL_plain.
Locate examples.View.TicketTower.TicketTower.tower_CompLin.
Print Assumptions examples.View.TicketTower.TicketTower.tower_CompLin.

(* §6.4 [sec:rlhl-summary]: the two-location counter has RLHL derivations,
   every complete trace is relaxed-linearizable under I_xy, and both reads
   return 1 in a complete execution (Thm. H.2, Prop. H.1). *)
Locate models.simlin.RelaxedHoareInherit.RelaxedHoareInherit.ren_provable.
Print Assumptions models.simlin.RelaxedHoareInherit.RelaxedHoareInherit.ren_provable.
Locate examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.cxy_rlhl2.
Print Assumptions examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.cxy_rlhl2.
Locate examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.cxy_rel_lin.
Print Assumptions examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.cxy_rel_lin.
Locate examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.lb_exec.
Print Assumptions examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.lb_exec.

(* §6.5 [sec:rlhl-lra]: SeqLocks over local release-acquire memory (App. K). *)
Locate examples.Relaxed.RelaxedHoareSLTKRead.RelaxedHoareSLTKRead.sltk_main.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKRead.RelaxedHoareSLTKRead.sltk_main.
Locate examples.Relaxed.RelaxedHoareSLTKRead.RelaxedHoareSLTKRead.sltk_complin.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKRead.RelaxedHoareSLTKRead.sltk_complin.
Locate examples.Relaxed.RelaxedHoareSLTKRead.RelaxedHoareSLTKRead.sltk_rel_lin.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKRead.RelaxedHoareSLTKRead.sltk_rel_lin.
Locate examples.Relaxed.RelaxedHoareSLTKExec.RelaxedHoareSLTKExec.lbx_exec.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKExec.RelaxedHoareSLTKExec.lbx_exec.
Locate examples.Relaxed.RelaxedHoareSLTKExec.RelaxedHoareSLTKExec.lbx_rel_lin_slx.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKExec.RelaxedHoareSLTKExec.lbx_rel_lin_slx.
Locate examples.Relaxed.RelaxedHoareSLTKOOTA.RelaxedHoareSLTKOOTA.oota_client_no_oota_tk.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKOOTA.RelaxedHoareSLTKOOTA.oota_client_no_oota_tk.
Locate examples.Relaxed.RelaxedHoareSLTKOOTA.RelaxedHoareSLTKOOTA.cond_client_oota_tk.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKOOTA.RelaxedHoareSLTKOOTA.cond_client_oota_tk.
Locate examples.Relaxed.RelaxedHoareWSLRAProof.RelaxedHoareWSLRAProof.ws_main.
Print Assumptions examples.Relaxed.RelaxedHoareWSLRAProof.RelaxedHoareWSLRAProof.ws_main.
Locate examples.Relaxed.RelaxedHoareWSLRAProof.RelaxedHoareWSLRAProof.ws_complin.
Print Assumptions examples.Relaxed.RelaxedHoareWSLRAProof.RelaxedHoareWSLRAProof.ws_complin.
(* The write-snapshot client over the SeqLock module, given one inclusion,
   which matches the first inclusion in the proof of Thm. B.34 of the TR. *)
Locate examples.Relaxed.RelaxedHoareSLTKOOTA.RelaxedHoareSLTKOOTA.ws_over_sltk_of_absorb.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKOOTA.RelaxedHoareSLTKOOTA.ws_over_sltk_of_absorb.
Locate examples.Relaxed.RelaxedHoareWSLRAComp.RelaxedHoareWSLRAComp.ws_not_strong.
Print Assumptions examples.Relaxed.RelaxedHoareWSLRAComp.RelaxedHoareWSLRAComp.ws_not_strong.

(* ===================================================================== *)
(** ** Technical report, appendices *)
(* ===================================================================== *)

(* --- App. B [app:copycat]: copycat, relaxed linearizability, possibilities --- *)

(* Thm. B.7 [thm:copycat-char], direction =>, for complete traces over EI(nu). *)
Locate models.simlin.RelaxedHoareCompLinSpec.RelaxedHoareCompLinSpec.cc_rel_lin.
Print Assumptions models.simlin.RelaxedHoareCompLinSpec.RelaxedHoareCompLinSpec.cc_rel_lin.
(* §B.4 [app:composition-proofs]: semantic layering, for every underlay. *)
Locate models.simlin.RelaxedHoareLayer.RelaxedHoareLayer.modlts_trlts.
Print Assumptions models.simlin.RelaxedHoareLayer.RelaxedHoareLayer.modlts_trlts.
Locate models.simlin.RelaxedHoareAbsorb.RelaxedHoareAbsorb.unabsorb.
Print Assumptions models.simlin.RelaxedHoareAbsorb.RelaxedHoareAbsorb.unabsorb.
(* §B.5.1 [app:possibility-rocq]: the Rocq thread-pool simulation and its soundness. *)
Locate models.simlin.RelaxedHoareCompLinSpec.RelaxedHoareCompLinSpec.cc_gsim.
Print Assumptions models.simlin.RelaxedHoareCompLinSpec.RelaxedHoareCompLinSpec.cc_gsim.
Locate models.simlin.RelaxedGSim.RelaxedGSim.gsim_rel_lin.
Print Assumptions models.simlin.RelaxedGSim.RelaxedGSim.gsim_rel_lin.
Locate models.simlin.RelaxedGSim.RelaxedGSim.TValid.
Print Assumptions models.simlin.RelaxedGSim.RelaxedGSim.TValid.
Locate models.simlin.RelaxedGSim.RelaxedGSim.transfer.
Print Assumptions models.simlin.RelaxedGSim.RelaxedGSim.transfer.
Locate models.simlin.RelaxedHoareSpec.RelaxedHoareSpec.ei_hvf.
Print Assumptions models.simlin.RelaxedHoareSpec.RelaxedHoareSpec.ei_hvf.
Locate models.simlin.RelaxedHoareCompLinSpec.RelaxedHoareCompLinSpec.gsim_rel_lin_traces.
Print Assumptions models.simlin.RelaxedHoareCompLinSpec.RelaxedHoareCompLinSpec.gsim_rel_lin_traces.
(* §B.6 [app:future-sim]: EI(nu) is a sound presentation. *)
Locate models.simlin.RelaxedHoareSpec.RelaxedHoareSpec.ei_sound_pres.
Print Assumptions models.simlin.RelaxedHoareSpec.RelaxedHoareSpec.ei_sound_pres.

(* --- App. C [app:composition-details]: horizontal composition --- *)

(* Thm. C.4 [thm:window-composition], for every underlay transition system;
   and its ordering-table form. *)
Locate examples.Relaxed.WindowLink.WindowLink.window_link.
Print Assumptions examples.Relaxed.WindowLink.WindowLink.window_link.
Locate examples.Relaxed.WindowLinkTable.WindowLinkTable.window_link_table.
Print Assumptions examples.Relaxed.WindowLinkTable.WindowLinkTable.window_link_table.
(* §C.2 [app:horizontal-rule]: mode inheritance is necessary (store buffering). *)
Locate examples.Relaxed.WindowComposition.WindowComposition.Necessity.fence_claim_fails.
Print Assumptions examples.Relaxed.WindowComposition.WindowComposition.Necessity.fence_claim_fails.
(* §C.2: lock-bracketed components, at the witness and at the module level;
   SB and IRIW are impossible on two lock-protected registers. *)
Locate examples.Relaxed.BracketedComposition.BracketedComposition.bracketed_composition.
Print Assumptions examples.Relaxed.BracketedComposition.BracketedComposition.bracketed_composition.
Locate examples.Relaxed.BracketedLink.BracketedLink.bracketed_link.
Print Assumptions examples.Relaxed.BracketedLink.BracketedLink.bracketed_link.
Locate examples.Relaxed.BracketedComposition.BracketedComposition.SB.sb_forbidden.
Print Assumptions examples.Relaxed.BracketedComposition.BracketedComposition.SB.sb_forbidden.
Locate examples.Relaxed.BracketedComposition.BracketedComposition.IRIW.iriw_forbidden.
Print Assumptions examples.Relaxed.BracketedComposition.BracketedComposition.IRIW.iriw_forbidden.
Locate examples.Relaxed.BracketedComposition.BracketedComposition.SB.sb_hypotheses_satisfiable.
Print Assumptions examples.Relaxed.BracketedComposition.BracketedComposition.SB.sb_hypotheses_satisfiable.
Locate examples.Relaxed.BracketedComposition.BracketedComposition.bracketed_not_compatible.
Print Assumptions examples.Relaxed.BracketedComposition.BracketedComposition.bracketed_not_compatible.
Locate examples.Relaxed.BracketedComposition.BracketedComposition.lock_registers_not_compatible.
Print Assumptions examples.Relaxed.BracketedComposition.BracketedComposition.lock_registers_not_compatible.
(* §C.2: the COH SeqLock module, an instance of the ordering-table form. *)
Locate examples.Relaxed.SeqLockModule.SeqLockModule.seqlock_module_rel_lin.
Print Assumptions examples.Relaxed.SeqLockModule.SeqLockModule.seqlock_module_rel_lin.

(* --- App. D [app:implementation-details]: module semantics --- *)

(* Lemmas D.2 [lem:wsc-dep] and D.3 [lem:wsc-indep] (§D.6), for every
   execution of the module semantics. *)
Locate models.simlin.RelaxedModuleSemantics.RelaxedModuleSemantics.module_dependency_soundness.
Print Assumptions models.simlin.RelaxedModuleSemantics.RelaxedModuleSemantics.module_dependency_soundness.
Locate models.simlin.RelaxedModuleSemantics.RelaxedModuleSemantics.select_frontier_tagged_split.
Print Assumptions models.simlin.RelaxedModuleSemantics.RelaxedModuleSemantics.select_frontier_tagged_split.

(* --- App. F [sec:mem]: memory cells with store forwarding --- *)

(* Lemma F.3 [mem:lem:shape], Cor. F.4 [mem:cor:pre]; Def. F.2 instance facts. *)
Locate memory.Cell.Cell.Instances.RC_shape_WR.
Print Assumptions memory.Cell.Cell.Instances.RC_shape_WR.
Locate memory.Cell.Cell.Instances.RC_shape_RR.
Print Assumptions memory.Cell.Cell.Instances.RC_shape_RR.
Locate memory.Cell.Cell.Instances.RC_shape_RW.
Print Assumptions memory.Cell.Cell.Instances.RC_shape_RW.
Locate memory.Cell.Cell.Instances.RC_shape_WW.
Print Assumptions memory.Cell.Cell.Instances.RC_shape_WW.
Locate memory.Cell.Cell.Instances.RC_shape_same_loc.
Print Assumptions memory.Cell.Cell.Instances.RC_shape_same_loc.
Locate memory.Consequences.Consequences.pre0_iff.
Print Assumptions memory.Consequences.Consequences.pre0_iff.
Locate memory.Cell.Cell.Instances.TSO_indep_iff.
Print Assumptions memory.Cell.Cell.Instances.TSO_indep_iff.
Locate memory.Cell.Cell.Instances.PSO_indep_iff.
Print Assumptions memory.Cell.Cell.Instances.PSO_indep_iff.
(* Lemma F.8 [mem:lem:book], Prop. F.10 [mem:prop:contract]. *)
Locate memory.Cell.Cell.bookkeeping.
Print Assumptions memory.Cell.Cell.bookkeeping.
Locate memory.Cell.Cell.flush_enabled_iff.
Print Assumptions memory.Cell.Cell.flush_enabled_iff.
Locate memory.Cell.Cell.contract_prefix.
Print Assumptions memory.Cell.Cell.contract_prefix.
(* Prop. F.11(b) [mem:prop:instances]. *)
Locate memory.TSO.TSO.flush_head.
Print Assumptions memory.TSO.TSO.flush_head.
Locate memory.TSO.TSO.TSO_no_WW.
Print Assumptions memory.TSO.TSO.TSO_no_WW.
Locate memory.TSO.TSO.step_backward.
Print Assumptions memory.TSO.TSO.step_backward.
Locate memory.TSO.TSO.pend_sorted.
Print Assumptions memory.TSO.TSO.pend_sorted.
(* Defs. F.13 [mem:def:tensor], F.14 [mem:def:model]: the memory tensor. *)
Locate memory.Tensor.Tensor.tens.
Print Assumptions memory.Tensor.Tensor.tens.
Locate memory.Tensor.Tensor.contract_proj_closed.
Print Assumptions memory.Tensor.Tensor.contract_proj_closed.
Locate memory.Tensor.Tensor.tens_assoc.
Print Assumptions memory.Tensor.Tensor.tens_assoc.
Locate memory.Tensor.Tensor.V_big.
Print Assumptions memory.Tensor.Tensor.V_big.
Locate memory.Tensor.Tensor.memory_tensor.
Print Assumptions memory.Tensor.Tensor.memory_tensor.
Locate memory.Litmus.Litmus.MP.hidden_tensor_is_not_a_product.
Print Assumptions memory.Litmus.Litmus.MP.hidden_tensor_is_not_a_product.
(* Prop. F.16 [mem:prop:tso]: x86-TSO, both directions. *)
Locate memory.TSO.TSO.tso_traces.
Print Assumptions memory.TSO.TSO.tso_traces.
(* Lemmas F.24 [mem:lem:handleorder], F.25 [mem:lem:complete]. *)
Locate memory.Extraction.Extraction.handle_ordered.
Print Assumptions memory.Extraction.Extraction.handle_ordered.
Locate memory.Extraction.Extraction.completion.
Print Assumptions memory.Extraction.Extraction.completion.
(* Lemma F.27 [mem:lem:extract]. *)
Locate memory.Extraction.Extraction.wx_wf.
Print Assumptions memory.Extraction.Extraction.wx_wf.
Locate memory.Extraction.Extraction.wx_consistent.
Print Assumptions memory.Extraction.Extraction.wx_consistent.
Locate memory.Extraction.Extraction.extraction.
Print Assumptions memory.Extraction.Extraction.extraction.
(* Lemma F.28 [mem:lem:realize]. *)
Locate memory.Realization.Realization.realization.
Print Assumptions memory.Realization.Realization.realization.
(* §F.7, consequences (C1)-(C3) of (D1). *)
Locate memory.Consequences.Consequences.po_loc_mo.
Print Assumptions memory.Consequences.Consequences.po_loc_mo.
Locate memory.Consequences.Consequences.rfi_po_loc.
Print Assumptions memory.Consequences.Consequences.rfi_po_loc.
Locate memory.Consequences.Consequences.moi_po_loc.
Print Assumptions memory.Consequences.Consequences.moi_po_loc.
Locate memory.Consequences.Consequences.po_loc_read_src.
Print Assumptions memory.Consequences.Consequences.po_loc_read_src.
Locate memory.Consequences.Consequences.rbi_po_loc.
Print Assumptions memory.Consequences.Consequences.rbi_po_loc.
Locate memory.Declarative.Decl.D1_per_loc.
Print Assumptions memory.Declarative.Decl.D1_per_loc.
(* Thm. F.32 [mem:thm:decl], with its RC, TSO and PSO instances. *)
Locate memory.Equivalence.Equivalence.declarative_characterization.
Print Assumptions memory.Equivalence.Equivalence.declarative_characterization.
Locate memory.Equivalence.Equivalence.declarative_RC.
Print Assumptions memory.Equivalence.Equivalence.declarative_RC.
Locate memory.Equivalence.Equivalence.declarative_TSO.
Print Assumptions memory.Equivalence.Equivalence.declarative_TSO.
Locate memory.Equivalence.Equivalence.declarative_PSO.
Print Assumptions memory.Equivalence.Equivalence.declarative_PSO.
(* §F.8 [sec:mem:compare]: the starred cells of the litmus table. *)
Locate memory.Litmus.Litmus.LB.ours_allow.
Print Assumptions memory.Litmus.Litmus.LB.ours_allow.
Locate memory.Litmus.Litmus.ISA2.ours_forbid.
Print Assumptions memory.Litmus.Litmus.ISA2.ours_forbid.
Locate memory.Litmus.Litmus.SB.ours_allow.
Print Assumptions memory.Litmus.Litmus.SB.ours_allow.
Locate memory.Litmus.Litmus.RSW.ours_forbid.
Print Assumptions memory.Litmus.Litmus.RSW.ours_forbid.
Locate memory.Litmus.Litmus.MP.ours_forbid.
Print Assumptions memory.Litmus.Litmus.MP.ours_forbid.
Locate memory.Litmus.Litmus.LB.rc11_forbid.
Print Assumptions memory.Litmus.Litmus.LB.rc11_forbid.
Locate memory.Litmus.Litmus.ISA2.rc11_allow.
Print Assumptions memory.Litmus.Litmus.ISA2.rc11_allow.
Locate memory.Litmus.Litmus.SB.arm_forbid.
Print Assumptions memory.Litmus.Litmus.SB.arm_forbid.
Locate memory.Litmus.Litmus.RSW.arm_allow.
Print Assumptions memory.Litmus.Litmus.RSW.arm_allow.
(* §F.8: the ARMv8 row of the shapes table. *)
Locate memory.ARMDecl.ARMDecl.arm_declarative.
Print Assumptions memory.ARMDecl.ARMDecl.arm_declarative.
(* Prop. F.40 [mem:prop:arm]. *)
Locate memory.ARM.ARM.arm_containment.
Print Assumptions memory.ARM.ARM.arm_containment.
(* Prop. F.41 [mem:prop:rc11]. *)
Locate memory.RC11.RC11.rc11_containment.
Print Assumptions memory.RC11.RC11.rc11_containment.

(* --- App. G [app:rlhl-presentation]: RLHL --- *)

(* §G.1.2 [app:rlhl-execution-records]: EIhl and EIhlv have exactly the
   overlay traces of EI, for every module. *)
Locate models.simlin.RelaxedHoareCompLinSpec.RelaxedHoareCompLinSpec.hlift_ei.
Print Assumptions models.simlin.RelaxedHoareCompLinSpec.RelaxedHoareCompLinSpec.hlift_ei.
Locate models.simlin.RelaxedHoareLog.RelaxedHoareLog.loglift_ei.
Print Assumptions models.simlin.RelaxedHoareLog.RelaxedHoareLog.loglift_ei.
(* §G.1.5 [sec:rlhl-rules]: the dependency graph of a run is exactly (F1)-(F3). *)
Locate models.simlin.RelaxedHoareRun.RelaxedHoareRun.dprec_run.
Print Assumptions models.simlin.RelaxedHoareRun.RelaxedHoareRun.dprec_run.
(* Cor. G.4 [cor:rlhl-sound-ei] (a): from derivations to the thread-pool
   simulation and to prefix inclusion into the forwarding implementation
   over EI(nu_F), for the module over EI(nu_E), for every generated
   sequential nu_E. *)
Locate models.simlin.RelaxedHoareSound.RelaxedHoareSound.method_sound.
Print Assumptions models.simlin.RelaxedHoareSound.RelaxedHoareSound.method_sound.
Locate models.simlin.RelaxedHoareGSim.RelaxedHoareGSim.rlhl2_of_provable.
Print Assumptions models.simlin.RelaxedHoareGSim.RelaxedHoareGSim.rlhl2_of_provable.
Locate models.simlin.RelaxedHoareCompLin.RelaxedHoareCompLin.rlhl_sound_complin.
Print Assumptions models.simlin.RelaxedHoareCompLin.RelaxedHoareCompLin.rlhl_sound_complin.
Locate models.simlin.RelaxedHoareGSim.RelaxedHoareGSim.rlhl_gsim.
Print Assumptions models.simlin.RelaxedHoareGSim.RelaxedHoareGSim.rlhl_gsim.
Locate models.simlin.RelaxedHoareGSim.RelaxedHoareGSim.rlhl_rsim.
Print Assumptions models.simlin.RelaxedHoareGSim.RelaxedHoareGSim.rlhl_rsim.
Locate models.simlin.RelaxedHoareCompLinSpec.RelaxedHoareCompLinSpec.rlhl_complin_eihl.
Print Assumptions models.simlin.RelaxedHoareCompLinSpec.RelaxedHoareCompLinSpec.rlhl_complin_eihl.
Locate models.simlin.RelaxedHoareLog.RelaxedHoareLog.rlhl_sound_complin_eihlv.
Print Assumptions models.simlin.RelaxedHoareLog.RelaxedHoareLog.rlhl_sound_complin_eihlv.
(* Cor. G.4 (b): every complete trace is relaxed-linearizable. *)
Locate models.simlin.RelaxedHoareCompLinSpec.RelaxedHoareCompLinSpec.cc_rel_lin.
Print Assumptions models.simlin.RelaxedHoareCompLinSpec.RelaxedHoareCompLinSpec.cc_rel_lin.
Locate models.simlin.RelaxedHoareCompLinSpec.RelaxedHoareCompLinSpec.complin_ei_rel_lin.
Print Assumptions models.simlin.RelaxedHoareCompLinSpec.RelaxedHoareCompLinSpec.complin_ei_rel_lin.
Locate models.simlin.RelaxedHoareLog.RelaxedHoareLog.rlhl_sound_rel_lin_eihlv.
Print Assumptions models.simlin.RelaxedHoareLog.RelaxedHoareLog.rlhl_sound_rel_lin_eihlv.
(* §G.2 [sec:rlhl-seqlock]: the SB execution of the seqcount SeqLock
   needs the semi-independence relation, for every two SeqLocks. *)
Locate examples.Relaxed.RelaxedHoareSL2Exec.RelaxedHoareSL2Exec.sb2_exec_rd_ij.
Print Assumptions examples.Relaxed.RelaxedHoareSL2Exec.RelaxedHoareSL2Exec.sb2_exec_rd_ij.
Locate examples.Relaxed.RelaxedHoareSL2Exec.RelaxedHoareSL2Exec.sb2_rel_lin_ij.
Print Assumptions examples.Relaxed.RelaxedHoareSL2Exec.RelaxedHoareSL2Exec.sb2_rel_lin_ij.
Locate examples.Relaxed.RelaxedHoareSL2Exec.RelaxedHoareSL2Exec.sb2_not_rel_lin_ij.
Print Assumptions examples.Relaxed.RelaxedHoareSL2Exec.RelaxedHoareSL2Exec.sb2_not_rel_lin_ij.
(* §G.2.5 [sec:rlhl-seqlock-reader]: method derivations lift to the logged
   underlay (the writer's among them). *)
Locate models.simlin.RelaxedHoareLog.RelaxedHoareLog.methodprovable_lift.
Print Assumptions models.simlin.RelaxedHoareLog.RelaxedHoareLog.methodprovable_lift.
(* Thm. G.13 [thm:seqlock]: the seqcount SeqLock over COH^b. *)
Locate examples.Relaxed.RelaxedHoareSL2Read.RelaxedHoareSL2Read.sl2_main.
Print Assumptions examples.Relaxed.RelaxedHoareSL2Read.RelaxedHoareSL2Read.sl2_main.
Locate examples.Relaxed.RelaxedHoareSL2Read.RelaxedHoareSL2Read.read_provable_v.
Print Assumptions examples.Relaxed.RelaxedHoareSL2Read.RelaxedHoareSL2Read.read_provable_v.
Locate examples.Relaxed.RelaxedHoareSL2Write.RelaxedHoareSL2Write.write_provable.
Print Assumptions examples.Relaxed.RelaxedHoareSL2Write.RelaxedHoareSL2Write.write_provable.
Locate examples.Relaxed.RelaxedHoareSL2Read.RelaxedHoareSL2Read.sl2_complin_unguarded.
Print Assumptions examples.Relaxed.RelaxedHoareSL2Read.RelaxedHoareSL2Read.sl2_complin_unguarded.
Locate examples.Relaxed.RelaxedHoareSL2Read.RelaxedHoareSL2Read.sl2_rel_lin_unguarded.
Print Assumptions examples.Relaxed.RelaxedHoareSL2Read.RelaxedHoareSL2Read.sl2_rel_lin_unguarded.
(* Prop. G.14 [prop:seqlock-tight]: the semi-independence relation is tight. *)
Locate examples.Relaxed.RelaxedHoareSL2Exec.RelaxedHoareSL2Exec.sl2rd_no_complin_pair.
Print Assumptions examples.Relaxed.RelaxedHoareSL2Exec.RelaxedHoareSL2Exec.sl2rd_no_complin_pair.
Locate examples.Relaxed.RelaxedHoareSL2Exec.RelaxedHoareSL2Exec.sw_exec_ij.
Print Assumptions examples.Relaxed.RelaxedHoareSL2Exec.RelaxedHoareSL2Exec.sw_exec_ij.
Locate examples.Relaxed.RelaxedHoareSL2Exec.RelaxedHoareSL2Exec.sw_not_rel_lin_ij.
Print Assumptions examples.Relaxed.RelaxedHoareSL2Exec.RelaxedHoareSL2Exec.sw_not_rel_lin_ij.
Locate examples.Relaxed.RelaxedHoareSL2Exec.RelaxedHoareSL2Exec.sl2rd_no_rlhl2_empty_any.
Print Assumptions examples.Relaxed.RelaxedHoareSL2Exec.RelaxedHoareSL2Exec.sl2rd_no_rlhl2_empty_any.
Locate examples.Relaxed.RelaxedHoareSL2Exec.RelaxedHoareSL2Exec.sl2rd_no_rlhl2v_empty.
Print Assumptions examples.Relaxed.RelaxedHoareSL2Exec.RelaxedHoareSL2Exec.sl2rd_no_rlhl2v_empty.
(* §G.2, after Prop. G.14: the exclusions (message passing, LB, SB with own reads). *)
Locate examples.Relaxed.RelaxedHoareSL2Read.RelaxedHoareSL2Read.lb2_not_trace_rd.
Print Assumptions examples.Relaxed.RelaxedHoareSL2Read.RelaxedHoareSL2Read.lb2_not_trace_rd.
Locate examples.Relaxed.RelaxedHoareSL2Read.RelaxedHoareSL2Read.sl2_no_mp.
Print Assumptions examples.Relaxed.RelaxedHoareSL2Read.RelaxedHoareSL2Read.sl2_no_mp.
Locate examples.Relaxed.RelaxedHoareSL2Read.RelaxedHoareSL2Read.sbo_not_trace_rd.
Print Assumptions examples.Relaxed.RelaxedHoareSL2Read.RelaxedHoareSL2Read.sbo_not_trace_rd.

(* --- App. H [app:rlhl-details]: the two-location counter --- *)

(* Prop. H.1 [prop:cxy-exec], Fig. 17 [fig:cxy-exec]. *)
Locate examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.sb_exec.
Print Assumptions examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.sb_exec.
Locate examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.lb_exec.
Print Assumptions examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.lb_exec.
Locate examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.sb_si_decides.
Print Assumptions examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.sb_si_decides.
Locate examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.lb_si_decides.
Print Assumptions examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.lb_si_decides.
Locate examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.sb_rel_lin_cb.
Print Assumptions examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.sb_rel_lin_cb.
(* Thm. H.2 [thm:cxy] (1). *)
Locate models.simlin.RelaxedHoareInherit.RelaxedHoareInherit.ren_provable.
Print Assumptions models.simlin.RelaxedHoareInherit.RelaxedHoareInherit.ren_provable.
Locate examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.cxy_rlhl2.
Print Assumptions examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.cxy_rlhl2.
Locate examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.cxy_complin_ei.
Print Assumptions examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.cxy_complin_ei.
Locate examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.cxy_rel_lin.
Print Assumptions examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.cxy_rel_lin.
(* Thm. H.2 (2). *)
Locate examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.cxy0_no_rlhl2.
Print Assumptions examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.cxy0_no_rlhl2.
Locate examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.cxy_mixed_no_rlhl2.
Print Assumptions examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.cxy_mixed_no_rlhl2.
(* Thm. H.2 (3). *)
Locate examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.cxyb_rlhl2.
Print Assumptions examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.cxyb_rlhl2.
Locate examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.cxyb_complin_ei.
Print Assumptions examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.cxyb_complin_ei.
Locate examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.cxyb_rel_lin.
Print Assumptions examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.cxyb_rel_lin.
Locate examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.sb_mtraces_b.
Print Assumptions examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.sb_mtraces_b.
Locate examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.lb_not_trace_b.
Print Assumptions examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.lb_not_trace_b.
(* Prop. H.3 [prop:cxy-table]. *)
Locate examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.cxy_si_char.
Print Assumptions examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.cxy_si_char.
Locate examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.mgen_rlhl2.
Print Assumptions examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.mgen_rlhl2.
(* Prop. H.4 [prop:cxy-client]. *)
Locate examples.Relaxed.RelaxedHoareClientSB.RelaxedHoareClientSB.sb_client_spec.
Print Assumptions examples.Relaxed.RelaxedHoareClientSB.RelaxedHoareClientSB.sb_client_spec.
Locate examples.Relaxed.RelaxedHoareClientSB.RelaxedHoareClientSB.sb_wait_decides.
Print Assumptions examples.Relaxed.RelaxedHoareClientSB.RelaxedHoareClientSB.sb_wait_decides.
Locate examples.Relaxed.RelaxedHoareClientSB.RelaxedHoareClientSB.sb_nowait_si_decides.
Print Assumptions examples.Relaxed.RelaxedHoareClientSB.RelaxedHoareClientSB.sb_nowait_si_decides.
Locate examples.Relaxed.RelaxedHoareClientSB.RelaxedHoareClientSB.sb_spec_live_gen.
Print Assumptions examples.Relaxed.RelaxedHoareClientSB.RelaxedHoareClientSB.sb_spec_live_gen.
(* §H.2 [app:rlhl-private-increment]. *)
Locate examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.CounterXYZ.cxyz_rlhl2.
Print Assumptions examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.CounterXYZ.cxyz_rlhl2.
Locate examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.CounterXYZ.z_reorder_exec.
Print Assumptions examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.CounterXYZ.z_reorder_exec.
Locate examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.CounterXYZ.Gz_breaks_KInv.
Print Assumptions examples.Relaxed.RelaxedHoareCounterXY.RelaxedHoareCounterXY.CounterXYZ.Gz_breaks_KInv.
(* §H.3 [app:rlhl-proof-state-checks]: why the proof state records order and
   freshness: no triple without the ghost; with it, RLHL verifies the counter;
   an obligation that also covers overwriting has no invariant, rely and
   guarantee. *)
Locate examples.Relaxed.RelaxedHoareChecks.RelaxedHoareChecks.Counter.counter_methodsem_unsat.
Print Assumptions examples.Relaxed.RelaxedHoareChecks.RelaxedHoareChecks.Counter.counter_methodsem_unsat.
Locate examples.Relaxed.RelaxedHoareChecks.RelaxedHoareChecks.CounterHL.counter_hl_rlhl2.
Print Assumptions examples.Relaxed.RelaxedHoareChecks.RelaxedHoareChecks.CounterHL.counter_hl_rlhl2.
Locate examples.Relaxed.RelaxedHoareChecks.RelaxedHoareChecks.CounterHL.counter_ow_unsat.
Print Assumptions examples.Relaxed.RelaxedHoareChecks.RelaxedHoareChecks.CounterHL.counter_ow_unsat.

(* --- App. I [app:whwqueue]: the weak Herlihy-Wing queue --- *)

(* App. I, with the calls of Ex. 3.12 [example:weaker-queue-spec]: Thm. I.1
   fails with the empty relation in place of I_Q. *)
Locate examples.Relaxed.WHWQ.WHWQExec.WHWQExec.whw_needs_qsi.
Print Assumptions examples.Relaxed.WHWQ.WHWQExec.WHWQExec.whw_needs_qsi.
Locate examples.Relaxed.WHWQ.WHWQExec.WHWQExec.whw_not_rel_lin_empty_all.
Print Assumptions examples.Relaxed.WHWQ.WHWQExec.WHWQExec.whw_not_rel_lin_empty_all.
Locate examples.Relaxed.WHWQ.WHWQExec.WHWQExec.rel_lin_no_self_overlap.
Print Assumptions examples.Relaxed.WHWQ.WHWQExec.WHWQExec.rel_lin_no_self_overlap.
Locate examples.Relaxed.WHWQ.WHWQTop.WHWQTop.whw_rel_lin_sharp.
Print Assumptions examples.Relaxed.WHWQ.WHWQTop.WHWQTop.whw_rel_lin_sharp.
(* Thm. I.1 [thm:whw-checked]. *)
Locate examples.Relaxed.WHWQ.WHWQProof.WHWQProof.enq_provable.
Print Assumptions examples.Relaxed.WHWQ.WHWQProof.WHWQProof.enq_provable.
Locate examples.Relaxed.WHWQ.WHWQDeq.WHWQDeq.deq_provable.
Print Assumptions examples.Relaxed.WHWQ.WHWQDeq.WHWQDeq.deq_provable.
Locate examples.Relaxed.WHWQ.WHWQDeq.WHWQDeq.whw_rlhl2.
Print Assumptions examples.Relaxed.WHWQ.WHWQDeq.WHWQDeq.whw_rlhl2.
Locate examples.Relaxed.WHWQ.POQueueRD.POQueueRD.poqrd_sound.
Print Assumptions examples.Relaxed.WHWQ.POQueueRD.POQueueRD.poqrd_sound.
Locate examples.Relaxed.WHWQ.WHWQTop.WHWQTop.whw_rel_lin.
Print Assumptions examples.Relaxed.WHWQ.WHWQTop.WHWQTop.whw_rel_lin.

(* --- App. J [app:rlhl-case-paper]: RLHL case studies over every underlay --- *)

(* The weak Herlihy-Wing queue: prefix inclusion, with POQueueRD as the
   abstract transition system. *)
Locate examples.Relaxed.WHWQ.WHWQTop.WHWQTop.whw_complin.
Print Assumptions examples.Relaxed.WHWQ.WHWQTop.WHWQTop.whw_complin.

(* --- App. K [app:rlhl-lra]: SeqLocks over local release-acquire memory --- *)

(* §K.1 [app:rlhl-lra-object]: the memory relation, the guarded module and
   the writer's tags. *)
Locate examples.Relaxed.RelaxedHoareSLTKProg.RelaxedHoareSLTKProg.sindep_lra_tensor.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKProg.RelaxedHoareSLTKProg.sindep_lra_tensor.
Locate examples.Relaxed.RelaxedHoareSLTKProg.RelaxedHoareSLTKProg.faa_not_sindep_l.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKProg.RelaxedHoareSLTKProg.faa_not_sindep_l.
Locate examples.Relaxed.RelaxedHoareSLTKProg.RelaxedHoareSLTKProg.faa_not_sindep_r.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKProg.RelaxedHoareSLTKProg.faa_not_sindep_r.
Locate examples.Relaxed.RelaxedHoareSLTKProg.RelaxedHoareSLTKProg.mtraces_guard.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKProg.RelaxedHoareSLTKProg.mtraces_guard.
Locate examples.Relaxed.RelaxedHoareSLTKProg.RelaxedHoareSLTKProg.mtraces_unguard.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKProg.RelaxedHoareSLTKProg.mtraces_unguard.
Locate examples.Relaxed.RelaxedHoareSLTKProg.RelaxedHoareSLTKProg.mtraces_guard_P1.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKProg.RelaxedHoareSLTKProg.mtraces_guard_P1.
Locate examples.Relaxed.RelaxedHoareSLTKProg.RelaxedHoareSLTKProg.wnext_tags.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKProg.RelaxedHoareSLTKProg.wnext_tags.
(* §K.2 [app:rlhl-lra-proof]: the invariant, the derivations and the main theorems. *)
Locate examples.Relaxed.RelaxedHoareSLTKInv.RelaxedHoareSLTKInv.holder_unique.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKInv.RelaxedHoareSLTKInv.holder_unique.
Locate examples.Relaxed.RelaxedHoareSLTKInv.RelaxedHoareSLTKInv.ready_lp.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKInv.RelaxedHoareSLTKInv.ready_lp.
Locate examples.Relaxed.RelaxedHoareSLTKWrite.RelaxedHoareSLTKWrite.write_provable.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKWrite.RelaxedHoareSLTKWrite.write_provable.
Locate examples.Relaxed.RelaxedHoareSLTKWrite.RelaxedHoareSLTKWrite.write_provable_v.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKWrite.RelaxedHoareSLTKWrite.write_provable_v.
Locate examples.Relaxed.RelaxedHoareSLTKRead.RelaxedHoareSLTKRead.read_provable_v.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKRead.RelaxedHoareSLTKRead.read_provable_v.
(* §K.2: both retry paths of the reader occur. *)
Locate examples.Relaxed.RelaxedHoareSLTKExec.RelaxedHoareSLTKExec.skip_exec.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKExec.RelaxedHoareSLTKExec.skip_exec.
Locate examples.Relaxed.RelaxedHoareSLTKExec.RelaxedHoareSLTKExec.skip_exec_mtraces.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKExec.RelaxedHoareSLTKExec.skip_exec_mtraces.
Locate examples.Relaxed.RelaxedHoareSLTKExec.RelaxedHoareSLTKExec.retry_exec.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKExec.RelaxedHoareSLTKExec.retry_exec.
Locate examples.Relaxed.RelaxedHoareSLTKExec.RelaxedHoareSLTKExec.retry_exec_mtraces.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKExec.RelaxedHoareSLTKExec.retry_exec_mtraces.
(* §K.2, main theorem. *)
Locate examples.Relaxed.RelaxedHoareSLTKRead.RelaxedHoareSLTKRead.sltk_main.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKRead.RelaxedHoareSLTKRead.sltk_main.
Locate examples.Relaxed.RelaxedHoareSLTKRead.RelaxedHoareSLTKRead.sltk_complin.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKRead.RelaxedHoareSLTKRead.sltk_complin.
Locate examples.Relaxed.RelaxedHoareSLTKRead.RelaxedHoareSLTKRead.sltk_rel_lin.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKRead.RelaxedHoareSLTKRead.sltk_rel_lin.
Locate examples.Relaxed.RelaxedHoareSLTKRead.RelaxedHoareSLTKRead.sltk_complin_unguarded.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKRead.RelaxedHoareSLTKRead.sltk_complin_unguarded.
Locate examples.Relaxed.RelaxedHoareSLTKRead.RelaxedHoareSLTKRead.sltk_rel_lin_unguarded.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKRead.RelaxedHoareSLTKRead.sltk_rel_lin_unguarded.
(* §K.2: the family uses reorderings outside I_SL; the contrast between
   I_× and I_SL in one theorem. *)
Locate examples.Relaxed.RelaxedHoareSLTKRead.RelaxedHoareSLTKRead.sltk_no_rlhl2v_slRA.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKRead.RelaxedHoareSLTKRead.sltk_no_rlhl2v_slRA.
Locate examples.Relaxed.RelaxedHoareSLTKMP.RelaxedHoareSLTKMP.sltk_no_rlhl2v_slRA_any.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKMP.RelaxedHoareSLTKMP.sltk_no_rlhl2v_slRA_any.
Locate examples.Relaxed.RelaxedHoareSLTKRead.RelaxedHoareSLTKRead.sltk_slx_vs_slRA.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKRead.RelaxedHoareSLTKRead.sltk_slx_vs_slRA.
(* §K.3 [app:rlhl-lra-litmus]: load buffering, and the same trace over the
   shared COH^b memory of §G.2. *)
Locate examples.Relaxed.RelaxedHoareSLTKExec.RelaxedHoareSLTKExec.lbx_exec.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKExec.RelaxedHoareSLTKExec.lbx_exec.
Locate examples.Relaxed.RelaxedHoareSLTKExec.RelaxedHoareSLTKExec.lbx_rel_lin_slx.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKExec.RelaxedHoareSLTKExec.lbx_rel_lin_slx.
Locate examples.Relaxed.RelaxedHoareSLTKRead.RelaxedHoareSLTKRead.sltk_lb_trace_rel_lin.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKRead.RelaxedHoareSLTKRead.sltk_lb_trace_rel_lin.
Locate examples.Relaxed.RelaxedHoareSL2Read.RelaxedHoareSL2Read.lb2_not_trace_rd.
Print Assumptions examples.Relaxed.RelaxedHoareSL2Read.RelaxedHoareSL2Read.lb2_not_trace_rd.
(* §K.3: message passing for overlapping calls. *)
Locate examples.Relaxed.RelaxedHoareSLTKMP.RelaxedHoareSLTKMP.mpx_exec.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKMP.RelaxedHoareSLTKMP.mpx_exec.
Locate examples.Relaxed.RelaxedHoareSLTKMP.RelaxedHoareSLTKMP.mpr_exec.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKMP.RelaxedHoareSLTKMP.mpr_exec.
Locate examples.Relaxed.RelaxedHoareSLTKMP.RelaxedHoareSLTKMP.mpx_summary.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKMP.RelaxedHoareSLTKMP.mpx_summary.
Locate examples.Relaxed.RelaxedHoareSLTKMP.RelaxedHoareSLTKMP.mpr_summary.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKMP.RelaxedHoareSLTKMP.mpr_summary.
Locate examples.Relaxed.RelaxedHoareSLLRAMP.RelaxedHoareSLLRAMP.mp_rt_not_rel_lin.
Print Assumptions examples.Relaxed.RelaxedHoareSLLRAMP.RelaxedHoareSLLRAMP.mp_rt_not_rel_lin.
Locate examples.Relaxed.RelaxedHoareSLTKMP.RelaxedHoareSLTKMP.sltk_no_waiting_mp.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKMP.RelaxedHoareSLTKMP.sltk_no_waiting_mp.
(* §K.3: out-of-thin-air, over the SeqLock specification and over the module. *)
Locate examples.Relaxed.RelaxedHoareSLLRAOOTA.RelaxedHoareSLLRAOOTA.lb_client_lb.
Print Assumptions examples.Relaxed.RelaxedHoareSLLRAOOTA.RelaxedHoareSLLRAOOTA.lb_client_lb.
Locate examples.Relaxed.RelaxedHoareSLLRAOOTA.RelaxedHoareSLLRAOOTA.oota_client_no_11.
Print Assumptions examples.Relaxed.RelaxedHoareSLLRAOOTA.RelaxedHoareSLLRAOOTA.oota_client_no_11.
Locate examples.Relaxed.RelaxedHoareSLLRAOOTA.RelaxedHoareSLLRAOOTA.oota_client_no_oota.
Print Assumptions examples.Relaxed.RelaxedHoareSLLRAOOTA.RelaxedHoareSLLRAOOTA.oota_client_no_oota.
Locate examples.Relaxed.RelaxedHoareSLLRAOOTA.RelaxedHoareSLLRAOOTA.cond_client_oota.
Print Assumptions examples.Relaxed.RelaxedHoareSLLRAOOTA.RelaxedHoareSLLRAOOTA.cond_client_oota.
Locate examples.Relaxed.RelaxedHoareSLTKOOTA.RelaxedHoareSLTKOOTA.lb_client_lb_tk.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKOOTA.RelaxedHoareSLTKOOTA.lb_client_lb_tk.
Locate examples.Relaxed.RelaxedHoareSLTKOOTA.RelaxedHoareSLTKOOTA.oota_client_no_11_tk.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKOOTA.RelaxedHoareSLTKOOTA.oota_client_no_11_tk.
Locate examples.Relaxed.RelaxedHoareSLTKOOTA.RelaxedHoareSLTKOOTA.oota_client_no_oota_tk.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKOOTA.RelaxedHoareSLTKOOTA.oota_client_no_oota_tk.
Locate examples.Relaxed.RelaxedHoareSLTKOOTA.RelaxedHoareSLTKOOTA.cond_client_oota_tk.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKOOTA.RelaxedHoareSLTKOOTA.cond_client_oota_tk.
Locate examples.Relaxed.RelaxedHoareSLTKOOTA.RelaxedHoareSLTKOOTA.tk_no_thin_air.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKOOTA.RelaxedHoareSLTKOOTA.tk_no_thin_air.
Locate examples.Relaxed.RelaxedHoareSLTKOOTA.RelaxedHoareSLTKOOTA.lb_under_tk.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKOOTA.RelaxedHoareSLTKOOTA.lb_under_tk.
Locate examples.Relaxed.RelaxedHoareSLTKOOTA.RelaxedHoareSLTKOOTA.oota_client_nonvac_tk.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKOOTA.RelaxedHoareSLTKOOTA.oota_client_nonvac_tk.
Locate examples.Relaxed.RelaxedHoareSLLRAOOTA.RelaxedHoareSLLRAOOTA.oota_not_rel_lin.
Print Assumptions examples.Relaxed.RelaxedHoareSLLRAOOTA.RelaxedHoareSLLRAOOTA.oota_not_rel_lin.
Locate examples.Relaxed.RelaxedHoareSLTKOOTA.RelaxedHoareSLTKOOTA.sltk_no_oota.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKOOTA.RelaxedHoareSLTKOOTA.sltk_no_oota.
(* §K.4 [app:rlhl-lra-ws]: the write-snapshot client. *)
Locate examples.Relaxed.RelaxedHoareWSLRAProof.RelaxedHoareWSLRAProof.ws_main.
Print Assumptions examples.Relaxed.RelaxedHoareWSLRAProof.RelaxedHoareWSLRAProof.ws_main.
Locate examples.Relaxed.RelaxedHoareWSLRAProof.RelaxedHoareWSLRAProof.ws_complin.
Print Assumptions examples.Relaxed.RelaxedHoareWSLRAProof.RelaxedHoareWSLRAProof.ws_complin.
Locate examples.Relaxed.RelaxedHoareWSLRAComp.RelaxedHoareWSLRAComp.ws_not_strong.
Print Assumptions examples.Relaxed.RelaxedHoareWSLRAComp.RelaxedHoareWSLRAComp.ws_not_strong.
(* §K.4: the same conclusion over the SeqLock module, by semantic layering,
   given one inclusion, which matches the first inclusion in the proof of
   Thm. B.34 of the TR. *)
Locate examples.Relaxed.RelaxedHoareSLTKOOTA.RelaxedHoareSLTKOOTA.ws_over_sltk_of_absorb.
Print Assumptions examples.Relaxed.RelaxedHoareSLTKOOTA.RelaxedHoareSLTKOOTA.ws_over_sltk_of_absorb.

(* --- App. N [app:vlhl-presentation]: the view-based proofs --- *)

(* Thm. N.1 [thm:lhl-sound]: LHL soundness, for every underlay LTS. *)
Locate models.simlin.RGILogic.RGILogic.soundness.
Print Assumptions models.simlin.RGILogic.RGILogic.soundness.
(* §N.6 [app:vlhl-presentation:ticket-lock], §N.7 [app:vlhl-presentation:seqlock]:
   the ticket lock, the record SeqLock and their composition. *)
Locate examples.View.TicketTowerLock.TicketTowerLock.M_TL_plain.
Print Assumptions examples.View.TicketTowerLock.TicketTowerLock.M_TL_plain.
Locate examples.View.TicketTowerSeqLock.TicketTowerSeqLock.M_SL_plain.
Print Assumptions examples.View.TicketTowerSeqLock.TicketTowerSeqLock.M_SL_plain.
Locate examples.View.TicketTower.TicketTower.tower_CompLin.
Print Assumptions examples.View.TicketTower.TicketTower.tower_CompLin.
(* §N.8 [sec:vlhl-presentations]: the two lock presentations simulate each
   other; the tower with the incrementing SeqLock; the torn holder read. *)
Locate examples.View.TicketTowerProbeSpecs.TicketTowerProbeSpecs.lock_A_sim_by_B.
Print Assumptions examples.View.TicketTowerProbeSpecs.TicketTowerProbeSpecs.lock_A_sim_by_B.
Locate examples.View.TicketTowerProbeSpecs.TicketTowerProbeSpecs.lock_B_sim_by_A.
Print Assumptions examples.View.TicketTowerProbeSpecs.TicketTowerProbeSpecs.lock_B_sim_by_A.
Locate examples.View.TicketTowerRMW.TicketTowerRMW.tower_RMW_CompLin.
Print Assumptions examples.View.TicketTowerRMW.TicketTowerRMW.tower_RMW_CompLin.
Locate examples.View.TicketTowerRMW.TicketTowerRMW.torn_TLC.
Print Assumptions examples.View.TicketTowerRMW.TicketTowerRMW.torn_TLC.
(* §N.9 [app:vlhl-presentation:writesnapshot]: the weak write-snapshot, with
   LHL soundness over sets of possibilities. *)
Locate models.simlin.RGILogicSet.RGILogic.soundness.
Print Assumptions models.simlin.RGILogicSet.RGILogic.soundness.
Locate examples.View.WSSeqLockProof.WSSeqLockProof.MWSSeqLockLinearizable.
Print Assumptions examples.View.WSSeqLockProof.WSSeqLockProof.MWSSeqLockLinearizable.
Locate examples.View.WSSeqLockTower.WSSeqLockTower.ws_over_tso_CompLin.
Print Assumptions examples.View.WSSeqLockTower.WSSeqLockTower.ws_over_tso_CompLin.
Locate examples.View.WSSeqLockNotStrong.WSSeqLockNotStrong.ws_seqlock_not_strong.
Print Assumptions examples.View.WSSeqLockNotStrong.WSSeqLockNotStrong.ws_seqlock_not_strong.
Locate examples.View.WSSeqLockNotStrong.WSSeqLockNotStrong.ws_seqlock_not_strong_seq.
Print Assumptions examples.View.WSSeqLockNotStrong.WSSeqLockNotStrong.ws_seqlock_not_strong_seq.

(* --- App. O [app:vlhl-details]: view-based models and further results --- *)

(* Thm. O.2 [thm:view-rt]. *)
Locate models.view.PrefixView.PrefixView.rel_lin_iff_view_rt.
Print Assumptions models.view.PrefixView.PrefixView.rel_lin_iff_view_rt.
Locate models.view.PrefixView.PrefixView.counterexample_I11.
Print Assumptions models.view.PrefixView.PrefixView.counterexample_I11.
Locate models.view.PrefixView.PrefixView.s0_no_view_rt.
Print Assumptions models.view.PrefixView.PrefixView.s0_no_view_rt.
Locate models.view.PrefixView.PrefixView.rel_lin_view_rt_chain.
Print Assumptions models.view.PrefixView.PrefixView.rel_lin_view_rt_chain.
(* Fig. 22 [fig:viewlift-stale]: a stale read in VL(Pi_tkt). *)
Locate examples.View.ViewLiftSeqLock.ViewLiftSeqLock.vl_stale_read.
Print Assumptions examples.View.ViewLiftSeqLock.ViewLiftSeqLock.vl_stale_read.
Locate examples.View.ViewLiftSeqLock.ViewLiftSeqLock.sc_no_stale_read.
Print Assumptions examples.View.ViewLiftSeqLock.ViewLiftSeqLock.sc_no_stale_read.
Locate examples.View.ViewLiftSeqLock.ViewLiftSeqLock.stale_run.
Print Assumptions examples.View.ViewLiftSeqLock.ViewLiftSeqLock.stale_run.
Locate examples.View.ViewLiftSeqLock.ViewLiftSeqLock.stale_canon.
Print Assumptions examples.View.ViewLiftSeqLock.ViewLiftSeqLock.stale_canon.
Locate examples.View.ViewLiftSeqLock.ViewLiftSeqLock.stale_rel_lin.
Print Assumptions examples.View.ViewLiftSeqLock.ViewLiftSeqLock.stale_rel_lin.
(* Thm. O.3 [thm:viewlift-adequacy], for every ViewLift instance: every
   execution determines a run with its stamps, and the canonical trace of
   the run is relaxed-linearizable. *)
Locate models.view.ViewLiftAdequacy.ViewLiftAdequacy.exec_run.
Print Assumptions models.view.ViewLiftAdequacy.ViewLiftAdequacy.exec_run.
Locate models.view.ViewLiftAdequacy.ViewLiftAdequacy.vl_exec_rel_lin.
Print Assumptions models.view.ViewLiftAdequacy.ViewLiftAdequacy.vl_exec_rel_lin.
Locate models.view.ViewLiftAdequacy.ViewLiftAdequacy.canon_rel_lin.
Print Assumptions models.view.ViewLiftAdequacy.ViewLiftAdequacy.canon_rel_lin.
Locate models.view.ViewLiftAdequacy.ViewLiftAdequacy.canon_sync_prompt.
Print Assumptions models.view.ViewLiftAdequacy.ViewLiftAdequacy.canon_sync_prompt.
(* §O.1 [app:view-models]: two writers on a two-location cell. *)
Locate examples.View.ViewLiftMultiWriter.ViewLiftMultiWriter.no_issue_order_run.
Print Assumptions examples.View.ViewLiftMultiWriter.ViewLiftMultiWriter.no_issue_order_run.
Locate examples.View.ViewLiftMultiWriter.ViewLiftMultiWriter.reorder_rel_lin.
Print Assumptions examples.View.ViewLiftMultiWriter.ViewLiftMultiWriter.reorder_rel_lin.
Locate examples.View.ViewLiftMultiWriter.ViewLiftMultiWriter.issue_trace_not_rel_lin.
Print Assumptions examples.View.ViewLiftMultiWriter.ViewLiftMultiWriter.issue_trace_not_rel_lin.
(* Thm. O.4 [thm:collapse]. *)
Locate models.view.ViewLift.ViewLift.vl_sim_by_sc.
Print Assumptions models.view.ViewLift.ViewLift.vl_sim_by_sc.
Locate models.view.ViewLift.ViewLift.sc_sim_by_vl.
Print Assumptions models.view.ViewLift.ViewLift.sc_sim_by_vl.
Locate models.view.ViewLift.ViewLift.cal_sc_to_view.
Print Assumptions models.view.ViewLift.ViewLift.cal_sc_to_view.
Locate models.view.ViewLift.ViewLift.cal_view_to_sc.
Print Assumptions models.view.ViewLift.ViewLift.cal_view_to_sc.
Locate models.view.UnderlayRefinement.UnderlayRefinement.cal_refine.
Print Assumptions models.view.UnderlayRefinement.UnderlayRefinement.cal_refine.
(* §O.3 [sec:vlhl-exchanger]: the exchanger. *)
Locate examples.View.ExchangerTSO.ExchangerImpl.Mexchanger.
Print Assumptions examples.View.ExchangerTSO.ExchangerImpl.Mexchanger.
Locate examples.View.ViewLiftCAS.ViewLiftCAS.cas_tso_to_sc.
Print Assumptions examples.View.ViewLiftCAS.ViewLiftCAS.cas_tso_to_sc.
(* §O.4 [app:vlhl-eb-stack]: the try-stack and both certified layers of the
   EB stack. *)
Locate examples.View.TryStackTSO.TryStackTSOImpl.Mtrystack.
Print Assumptions examples.View.TryStackTSO.TryStackTSOImpl.Mtrystack.
Locate examples.View.ViewLiftMem.ViewLiftMem.mem_tso_to_sc.
Print Assumptions examples.View.ViewLiftMem.ViewLiftMem.mem_tso_to_sc.
Locate examples.View.EBStackTSO.EBStackTSOImpl.components_correct.
Print Assumptions examples.View.EBStackTSO.EBStackTSOImpl.components_correct.
Locate models.view.ViewLiftTensor.ViewLiftTensor.shared_sim_by_tensor.
Print Assumptions models.view.ViewLiftTensor.ViewLiftTensor.shared_sim_by_tensor.
Locate examples.View.EBStackTSO.EBStackTSOImpl.MebstackMid.
Print Assumptions examples.View.EBStackTSO.EBStackTSOImpl.MebstackMid.
Locate examples.View.EBStackViewLift.EBStackViewLift.components_correct_sc.
Print Assumptions examples.View.EBStackViewLift.EBStackViewLift.components_correct_sc.
(* §O.5 [app:vlhl-ticket-seqlock]: the ticket SeqLock over VL(Pi_tkt). *)
Locate examples.View.SeqLockTSO.SeqLockImpl.Mseqlock.
Print Assumptions examples.View.SeqLockTSO.SeqLockImpl.Mseqlock.
Locate examples.View.ViewLiftSeqLock.ViewLiftSeqLock.seqlock_tso_to_vl.
Print Assumptions examples.View.ViewLiftSeqLock.ViewLiftSeqLock.seqlock_tso_to_vl.
Locate examples.View.ViewLiftSeqLock.ViewLiftSeqLock.Mseqlock_vl.
Print Assumptions examples.View.ViewLiftSeqLock.ViewLiftSeqLock.Mseqlock_vl.
(* §O.1 [app:view-models], §O.2 [app:view-collapse], §O.8 [sec:view-limits]:
   the ViewLift instances. *)
Locate examples.View.ViewLiftCAS.ViewLiftCAS.CASP.
Print Assumptions examples.View.ViewLiftCAS.ViewLiftCAS.CASP.
Locate examples.View.ViewLiftMem.ViewLiftMem.MemP.
Print Assumptions examples.View.ViewLiftMem.ViewLiftMem.MemP.
Locate examples.View.EBStackTSO.EBStackTSOImpl.Pall.
Print Assumptions examples.View.EBStackTSO.EBStackTSOImpl.Pall.
Locate examples.View.EBStackViewLift.EBStackViewLift.Pall_sync.
Print Assumptions examples.View.EBStackViewLift.EBStackViewLift.Pall_sync.
Locate examples.View.ViewLiftSeqLock.ViewLiftSeqLock.SLP.
Print Assumptions examples.View.ViewLiftSeqLock.ViewLiftSeqLock.SLP.
Locate examples.View.ViewLiftMultiWriter.ViewLiftMultiWriter.TP.
Print Assumptions examples.View.ViewLiftMultiWriter.ViewLiftMultiWriter.TP.
Locate examples.View.ViewLiftOMCA.ViewLiftOMCA.TPd.
Print Assumptions examples.View.ViewLiftOMCA.ViewLiftOMCA.TPd.
(* Thm. O.6 [thm:poss-sound]: stamped possibilities. *)
Locate models.view.ViewPossibility.ViewPossibility.poss_view_rt.
Print Assumptions models.view.ViewPossibility.ViewPossibility.poss_view_rt.
Locate models.view.ViewPossibility.ViewPossibility.poss_rel_lin.
Print Assumptions models.view.ViewPossibility.ViewPossibility.poss_rel_lin.
Locate models.view.ViewPossibility.ViewPossibility.timeline_valid.
Print Assumptions models.view.ViewPossibility.ViewPossibility.timeline_valid.
Locate models.view.ViewPossibility.ViewPossibility.timeline_rel_lin.
Print Assumptions models.view.ViewPossibility.ViewPossibility.timeline_rel_lin.
Locate examples.View.ViewLiftMultiWriter.ViewLiftMultiWriter.poss_run_rel_lin.
Print Assumptions examples.View.ViewLiftMultiWriter.ViewLiftMultiWriter.poss_run_rel_lin.
Locate examples.View.ViewLiftOMCA.ViewLiftOMCA.lb_rel_lin.
Print Assumptions examples.View.ViewLiftOMCA.ViewLiftOMCA.lb_rel_lin.
Locate models.view.ViewLHL.ViewLHL.vt0_not_sound.
Print Assumptions models.view.ViewLHL.ViewLHL.vt0_not_sound.
(* Prop. O.8 [prop:presentation-choice]. *)
Locate models.view.ViewLHL.ViewLHL.presentation_choice.
Print Assumptions models.view.ViewLHL.ViewLHL.presentation_choice.
Locate models.view.ViewLHL.ViewLHL.vlhl_sound.
Print Assumptions models.view.ViewLHL.ViewLHL.vlhl_sound.
Locate models.view.ViewLHL.ViewLHL.vt_sound.
Print Assumptions models.view.ViewLHL.ViewLHL.vt_sound.
Locate models.view.ViewLHL.ViewLHL.vt_complete.
Print Assumptions models.view.ViewLHL.ViewLHL.vt_complete.
Locate models.view.ViewLHL.ViewLHL.vt0_complete.
Print Assumptions models.view.ViewLHL.ViewLHL.vt0_complete.
(* Prop. O.9 [prop:view-limits]. *)
Locate examples.View.ViewLiftOMCA.ViewLiftOMCA.no_lb.
Print Assumptions examples.View.ViewLiftOMCA.ViewLiftOMCA.no_lb.
Locate examples.View.ViewLiftOMCA.ViewLiftOMCA.no_2p2w.
Print Assumptions examples.View.ViewLiftOMCA.ViewLiftOMCA.no_2p2w.
Locate examples.View.ViewLiftOMCA.ViewLiftOMCA.n6_mp_inseparable.
Print Assumptions examples.View.ViewLiftOMCA.ViewLiftOMCA.n6_mp_inseparable.
Locate examples.View.ViewLiftOMCA.ViewLiftOMCA.tso_no_n6.
Print Assumptions examples.View.ViewLiftOMCA.ViewLiftOMCA.tso_no_n6.
Locate examples.View.ViewLiftOMCA.ViewLiftOMCA.lb_rel_lin.
Print Assumptions examples.View.ViewLiftOMCA.ViewLiftOMCA.lb_rel_lin.
