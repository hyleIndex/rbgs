(** * RelaxedHoareSLTKOOTA: load buffering is allowed and out-of-thin-air
      is excluded at the interface of the SeqLock of Fig. 4 (ticket lock
      inlined) over per-instance LRA memory with fetch-and-add

    Plan: [.rocq-review/tasks/RLHL-seqlock-ticket-lra.md] §3, Phase B.
    This file is the TK (ticket lock) counterpart of
    [RelaxedHoareSLLRAOOTA] and of the composition part of
    [RelaxedHoareWSLRAComp], for the module [M2w si tw] of
    [RelaxedHoareSLTKProg].  The overlay of the TK module is literally
    SLLRA's ([F2 slx], [EI δF], [(A0, [])]).  So the definitions and
    lemmas of [RelaxedHoareSLLRAOOTA] (alias [LO]) about traces of the
    interface, about the clients and about generic underlays apply as
    they are, qualified, and so do those of [RelaxedHoareWSLRAProg],
    [RelaxedHoareWSLRAProof] and [RelaxedHoareWSLRAComp] (aliases [WSP],
    [WSPf], [WSC]).  This file proves the two module executions over the
    TK module ([lb_under_tk], with 14-event writes, and [u00_tk]) and
    instantiates the generic results with the TK main theorems
    [RelaxedHoareSLTKRead.sltk_rel_lin] and
    [RelaxedHoareSLTKRead.sltk_complin].  It changes no definition of
    those files.

    ** Main results
    - Trace level.  [LO.oota_shaped s]: the events of [s] are those of
      [R1 = (t1, fR 1) -> (1,1)], [W2 = (t1, fW 2 1 1)],
      [R2 = (t2, fR 2) -> (1,1)] and [W1 = (t2, fW 1 1 1)], with distinct
      keys; [R1] responds before [W2] is invoked, and [R2] responds
      before [W1] is invoked.  Such a trace is relaxed-linearizable under
      no relation ([LO.oota_not_rel_lin]: real time gives [R1 < W2] and
      [R2 < W1], legality gives [W1 < R1] and [W2 < R2]).
      - [sltk_no_oota]: no complete trace of [M2w si tw] over [EI δS] is
        OOTA-shaped, for every [si ⊇ slx] and every [tw] (through
        [sltk_rel_lin]).  [sltk_oota_not_trace]: so the sequential OOTA
        trace [LO.oota_trace] is not a module trace.
      - [lb_not_oota_tk]: the LB trace [RelaxedHoareSL2Exec.lb2_trace] is
        a complete trace of the TK module
        ([RelaxedHoareSLTKExec.lbx_exec]; [t1 ≠ t2], [tw 1 = t2],
        [tw 2 = t1]), is relaxed-linearizable at every [si ⊇ slx], and is
        not OOTA-shaped ([LO.lb2_not_oota_shaped]: a write is invoked
        before its thread's read responds).
    - Client level.  The clients of [LO] over the interface [F2 slx] have
      one method [cl i j]: read instance [j], write (1,1) into instance
      [i], return the pair read.  [LO.lb_client] issues an untagged write.
      [LO.oota_client] writes when the read returned (1,1), and the write
      is tagged with the read (the control dependency of a
      control-ordered operation).  [LO.cond_client] has the branch of
      [oota_client] and an untagged write.  A client runs over the TK
      module by semantic layering, as over the LTS
      [RelaxedHoareLayer.ModLTS (EI δS) (M2w slx tw)].
      - [lb_under_tk]: the SeqLock trace [LO.lb_under t1 t2] is a trace of
        [M2w slx tw] ([tw 1 = t2], [tw 2 = t1]).  The four SeqLock calls
        run one after the other.  Each write takes the ticket 0, spins
        once (reading 0), acquires ([owner_i := 1]), writes (1,1), reads 1
        in its release and releases ([owner_i := 2]); each read validates
        at its first iteration and returns (1,1).
      - [lb_client_lb_tk] ([t1 ≠ t2], [tw 1 = t2], [tw 2 = t1]): an
        execution of [lb_client] over the TK module in which [cl 1 2]
        (thread [t2]) and [cl 2 1] (thread [t1]) both return (1,1); its
        trace is complete ([LO.lbc_trace_complete]).  Thread [t2]'s
        untagged write overtakes its own read ([LO.lbprod_lb_gen]); the
        two calls are on different instances, so the pair is in [slx].
        The SeqLock trace used, [lb_under], is sequential: the overlap
        comes from the interface relation [slx].
      - [cond_client_oota_tk]: the same outcome for [cond_client].  So
        the tag, not the branch, excludes OOTA.
      - [tk_no_thin_air tw]: the TK module as an LTS satisfies
        [LO.NoThinAir] (along every path without a write invocation, no
        read returns (1,1)), for every [tw].  Its paths are its module
        traces ([RelaxedHoareLayer.modlts_paths]), hence copy-cat traces
        of [EI δF] ([sltk_complin]), and these satisfy [NoThinAir]
        ([LO.cc_no_thin_air]).
      - [oota_client_no_11_tk], [oota_client_no_oota_tk]: in no execution
        of [oota_client] over the TK module (every [tw]) does a call
        return (1,1); in particular the OOTA outcome is excluded.  Both
        follow from [LO.oota_client_never_11], which holds over every
        underlay with [NoThinAir].
      - Non-vacuity: [u00_tk] (two reads that return (0,0) form a trace
        of [M2w slx tw], every [tw]) and [oota_client_nonvac_tk] (an
        execution of [oota_client] over the TK module, every [tw], in
        which both calls return (0,0) and nothing is written, through
        [LO.oota_00_gen]).  The (1,1) branch of [oota_client], with its
        write, has a method run ([LO.oota_prod11]).  So
        [oota_client_no_11_tk] is about a nonempty set of executions, and
        the branch it excludes has a method run.
    - The write-snapshot (WS) client over the TK module.
      - [ws_over_sltk_of_absorb si n]: under [WSC.absorb_hyp si n],
        [RCompLin (Mws slx si n) (ModLTS (EI δS) (M2w slx twn))
         (initial_tagged_module (EI δS) (regs0, [])) (VF_WS si) vws_init],
        with the TK [EI δS] and [M2w].  Every overlay trace of the WS
        module run over the TK SeqLock module, complete or not, is a trace
        of the copy-cat over [VF_WS si].  Proof: [sltk_complin] (at
        [si = slx], [tw = twn]) bounds the paths of the composite
        underlay ([RelaxedHoareLayer.modlts_paths]);
        [RelaxedHoareLayer.complin_mono_under] moves the WS module to the
        copy-cat over [EI δF]; [absorb_hyp] removes the copy-cat;
        [WSPf.ws_complin] concludes.
      - The hypothesis [WSC.absorb_hyp si n] is the exact trace
        inclusion [MTraces (ModLTS (EI δF) idF) (Mws slx si n)
         (initial_tagged_module (EI δF) (A0, [])) ⊆
         MTraces (EI δF) (Mws slx si n) (A0, [])]: running the WS module
        behind the copy-cat over [EI δF] adds no trace.
        [ws_over_sltk_of_absorb_stmt] is the composition under
        [WSC.absorb_stmt], the same inclusion for every module and every
        [CCClosed] underlay, through [WSC.absorb_hyp_of_absorb].
      - Every write that the WS machine of thread [t] issues targets
        instance [Pos.to_nat t] and satisfies [Pos.eqb t (twn i) = true]
        ([WSC.ws_write_guard]), the guard of the TK [M2w slx twn].

    ** The argument for [oota_client] (in [LO])
    The invariant [LO.CInv] of a client execution states three facts.  No
    write has been emitted.  Every queued write invocation has, queued
    before it on its thread, a read response (1,1) whose handle is in its
    tag.  Every active call that committed to (1,1) still has such a
    response queued.  The scheduler cannot emit such a write, by the
    frontier constraint (F3) of [select_frontier_tagged] (a response
    precedes every invocation tagged with it).  It cannot emit the
    response (1,1) either, by [NoThinAir].  So no write is ever emitted,
    and no call returns (1,1).  The argument covers every number of
    calls, threads and instances.

    ** Scope
    - Underlay: [RelaxedHoareSLTKProg]'s LRA of trace.tex Ex.
      ex:local-ra with fetch-and-add, a sequential, multi-copy-atomic
      register file with the relation [sindep]; it is the tensor
      ⊗_i LRA[{next_i, owner_i, x_i, y_i}] with [Local] modes, encoded as
      one signature.  Module traces are taken over the plain [EI δS] from
      [(regs0, [])]; the overlay is [EI δF].
    - The paper's LRA is over the register specification of trace.tex
      Ex. ex:mem-cell (l.72-83), with [rd] and [wrt]; fetch-and-add is an
      operation of RCMem (l.198-206).  This development adds
      fetch-and-add to LRA as a [δS] case, with I_RA unchanged and mode
      [Local].
    - Each SeqLock has one writer thread (P1, the guard of [M2w]).  The
      exclusion results hold for every writer map [tw] ([sltk_no_oota]
      and [sltk_oota_not_trace] also for every [si ⊇ slx]); the LB
      executions are for [tw 1 = t2], [tw 2 = t1]; the WS composition is
      for [tw = twn] ([WSP.twn i = Pos.of_nat i]).
    - The trace-level results are for instances 1 and 2 and the value
      (1,1); the client-level exclusion holds for every [i] and [j].
    - The client interface [LO.FC] has the empty relation.  The client
      tags are written by hand ([LO.lb_write_untagged],
      [LO.oota_write_tagged], [LO.cond_write_untagged]), following the
      paper's dependency policy (writes are control-ordered, reads are
      not).  The TK module's tags are those of [RelaxedHoareSLTKProg]:
      the policy applied to the inlined body of decision 1, with κ per
      method body.
    - The client-level exclusion is proved on client executions
      ([LO.oota_client_never_11]).
    - Layering is semantic: a client runs over the LTS
      [RelaxedHoareLayer.ModLTS (EI δS) (M2w slx tw)], whose states are
      configurations of the SeqLock module.  For the WS client this is an
      instance of the paper's vertical composition (Prop
      prop:vertical-composition), in copy-cat form.

    ** K / S / P / R
    - K ([Print Assumptions], Rocq 9.2.0, 2026-11-10): the 13
      [Lemma]/[Theorem]/[Corollary] results of this file.
      - Closed under the global context: [lb_under_tk], [u00_tk],
        [lb_client_lb_tk], [cond_client_oota_tk], [oota_client_nonvac_tk].
      - [Classical_Prop.classic]: [tk_no_thin_air],
        [oota_client_no_11_tk], [oota_client_no_oota_tk],
        [ws_over_sltk_of_absorb], [ws_over_sltk_of_absorb_stmt],
        inherited from [RelaxedHoareSLTKRead.sltk_complin] (and, for the
        last two, [RelaxedHoareWSLRAProof.ws_complin]).
      - [classic] and [Eqdep.Eq_rect_eq.eq_rect_eq]: [sltk_no_oota],
        [sltk_oota_not_trace], [lb_not_oota_tk], inherited from
        [RelaxedHoareSLTKRead.sltk_rel_lin].
      No proof here uses an axiom directly; there is no [vm_compute] or
      [native_compute].  The reused lemmas [LO.oota_not_rel_lin],
      [LO.lb2_not_oota_shaped], [LO.lbprod_lb_gen], [LO.lb_prod],
      [LO.cond_prod], [LO.cc_no_thin_air], [LO.oota_client_never_11],
      [LO.oota_00_gen], [LO.oota_trace_shaped], [LO.oota_trace_complete],
      [LO.lbc_trace_complete], [LO.oota_prod11],
      [WSC.absorb_hyp_of_absorb] and [WSC.ws_write_guard] are closed.
    - S: as listed above.
    - P: paper (the PLDI draft at
      [async-ccal/POPL2027/relaxed linearizability/PLDI]; line numbers of
      2026-11-10): Fig. fig:decompose-po-variants (figures/LBOOTA.tex) and
      intro.tex (in the guarded variant each write's invocation follows
      its read's response, which rules out OOTA); implex.tex l.303 (LB
      at the SeqLock level); Appendix Lemma lem:wsc-dep
      (Appendix/implementation-details.tex l.515), whose frontier
      constraint (F3) the invariant of [LO] applies directly;
      Fig. 4 (figures/OverviewComposition.tex l.24-36), with the ticket
      lock of implex.tex §6.3 (l.228-239) inlined; the dependency policy,
      Appendix/implementation-details.tex l.99-111 ([ctrlops_Mem = {wrt}]),
      with κ per method body (l.298-303), and the tags are this policy
      applied to the inlined body; LRA, trace.tex Ex. ex:local-ra
      (l.248-255), over the register specification with [rd] and [wrt],
      to which this development adds fetch-and-add (above); Thm.
      thm:ei-absorb (Appendix/relaxedlin.tex l.1630): the first inclusion
      in its proof, ν;cc_E;⟦N⟧ ⊆ OT(N, EI(ν)), is the paper counterpart
      of the hypothesis [WSC.absorb_hyp] for [ν = δF] from [A0] and
      [N = Mws slx si n], whose copy-cat runs over [EI δF]; Prop
      prop:vertical-composition (relaxedlin.tex l.51) and
      Ex. ex:write-snapshot (trace.tex l.85, the WS client).
    - R: reviewer W1 (the composed SeqLocks exhibit LB), for the SeqLock of
      Fig. 4 itself (author decision 2026-11-10): over the TK module, LB
      is allowed ([lb_not_oota_tk], [lb_client_lb_tk]) and a client with
      the dependency excludes OOTA ([oota_client_no_oota_tk]). *)

From Stdlib Require Import List Bool Arith.PeanoNat PArith.PArith micromega.Lia.
Require Import models.EffectSignatures.
Require Import models.RelaxedSignature.
Require Import models.LinCCAL.
Require Import models.simlin.RelaxedLTS.
Require Import models.simlin.RelaxedLang.
Require Import models.simlin.RelaxedSemantics.
Require Import models.simlin.RelaxedModuleSemantics.
Require Import models.simlin.RelaxedTraceLin.
Require Import models.simlin.RelaxedGSim.
Require Import models.simlin.RelaxedHoareBase.
Require Import models.simlin.RelaxedHoareSpec.
Require Import models.simlin.RelaxedHoareCompLin.
Require Import models.simlin.RelaxedHoareCompLinSpec.
Require Import models.simlin.RelaxedHoareRun.
Require Import models.simlin.RelaxedHoareLayer.
Require Import models.view.PrefixView.
Require Import examples.Relaxed.RelaxedHoareSL2Prog.
Require Import examples.Relaxed.RelaxedHoareSL2Exec.
Require Import examples.Relaxed.RelaxedHoareSLLRAOOTA.
Require Import examples.Relaxed.RelaxedHoareWSLRAProg.
Require Import examples.Relaxed.RelaxedHoareWSLRAProof.
Require Import examples.Relaxed.RelaxedHoareWSLRAComp.
Require Import examples.Relaxed.RelaxedHoareSLTKProg.
Require Import examples.Relaxed.RelaxedHoareSLTKExec.
Require Import examples.Relaxed.RelaxedHoareSLTKRead.

Import ListNotations.

Module RelaxedHoareSLTKOOTA.
  Import LinCCALBase.
  Import RelaxedSig.
  Import RelaxedLTSSpec.
  Import RelaxedLang.
  Import RelaxedSemantics.
  Import RelaxedHoareRun.
  Import RelaxedHoareSLTKProg.

  Module SX := RelaxedHoareSL2Exec.RelaxedHoareSL2Exec.
  Module MS := RelaxedModuleSemantics.
  Module LO := RelaxedHoareSLLRAOOTA.RelaxedHoareSLLRAOOTA.
  Module WSP := RelaxedHoareWSLRAProg.RelaxedHoareWSLRAProg.
  Module WSPf := RelaxedHoareWSLRAProof.RelaxedHoareWSLRAProof.
  Module WSC := RelaxedHoareWSLRAComp.RelaxedHoareWSLRAComp.

  Local Abbreviation selF si := (@PrefixView.sel (F2 si)).
  Local Abbreviation VES := (RelaxedHoareSpec.EI (F := E_L) δS).
  Local Abbreviation VEF := (RelaxedHoareSpec.EI (F := F2 slx) δF).

  (** ** Part 1. The trace level *)

  (** No complete trace of the TK module is OOTA-shaped, at every
      [si ⊇ slx] (through the main theorem). *)
  Corollary sltk_no_oota si tw s :
    (forall o o', slx o o' -> si o o') ->
    RelaxedHoareCompLin.MTraces VES (M2w si tw) (regs0, []) s ->
    PrefixView.complete s -> ~ LO.oota_shaped s.
  Proof.
    intros Hsi Hm Hc Ho.
    exact (LO.oota_not_rel_lin si si s Ho (RelaxedHoareSLTKRead.sltk_rel_lin si tw s Hsi Hm Hc)).
  Qed.

  (** So the sequential OOTA trace is not a trace of the TK module, for
      any writer map and any threads. *)
  Corollary sltk_oota_not_trace si tw t1 t2 :
    (forall o o', slx o o' -> si o o') ->
    ~ RelaxedHoareCompLin.MTraces VES (M2w si tw) (regs0, []) (LO.oota_trace si t1 t2).
  Proof.
    intros Hsi Hm.
    exact (sltk_no_oota si tw _ Hsi Hm (LO.oota_trace_complete si t1 t2) (LO.oota_trace_shaped si t1 t2)).
  Qed.

  (** LB is a complete trace of the TK module, relaxed-linearizable at
      every [si ⊇ slx], and not OOTA-shaped. *)
  Theorem lb_not_oota_tk si tw t1 t2 :
    (forall o o', slx o o' -> si o o') -> t1 <> t2 -> tw 1 = t2 -> tw 2 = t1 ->
    RelaxedHoareCompLin.MTraces VES (M2w si tw) (regs0, []) (SX.lb2_trace si t1 t2) /\
    PrefixView.complete (SX.lb2_trace si t1 t2) /\
    RelaxedTraceLin.rel_lin (selF si) (SX.lb2_trace si t1 t2) si (RelaxedHoareSpec.seq_legal (F := F2 si) δF A0) /\
    ~ LO.oota_shaped (SX.lb2_trace si t1 t2).
  Proof.
    intros Hsi Ht H1 H2. destruct (RelaxedHoareSLTKExec.lbx_exec si tw t1 t2 Ht H1 H2) as [Hm Hc].
    split; [exact Hm |]. split; [exact Hc |]. split.
    - exact (RelaxedHoareSLTKRead.sltk_rel_lin si tw _ Hsi Hm Hc).
    - apply LO.lb2_not_oota_shaped.
  Qed.

  (** ** Part 2. Clients over the TK module: LB *)

  Local Ltac fresh_call := cbn; let H := fresh in intros H; repeat (destruct H as [H | H]; [discriminate H |]); exact H.

  Local Ltac fresh_used Hk Hu :=
    cbn [map app] in Hu; untag_rw_in Hu; cbn in Hk, Hu;
    repeat (destruct Hk as [<- | Hk]; [repeat (destruct Hu as [Hu | Hu]; [discriminate Hu |]); exact Hu |]); exact Hk.

  Local Ltac res0 := ei_res (@nil (RelaxedTraceLin.Op E_L)).

  (** [LO.lb_under] is a trace of the TK module: the four SeqLock calls
      run one after the other (writer map: [tw 1 = t2], [tw 2 = t1]).
      Overlay handles 1, 2, 3, 0.  Underlay handles: [t2]'s write of
      instance 1 0..6, [t1]'s read of instance 1 10..13, [t1]'s write of
      instance 2 20..26, [t2]'s read of instance 2 30..33.  Each write
      takes the ticket 0 ([next_i := 2]), spins once (reading 0),
      acquires ([owner_i := 1]), writes (1,1), reads 1 in its release and
      releases ([owner_i := 2]); each read returns (1,1) at its first
      iteration (2, 1, 1, 2). *)
  Lemma lb_under_tk tw t1 t2 :
    tw 1 = t2 -> tw 2 = t1 ->
    RelaxedHoareCompLin.MTraces VES (M2w slx tw) (regs0, []) (LO.lb_under t1 t2).
  Proof.
    intros Htw1 Htw2.
    destruct (wr_guard_prod slx tw t2 1 0 0 1 1 1 Htw1) as (trw1 & Hpw1 & Hmw1 & _).
    destruct (rd_prod slx t1 1 10 2 1 1 eq_refl) as (trr1 & Hpr1 & Hmr1 & _).
    destruct (wr_guard_prod slx tw t1 2 20 0 1 1 1 Htw2) as (trw2 & Hpw2 & Hmw2 & _).
    destruct (rd_prod slx t2 2 30 2 1 1 eq_refl) as (trr2 & Hpr2 & Hmr2 & _).
    destruct trw1 as [|w0 [|w1 [|w2 [|w3 [|w4 [|w5 [|w6 [|w7 [|w8 [|w9 [|w10 [|w11 [|w12 [|w13 [|w14 trw1]]]]]]]]]]]]]]];
      try discriminate Hmw1.
    pose proof Hmw1 as Hmw1'. injection Hmw1' as V0 V1 V2 V3 V4 V5 V6 V7 V8 V9 V10 V11 V12 V13.
    destruct trr1 as [|r0 [|r1 [|r2 [|r3 [|r4 [|r5 [|r6 [|r7 [|r8 trr1]]]]]]]]]; try discriminate Hmr1.
    pose proof Hmr1 as Hmr1'. injection Hmr1' as R0 R1 R2 R3 R4 R5 R6 R7.
    destruct trw2 as [|u0 [|u1 [|u2 [|u3 [|u4 [|u5 [|u6 [|u7 [|u8 [|u9 [|u10 [|u11 [|u12 [|u13 [|u14 trw2]]]]]]]]]]]]]]];
      try discriminate Hmw2.
    pose proof Hmw2 as Hmw2'. injection Hmw2' as U0 U1 U2 U3 U4 U5 U6 U7 U8 U9 U10 U11 U12 U13.
    destruct trr2 as [|x0 [|x1 [|x2 [|x3 [|x4 [|x5 [|x6 [|x7 [|x8 trr2]]]]]]]]]; try discriminate Hmr2.
    pose proof Hmr2 as Hmr2'. injection Hmr2' as X0 X1 X2 X3 X4 X5 X6 X7.
    do 2 eexists. split.
    - (* t2 writes (1,1) into instance 1 *)
      eapply MS.tagged_module_execution_cons.
      { eapply MS.tagged_invoke with (t := t2) (h := 1); [intros [] | exact Hpw1 |].
        rewrite Hmw1. split; [cbn; repeat constructor; cbn; intuition discriminate | intros key _ []]. }
      cbn [app MS.schedule_trace_tagged map].
      m_step (sk slx t2 1) w0 m_here ei_inv. m_step (sk slx t2 1) w1 m_here res0.
      m_step (sk slx t2 1) w2 m_here ei_inv. m_step (sk slx t2 1) w3 m_here res0.
      m_step (sk slx t2 1) w4 m_here ei_inv. m_step (sk slx t2 1) w5 m_here res0.
      m_step (sk slx t2 1) w6 m_here ei_inv. m_step (sk slx t2 1) w7 m_here res0.
      m_step (sk slx t2 1) w8 m_here ei_inv. m_step (sk slx t2 1) w9 m_here res0.
      m_step (sk slx t2 1) w10 m_here ei_inv. m_step (sk slx t2 1) w11 m_here res0.
      m_step (sk slx t2 1) w12 m_here ei_inv. m_step (sk slx t2 1) w13 m_here res0.
      m_return (fW 1 1 1).
      (* t1 reads (1,1) from instance 1 *)
      eapply MS.tagged_module_execution_cons.
      { eapply MS.tagged_invoke with (t := t1) (h := 2); [fresh_call | exact Hpr1 |].
        rewrite Hmr1. split; [cbn; repeat constructor; cbn; intuition discriminate |].
        intros key Hk Hu. fresh_used Hk Hu. }
      cbn [app MS.schedule_trace_tagged map].
      m_step (sk slx t1 2) r0 m_here ei_inv. m_step (sk slx t1 2) r1 m_here res0.
      m_step (sk slx t1 2) r2 m_here ei_inv. m_step (sk slx t1 2) r3 m_here res0.
      m_step (sk slx t1 2) r4 m_here ei_inv. m_step (sk slx t1 2) r5 m_here res0.
      m_step (sk slx t1 2) r6 m_here ei_inv. m_step (sk slx t1 2) r7 m_here res0.
      m_return (fR 1).
      (* t1 writes (1,1) into instance 2 *)
      eapply MS.tagged_module_execution_cons.
      { eapply MS.tagged_invoke with (t := t1) (h := 3); [fresh_call | exact Hpw2 |].
        rewrite Hmw2. split; [cbn; repeat constructor; cbn; intuition discriminate |].
        intros key Hk Hu. fresh_used Hk Hu. }
      cbn [app MS.schedule_trace_tagged map].
      m_step (sk slx t1 3) u0 m_here ei_inv. m_step (sk slx t1 3) u1 m_here res0.
      m_step (sk slx t1 3) u2 m_here ei_inv. m_step (sk slx t1 3) u3 m_here res0.
      m_step (sk slx t1 3) u4 m_here ei_inv. m_step (sk slx t1 3) u5 m_here res0.
      m_step (sk slx t1 3) u6 m_here ei_inv. m_step (sk slx t1 3) u7 m_here res0.
      m_step (sk slx t1 3) u8 m_here ei_inv. m_step (sk slx t1 3) u9 m_here res0.
      m_step (sk slx t1 3) u10 m_here ei_inv. m_step (sk slx t1 3) u11 m_here res0.
      m_step (sk slx t1 3) u12 m_here ei_inv. m_step (sk slx t1 3) u13 m_here res0.
      m_return (fW 2 1 1).
      (* t2 reads (1,1) from instance 2 *)
      eapply MS.tagged_module_execution_cons.
      { eapply MS.tagged_invoke with (t := t2) (h := 0); [fresh_call | exact Hpr2 |].
        rewrite Hmr2. split; [cbn; repeat constructor; cbn; intuition discriminate |].
        intros key Hk Hu. fresh_used Hk Hu. }
      cbn [app MS.schedule_trace_tagged map].
      m_step (sk slx t2 0) x0 m_here ei_inv. m_step (sk slx t2 0) x1 m_here res0.
      m_step (sk slx t2 0) x2 m_here ei_inv. m_step (sk slx t2 0) x3 m_here res0.
      m_step (sk slx t2 0) x4 m_here ei_inv. m_step (sk slx t2 0) x5 m_here res0.
      m_step (sk slx t2 0) x6 m_here ei_inv. m_step (sk slx t2 0) x7 m_here res0.
      m_return (fR 2).
      apply MS.tagged_module_execution_refl.
    - reflexivity.
  Qed.

  (** Client-level LB over the TK SeqLock module, by semantic layering
      ([RelaxedHoareLayer.ModLTS]): both calls of [LO.lb_client] return
      (1,1). *)
  Theorem lb_client_lb_tk tw t1 t2 :
    t1 <> t2 -> tw 1 = t2 -> tw 2 = t1 ->
    RelaxedHoareCompLin.MTraces (RelaxedHoareLayer.ModLTS VES (M2w slx tw))
      LO.lb_client (@MS.initial_tagged_module E_L (F2 slx) VES (regs0, [])) (LO.lbc_trace t1 t2).
  Proof.
    intros Ht H1 H2.
    destruct (proj2 (RelaxedHoareLayer.modlts_paths _ _ _ _) (lb_under_tk tw t1 t2 H1 H2)) as (v' & Hp).
    exact (LO.lbprod_lb_gen _ _ _ v' t1 t2 LO.lb_prod Ht Hp).
  Qed.

  (** Control experiment: [LO.cond_client] (the branch of [oota_client],
      no tag) produces the OOTA outcome over the TK module. *)
  Theorem cond_client_oota_tk tw t1 t2 :
    t1 <> t2 -> tw 1 = t2 -> tw 2 = t1 ->
    RelaxedHoareCompLin.MTraces (RelaxedHoareLayer.ModLTS VES (M2w slx tw))
      LO.cond_client (@MS.initial_tagged_module E_L (F2 slx) VES (regs0, [])) (LO.lbc_trace t1 t2).
  Proof.
    intros Ht H1 H2.
    destruct (proj2 (RelaxedHoareLayer.modlts_paths _ _ _ _) (lb_under_tk tw t1 t2 H1 H2)) as (v' & Hp).
    exact (LO.lbprod_lb_gen _ _ _ v' t1 t2 LO.cond_prod Ht Hp).
  Qed.

  (** ** Part 3. No out-of-thin-air values for [oota_client] over the TK
      module *)

  (** The TK module as an LTS has no thin-air reads: its paths are
      copy-cat traces of [EI δF] ([sltk_complin] at [slx]). *)
  Lemma tk_no_thin_air tw :
    LO.NoThinAir (RelaxedHoareLayer.ModLTS VES (M2w slx tw)) (@MS.initial_tagged_module E_L (F2 slx) VES (regs0, [])).
  Proof.
    intros u v Hp Hw.
    assert (Hm : RelaxedHoareCompLin.MTraces VES (M2w slx tw) (regs0, []) u)
      by (apply RelaxedHoareLayer.modlts_paths; exists v; exact Hp).
    exact (LO.cc_no_thin_air u (RelaxedHoareSLTKRead.sltk_complin slx tw (fun _ _ H => H) u Hm) Hw).
  Qed.

  (** [LO.oota_client] over the TK module: no call returns (1,1), for
      every writer map [tw]. *)
  Theorem oota_client_no_11_tk tw s :
    RelaxedHoareCompLin.MTraces (RelaxedHoareLayer.ModLTS VES (M2w slx tw))
      LO.oota_client (@MS.initial_tagged_module E_L (F2 slx) VES (regs0, [])) s ->
    forall e, In e s -> ~ LO.client_res11 e.
  Proof. exact (LO.oota_client_never_11 _ _ (tk_no_thin_air tw) s). Qed.

  (** The client-level OOTA outcome is excluded: no execution of
      [oota_client] over the TK module has a call [cl 2 1] and a call
      [cl 1 2] that both return (1,1). *)
  Corollary oota_client_no_oota_tk tw s :
    RelaxedHoareCompLin.MTraces (RelaxedHoareLayer.ModLTS VES (M2w slx tw))
      LO.oota_client (@MS.initial_tagged_module E_L (F2 slx) VES (regs0, [])) s ->
    ~ exists t1 h1 t2 h2,
        In (Build_ThreadEvent t1 (@ResEv LO.FC h1 (LO.cl 2 1) (1, 1))) s /\
        In (Build_ThreadEvent t2 (@ResEv LO.FC h2 (LO.cl 1 2) (1, 1))) s.
  Proof. intros Hm (t1 & h1 & t2 & h2 & H1 & _). exact (oota_client_no_11_tk tw s Hm _ H1 eq_refl). Qed.

  (** ** Part 4. Non-vacuity of the exclusion *)

  (** [LO.u00]: [t2] reads (0,0) from instance 2, then [t1] reads (0,0)
      from instance 1, as a trace of the TK module (every [tw]).  Overlay
      handles 0, 2; underlay handles 0..3, 10..13. *)
  Lemma u00_tk tw t1 t2 :
    RelaxedHoareCompLin.MTraces VES (M2w slx tw) (regs0, []) (LO.u00 t1 t2).
  Proof.
    destruct (rd_prod slx t2 2 0 0 0 0 eq_refl) as (trr2 & Hpr2 & Hmr2 & _).
    destruct (rd_prod slx t1 1 10 0 0 0 eq_refl) as (trr1 & Hpr1 & Hmr1 & _).
    destruct trr2 as [|x0 [|x1 [|x2 [|x3 [|x4 [|x5 [|x6 [|x7 [|x8 trr2]]]]]]]]]; try discriminate Hmr2.
    pose proof Hmr2 as Hmr2'. injection Hmr2' as X0 X1 X2 X3 X4 X5 X6 X7.
    destruct trr1 as [|r0 [|r1 [|r2 [|r3 [|r4 [|r5 [|r6 [|r7 [|r8 trr1]]]]]]]]]; try discriminate Hmr1.
    pose proof Hmr1 as Hmr1'. injection Hmr1' as R0 R1 R2 R3 R4 R5 R6 R7.
    do 2 eexists. split.
    - eapply MS.tagged_module_execution_cons.
      { eapply MS.tagged_invoke with (t := t2) (h := 0); [intros [] | exact Hpr2 |].
        rewrite Hmr2. split; [cbn; repeat constructor; cbn; intuition discriminate | intros key _ []]. }
      cbn [app MS.schedule_trace_tagged map].
      m_step (sk slx t2 0) x0 m_here ei_inv. m_step (sk slx t2 0) x1 m_here res0.
      m_step (sk slx t2 0) x2 m_here ei_inv. m_step (sk slx t2 0) x3 m_here res0.
      m_step (sk slx t2 0) x4 m_here ei_inv. m_step (sk slx t2 0) x5 m_here res0.
      m_step (sk slx t2 0) x6 m_here ei_inv. m_step (sk slx t2 0) x7 m_here res0.
      m_return (fR 2).
      eapply MS.tagged_module_execution_cons.
      { eapply MS.tagged_invoke with (t := t1) (h := 2); [fresh_call | exact Hpr1 |].
        rewrite Hmr1. split; [cbn; repeat constructor; cbn; intuition discriminate |].
        intros key Hk Hu. fresh_used Hk Hu. }
      cbn [app MS.schedule_trace_tagged map].
      m_step (sk slx t1 2) r0 m_here ei_inv. m_step (sk slx t1 2) r1 m_here res0.
      m_step (sk slx t1 2) r2 m_here ei_inv. m_step (sk slx t1 2) r3 m_here res0.
      m_step (sk slx t1 2) r4 m_here ei_inv. m_step (sk slx t1 2) r5 m_here res0.
      m_step (sk slx t1 2) r6 m_here ei_inv. m_step (sk slx t1 2) r7 m_here res0.
      m_return (fR 1).
      apply MS.tagged_module_execution_refl.
    - reflexivity.
  Qed.

  (** [LO.oota_client] has an execution over the TK module (every [tw])
      in which both calls read (0,0) and return it, and nothing is
      written. *)
  Theorem oota_client_nonvac_tk tw t1 t2 :
    t1 <> t2 ->
    RelaxedHoareCompLin.MTraces (RelaxedHoareLayer.ModLTS VES (M2w slx tw))
      LO.oota_client (@MS.initial_tagged_module E_L (F2 slx) VES (regs0, [])) (LO.oc00 t1 t2).
  Proof.
    intros Ht. destruct (proj2 (RelaxedHoareLayer.modlts_paths _ _ _ _) (u00_tk tw t1 t2)) as (v' & Hp).
    exact (LO.oota_00_gen _ _ v' t1 t2 Ht Hp).
  Qed.

  (** ** Part 5. The write-snapshot client over the TK module *)

  (** The WS module over the TK SeqLock module [M2w slx twn] (writer of
      instance [i]: thread [twn i]), run over the TK [EI δS] from
      [(regs0, [])], under [WSC.absorb_hyp si n]: copy-cat inclusion into
      the weak specification [VF_WS si], for every overlay trace,
      complete or not. *)
  Theorem ws_over_sltk_of_absorb si n :
    WSC.absorb_hyp si n ->
    RelaxedHoareCompLin.RCompLin (WSP.Mws slx si n) (RelaxedHoareLayer.ModLTS VES (M2w slx WSP.twn))
      (@MS.initial_tagged_module E_L (F2 slx) VES (regs0, [])) (WSP.VF_WS si) WSP.vws_init.
  Proof.
    intros Hab.
    apply (RelaxedHoareLayer.complin_mono_under (WSP.Mws slx si n) _
             (RelaxedHoareLayer.ModLTS VEF (@RelaxedHoareCompLin.idF (F2 slx)))
             _ (@MS.initial_tagged_module (F2 slx) (F2 slx) VEF (A0, []))).
    - intros u Hu. apply RelaxedHoareLayer.modlts_paths in Hu. apply RelaxedHoareLayer.modlts_paths.
      exact (RelaxedHoareSLTKRead.sltk_complin slx WSP.twn (fun _ _ H => H) u Hu).
    - intros s Hs. apply (WSPf.ws_complin si n). apply Hab. exact Hs.
  Qed.

  (** The same under the general statement [WSC.absorb_stmt]. *)
  Corollary ws_over_sltk_of_absorb_stmt :
    WSC.absorb_stmt -> forall si n,
    RelaxedHoareCompLin.RCompLin (WSP.Mws slx si n) (RelaxedHoareLayer.ModLTS VES (M2w slx WSP.twn))
      (@MS.initial_tagged_module E_L (F2 slx) VES (regs0, [])) (WSP.VF_WS si) WSP.vws_init.
  Proof. intros Hab si n. exact (ws_over_sltk_of_absorb si n (WSC.absorb_hyp_of_absorb Hab si n)). Qed.

End RelaxedHoareSLTKOOTA.
