(** * RelaxedHoareSLTKExec: module executions of the RLHL SeqLock of
      Fig. 4 (ticket lock inlined) over per-instance LRA memory with
      fetch-and-add

    Plan: [.rocq-review/tasks/RLHL-seqlock-ticket-lra.md] §1.8 (module
    executions) and §3; the GO/NO-GO items of Checkpoint 1 (§4) in this
    file are [lbx_exec_mtraces], [lbx_exec] and [skip_exec].  This file is
    the TK (ticket lock) counterpart of [RelaxedHoareSLLRAExec]: the same
    LB execution, with 14-event writes (faa, one spin, acquire, [wr x],
    [wr y], release read, release write) in place of SLLRA's 10-event
    writes, and two new executions of the reader's loop ([skip_exec],
    [retry_exec]).  It uses [RelaxedHoareSLTKProg] (the module
    [M2w si tw], [δS], [regs0], the productions [rd_prod], [rd_skip_prod],
    [rd_retry_prod_gen], [wr_guard_prod], and the execution tactics) and
    [RelaxedHoareSL2Exec] (alias [SX]: the traces [lb2_trace] and
    [retry_trace], the projection [underlay_of_thread], and the
    trace-level results); neither file is edited.

    ** Main results
    - [lbx_exec_mtraces si tw t1 t2]: for every overlay relation [si],
      writer map [tw] with [tw 1 = t2], [tw 2 = t1], and threads
      [t1 ≠ t2], the cross-SeqLock LB trace [SX.lb2_trace si t1 t2] is a
      trace of the TK module [M2w si tw] over [EI δS] from [regs0]:
      [t2] reads instance 2 and then writes (1,1) into instance 1; [t1]
      reads instance 1 and then writes (1,1) into instance 2; both reads
      return (1,1).  The schedule: each of the 14 events of [t2]'s write
      of instance 1 overtakes all eight queued events of [t2]'s older
      read of instance 2 (same thread; every pair of invocations is
      semi-independent because the instances differ, the faa included,
      [RelaxedHoareSLTKProg.lb_crossing], and no tag of the write names a
      handle of the read); then [t1] reads (1,1) from instance 1 and
      writes instance 2; finally [t2]'s read runs and returns (1,1).
      Each write takes the ticket 0, spins once (reading 0), acquires
      ([owner := 1]), reads 1 in its release and releases
      ([owner := 2]).  [lbx_exec] adds completeness.
    - [lbx_rel_lin], [lbx_rel_lin_slx], [lbx_not_rel_lin_slRA]: trace
      level, re-exported from [SX] with the statements of SLLRAExec: the
      LB trace is relaxed-linearizable under every relation containing
      [slsi], in particular [slx] ([t1 ≠ t2]), and under no relation
      contained in [slRA].
    - [sltk_not_rel_lin_slRA]: hence the TK module has a complete trace
      that is relaxed-linearizable at no [si ⊆ slRA].
    - [skip_exec si tw t1 t2] ([t1 ≠ t2], [tw 1 = t1]): a module
      execution whose overlay trace is [SX.retry_trace si t1 t2] ([t1]
      writes (1,1) into instance 1 while [t2] reads it and gets (1,1)),
      in which [t1]'s underlay events are one write
      ([wr_evs t1 1 0 0 1 1 1]: ticket 0, one spin reading 0, release
      read 1) and [t2]'s are a skipped iteration (the first read of
      [owner_1] returns 1, odd: Fig. 4's early [continue]) followed by a
      validating iteration (2, 1, 1, 2).  The schedule: both calls are
      invoked; the write emits its faa, its spin and its acquire
      ([owner_1 := 1]); the reader's skipped read and its response each
      cross the write's 8 remaining queued events (other thread); the
      write completes ([owner_1 := 2]) and responds; the reader's next
      iteration validates and returns (1,1).  The overlay trace is that
      of a run without the skip, so the statement exposes the underlay
      events of both threads.  [skip_exec_mtraces]: its [MTraces] form,
      with completeness.
    - [retry_exec] (the optional item of §1.8), same shape and overlay
      trace: [t2]'s first iteration reads [owner_1 = 0] (even),
      [x_1 = 0] and [y_1 = 0], each event crossing all 14 queued events of
      the write (other thread); the write then runs to completion and
      responds; the iteration's last read of [owner_1] returns 2 ≠ 0, so
      its validation fails (Fig. 4's path "q1 even, q1 ≠ q2"); the second
      iteration reads 2, 1, 1, 2 and returns (1,1).
      [retry_exec_mtraces]: its [MTraces] form, with completeness.

    ** Scope
    - The results are module executions of [M2w si tw] and their traces,
      for the values (1,1), instances 1 and 2 (LB) or 1 (skip, retry), and
      two distinct threads.  Module traces are taken over the plain
      [EI δS] from [(regs0, [])], as in [MTraces]; the overlay is
      [EI δF].
    - Underlay: [RelaxedHoareSLTKProg]'s LRA of trace.tex
      Ex. ex:local-ra with fetch-and-add, a sequential, multi-copy-atomic
      register file with the relation [sindep]; it is the tensor
      ⊗_i LRA[{next_i, owner_i, x_i, y_i}] with [Local] modes, encoded as
      one signature.
    - The paper's LRA is over the register specification of
      trace.tex Ex. ex:mem-cell (l.72-83), with [rd] and [wrt];
      fetch-and-add is an operation of RCMem (l.198-206).  This
      development adds fetch-and-add to LRA as a [δS] case, with I_RA
      unchanged and mode [Local].
    - Each SeqLock has one writer thread (P1, the guard of [M2w]).  In
      each execution here every write spins once, and its spin reads its
      ticket ([wr_evs]).  The back edge of the spin loop is produced at
      the program level by [RelaxedHoareSLTKProg.wr_prod2].
    - The tags are those of [RelaxedHoareSLTKProg]: the policy applied to
      the inlined body of decision 1, with κ per method body.  The
      same-thread crossings in this file are those of the LB execution,
      between calls of different instances; there the write's tags name
      the write's own handles (its faa, spin and release read), so no tag
      blocks one of these crossings.
    - Every crossing is checked by the kernel against [must_precede]: the
      scripts discharge each one with [cross_ok] (different threads, or
      [sindep_ok] computing [sindep_b], or handle and tag facts), with no
      hand-written crossing proof.

    ** K / S / P / R
    - K: all 10 [Theorem]/[Corollary] results of this file are closed
      under the global context ([Print Assumptions], Rocq 9.2.0,
      2026-11-10); the reused SL2Exec lemmas [lb2_rel_lin_slsi_gen],
      [lb2_not_rel_lin], [lb2_complete] and [retry_complete] are closed as
      well.
    - S: as listed above: module executions (LB with 14-event writes; the
      reader's early [continue]; the reader's failed validation) and the
      trace-level LB facts.
    - P: paper (the PLDI draft at
      [async-ccal/POPL2027/relaxed linearizability/PLDI]; line numbers of
      2026-11-10): Fig. 4 (figures/OverviewComposition.tex l.24-36), whose
      reader's early [continue] (l.30) occurs in [skip_exec], with the
      ticket lock of implex.tex §6.3 (l.228-239) inlined; the dependency
      policy, Appendix/implementation-details.tex l.99-111, with κ per
      method body (l.298-303), and the tags are this policy applied to the
      inlined body; LRA, trace.tex Ex. ex:local-ra (l.248-255), over the
      register specification with [rd] and [wrt], to which this
      development adds fetch-and-add (above).  The LB execution is the
      proposal's LB example (two SeqLocks over separate LRA memories,
      composed side by side).
    - R: reviewer W1 (the abstract claim that the RLHL SeqLock admits LB),
      now for the SeqLock of Fig. 4 itself (author decision 2026-11-10);
      plan §6 point 3 (coverage of the new reader code by module traces:
      [skip_exec], [retry_exec]). *)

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
Require Import models.view.PrefixView.
Require Import examples.Relaxed.RelaxedHoareSL2Prog.
Require Import examples.Relaxed.RelaxedHoareSL2Exec.
Require Import examples.Relaxed.RelaxedHoareSLTKProg.

Import ListNotations.

Module RelaxedHoareSLTKExec.
  Import LinCCALBase.
  Import RelaxedSig.
  Import RelaxedLTSSpec.
  Import RelaxedLang.
  Import RelaxedSemantics.
  Import RelaxedHoareRun.
  Import RelaxedHoareSLTKProg.

  Module SX := RelaxedHoareSL2Exec.RelaxedHoareSL2Exec.

  Local Ltac fresh_call := cbn; let H := fresh in intros H; repeat (destruct H as [H | H]; [discriminate H |]); exact H.

  Local Ltac fresh_used Hk Hu :=
    cbn [map app] in Hu; untag_rw_in Hu; cbn in Hk, Hu;
    repeat (destruct Hk as [<- | Hk]; [repeat (destruct Hu as [Hu | Hu]; [discriminate Hu |]); exact Hu |]); exact Hk.

  Local Ltac res0 := ei_res (@nil (RelaxedTraceLin.Op E_L)).

  (** ** Load buffering across two SeqLocks

      Overlay handles: [t2]'s read 0, [t2]'s write 1, [t1]'s read 2,
      [t1]'s write 3.  Underlay handles: [t2]'s read 0..3, [t2]'s write
      10..16, [t1]'s read 20..23, [t1]'s write 30..36. *)
  Theorem lbx_exec_mtraces si tw t1 t2 :
    t1 <> t2 -> tw 1 = t2 -> tw 2 = t1 ->
    RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := E_L) δS) (M2w si tw) (regs0, [])
      (SX.lb2_trace si t1 t2).
  Proof.
    intros Ht12 Htw1 Htw2.
    destruct (rd_prod si t2 2 0 2 1 1 eq_refl) as (trr2 & Hpr2 & Hmr2 & Hdr2).
    destruct (wr_guard_prod si tw t2 1 10 0 1 1 1 Htw1) as (trw1 & Hpw1 & Hmw1 & Hdw1).
    destruct (rd_prod si t1 1 20 2 1 1 eq_refl) as (trr1 & Hpr1 & Hmr1 & Hdr1).
    destruct (wr_guard_prod si tw t1 2 30 0 1 1 1 Htw2) as (trw2 & Hpw2 & Hmw2 & Hdw2).
    destruct trr2 as [|x0 [|x1 [|x2 [|x3 [|x4 [|x5 [|x6 [|x7 [|x8 trr2]]]]]]]]]; try discriminate Hmr2.
    pose proof Hmr2 as Hmr2'. injection Hmr2' as X0 X1 X2 X3 X4 X5 X6 X7.
    destruct trw1 as [|w0 [|w1 [|w2 [|w3 [|w4 [|w5 [|w6 [|w7 [|w8 [|w9 [|w10 [|w11 [|w12 [|w13 [|w14 trw1]]]]]]]]]]]]]]];
      try discriminate Hmw1.
    pose proof Hmw1 as Hmw1'. injection Hmw1' as V0 V1 V2 V3 V4 V5 V6 V7 V8 V9 V10 V11 V12 V13.
    destruct trr1 as [|r0 [|r1 [|r2 [|r3 [|r4 [|r5 [|r6 [|r7 [|r8 trr1]]]]]]]]]; try discriminate Hmr1.
    pose proof Hmr1 as Hmr1'. injection Hmr1' as R0 R1 R2 R3 R4 R5 R6 R7.
    destruct trw2 as [|u0 [|u1 [|u2 [|u3 [|u4 [|u5 [|u6 [|u7 [|u8 [|u9 [|u10 [|u11 [|u12 [|u13 [|u14 trw2]]]]]]]]]]]]]]];
      try discriminate Hmw2.
    pose proof Hmw2 as Hmw2'. injection Hmw2' as U0 U1 U2 U3 U4 U5 U6 U7 U8 U9 U10 U11 U12 U13.
    unpack_forall Hdw1.
    do 2 eexists. split.
    - (* t2 invokes its read of instance 2, then its write of instance 1 *)
      eapply RelaxedModuleSemantics.tagged_module_execution_cons.
      { eapply RelaxedModuleSemantics.tagged_invoke with (t := t2) (h := 0); [intros [] | exact Hpr2 |].
        rewrite Hmr2. split; [cbn; repeat constructor; cbn; intuition discriminate | intros key _ []]. }
      eapply RelaxedModuleSemantics.tagged_module_execution_cons.
      { eapply RelaxedModuleSemantics.tagged_invoke with (t := t2) (h := 1); [fresh_call | exact Hpw1 |].
        rewrite Hmw1. split; [cbn; repeat constructor; cbn; intuition discriminate |].
        intros key Hk Hu. fresh_used Hk Hu. }
      cbn [app RelaxedModuleSemantics.schedule_trace_tagged map].
      (* each of the 14 events of t2's write of instance 1 (faa, spin,
         acquire, wr x, wr y, release read, release write) overtakes the
         8 queued events of its read of instance 2 *)
      m_step (sk si t2 1) w0 ltac:(do 8 m_next; m_here) ei_inv.
      m_step (sk si t2 1) w1 ltac:(do 8 m_next; m_here) res0.
      m_step (sk si t2 1) w2 ltac:(do 8 m_next; m_here) ei_inv.
      m_step (sk si t2 1) w3 ltac:(do 8 m_next; m_here) res0.
      m_step (sk si t2 1) w4 ltac:(do 8 m_next; m_here) ei_inv.
      m_step (sk si t2 1) w5 ltac:(do 8 m_next; m_here) res0.
      m_step (sk si t2 1) w6 ltac:(do 8 m_next; m_here) ei_inv.
      m_step (sk si t2 1) w7 ltac:(do 8 m_next; m_here) res0.
      m_step (sk si t2 1) w8 ltac:(do 8 m_next; m_here) ei_inv.
      m_step (sk si t2 1) w9 ltac:(do 8 m_next; m_here) res0.
      m_step (sk si t2 1) w10 ltac:(do 8 m_next; m_here) ei_inv.
      m_step (sk si t2 1) w11 ltac:(do 8 m_next; m_here) res0.
      m_step (sk si t2 1) w12 ltac:(do 8 m_next; m_here) ei_inv.
      m_step (sk si t2 1) w13 ltac:(do 8 m_next; m_here) res0.
      m_return (fW 1 1 1).
      (* t1 reads (1,1) from instance 1 *)
      eapply RelaxedModuleSemantics.tagged_module_execution_cons.
      { eapply RelaxedModuleSemantics.tagged_invoke with (t := t1) (h := 2); [fresh_call | exact Hpr1 |].
        rewrite Hmr1. split; [cbn; repeat constructor; cbn; intuition discriminate |].
        intros key Hk Hu. fresh_used Hk Hu. }
      cbn [app RelaxedModuleSemantics.schedule_trace_tagged map].
      m_step (sk si t1 2) r0 ltac:(do 8 m_next; m_here) ei_inv.
      m_step (sk si t1 2) r1 ltac:(do 8 m_next; m_here) res0.
      m_step (sk si t1 2) r2 ltac:(do 8 m_next; m_here) ei_inv.
      m_step (sk si t1 2) r3 ltac:(do 8 m_next; m_here) res0.
      m_step (sk si t1 2) r4 ltac:(do 8 m_next; m_here) ei_inv.
      m_step (sk si t1 2) r5 ltac:(do 8 m_next; m_here) res0.
      m_step (sk si t1 2) r6 ltac:(do 8 m_next; m_here) ei_inv.
      m_step (sk si t1 2) r7 ltac:(do 8 m_next; m_here) res0.
      m_return (fR 1).
      (* t1 writes (1,1) into instance 2 *)
      eapply RelaxedModuleSemantics.tagged_module_execution_cons.
      { eapply RelaxedModuleSemantics.tagged_invoke with (t := t1) (h := 3); [fresh_call | exact Hpw2 |].
        rewrite Hmw2. split; [cbn; repeat constructor; cbn; intuition discriminate |].
        intros key Hk Hu. fresh_used Hk Hu. }
      cbn [app RelaxedModuleSemantics.schedule_trace_tagged map].
      m_step (sk si t1 3) u0 ltac:(do 8 m_next; m_here) ei_inv.
      m_step (sk si t1 3) u1 ltac:(do 8 m_next; m_here) res0.
      m_step (sk si t1 3) u2 ltac:(do 8 m_next; m_here) ei_inv.
      m_step (sk si t1 3) u3 ltac:(do 8 m_next; m_here) res0.
      m_step (sk si t1 3) u4 ltac:(do 8 m_next; m_here) ei_inv.
      m_step (sk si t1 3) u5 ltac:(do 8 m_next; m_here) res0.
      m_step (sk si t1 3) u6 ltac:(do 8 m_next; m_here) ei_inv.
      m_step (sk si t1 3) u7 ltac:(do 8 m_next; m_here) res0.
      m_step (sk si t1 3) u8 ltac:(do 8 m_next; m_here) ei_inv.
      m_step (sk si t1 3) u9 ltac:(do 8 m_next; m_here) res0.
      m_step (sk si t1 3) u10 ltac:(do 8 m_next; m_here) ei_inv.
      m_step (sk si t1 3) u11 ltac:(do 8 m_next; m_here) res0.
      m_step (sk si t1 3) u12 ltac:(do 8 m_next; m_here) ei_inv.
      m_step (sk si t1 3) u13 ltac:(do 8 m_next; m_here) res0.
      m_return (fW 2 1 1).
      (* t2's read of instance 2 finally runs and returns (1,1) *)
      m_step (sk si t2 0) x0 m_here ei_inv. m_step (sk si t2 0) x1 m_here res0.
      m_step (sk si t2 0) x2 m_here ei_inv. m_step (sk si t2 0) x3 m_here res0.
      m_step (sk si t2 0) x4 m_here ei_inv. m_step (sk si t2 0) x5 m_here res0.
      m_step (sk si t2 0) x6 m_here ei_inv. m_step (sk si t2 0) x7 m_here res0.
      m_return (fR 2).
      apply RelaxedModuleSemantics.tagged_module_execution_refl.
    - reflexivity.
  Qed.

  Theorem lbx_exec si tw t1 t2 :
    t1 <> t2 -> tw 1 = t2 -> tw 2 = t1 ->
    RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := E_L) δS) (M2w si tw) (regs0, [])
      (SX.lb2_trace si t1 t2) /\
    PrefixView.complete (SX.lb2_trace si t1 t2).
  Proof.
    intros Ht Htw1 Htw2. split; [exact (lbx_exec_mtraces si tw t1 t2 Ht Htw1 Htw2) | apply SX.lb2_complete].
  Qed.

  (** *** Relaxed linearizability of the LB trace (trace level, from SX) *)

  (** Under every relation containing [slsi] (in particular [slx]), with
      distinct threads, the LB trace has the witness [W1; R1; W2; R2]. *)
  Corollary lbx_rel_lin si indep t1 t2 :
    (forall o o', slsi o o' -> indep o o') -> t1 <> t2 ->
    RelaxedTraceLin.rel_lin (@PrefixView.sel (F2 si)) (SX.lb2_trace si t1 t2) indep
      (RelaxedHoareSpec.seq_legal (F := F2 si) δF A0).
  Proof. exact (SX.lb2_rel_lin_slsi_gen si indep t1 t2). Qed.

  Corollary lbx_rel_lin_slx t1 t2 :
    t1 <> t2 ->
    RelaxedTraceLin.rel_lin (@PrefixView.sel (F2 slx)) (SX.lb2_trace slx t1 t2) slx
      (RelaxedHoareSpec.seq_legal (F := F2 slx) δF A0).
  Proof. intros Ht. exact (lbx_rel_lin slx slx t1 t2 LP.slsi_slx Ht). Qed.

  (** Under every relation contained in [slRA] it is not. *)
  Corollary lbx_not_rel_lin_slRA si indep t1 t2 :
    (forall o o', indep o o' -> slRA o o') ->
    ~ RelaxedTraceLin.rel_lin (@PrefixView.sel (F2 si)) (SX.lb2_trace si t1 t2) indep
        (RelaxedHoareSpec.seq_legal (F := F2 si) δF A0).
  Proof. exact (SX.lb2_not_rel_lin si indep t1 t2). Qed.

  (** So the TK module has a complete trace that is not
      relaxed-linearizable under any relation contained in [slRA]. *)
  Theorem sltk_not_rel_lin_slRA si tw t1 t2 :
    t1 <> t2 -> tw 1 = t2 -> tw 2 = t1 ->
    (forall o o', si o o' -> slRA o o') ->
    exists s, RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := E_L) δS) (M2w si tw) (regs0, []) s /\
      PrefixView.complete s /\
      ~ RelaxedTraceLin.rel_lin (@PrefixView.sel (F2 si)) s si (RelaxedHoareSpec.seq_legal (F := F2 si) δF A0).
  Proof.
    intros Ht Htw1 Htw2 Hsub. exists (SX.lb2_trace si t1 t2).
    destruct (lbx_exec si tw t1 t2 Ht Htw1 Htw2) as [Hm Hc].
    split; [exact Hm |]. split; [exact Hc |]. exact (lbx_not_rel_lin_slRA si si t1 t2 Hsub).
  Qed.

  (** ** The reader's early [continue] in a module trace

      Writer [t1 = tw 1] writes (1,1) into instance 1; reader [t2 ≠ t1]
      reads instance 1.  Overlay handles: the write 0, the read 1.
      Underlay handles: the write 0..6, the read 10..14.  The schedule:
      - the write and the read are invoked;
      - the write's faa (returns 0, [next_1 := 2]), its spin (returns 0)
        and its acquire ([owner_1 := 1]);
      - the read's skipped iteration, each event crossing the write's 8
        remaining events (other thread): [rd owner_1] returns 1 (odd),
        "continue";
      - the write completes ([wr x_1 1], [wr y_1 1], the release read
        returns 1, [owner_1 := 2]) and responds;
      - the read's next iteration reads 2, 1, 1, 2, validates and returns
        (1,1). *)
  Theorem skip_exec si tw t1 t2 :
    t1 <> t2 -> tw 1 = t1 ->
    exists evs c,
      RelaxedModuleSemantics.module_execution_tagged (RelaxedHoareSpec.EI (F := E_L) δS) (M2w si tw)
        (RelaxedModuleSemantics.initial_tagged_module (RelaxedHoareSpec.EI (F := E_L) δS) (regs0, [])) evs c /\
      RelaxedGSim.overlay_events evs = SX.retry_trace si t1 t2 /\
      SX.underlay_of_thread t1 evs = wr_evs t1 1 0 0 1 1 1 /\
      SX.underlay_of_thread t2 evs = rd_skip_evs t2 1 10 1 ++ rd_iter_evs t2 1 11 2 1 1 2.
  Proof.
    intros Ht12 Htw1.
    assert (E12 : Pos.eqb t1 t2 = false) by (apply Pos.eqb_neq; exact Ht12).
    assert (E21 : Pos.eqb t2 t1 = false) by (apply Pos.eqb_neq; congruence).
    destruct (wr_guard_prod si tw t1 1 0 0 1 1 1 Htw1) as (trw & Hpw & Hmw & _).
    destruct (rd_skip_prod si t2 1 10 1 2 1 1 eq_refl eq_refl) as (trr & Hpr & Hmr & _).
    destruct trw as [|w0 [|w1 [|w2 [|w3 [|w4 [|w5 [|w6 [|w7 [|w8 [|w9 [|w10 [|w11 [|w12 [|w13 [|w14 trw]]]]]]]]]]]]]]];
      try discriminate Hmw.
    pose proof Hmw as Hmw'. injection Hmw' as V0 V1 V2 V3 V4 V5 V6 V7 V8 V9 V10 V11 V12 V13.
    destruct trr as [|r0 [|r1 [|r2 [|r3 [|r4 [|r5 [|r6 [|r7 [|r8 [|r9 [|r10 trr]]]]]]]]]]]; try discriminate Hmr.
    pose proof Hmr as Hmr'. injection Hmr' as R0 R1 R2 R3 R4 R5 R6 R7 R8 R9.
    do 2 eexists. split; [| split; [| split]].
    - eapply RelaxedModuleSemantics.tagged_module_execution_cons.
      { eapply RelaxedModuleSemantics.tagged_invoke with (t := t1) (h := 0); [intros [] | exact Hpw |].
        rewrite Hmw. split; [cbn; repeat constructor; cbn; intuition discriminate | intros key _ []]. }
      eapply RelaxedModuleSemantics.tagged_module_execution_cons.
      { eapply RelaxedModuleSemantics.tagged_invoke with (t := t2) (h := 1); [fresh_call | exact Hpr |].
        rewrite Hmr. split; [cbn; repeat constructor; cbn; intuition discriminate |].
        intros key Hk Hu. fresh_used Hk Hu. }
      cbn [app RelaxedModuleSemantics.schedule_trace_tagged map].
      (* the write's faa, spin and acquire *)
      m_step (sk si t1 0) w0 m_here ei_inv. m_step (sk si t1 0) w1 m_here res0.
      m_step (sk si t1 0) w2 m_here ei_inv. m_step (sk si t1 0) w3 m_here res0.
      m_step (sk si t1 0) w4 m_here ei_inv. m_step (sk si t1 0) w5 m_here res0.
      (* the read's skipped iteration, past the write's 8 remaining events *)
      m_step (sk si t2 1) r0 ltac:(do 8 m_next; m_here) ei_inv.
      m_step (sk si t2 1) r1 ltac:(do 8 m_next; m_here) res0.
      (* the write completes *)
      m_step (sk si t1 0) w6 m_here ei_inv. m_step (sk si t1 0) w7 m_here res0.
      m_step (sk si t1 0) w8 m_here ei_inv. m_step (sk si t1 0) w9 m_here res0.
      m_step (sk si t1 0) w10 m_here ei_inv. m_step (sk si t1 0) w11 m_here res0.
      m_step (sk si t1 0) w12 m_here ei_inv. m_step (sk si t1 0) w13 m_here res0.
      m_return (fW 1 1 1).
      (* the read's validating iteration *)
      m_step (sk si t2 1) r2 m_here ei_inv. m_step (sk si t2 1) r3 m_here res0.
      m_step (sk si t2 1) r4 m_here ei_inv. m_step (sk si t2 1) r5 m_here res0.
      m_step (sk si t2 1) r6 m_here ei_inv. m_step (sk si t2 1) r7 m_here res0.
      m_step (sk si t2 1) r8 m_here ei_inv. m_step (sk si t2 1) r9 m_here res0.
      m_return (fR 1).
      apply RelaxedModuleSemantics.tagged_module_execution_refl.
    - reflexivity.
    - unfold SX.underlay_of_thread. cbn [flat_map app RelaxedModuleSemantics.ts_event].
      untag_rw. cbn [te_tid]. rewrite E21, Pos.eqb_refl. reflexivity.
    - unfold SX.underlay_of_thread. cbn [flat_map app RelaxedModuleSemantics.ts_event].
      untag_rw. cbn [te_tid]. rewrite E12, Pos.eqb_refl. reflexivity.
  Qed.

  (** [MTraces] form of [skip_exec], with completeness. *)
  Corollary skip_exec_mtraces si tw t1 t2 :
    t1 <> t2 -> tw 1 = t1 ->
    RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := E_L) δS) (M2w si tw) (regs0, []) (SX.retry_trace si t1 t2) /\
    PrefixView.complete (SX.retry_trace si t1 t2).
  Proof.
    intros Ht12 Htw1. destruct (skip_exec si tw t1 t2 Ht12 Htw1) as (evs & c & Hx & Ho & _).
    split; [exists evs, c; split; assumption | apply SX.retry_complete].
  Qed.

  (** ** A failed validation in a module trace

      Same calls and handles as [skip_exec], except the read's underlay
      handles 10..17.  The schedule:
      - the write and the read are invoked;
      - the read's first [rd owner_1] (0, even), [rd x_1] (0) and
        [rd y_1] (0), each event crossing the write's 14 queued events
        (other thread);
      - the write runs to completion as in [skip_exec] and responds;
      - the read's last [rd owner_1] returns 2 ≠ 0, so the iteration
        fails validation; the next iteration reads 2, 1, 1, 2, validates
        and returns (1,1). *)
  Theorem retry_exec si tw t1 t2 :
    t1 <> t2 -> tw 1 = t1 ->
    exists evs c,
      RelaxedModuleSemantics.module_execution_tagged (RelaxedHoareSpec.EI (F := E_L) δS) (M2w si tw)
        (RelaxedModuleSemantics.initial_tagged_module (RelaxedHoareSpec.EI (F := E_L) δS) (regs0, [])) evs c /\
      RelaxedGSim.overlay_events evs = SX.retry_trace si t1 t2 /\
      SX.underlay_of_thread t1 evs = wr_evs t1 1 0 0 1 1 1 /\
      SX.underlay_of_thread t2 evs = rd_iter_evs t2 1 10 0 0 0 2 ++ rd_iter_evs t2 1 14 2 1 1 2.
  Proof.
    intros Ht12 Htw1.
    assert (E12 : Pos.eqb t1 t2 = false) by (apply Pos.eqb_neq; exact Ht12).
    assert (E21 : Pos.eqb t2 t1 = false) by (apply Pos.eqb_neq; congruence).
    destruct (wr_guard_prod si tw t1 1 0 0 1 1 1 Htw1) as (trw & Hpw & Hmw & _).
    destruct (rd_retry_prod_gen si t2 1 10 0 0 0 2 2 1 1 eq_refl ltac:(discriminate) eq_refl) as (trr & Hpr & Hmr & _).
    destruct trw as [|w0 [|w1 [|w2 [|w3 [|w4 [|w5 [|w6 [|w7 [|w8 [|w9 [|w10 [|w11 [|w12 [|w13 [|w14 trw]]]]]]]]]]]]]]];
      try discriminate Hmw.
    pose proof Hmw as Hmw'. injection Hmw' as V0 V1 V2 V3 V4 V5 V6 V7 V8 V9 V10 V11 V12 V13.
    destruct trr as [|r0 [|r1 [|r2 [|r3 [|r4 [|r5 [|r6 [|r7 [|r8 [|r9 [|r10 [|r11
                    [|r12 [|r13 [|r14 [|r15 [|r16 trr]]]]]]]]]]]]]]]]]; try discriminate Hmr.
    pose proof Hmr as Hmr'. injection Hmr' as R0 R1 R2 R3 R4 R5 R6 R7 R8 R9 R10 R11 R12 R13 R14 R15.
    do 2 eexists. split; [| split; [| split]].
    - eapply RelaxedModuleSemantics.tagged_module_execution_cons.
      { eapply RelaxedModuleSemantics.tagged_invoke with (t := t1) (h := 0); [intros [] | exact Hpw |].
        rewrite Hmw. split; [cbn; repeat constructor; cbn; intuition discriminate | intros key _ []]. }
      eapply RelaxedModuleSemantics.tagged_module_execution_cons.
      { eapply RelaxedModuleSemantics.tagged_invoke with (t := t2) (h := 1); [fresh_call | exact Hpr |].
        rewrite Hmr. split; [cbn; repeat constructor; cbn; intuition discriminate |].
        intros key Hk Hu. fresh_used Hk Hu. }
      cbn [app RelaxedModuleSemantics.schedule_trace_tagged map].
      (* the read's first three reads, past all 14 queued events of the write *)
      m_step (sk si t2 1) r0 ltac:(do 14 m_next; m_here) ei_inv.
      m_step (sk si t2 1) r1 ltac:(do 14 m_next; m_here) res0.
      m_step (sk si t2 1) r2 ltac:(do 14 m_next; m_here) ei_inv.
      m_step (sk si t2 1) r3 ltac:(do 14 m_next; m_here) res0.
      m_step (sk si t2 1) r4 ltac:(do 14 m_next; m_here) ei_inv.
      m_step (sk si t2 1) r5 ltac:(do 14 m_next; m_here) res0.
      (* the write runs to completion *)
      m_step (sk si t1 0) w0 m_here ei_inv. m_step (sk si t1 0) w1 m_here res0.
      m_step (sk si t1 0) w2 m_here ei_inv. m_step (sk si t1 0) w3 m_here res0.
      m_step (sk si t1 0) w4 m_here ei_inv. m_step (sk si t1 0) w5 m_here res0.
      m_step (sk si t1 0) w6 m_here ei_inv. m_step (sk si t1 0) w7 m_here res0.
      m_step (sk si t1 0) w8 m_here ei_inv. m_step (sk si t1 0) w9 m_here res0.
      m_step (sk si t1 0) w10 m_here ei_inv. m_step (sk si t1 0) w11 m_here res0.
      m_step (sk si t1 0) w12 m_here ei_inv. m_step (sk si t1 0) w13 m_here res0.
      m_return (fW 1 1 1).
      (* the failing last read, then the validating iteration *)
      m_step (sk si t2 1) r6 m_here ei_inv. m_step (sk si t2 1) r7 m_here res0.
      m_step (sk si t2 1) r8 m_here ei_inv. m_step (sk si t2 1) r9 m_here res0.
      m_step (sk si t2 1) r10 m_here ei_inv. m_step (sk si t2 1) r11 m_here res0.
      m_step (sk si t2 1) r12 m_here ei_inv. m_step (sk si t2 1) r13 m_here res0.
      m_step (sk si t2 1) r14 m_here ei_inv. m_step (sk si t2 1) r15 m_here res0.
      m_return (fR 1).
      apply RelaxedModuleSemantics.tagged_module_execution_refl.
    - reflexivity.
    - unfold SX.underlay_of_thread. cbn [flat_map app RelaxedModuleSemantics.ts_event].
      untag_rw. cbn [te_tid]. rewrite E21, Pos.eqb_refl. reflexivity.
    - unfold SX.underlay_of_thread. cbn [flat_map app RelaxedModuleSemantics.ts_event].
      untag_rw. cbn [te_tid]. rewrite E12, Pos.eqb_refl. reflexivity.
  Qed.

  (** [MTraces] form of [retry_exec], with completeness. *)
  Corollary retry_exec_mtraces si tw t1 t2 :
    t1 <> t2 -> tw 1 = t1 ->
    RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := E_L) δS) (M2w si tw) (regs0, []) (SX.retry_trace si t1 t2) /\
    PrefixView.complete (SX.retry_trace si t1 t2).
  Proof.
    intros Ht12 Htw1. destruct (retry_exec si tw t1 t2 Ht12 Htw1) as (evs & c & Hx & Ho & _).
    split; [exists evs, c; split; assumption | apply SX.retry_complete].
  Qed.

End RelaxedHoareSLTKExec.
