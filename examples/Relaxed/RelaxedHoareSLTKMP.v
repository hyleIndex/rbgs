(** * RelaxedHoareSLTKMP: message passing (MP) between SeqLocks of
      Fig. 4 (ticket lock inlined) over per-instance LRA memory with
      fetch-and-add

    Plan: [.rocq-review/tasks/RLHL-seqlock-ticket-lra.md] §3 (Phase B,
    [RelaxedHoareSLTKMP.v]).  This file is the TK (ticket lock)
    counterpart of [RelaxedHoareSLLRAMP]: the same two MP executions, with
    14-event writes (faa, one spin, acquire, [wr x], [wr y], release read,
    release write) in place of SLLRA's 10-event writes, and the same
    summaries and negatives, for the TK module [M2w si tw] over [EI δS]
    from [regs0] ([RelaxedHoareSLTKProg]) and the TK main theorem
    [RelaxedHoareSLTKRead.sltk_rel_lin].  The trace-level definitions and
    lemmas are those of [RelaxedHoareSLLRAMP] (alias [MP]), used as they
    are: the traces [MP.mpx_trace] and [MP.mpr_trace], their completeness
    ([MP.mpx_complete], [MP.mpr_complete]) and MP shape ([MP.mpx_shaped],
    [MP.mpr_shaped]), the real-time MP shape [MP.mp_rt_shaped] with
    [MP.mp_rt_not_rel_lin], and [MP.mp2_trace_rt_shaped].  They are
    stated over the overlay [F2 si], which the TK module shares with
    SLLRA.  The module executions are scripted here; no other file is
    edited.

    ** Main results
    - [mpx_exec si tw t1 t2] (writer side; [t1 ≠ t2], [tw 1 = tw 2 = t1]):
      [MP.mpx_trace si t1 t2] is a trace of [M2w si tw] over [EI δS] from
      [regs0].  The writer thread [t1] invokes [fW 1 1 1] and then
      [fW 2 1 1] without waiting.  Each of the 14 events of the younger
      write, of instance 2, overtakes the 14 queued events of the older
      write, of instance 1 (same thread; every pair of invocations of
      different instances is semi-independent, the faa included,
      [RelaxedHoareSLTKProg.cross_inst_sindep], and every tag of the
      younger write names one of its own handles).  The younger write
      returns; the reader thread [t2] then reads instance 2 and gets
      (1,1), and reads instance 1 and gets (0,0), each of its events
      crossing the 14 queued events of the older write (other thread);
      finally the older write runs and returns.
    - [mpr_exec si tw t1 t2] (reader side; same hypotheses):
      [MP.mpr_trace si t1 t2] is a trace of [M2w si tw] over [EI δS] from
      [regs0].  The reader [t2] invokes [fR 2] and then [fR 1] without
      waiting.  Each of the 8 events of [fR 1] overtakes the 8 queued
      events of [fR 2] (same thread, different instances, no tag), and
      [fR 1] returns (0,0).  The writer [t1] then writes instance 1 and
      then instance 2, one call after the other, each of its events
      crossing the 8 queued events of [fR 2] (other thread).  Finally
      [fR 2] runs and returns (1,1).
      In the schedules of both proofs every write takes the ticket 0,
      spins once (reading 0), acquires ([owner := 1]), reads 1 in its
      release and releases ([owner := 2]).
    - [mpx_summary], [mpr_summary] (for every [si ⊇ slx]): each trace is a
      complete trace of [M2w si tw]; it is relaxed-linearizable at [si]
      ([RelaxedHoareSLTKRead.sltk_rel_lin]) and under no relation
      contained in [slsi] ([RelaxedHoareSL2Exec.mp2_not_rel_lin]).
    - [sltk_no_rlhl2v_slsi_one_writer si tw] ([si ⊆ slsi],
      [tw 1 = tw 2]): no [I], [R], [G] satisfy [RLHL2Hyps] over
      [EIhlv δS] for [M2w si tw].  Soundness
      ([RelaxedHoareLog.rlhl_eihlv_rel_lin]) would make the writer-side
      MP trace, a complete trace of [M2w si tw] ([mpx_exec] with
      [t1 := tw 1]), relaxed-linearizable at [si], which
      [RelaxedHoareSL2Exec.mp2_not_rel_lin] refutes.
    - [sltk_no_rlhl2v_slRA_any si tw] ([si ⊆ slRA], every [tw]): the same
      conclusion, from [sltk_no_rlhl2v_slsi_one_writer] when
      [tw 1 = tw 2] ([slRA ⊆ slsi]) and from
      [RelaxedHoareSLTKRead.sltk_no_rlhl2v_slRA] when [tw 1 ≠ tw 2].
    - [sltk_no_waiting_mp si tw s] (for every [si ⊇ slx] and every
      [tw]): no complete trace of [M2w si tw] has the shape
      [MP.mp_rt_shaped], in which the write of instance 1 returns before
      the write of instance 2 is invoked and the read of instance 2
      returns before the read of instance 1 is invoked.  By
      [MP.mp_rt_not_rel_lin], such a trace is relaxed-linearizable under
      no relation (real-time order and legality give a cycle).
    - [sltk_mp2_not_trace si tw w r] (for every [si ⊇ slx], every [tw]
      and all threads [w], [r]): SL2's sequential MP trace
      [RelaxedHoareSL2Exec.mp2_trace si w r] is not a trace of
      [M2w si tw] ([MP.mp2_trace_rt_shaped]).

    ** MP and real-time order
    Every pair of underlay invocations of different instances is
    semi-independent, the faa included
    ([RelaxedHoareSLTKProg.cross_inst_sindep]).  In [mpx_exec] the
    underlay events of the writer's younger call overtake those of its
    older pending call of the other instance; in [mpr_exec] those of the
    reader's younger call do.  When the write of instance 1 returns
    before the write of instance 2 is invoked and the read of instance 2
    returns before the read of instance 1 is invoked, real-time order and
    legality exclude MP ([MP.mp_rt_not_rel_lin], [sltk_no_waiting_mp]).

    ** Scope
    - [mpx_exec] and [mpr_exec] are module executions of [M2w si tw],
      stated as traces, for the values (1,1), instances 1 and 2, two
      distinct threads, and one writer thread [t1] of both instances
      ([tw 1 = tw 2 = t1]).
      Module traces are taken over the plain [EI δS] from [(regs0, [])],
      as in [MTraces]; the overlay is [EI δF].  Overlay handles 0..3;
      underlay handle bases 0, 10, 20 and 30 (a write uses 7 handles, a
      read 4).
    - Underlay: [RelaxedHoareSLTKProg]'s LRA of trace.tex
      Ex. ex:local-ra with fetch-and-add, a sequential, multi-copy-atomic
      register file with the relation [sindep]; it is the tensor
      ⊗_i LRA[{next_i, owner_i, x_i, y_i}] with [Local] modes, encoded as
      one signature.
    - Each SeqLock has one writer thread (P1, the guard of [M2w]).  The
      executions and the summaries take [tw 1 = tw 2 = t1];
      [sltk_no_rlhl2v_slsi_one_writer] takes [tw 1 = tw 2];
      [sltk_no_rlhl2v_slRA_any], [sltk_no_waiting_mp] and
      [sltk_mp2_not_trace] hold for every [tw].  The summaries,
      [sltk_no_waiting_mp] and [sltk_mp2_not_trace] hold for every
      [si ⊇ slx]; the negatives for every [si ⊆ slsi]
      ([sltk_no_rlhl2v_slsi_one_writer]) or [si ⊆ slRA]
      ([sltk_no_rlhl2v_slRA_any]).
    - The tags are those of [RelaxedHoareSLTKProg]: the policy applied to
      the inlined body of decision 1, with κ per method body.  The
      same-thread crossings in this file are between calls of different
      instances; there the overtaking write's tags name its own handles
      (its faa, spin and release read), and the reads are untagged, so no
      tag blocks one of these crossings.
    - Every crossing is checked by the kernel against [must_precede]: the
      scripts discharge each one with [cross_ok] (different threads, or
      [sindep_ok] computing [sindep_b], or handle and tag facts), with no
      hand-written crossing proof.

    ** K / S / P / R
    - K (Print Assumptions, Rocq 9.2.0, 2026-11-10): 8 [Theorem]/
      [Corollary] results.  [mpx_exec] and [mpr_exec] are closed under
      the global context.  [mpx_summary], [mpr_summary],
      [sltk_no_rlhl2v_slsi_one_writer], [sltk_no_rlhl2v_slRA_any],
      [sltk_no_waiting_mp] and [sltk_mp2_not_trace] use
      [Classical_Prop.classic] and [Eqdep.Eq_rect_eq.eq_rect_eq],
      inherited through [RelaxedHoareLog.rlhl_eihlv_rel_lin] (directly,
      or through [RelaxedHoareSLTKRead.sltk_rel_lin] and
      [RelaxedHoareSLTKRead.sltk_no_rlhl2v_slRA]).  The reused trace-level
      lemmas [MP.mpx_complete], [MP.mpr_complete], [MP.mpx_shaped],
      [MP.mpr_shaped], [MP.mp_rt_not_rel_lin], [MP.mp2_trace_rt_shaped],
      [RelaxedHoareSL2Exec.mp2_not_rel_lin] and
      [RelaxedHoareSL2Exec.mp2_trace_complete] are closed.  No proof here
      uses an axiom directly; there is no [vm_compute] or
      [native_compute].
    - S: as listed above: two module executions (MP with 14-event
      writes, writer side and reader side), their relaxed linearizability
      at every [si ⊇ slx] through the main theorem, and the negatives.
    - P: paper (the PLDI draft at
      [async-ccal/POPL2027/relaxed linearizability/PLDI]; line numbers of
      2026-11-10): Fig. 4 (figures/OverviewComposition.tex l.24-36) with
      the ticket lock of implex.tex §6.3 (l.228-239) inlined; the
      dependency policy, Appendix/implementation-details.tex l.99-111,
      with κ per method body (l.298-303), and the tags are this policy
      applied to the inlined body; LRA, trace.tex Ex. ex:local-ra
      (l.248-255), over the register specification with [rd] and [wrt],
      to which this development adds fetch-and-add as a [δS] case, with
      I_RA unchanged and mode [Local]; the locality of LRA under the
      tensor, trace.tex l.278-281.  The two MP executions accompany the
      LB execution [RelaxedHoareSLTKExec.lbx_exec] (two SeqLocks over
      separate LRA memories, composed side by side): the TK module admits
      both.
    - R: reviewer W1 (the abstract claim that the RLHL SeqLock admits
      LB), for the SeqLock of Fig. 4 itself (author decision 2026-11-10);
      MP is review finding 1 of task RLHL-seqlock-lra
      ([RelaxedHoareSLLRAMP]), here for the TK module. *)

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
Require Import models.simlin.RelaxedHoareLog.
Require Import models.view.PrefixView.
Require Import examples.Relaxed.RelaxedHoareSL2Prog.
Require Import examples.Relaxed.RelaxedHoareSL2Exec.
Require Import examples.Relaxed.RelaxedHoareSLTKProg.
Require Import examples.Relaxed.RelaxedHoareSLTKRead.
Require examples.Relaxed.RelaxedHoareSLLRAMP.

Import ListNotations.

Module RelaxedHoareSLTKMP.
  Import LinCCALBase.
  Import RelaxedSig.
  Import RelaxedLTSSpec.
  Import RelaxedLang.
  Import RelaxedSemantics.
  Import RelaxedHoareBase.
  Import RelaxedHoareRun.
  Import RelaxedHoareLog.
  Import RelaxedHoareSLTKProg.

  Module SX := RelaxedHoareSL2Exec.RelaxedHoareSL2Exec.
  Module MP := RelaxedHoareSLLRAMP.RelaxedHoareSLLRAMP.

  Local Ltac fresh_call := cbn; let H := fresh in intros H; repeat (destruct H as [H | H]; [discriminate H |]); exact H.

  Local Ltac fresh_used Hk Hu :=
    cbn [map app] in Hu; untag_rw_in Hu; cbn in Hk, Hu;
    repeat (destruct Hk as [<- | Hk]; [repeat (destruct Hu as [Hu | Hu]; [discriminate Hu |]); exact Hu |]); exact Hk.

  Local Ltac res0 := ei_res (@nil (RelaxedTraceLin.Op E_L)).

  (** ** Writer-side MP

      Overlay handles: [t1]'s write of instance 1 is 0, its write of
      instance 2 is 1; [t2]'s read of instance 2 is 2, its read of
      instance 1 is 3.  Underlay handles: 0..6, 10..16, 20..23, 30..33. *)
  Theorem mpx_exec si tw t1 t2 :
    t1 <> t2 -> tw 1 = t1 -> tw 2 = t1 ->
    RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := E_L) δS) (M2w si tw) (regs0, []) (MP.mpx_trace si t1 t2).
  Proof.
    intros Ht12 Htw1 Htw2.
    destruct (wr_guard_prod si tw t1 1 0 0 1 1 1 Htw1) as (trw1 & Hpw1 & Hmw1 & Hdw1).
    destruct (wr_guard_prod si tw t1 2 10 0 1 1 1 Htw2) as (trw2 & Hpw2 & Hmw2 & Hdw2).
    destruct (rd_prod si t2 2 20 2 1 1 eq_refl) as (trr2 & Hpr2 & Hmr2 & Hdr2).
    destruct (rd_prod si t2 1 30 0 0 0 eq_refl) as (trr1 & Hpr1 & Hmr1 & Hdr1).
    destruct trw1 as [|w0 [|w1 [|w2 [|w3 [|w4 [|w5 [|w6 [|w7 [|w8 [|w9 [|w10 [|w11 [|w12 [|w13 [|w14 trw1]]]]]]]]]]]]]]];
      try discriminate Hmw1.
    pose proof Hmw1 as Hmw1'. injection Hmw1' as V0 V1 V2 V3 V4 V5 V6 V7 V8 V9 V10 V11 V12 V13.
    destruct trw2 as [|u0 [|u1 [|u2 [|u3 [|u4 [|u5 [|u6 [|u7 [|u8 [|u9 [|u10 [|u11 [|u12 [|u13 [|u14 trw2]]]]]]]]]]]]]]];
      try discriminate Hmw2.
    pose proof Hmw2 as Hmw2'. injection Hmw2' as U0 U1 U2 U3 U4 U5 U6 U7 U8 U9 U10 U11 U12 U13.
    destruct trr2 as [|x0 [|x1 [|x2 [|x3 [|x4 [|x5 [|x6 [|x7 [|x8 trr2]]]]]]]]]; try discriminate Hmr2.
    pose proof Hmr2 as Hmr2'. injection Hmr2' as X0 X1 X2 X3 X4 X5 X6 X7.
    destruct trr1 as [|r0 [|r1 [|r2 [|r3 [|r4 [|r5 [|r6 [|r7 [|r8 trr1]]]]]]]]]; try discriminate Hmr1.
    pose proof Hmr1 as Hmr1'. injection Hmr1' as R0 R1 R2 R3 R4 R5 R6 R7.
    unpack_forall Hdw2.
    do 2 eexists. split.
    - (* t1 invokes fW 1, then fW 2, without waiting *)
      eapply RelaxedModuleSemantics.tagged_module_execution_cons.
      { eapply RelaxedModuleSemantics.tagged_invoke with (t := t1) (h := 0); [intros [] | exact Hpw1 |].
        rewrite Hmw1. split; [cbn; repeat constructor; cbn; intuition discriminate | intros key _ []]. }
      eapply RelaxedModuleSemantics.tagged_module_execution_cons.
      { eapply RelaxedModuleSemantics.tagged_invoke with (t := t1) (h := 1); [fresh_call | exact Hpw2 |].
        rewrite Hmw2. split; [cbn; repeat constructor; cbn; intuition discriminate |].
        intros key Hk Hu. fresh_used Hk Hu. }
      cbn [app RelaxedModuleSemantics.schedule_trace_tagged map].
      (* each of the 14 events of fW 2 (faa, spin, acquire, wr x, wr y,
         release read, release write) overtakes the 14 queued events of
         the older fW 1 (same thread) *)
      m_step (sk si t1 1) u0 ltac:(do 14 m_next; m_here) ei_inv.
      m_step (sk si t1 1) u1 ltac:(do 14 m_next; m_here) res0.
      m_step (sk si t1 1) u2 ltac:(do 14 m_next; m_here) ei_inv.
      m_step (sk si t1 1) u3 ltac:(do 14 m_next; m_here) res0.
      m_step (sk si t1 1) u4 ltac:(do 14 m_next; m_here) ei_inv.
      m_step (sk si t1 1) u5 ltac:(do 14 m_next; m_here) res0.
      m_step (sk si t1 1) u6 ltac:(do 14 m_next; m_here) ei_inv.
      m_step (sk si t1 1) u7 ltac:(do 14 m_next; m_here) res0.
      m_step (sk si t1 1) u8 ltac:(do 14 m_next; m_here) ei_inv.
      m_step (sk si t1 1) u9 ltac:(do 14 m_next; m_here) res0.
      m_step (sk si t1 1) u10 ltac:(do 14 m_next; m_here) ei_inv.
      m_step (sk si t1 1) u11 ltac:(do 14 m_next; m_here) res0.
      m_step (sk si t1 1) u12 ltac:(do 14 m_next; m_here) ei_inv.
      m_step (sk si t1 1) u13 ltac:(do 14 m_next; m_here) res0.
      m_return (fW 2 1 1).
      (* t2 reads (1,1) from instance 2, past the 14 queued events of fW 1 *)
      eapply RelaxedModuleSemantics.tagged_module_execution_cons.
      { eapply RelaxedModuleSemantics.tagged_invoke with (t := t2) (h := 2); [fresh_call | exact Hpr2 |].
        rewrite Hmr2. split; [cbn; repeat constructor; cbn; intuition discriminate |].
        intros key Hk Hu. fresh_used Hk Hu. }
      cbn [app RelaxedModuleSemantics.schedule_trace_tagged map].
      m_step (sk si t2 2) x0 ltac:(do 14 m_next; m_here) ei_inv.
      m_step (sk si t2 2) x1 ltac:(do 14 m_next; m_here) res0.
      m_step (sk si t2 2) x2 ltac:(do 14 m_next; m_here) ei_inv.
      m_step (sk si t2 2) x3 ltac:(do 14 m_next; m_here) res0.
      m_step (sk si t2 2) x4 ltac:(do 14 m_next; m_here) ei_inv.
      m_step (sk si t2 2) x5 ltac:(do 14 m_next; m_here) res0.
      m_step (sk si t2 2) x6 ltac:(do 14 m_next; m_here) ei_inv.
      m_step (sk si t2 2) x7 ltac:(do 14 m_next; m_here) res0.
      m_return (fR 2).
      (* t2 reads (0,0) from instance 1, past the 14 queued events of fW 1 *)
      eapply RelaxedModuleSemantics.tagged_module_execution_cons.
      { eapply RelaxedModuleSemantics.tagged_invoke with (t := t2) (h := 3); [fresh_call | exact Hpr1 |].
        rewrite Hmr1. split; [cbn; repeat constructor; cbn; intuition discriminate |].
        intros key Hk Hu. fresh_used Hk Hu. }
      cbn [app RelaxedModuleSemantics.schedule_trace_tagged map].
      m_step (sk si t2 3) r0 ltac:(do 14 m_next; m_here) ei_inv.
      m_step (sk si t2 3) r1 ltac:(do 14 m_next; m_here) res0.
      m_step (sk si t2 3) r2 ltac:(do 14 m_next; m_here) ei_inv.
      m_step (sk si t2 3) r3 ltac:(do 14 m_next; m_here) res0.
      m_step (sk si t2 3) r4 ltac:(do 14 m_next; m_here) ei_inv.
      m_step (sk si t2 3) r5 ltac:(do 14 m_next; m_here) res0.
      m_step (sk si t2 3) r6 ltac:(do 14 m_next; m_here) ei_inv.
      m_step (sk si t2 3) r7 ltac:(do 14 m_next; m_here) res0.
      m_return (fR 1).
      (* fW 1 finally runs *)
      m_step (sk si t1 0) w0 m_here ei_inv. m_step (sk si t1 0) w1 m_here res0.
      m_step (sk si t1 0) w2 m_here ei_inv. m_step (sk si t1 0) w3 m_here res0.
      m_step (sk si t1 0) w4 m_here ei_inv. m_step (sk si t1 0) w5 m_here res0.
      m_step (sk si t1 0) w6 m_here ei_inv. m_step (sk si t1 0) w7 m_here res0.
      m_step (sk si t1 0) w8 m_here ei_inv. m_step (sk si t1 0) w9 m_here res0.
      m_step (sk si t1 0) w10 m_here ei_inv. m_step (sk si t1 0) w11 m_here res0.
      m_step (sk si t1 0) w12 m_here ei_inv. m_step (sk si t1 0) w13 m_here res0.
      m_return (fW 1 1 1).
      apply RelaxedModuleSemantics.tagged_module_execution_refl.
    - reflexivity.
  Qed.

  (** MP (writer side) is a complete trace of the module.  It is
      relaxed-linearizable at every [si ⊇ slx] (main theorem) and under
      no relation contained in [slsi] (hence not at [slRA]). *)
  Theorem mpx_summary si tw t1 t2 :
    (forall o o', slx o o' -> si o o') -> t1 <> t2 -> tw 1 = t1 -> tw 2 = t1 ->
    RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := E_L) δS) (M2w si tw) (regs0, []) (MP.mpx_trace si t1 t2) /\
    PrefixView.complete (MP.mpx_trace si t1 t2) /\
    RelaxedTraceLin.rel_lin (@PrefixView.sel (F2 si)) (MP.mpx_trace si t1 t2) si
      (RelaxedHoareSpec.seq_legal (F := F2 si) δF A0) /\
    (forall indep, (forall o o', indep o o' -> slsi o o') ->
       ~ RelaxedTraceLin.rel_lin (@PrefixView.sel (F2 si)) (MP.mpx_trace si t1 t2) indep
           (RelaxedHoareSpec.seq_legal (F := F2 si) δF A0)).
  Proof.
    intros Hsi Ht H1 H2. pose proof (mpx_exec si tw t1 t2 Ht H1 H2) as Hm.
    split; [exact Hm |]. split; [apply MP.mpx_complete |]. split.
    - exact (RelaxedHoareSLTKRead.sltk_rel_lin si tw _ Hsi Hm (MP.mpx_complete si t1 t2)).
    - intros indep Hsub. exact (SX.mp2_not_rel_lin si indep _ Hsub (MP.mpx_shaped si t1 t2)).
  Qed.

  (** ** Reader-side MP

      Overlay handles: [t2]'s read of instance 2 is 0, its read of
      instance 1 is 1; [t1]'s write of instance 1 is 2, its write of
      instance 2 is 3.  Underlay handles: 0..3, 10..13, 20..26, 30..36. *)
  Theorem mpr_exec si tw t1 t2 :
    t1 <> t2 -> tw 1 = t1 -> tw 2 = t1 ->
    RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := E_L) δS) (M2w si tw) (regs0, []) (MP.mpr_trace si t1 t2).
  Proof.
    intros Ht12 Htw1 Htw2.
    destruct (rd_prod si t2 2 0 2 1 1 eq_refl) as (trr2 & Hpr2 & Hmr2 & Hdr2).
    destruct (rd_prod si t2 1 10 0 0 0 eq_refl) as (trr1 & Hpr1 & Hmr1 & Hdr1).
    destruct (wr_guard_prod si tw t1 1 20 0 1 1 1 Htw1) as (trw1 & Hpw1 & Hmw1 & Hdw1).
    destruct (wr_guard_prod si tw t1 2 30 0 1 1 1 Htw2) as (trw2 & Hpw2 & Hmw2 & Hdw2).
    destruct trr2 as [|x0 [|x1 [|x2 [|x3 [|x4 [|x5 [|x6 [|x7 [|x8 trr2]]]]]]]]]; try discriminate Hmr2.
    pose proof Hmr2 as Hmr2'. injection Hmr2' as X0 X1 X2 X3 X4 X5 X6 X7.
    destruct trr1 as [|r0 [|r1 [|r2 [|r3 [|r4 [|r5 [|r6 [|r7 [|r8 trr1]]]]]]]]]; try discriminate Hmr1.
    pose proof Hmr1 as Hmr1'. injection Hmr1' as R0 R1 R2 R3 R4 R5 R6 R7.
    destruct trw1 as [|w0 [|w1 [|w2 [|w3 [|w4 [|w5 [|w6 [|w7 [|w8 [|w9 [|w10 [|w11 [|w12 [|w13 [|w14 trw1]]]]]]]]]]]]]]];
      try discriminate Hmw1.
    pose proof Hmw1 as Hmw1'. injection Hmw1' as V0 V1 V2 V3 V4 V5 V6 V7 V8 V9 V10 V11 V12 V13.
    destruct trw2 as [|u0 [|u1 [|u2 [|u3 [|u4 [|u5 [|u6 [|u7 [|u8 [|u9 [|u10 [|u11 [|u12 [|u13 [|u14 trw2]]]]]]]]]]]]]]];
      try discriminate Hmw2.
    pose proof Hmw2 as Hmw2'. injection Hmw2' as U0 U1 U2 U3 U4 U5 U6 U7 U8 U9 U10 U11 U12 U13.
    unpack_forall Hdr1.
    do 2 eexists. split.
    - (* t2 invokes fR 2, then fR 1, without waiting *)
      eapply RelaxedModuleSemantics.tagged_module_execution_cons.
      { eapply RelaxedModuleSemantics.tagged_invoke with (t := t2) (h := 0); [intros [] | exact Hpr2 |].
        rewrite Hmr2. split; [cbn; repeat constructor; cbn; intuition discriminate | intros key _ []]. }
      eapply RelaxedModuleSemantics.tagged_module_execution_cons.
      { eapply RelaxedModuleSemantics.tagged_invoke with (t := t2) (h := 1); [fresh_call | exact Hpr1 |].
        rewrite Hmr1. split; [cbn; repeat constructor; cbn; intuition discriminate |].
        intros key Hk Hu. fresh_used Hk Hu. }
      cbn [app RelaxedModuleSemantics.schedule_trace_tagged map].
      (* fR 1 overtakes the 8 queued events of the older fR 2 (same thread) *)
      m_step (sk si t2 1) r0 ltac:(do 8 m_next; m_here) ei_inv.
      m_step (sk si t2 1) r1 ltac:(do 8 m_next; m_here) res0.
      m_step (sk si t2 1) r2 ltac:(do 8 m_next; m_here) ei_inv.
      m_step (sk si t2 1) r3 ltac:(do 8 m_next; m_here) res0.
      m_step (sk si t2 1) r4 ltac:(do 8 m_next; m_here) ei_inv.
      m_step (sk si t2 1) r5 ltac:(do 8 m_next; m_here) res0.
      m_step (sk si t2 1) r6 ltac:(do 8 m_next; m_here) ei_inv.
      m_step (sk si t2 1) r7 ltac:(do 8 m_next; m_here) res0.
      m_return (fR 1).
      (* t1 writes (1,1) into instance 1, past the 8 queued events of fR 2 *)
      eapply RelaxedModuleSemantics.tagged_module_execution_cons.
      { eapply RelaxedModuleSemantics.tagged_invoke with (t := t1) (h := 2); [fresh_call | exact Hpw1 |].
        rewrite Hmw1. split; [cbn; repeat constructor; cbn; intuition discriminate |].
        intros key Hk Hu. fresh_used Hk Hu. }
      cbn [app RelaxedModuleSemantics.schedule_trace_tagged map].
      m_step (sk si t1 2) w0 ltac:(do 8 m_next; m_here) ei_inv.
      m_step (sk si t1 2) w1 ltac:(do 8 m_next; m_here) res0.
      m_step (sk si t1 2) w2 ltac:(do 8 m_next; m_here) ei_inv.
      m_step (sk si t1 2) w3 ltac:(do 8 m_next; m_here) res0.
      m_step (sk si t1 2) w4 ltac:(do 8 m_next; m_here) ei_inv.
      m_step (sk si t1 2) w5 ltac:(do 8 m_next; m_here) res0.
      m_step (sk si t1 2) w6 ltac:(do 8 m_next; m_here) ei_inv.
      m_step (sk si t1 2) w7 ltac:(do 8 m_next; m_here) res0.
      m_step (sk si t1 2) w8 ltac:(do 8 m_next; m_here) ei_inv.
      m_step (sk si t1 2) w9 ltac:(do 8 m_next; m_here) res0.
      m_step (sk si t1 2) w10 ltac:(do 8 m_next; m_here) ei_inv.
      m_step (sk si t1 2) w11 ltac:(do 8 m_next; m_here) res0.
      m_step (sk si t1 2) w12 ltac:(do 8 m_next; m_here) ei_inv.
      m_step (sk si t1 2) w13 ltac:(do 8 m_next; m_here) res0.
      m_return (fW 1 1 1).
      (* t1 writes (1,1) into instance 2, past the 8 queued events of fR 2 *)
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
      (* fR 2 finally runs and returns (1,1) *)
      m_step (sk si t2 0) x0 m_here ei_inv. m_step (sk si t2 0) x1 m_here res0.
      m_step (sk si t2 0) x2 m_here ei_inv. m_step (sk si t2 0) x3 m_here res0.
      m_step (sk si t2 0) x4 m_here ei_inv. m_step (sk si t2 0) x5 m_here res0.
      m_step (sk si t2 0) x6 m_here ei_inv. m_step (sk si t2 0) x7 m_here res0.
      m_return (fR 2).
      apply RelaxedModuleSemantics.tagged_module_execution_refl.
    - reflexivity.
  Qed.

  Theorem mpr_summary si tw t1 t2 :
    (forall o o', slx o o' -> si o o') -> t1 <> t2 -> tw 1 = t1 -> tw 2 = t1 ->
    RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := E_L) δS) (M2w si tw) (regs0, []) (MP.mpr_trace si t1 t2) /\
    PrefixView.complete (MP.mpr_trace si t1 t2) /\
    RelaxedTraceLin.rel_lin (@PrefixView.sel (F2 si)) (MP.mpr_trace si t1 t2) si
      (RelaxedHoareSpec.seq_legal (F := F2 si) δF A0) /\
    (forall indep, (forall o o', indep o o' -> slsi o o') ->
       ~ RelaxedTraceLin.rel_lin (@PrefixView.sel (F2 si)) (MP.mpr_trace si t1 t2) indep
           (RelaxedHoareSpec.seq_legal (F := F2 si) δF A0)).
  Proof.
    intros Hsi Ht H1 H2. pose proof (mpr_exec si tw t1 t2 Ht H1 H2) as Hm.
    split; [exact Hm |]. split; [apply MP.mpr_complete |]. split.
    - exact (RelaxedHoareSLTKRead.sltk_rel_lin si tw _ Hsi Hm (MP.mpr_complete si t1 t2)).
    - intros indep Hsub. exact (SX.mp2_not_rel_lin si indep _ Hsub (MP.mpr_shaped si t1 t2)).
  Qed.

  (** ** Negatives for a single writer thread *)

  (** If one thread writes both instances ([tw 1 = tw 2]), then for every
      [si ⊆ slsi] no [I], [R], [G] satisfy [RLHL2Hyps] over [EIhlv δS]
      for [M2w si tw]: the writer-side MP trace is a complete module
      trace, soundness would make it relaxed-linearizable at [si], and no
      relation inside [slsi] admits it. *)
  Theorem sltk_no_rlhl2v_slsi_one_writer si tw :
    (forall o o', si o o' -> slsi o o') -> tw 1 = tw 2 ->
    forall (I : Assn (EIhlv (E := E_L) δS) (RelaxedHoareSpec.EI (F := F2 si) δF))
           (R G : CallKey (F2 si) -> PRel (EIhlv (E := E_L) δS) (RelaxedHoareSpec.EI (F := F2 si) δF)),
      ~ RLHL2Hyps (VE := EIhlv (E := E_L) δS) (VF := RelaxedHoareSpec.EI (F := F2 si) δF)
          I R G (M2w si tw) ((((regs0, []), []), [])) (A0, []).
  Proof.
    intros Hsub Htw I R G HH.
    pose proof (Pos.succ_discr (tw 1)) as Hne.
    pose proof (mpx_exec si tw (tw 1) (Pos.succ (tw 1)) Hne eq_refl (eq_sym Htw)) as Hm.
    exact (SX.mp2_not_rel_lin si si _ Hsub (MP.mpx_shaped si (tw 1) (Pos.succ (tw 1)))
             (rlhl_eihlv_rel_lin (E := E_L) (F := F2 si) δS δF A0 I R G (M2w si tw) (regs0, []) HH _ Hm
                (MP.mpx_complete si (tw 1) (Pos.succ (tw 1))))).
  Qed.

  (** Together with [RelaxedHoareSLTKRead.sltk_no_rlhl2v_slRA] (for
      [tw 1 ≠ tw 2]): for every writer map [tw] and every [si ⊆ slRA], no
      [I], [R], [G] satisfy [RLHL2Hyps] over [EIhlv δS] for
      [M2w si tw]. *)
  Corollary sltk_no_rlhl2v_slRA_any si tw :
    (forall o o', si o o' -> slRA o o') ->
    forall (I : Assn (EIhlv (E := E_L) δS) (RelaxedHoareSpec.EI (F := F2 si) δF))
           (R G : CallKey (F2 si) -> PRel (EIhlv (E := E_L) δS) (RelaxedHoareSpec.EI (F := F2 si) δF)),
      ~ RLHL2Hyps (VE := EIhlv (E := E_L) δS) (VF := RelaxedHoareSpec.EI (F := F2 si) δF)
          I R G (M2w si tw) ((((regs0, []), []), [])) (A0, []).
  Proof.
    intros Hsub I R G. destruct (Pos.eq_dec (tw 1) (tw 2)) as [E | Hne].
    - apply (sltk_no_rlhl2v_slsi_one_writer si tw); [| exact E].
      intros o o' H. apply RelaxedHoareSL2Prog.RelaxedHoareSL2Prog.slRA_slsi. exact (Hsub o o' H).
    - exact (RelaxedHoareSLTKRead.sltk_no_rlhl2v_slRA si tw Hsub Hne I R G).
  Qed.

  (** ** MP is excluded when the client orders the calls by waiting

      [MP.mp_rt_shaped s]: an MP trace in which the write of instance 1
      returns before the write of instance 2 is invoked, and the read of
      instance 2 returns before the read of instance 1 is invoked.  By
      [MP.mp_rt_not_rel_lin] such a trace is relaxed-linearizable under
      no relation: real-time order gives [W1 < W2] and [R2 < R1] in every
      witness, legality gives [W2 < R2] and [R1 < W1], a cycle. *)

  (** Hence no complete trace of the module has this shape, at every
      [si ⊇ slx] (through the main theorem). *)
  Corollary sltk_no_waiting_mp si tw s :
    (forall o o', slx o o' -> si o o') ->
    RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := E_L) δS) (M2w si tw) (regs0, []) s ->
    PrefixView.complete s -> ~ MP.mp_rt_shaped s.
  Proof.
    intros Hsi Hm Hc Hmp.
    exact (MP.mp_rt_not_rel_lin si si s Hmp (RelaxedHoareSLTKRead.sltk_rel_lin si tw s Hsi Hm Hc)).
  Qed.

  (** The sequential MP trace of SL2 has this shape
      ([MP.mp2_trace_rt_shaped]), so it is not a trace of the module, for
      every writer map [tw] and every writer thread [w] and reader thread
      [r]. *)
  Corollary sltk_mp2_not_trace si tw w r :
    (forall o o', slx o o' -> si o o') ->
    ~ RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := E_L) δS) (M2w si tw) (regs0, []) (SX.mp2_trace si w r).
  Proof.
    intros Hsi Hm.
    exact (sltk_no_waiting_mp si tw _ Hsi Hm (SX.mp2_trace_complete si w r) (MP.mp2_trace_rt_shaped si w r)).
  Qed.

End RelaxedHoareSLTKMP.
