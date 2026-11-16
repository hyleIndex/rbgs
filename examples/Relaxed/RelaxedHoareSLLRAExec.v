(** * RelaxedHoareSLLRAExec: load buffering between two SeqLocks over
      per-instance LRA memory, relaxed-linearizable under [slx] and under
      no relation contained in [slRA]

    ** Main results
    - [lbx_exec_mtraces si tw t1 t2]: for every overlay relation [si],
      writer map [tw] with [tw 1 = t2], [tw 2 = t1], and threads
      [t1 ≠ t2], the cross-SeqLock LB trace
      [RelaxedHoareSL2Exec.lb2_trace si t1 t2] is a trace of the guarded
      module [M2w si tw] over [EI δS] from [regs0]:
      [t2] reads instance 2 and then writes (1,1) into instance 1; [t1]
      reads instance 1 and then writes (1,1) into instance 2; both reads
      return (1,1).  The schedule: [t2]'s write of instance 1 overtakes
      all eight queued events of [t2]'s older read of instance 2 (same
      thread; every pair is semi-independent because the instances differ,
      [RelaxedHoareSLLRAProg.lb_crossing]); then [t1] reads (1,1) from
      instance 1 and writes instance 2; finally [t2]'s read runs and
      returns (1,1).  [lbx_exec] adds completeness.
    - [lbx_rel_lin]: the LB trace is relaxed-linearizable under every
      relation containing [slsi], in particular under [slx]
      ([RelaxedHoareSL2Exec.lb2_rel_lin_slsi_gen]).
    - [lbx_not_rel_lin_slRA]: it is not relaxed-linearizable under any
      relation contained in [slRA] ([RelaxedHoareSL2Exec.lb2_not_rel_lin]).
    - [sllra_not_rel_lin_slRA]: hence the module has a complete trace that
      is not relaxed-linearizable at any [si ⊆ slRA].  More precisely
      ([RelaxedHoareSL2Exec.lb2_not_rel_lin_gen]), every relation that
      admits the LB trace contains [(fR 2, fW 1 1 1)] or
      [(fR 1, fW 2 1 1)].  [RelaxedHoareSLLRAMP] shows that the
      message-passing traces are relaxed-linearizable under no relation
      contained in [slsi] ([RelaxedHoareSLLRAMP.mpx_summary],
      [RelaxedHoareSLLRAMP.mpr_summary]), so a relation contained in
      [slx] admits them only with a cross-instance (W, W) or (R, R) pair.

    Contrast: over SL2's shared memory with barriers the same trace is
    not a module trace ([RelaxedHoareSL2Read.lb2_not_trace_rd]).

    ** Scope
    - Execution level: the module trace, its witness and the refutation
      are proved directly on the trace semantics, independently of RLHL
      and its soundness theorem.
    - Instances 1 and 2, values (1,1), two distinct threads.

    ** K / S / P / R
    - K: every result of this file is closed under the global context
      ([Print Assumptions], Rocq 9.2.0, 2026-11-10); the reused SL2
      lemmas [lb2_rel_lin_slsi_gen], [lb2_not_rel_lin], [lb2_complete]
      are closed as well.
    - S: as above.
    - P: load buffering (Fig. [fig:decompose-po-variants] of the paper)
      between two SeqLocks over separate LRA memories, composed side by
      side.
    - R: two SeqLocks, each over its own LRA memory, admit load
      buffering in a complete module execution. *)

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
Require Import examples.Relaxed.RelaxedHoareSLLRAProg.

Import ListNotations.

Module RelaxedHoareSLLRAExec.
  Import LinCCALBase.
  Import RelaxedSig.
  Import RelaxedLTSSpec.
  Import RelaxedLang.
  Import RelaxedSemantics.
  Import RelaxedHoareRun.
  Import RelaxedHoareSLLRAProg.

  Module SX := RelaxedHoareSL2Exec.

  Local Ltac fresh_call := cbn; let H := fresh in intros H; repeat (destruct H as [H | H]; [discriminate H |]); exact H.

  Local Ltac fresh_used Hk Hu :=
    cbn [map app] in Hu; untag_rw_in Hu; cbn in Hk, Hu;
    repeat (destruct Hk as [<- | Hk]; [repeat (destruct Hu as [Hu | Hu]; [discriminate Hu |]); exact Hu |]); exact Hk.

  Local Ltac res0 := ei_res (@nil (RelaxedTraceLin.Op E_L)).

  (** ** The module execution

      Overlay handles: [t2]'s read 0, [t2]'s write 1, [t1]'s read 2,
      [t1]'s write 3.  Underlay handles: [t2]'s read 0..3, [t2]'s write
      10..14, [t1]'s read 20..23, [t1]'s write 30..34. *)
  Theorem lbx_exec_mtraces si tw t1 t2 :
    t1 <> t2 -> tw 1 = t2 -> tw 2 = t1 ->
    RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := E_L) δS) (M2w si tw) (regs0, [])
      (SX.lb2_trace si t1 t2).
  Proof.
    intros Ht12 Htw1 Htw2.
    destruct (rd_prod si t2 2 0 2 1 1 eq_refl) as (trr2 & Hpr2 & Hmr2 & Hdr2).
    destruct (wr_guard_prod si tw t2 1 10 0 1 1 Htw1) as (trw1 & Hpw1 & Hmw1 & Hdw1).
    destruct (rd_prod si t1 1 20 2 1 1 eq_refl) as (trr1 & Hpr1 & Hmr1 & Hdr1).
    destruct (wr_guard_prod si tw t1 2 30 0 1 1 Htw2) as (trw2 & Hpw2 & Hmw2 & Hdw2).
    destruct trr2 as [|x0 [|x1 [|x2 [|x3 [|x4 [|x5 [|x6 [|x7 [|x8 trr2]]]]]]]]]; try discriminate Hmr2.
    pose proof Hmr2 as Hmr2'. injection Hmr2' as X0 X1 X2 X3 X4 X5 X6 X7.
    destruct trw1 as [|w0 [|w1 [|w2 [|w3 [|w4 [|w5 [|w6 [|w7 [|w8 [|w9 [|w10 trw1]]]]]]]]]]]; try discriminate Hmw1.
    pose proof Hmw1 as Hmw1'. injection Hmw1' as V0 V1 V2 V3 V4 V5 V6 V7 V8 V9.
    destruct trr1 as [|r0 [|r1 [|r2 [|r3 [|r4 [|r5 [|r6 [|r7 [|r8 trr1]]]]]]]]]; try discriminate Hmr1.
    pose proof Hmr1 as Hmr1'. injection Hmr1' as R0 R1 R2 R3 R4 R5 R6 R7.
    destruct trw2 as [|u0 [|u1 [|u2 [|u3 [|u4 [|u5 [|u6 [|u7 [|u8 [|u9 [|u10 trw2]]]]]]]]]]]; try discriminate Hmw2.
    pose proof Hmw2 as Hmw2'. injection Hmw2' as U0 U1 U2 U3 U4 U5 U6 U7 U8 U9.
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
      (* t2's write of instance 1 overtakes the 8 queued events of its read *)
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

  (** ** Relaxed linearizability of the LB trace *)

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
  Proof. intros Ht. exact (lbx_rel_lin slx slx t1 t2 slsi_slx Ht). Qed.

  (** Under every relation contained in [slRA] it is not. *)
  Corollary lbx_not_rel_lin_slRA si indep t1 t2 :
    (forall o o', indep o o' -> slRA o o') ->
    ~ RelaxedTraceLin.rel_lin (@PrefixView.sel (F2 si)) (SX.lb2_trace si t1 t2) indep
        (RelaxedHoareSpec.seq_legal (F := F2 si) δF A0).
  Proof. exact (SX.lb2_not_rel_lin si indep t1 t2). Qed.

  (** So the LRA module has a complete trace that is not
      relaxed-linearizable under any relation contained in [slRA]. *)
  Theorem sllra_not_rel_lin_slRA si tw t1 t2 :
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

End RelaxedHoareSLLRAExec.
