(** * RelaxedHoareSLLRAMP: message passing (MP) between SeqLocks over
      per-instance LRA memory, allowed for overlapping calls and excluded
      for clients that wait

    ** Main results
    - [mpx_exec] (writer side): one writer thread [t1] ([tw 1 = tw 2 = t1])
      invokes [fW 1 1 1] and then [fW 2 1 1] without waiting. In the
      underlay, the younger write of instance 2 overtakes the older
      write of instance 1. Every pair across instances is
      semi-independent ([RelaxedHoareSLLRAProg.cross_inst_sindep]), so
      the write/write pairs cross as well. A reader [t2 ≠ t1] then reads
      instance 2 and gets (1,1), and reads instance 1 and gets (0,0).
    - [mpr_exec] (reader side): reader [t2] invokes [fR 2] and then
      [fR 1] without waiting; [fR 1] overtakes [fR 2] and returns (0,0).
      Writer [t1] then writes instance 1 and then instance 2, one call
      after the other. Finally [fR 2] runs and returns (1,1).
    - [mpx_summary], [mpr_summary]: both traces are complete module traces
      of [M2w si tw] over [EI δS]. Both are relaxed-linearizable at every
      [si ⊇ slx] (by the main theorem
      [RelaxedHoareSLLRARead.sllra_rel_lin]). Neither is
      relaxed-linearizable under any relation contained in [slsi]
      ([RelaxedHoareSL2Exec.mp2_not_rel_lin]). So a relation contained in
      [slx] admits them only with a cross-instance (W,W) or (R,R) pair,
      and the composed object
      gives no cross-instance ordering to overlapping calls of one
      thread.
    - [sllra_no_rlhl2v_slsi_one_writer]: when one thread writes both
      instances ([tw 1 = tw 2]), no invariant, rely and guarantee satisfy
      the RLHL hypotheses over [EIhlv] at any [si ⊆ slsi]. With
      [RelaxedHoareSLLRARead.sllra_no_rlhl2v_slRA] (for [tw 1 ≠ tw 2]),
      [sllra_no_rlhl2v_slRA_any] covers every [tw] at [si ⊆ slRA].
    - [mp_rt_not_rel_lin]: an MP trace in which [W1] returns before [W2]
      is invoked and [R2] returns before [R1] is invoked
      ([mp_rt_shaped]) is relaxed-linearizable under no relation (real
      time plus legality give a cycle).  [sllra_no_waiting_mp]: hence no
      complete module trace has this shape, at every [si ⊇ slx].
      [sllra_mp2_not_trace]: SL2's sequential MP trace is not a module
      trace.  So MP is excluded for a client that waits (the writer for
      its first write, the reader's second read for its first); the
      order then comes from the program, not from [slx].

    ** Why MP is allowed
    All modes are [Local]: the locality of LRA under the
    tensor (§[sec:trace:tensor]) gives no cross-object order at all. The SL2
    SeqLock over one shared memory with barriers excludes MP
    ([RelaxedHoareSL2Read.sl2_no_mp]). Both LB and MP here need
    overlapping calls within one thread: real-time order orders a call
    after every call that returned before its invocation.

    ** K / S / P / R
    - K: [mpx_exec], [mpr_exec], [mpx_complete], [mpr_complete],
      [mpx_shaped], [mpr_shaped], [mp_rt_not_rel_lin] and
      [mp2_trace_rt_shaped] are closed (8 of 14). The summaries, the
      negatives and [sllra_no_waiting_mp]/[sllra_mp2_not_trace] use
      [classic] and [eq_rect_eq] (through the main theorem and
      [RelaxedHoareLog.rlhl_eihlv_rel_lin]). [Print Assumptions],
      Rocq 9.2.0.
    - S: as above; instances 1 and 2, values (1,1), threads [t1 ≠ t2].
    - P: §[app:rlhl-lra-litmus] of the TR, the paragraph on message
      passing, which cites [mp_rt_not_rel_lin] of
      this file; its module executions are those of the ticket-lock
      SeqLock, [RelaxedHoareSLTKMP].
    - R: for overlapping calls the composed SeqLocks admit MP, which no
      relation contained in [slsi] admits; for a client that waits,
      real-time order excludes the MP outcome at every [si ⊇ slx]. *)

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
Require Import examples.Relaxed.RelaxedHoareSLLRAProg.
Require Import examples.Relaxed.RelaxedHoareSLLRAExec.
Require Import examples.Relaxed.RelaxedHoareSLLRARead.

Import ListNotations.

Module RelaxedHoareSLLRAMP.
  Import LinCCALBase.
  Import RelaxedSig.
  Import RelaxedLTSSpec.
  Import RelaxedLang.
  Import RelaxedSemantics.
  Import RelaxedHoareBase.
  Import RelaxedHoareRun.
  Import RelaxedHoareLog.
  Import RelaxedHoareSLLRAProg.

  Module SX := RelaxedHoareSL2Exec.RelaxedHoareSL2Exec.

  Local Ltac fresh_call := cbn; let H := fresh in intros H; repeat (destruct H as [H | H]; [discriminate H |]); exact H.

  Local Ltac fresh_used Hk Hu :=
    cbn [map app] in Hu; untag_rw_in Hu; cbn in Hk, Hu;
    repeat (destruct Hk as [<- | Hk]; [repeat (destruct Hu as [Hu | Hu]; [discriminate Hu |]); exact Hu |]); exact Hk.

  Local Ltac res0 := ei_res (@nil (RelaxedTraceLin.Op E_L)).

  (** ** Writer-side MP *)

  Definition mpx_trace (si : FOp -> FOp -> Prop) (t1 t2 : tid) : list (ThreadEvent (F2 si)) :=
    [Build_ThreadEvent t1 (@InvEv (F2 si) 0 (fW 1 1 1)); Build_ThreadEvent t1 (@InvEv (F2 si) 1 (fW 2 1 1));
     Build_ThreadEvent t1 (@ResEv (F2 si) 1 (fW 2 1 1) tt);
     Build_ThreadEvent t2 (@InvEv (F2 si) 2 (fR 2)); Build_ThreadEvent t2 (@ResEv (F2 si) 2 (fR 2) (1, 1));
     Build_ThreadEvent t2 (@InvEv (F2 si) 3 (fR 1)); Build_ThreadEvent t2 (@ResEv (F2 si) 3 (fR 1) (0, 0));
     Build_ThreadEvent t1 (@ResEv (F2 si) 0 (fW 1 1 1) tt)].

  Theorem mpx_exec si tw t1 t2 :
    t1 <> t2 -> tw 1 = t1 -> tw 2 = t1 ->
    RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := E_L) δS) (M2w si tw) (regs0, []) (mpx_trace si t1 t2).
  Proof.
    intros Ht12 Htw1 Htw2.
    destruct (wr_guard_prod si tw t1 1 0 0 1 1 Htw1) as (trw1 & Hpw1 & Hmw1 & Hdw1).
    destruct (wr_guard_prod si tw t1 2 10 0 1 1 Htw2) as (trw2 & Hpw2 & Hmw2 & Hdw2).
    destruct (rd_prod si t2 2 20 2 1 1 eq_refl) as (trr2 & Hpr2 & Hmr2 & Hdr2).
    destruct (rd_prod si t2 1 30 0 0 0 eq_refl) as (trr1 & Hpr1 & Hmr1 & Hdr1).
    destruct trw1 as [|w0 [|w1 [|w2 [|w3 [|w4 [|w5 [|w6 [|w7 [|w8 [|w9 [|w10 trw1]]]]]]]]]]]; try discriminate Hmw1.
    pose proof Hmw1 as Hmw1'. injection Hmw1' as V0 V1 V2 V3 V4 V5 V6 V7 V8 V9.
    destruct trw2 as [|u0 [|u1 [|u2 [|u3 [|u4 [|u5 [|u6 [|u7 [|u8 [|u9 [|u10 trw2]]]]]]]]]]]; try discriminate Hmw2.
    pose proof Hmw2 as Hmw2'. injection Hmw2' as U0 U1 U2 U3 U4 U5 U6 U7 U8 U9.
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
      (* fW 2 overtakes the 10 queued events of the older fW 1 (same thread) *)
      m_step (sk si t1 1) u0 ltac:(do 10 m_next; m_here) ei_inv.
      m_step (sk si t1 1) u1 ltac:(do 10 m_next; m_here) res0.
      m_step (sk si t1 1) u2 ltac:(do 10 m_next; m_here) ei_inv.
      m_step (sk si t1 1) u3 ltac:(do 10 m_next; m_here) res0.
      m_step (sk si t1 1) u4 ltac:(do 10 m_next; m_here) ei_inv.
      m_step (sk si t1 1) u5 ltac:(do 10 m_next; m_here) res0.
      m_step (sk si t1 1) u6 ltac:(do 10 m_next; m_here) ei_inv.
      m_step (sk si t1 1) u7 ltac:(do 10 m_next; m_here) res0.
      m_step (sk si t1 1) u8 ltac:(do 10 m_next; m_here) ei_inv.
      m_step (sk si t1 1) u9 ltac:(do 10 m_next; m_here) res0.
      m_return (fW 2 1 1).
      (* t2 reads (1,1) from instance 2 *)
      eapply RelaxedModuleSemantics.tagged_module_execution_cons.
      { eapply RelaxedModuleSemantics.tagged_invoke with (t := t2) (h := 2); [fresh_call | exact Hpr2 |].
        rewrite Hmr2. split; [cbn; repeat constructor; cbn; intuition discriminate |].
        intros key Hk Hu. fresh_used Hk Hu. }
      cbn [app RelaxedModuleSemantics.schedule_trace_tagged map].
      m_step (sk si t2 2) x0 ltac:(do 10 m_next; m_here) ei_inv.
      m_step (sk si t2 2) x1 ltac:(do 10 m_next; m_here) res0.
      m_step (sk si t2 2) x2 ltac:(do 10 m_next; m_here) ei_inv.
      m_step (sk si t2 2) x3 ltac:(do 10 m_next; m_here) res0.
      m_step (sk si t2 2) x4 ltac:(do 10 m_next; m_here) ei_inv.
      m_step (sk si t2 2) x5 ltac:(do 10 m_next; m_here) res0.
      m_step (sk si t2 2) x6 ltac:(do 10 m_next; m_here) ei_inv.
      m_step (sk si t2 2) x7 ltac:(do 10 m_next; m_here) res0.
      m_return (fR 2).
      (* t2 reads (0,0) from instance 1 *)
      eapply RelaxedModuleSemantics.tagged_module_execution_cons.
      { eapply RelaxedModuleSemantics.tagged_invoke with (t := t2) (h := 3); [fresh_call | exact Hpr1 |].
        rewrite Hmr1. split; [cbn; repeat constructor; cbn; intuition discriminate |].
        intros key Hk Hu. fresh_used Hk Hu. }
      cbn [app RelaxedModuleSemantics.schedule_trace_tagged map].
      m_step (sk si t2 3) r0 ltac:(do 10 m_next; m_here) ei_inv.
      m_step (sk si t2 3) r1 ltac:(do 10 m_next; m_here) res0.
      m_step (sk si t2 3) r2 ltac:(do 10 m_next; m_here) ei_inv.
      m_step (sk si t2 3) r3 ltac:(do 10 m_next; m_here) res0.
      m_step (sk si t2 3) r4 ltac:(do 10 m_next; m_here) ei_inv.
      m_step (sk si t2 3) r5 ltac:(do 10 m_next; m_here) res0.
      m_step (sk si t2 3) r6 ltac:(do 10 m_next; m_here) ei_inv.
      m_step (sk si t2 3) r7 ltac:(do 10 m_next; m_here) res0.
      m_return (fR 1).
      (* fW 1 finally runs *)
      m_step (sk si t1 0) w0 m_here ei_inv. m_step (sk si t1 0) w1 m_here res0.
      m_step (sk si t1 0) w2 m_here ei_inv. m_step (sk si t1 0) w3 m_here res0.
      m_step (sk si t1 0) w4 m_here ei_inv. m_step (sk si t1 0) w5 m_here res0.
      m_step (sk si t1 0) w6 m_here ei_inv. m_step (sk si t1 0) w7 m_here res0.
      m_step (sk si t1 0) w8 m_here ei_inv. m_step (sk si t1 0) w9 m_here res0.
      m_return (fW 1 1 1).
      apply RelaxedModuleSemantics.tagged_module_execution_refl.
    - reflexivity.
  Qed.

  Local Ltac in_tac := cbn; solve [repeat (first [left; reflexivity | right])].
  Local Ltac nodup_keys := cbn; repeat constructor; cbn; let H := fresh in intros H;
    repeat (destruct H as [H | H]; [discriminate H |]); exact H.
  Local Ltac inv_here := eexists; split; reflexivity.
  Local Ltac find_res :=
    first [ solve [exists 0; eexists; inv_here] | solve [exists 1; eexists; inv_here]
          | solve [exists 2; eexists; inv_here] | solve [exists 3; eexists; inv_here]
          | solve [exists 4; eexists; inv_here] | solve [exists 5; eexists; inv_here]
          | solve [exists 6; eexists; inv_here] | solve [exists 7; eexists; inv_here] ].
  Local Ltac complete8 :=
    let i := fresh "i" in let kt := fresh "kt" in let kh := fresh "kh" in let op := fresh "op" in
    let x := fresh "x" in let Hn := fresh "Hn" in let Hs := fresh "Hs" in
    intros i [kt kh] op (x & Hn & Hs);
    do 8 (destruct i as [| i];
            [ cbn in Hn; injection Hn as <-; unfold PrefixView.sel in Hs;
              first [ discriminate Hs | injection Hs as <- <- <-; find_res ]
            | ]);
    destruct i; cbn in Hn; discriminate Hn.

  Lemma mpx_complete si t1 t2 : PrefixView.complete (mpx_trace si t1 t2).
  Proof. complete8. Qed.

  Lemma mpx_shaped si t1 t2 : SX.mp_shaped (mpx_trace si t1 t2).
  Proof.
    exists t1, t2, 0, 1, 2, 3, 0, 1, 3, 5. split; [nodup_keys |]. split.
    - intros e He. cbn in He. repeat (destruct He as [<- | He]; [in_tac |]). destruct He.
    - repeat split; first [lia | inv_here].
  Qed.

  (** MP (writer side) is a complete trace of the module. It is
      relaxed-linearizable at every [si ⊇ slx] (main theorem) and at no
      [indep ⊆ slsi] (hence not at [slRA]). *)
  Theorem mpx_summary si tw t1 t2 :
    (forall o o', slx o o' -> si o o') -> t1 <> t2 -> tw 1 = t1 -> tw 2 = t1 ->
    RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := E_L) δS) (M2w si tw) (regs0, []) (mpx_trace si t1 t2) /\
    PrefixView.complete (mpx_trace si t1 t2) /\
    RelaxedTraceLin.rel_lin (@PrefixView.sel (F2 si)) (mpx_trace si t1 t2) si
      (RelaxedHoareSpec.seq_legal (F := F2 si) δF A0) /\
    (forall indep, (forall o o', indep o o' -> slsi o o') ->
       ~ RelaxedTraceLin.rel_lin (@PrefixView.sel (F2 si)) (mpx_trace si t1 t2) indep
           (RelaxedHoareSpec.seq_legal (F := F2 si) δF A0)).
  Proof.
    intros Hsi Ht H1 H2. pose proof (mpx_exec si tw t1 t2 Ht H1 H2) as Hm.
    split; [exact Hm |]. split; [apply mpx_complete |]. split.
    - exact (RelaxedHoareSLLRARead.sllra_rel_lin si tw _ Hsi Hm (mpx_complete si t1 t2)).
    - intros indep Hsub. exact (SX.mp2_not_rel_lin si indep _ Hsub (mpx_shaped si t1 t2)).
  Qed.

  (** ** Reader-side MP *)

  Definition mpr_trace (si : FOp -> FOp -> Prop) (t1 t2 : tid) : list (ThreadEvent (F2 si)) :=
    [Build_ThreadEvent t2 (@InvEv (F2 si) 0 (fR 2)); Build_ThreadEvent t2 (@InvEv (F2 si) 1 (fR 1));
     Build_ThreadEvent t2 (@ResEv (F2 si) 1 (fR 1) (0, 0));
     Build_ThreadEvent t1 (@InvEv (F2 si) 2 (fW 1 1 1)); Build_ThreadEvent t1 (@ResEv (F2 si) 2 (fW 1 1 1) tt);
     Build_ThreadEvent t1 (@InvEv (F2 si) 3 (fW 2 1 1)); Build_ThreadEvent t1 (@ResEv (F2 si) 3 (fW 2 1 1) tt);
     Build_ThreadEvent t2 (@ResEv (F2 si) 0 (fR 2) (1, 1))].

  Theorem mpr_exec si tw t1 t2 :
    t1 <> t2 -> tw 1 = t1 -> tw 2 = t1 ->
    RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := E_L) δS) (M2w si tw) (regs0, []) (mpr_trace si t1 t2).
  Proof.
    intros Ht12 Htw1 Htw2.
    destruct (rd_prod si t2 2 0 2 1 1 eq_refl) as (trr2 & Hpr2 & Hmr2 & Hdr2).
    destruct (rd_prod si t2 1 10 0 0 0 eq_refl) as (trr1 & Hpr1 & Hmr1 & Hdr1).
    destruct (wr_guard_prod si tw t1 1 20 0 1 1 Htw1) as (trw1 & Hpw1 & Hmw1 & Hdw1).
    destruct (wr_guard_prod si tw t1 2 30 0 1 1 Htw2) as (trw2 & Hpw2 & Hmw2 & Hdw2).
    destruct trr2 as [|x0 [|x1 [|x2 [|x3 [|x4 [|x5 [|x6 [|x7 [|x8 trr2]]]]]]]]]; try discriminate Hmr2.
    pose proof Hmr2 as Hmr2'. injection Hmr2' as X0 X1 X2 X3 X4 X5 X6 X7.
    destruct trr1 as [|r0 [|r1 [|r2 [|r3 [|r4 [|r5 [|r6 [|r7 [|r8 trr1]]]]]]]]]; try discriminate Hmr1.
    pose proof Hmr1 as Hmr1'. injection Hmr1' as R0 R1 R2 R3 R4 R5 R6 R7.
    destruct trw1 as [|w0 [|w1 [|w2 [|w3 [|w4 [|w5 [|w6 [|w7 [|w8 [|w9 [|w10 trw1]]]]]]]]]]]; try discriminate Hmw1.
    pose proof Hmw1 as Hmw1'. injection Hmw1' as V0 V1 V2 V3 V4 V5 V6 V7 V8 V9.
    destruct trw2 as [|u0 [|u1 [|u2 [|u3 [|u4 [|u5 [|u6 [|u7 [|u8 [|u9 [|u10 trw2]]]]]]]]]]]; try discriminate Hmw2.
    pose proof Hmw2 as Hmw2'. injection Hmw2' as U0 U1 U2 U3 U4 U5 U6 U7 U8 U9.
    unpack_forall Hdr1.
    do 2 eexists. split.
    - eapply RelaxedModuleSemantics.tagged_module_execution_cons.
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
      m_return (fW 1 1 1).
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
      m_step (sk si t2 0) x0 m_here ei_inv. m_step (sk si t2 0) x1 m_here res0.
      m_step (sk si t2 0) x2 m_here ei_inv. m_step (sk si t2 0) x3 m_here res0.
      m_step (sk si t2 0) x4 m_here ei_inv. m_step (sk si t2 0) x5 m_here res0.
      m_step (sk si t2 0) x6 m_here ei_inv. m_step (sk si t2 0) x7 m_here res0.
      m_return (fR 2).
      apply RelaxedModuleSemantics.tagged_module_execution_refl.
    - reflexivity.
  Qed.

  Lemma mpr_complete si t1 t2 : PrefixView.complete (mpr_trace si t1 t2).
  Proof. complete8. Qed.

  Lemma mpr_shaped si t1 t2 : SX.mp_shaped (mpr_trace si t1 t2).
  Proof.
    exists t1, t2, 2, 3, 0, 1, 3, 5, 0, 1. split; [nodup_keys |]. split.
    - intros e He. cbn in He. repeat (destruct He as [<- | He]; [in_tac |]). destruct He.
    - repeat split; first [lia | inv_here].
  Qed.

  Theorem mpr_summary si tw t1 t2 :
    (forall o o', slx o o' -> si o o') -> t1 <> t2 -> tw 1 = t1 -> tw 2 = t1 ->
    RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := E_L) δS) (M2w si tw) (regs0, []) (mpr_trace si t1 t2) /\
    PrefixView.complete (mpr_trace si t1 t2) /\
    RelaxedTraceLin.rel_lin (@PrefixView.sel (F2 si)) (mpr_trace si t1 t2) si
      (RelaxedHoareSpec.seq_legal (F := F2 si) δF A0) /\
    (forall indep, (forall o o', indep o o' -> slsi o o') ->
       ~ RelaxedTraceLin.rel_lin (@PrefixView.sel (F2 si)) (mpr_trace si t1 t2) indep
           (RelaxedHoareSpec.seq_legal (F := F2 si) δF A0)).
  Proof.
    intros Hsi Ht H1 H2. pose proof (mpr_exec si tw t1 t2 Ht H1 H2) as Hm.
    split; [exact Hm |]. split; [apply mpr_complete |]. split.
    - exact (RelaxedHoareSLLRARead.sllra_rel_lin si tw _ Hsi Hm (mpr_complete si t1 t2)).
    - intros indep Hsub. exact (SX.mp2_not_rel_lin si indep _ Hsub (mpr_shaped si t1 t2)).
  Qed.

  (** ** Negatives for a single writer thread *)

  (** If one thread writes both instances, no RLHL proof exists at any
      [si ⊆ slsi]: the writer-side MP trace is a complete module trace,
      soundness would make it relaxed-linearizable at [si], and no
      relation inside [slsi] admits it. *)
  Theorem sllra_no_rlhl2v_slsi_one_writer si tw :
    (forall o o', si o o' -> slsi o o') -> tw 1 = tw 2 ->
    forall (I : Assn (EIhlv (E := E_L) δS) (RelaxedHoareSpec.EI (F := F2 si) δF))
           (R G : CallKey (F2 si) -> PRel (EIhlv (E := E_L) δS) (RelaxedHoareSpec.EI (F := F2 si) δF)),
      ~ RLHL2Hyps (VE := EIhlv (E := E_L) δS) (VF := RelaxedHoareSpec.EI (F := F2 si) δF)
          I R G (M2w si tw) ((((regs0, []), []), [])) (A0, []).
  Proof.
    intros Hsub Htw I R G HH.
    pose proof (Pos.succ_discr (tw 1)) as Hne.
    pose proof (mpx_exec si tw (tw 1) (Pos.succ (tw 1)) Hne eq_refl (eq_sym Htw)) as Hm.
    exact (SX.mp2_not_rel_lin si si _ Hsub (mpx_shaped si (tw 1) (Pos.succ (tw 1)))
             (rlhl_eihlv_rel_lin (E := E_L) (F := F2 si) δS δF A0 I R G (M2w si tw) (regs0, []) HH _ Hm
                (mpx_complete si (tw 1) (Pos.succ (tw 1))))).
  Qed.

  (** Together with [RelaxedHoareSLLRARead.sllra_no_rlhl2v_slRA]: for every
      writer map [tw], no RLHL proof exists at any [si ⊆ slRA]. *)
  Corollary sllra_no_rlhl2v_slRA_any si tw :
    (forall o o', si o o' -> slRA o o') ->
    forall (I : Assn (EIhlv (E := E_L) δS) (RelaxedHoareSpec.EI (F := F2 si) δF))
           (R G : CallKey (F2 si) -> PRel (EIhlv (E := E_L) δS) (RelaxedHoareSpec.EI (F := F2 si) δF)),
      ~ RLHL2Hyps (VE := EIhlv (E := E_L) δS) (VF := RelaxedHoareSpec.EI (F := F2 si) δF)
          I R G (M2w si tw) ((((regs0, []), []), [])) (A0, []).
  Proof.
    intros Hsub I R G. destruct (Pos.eq_dec (tw 1) (tw 2)) as [E | Hne].
    - apply (sllra_no_rlhl2v_slsi_one_writer si tw); [| exact E].
      intros o o' H. apply RelaxedHoareSL2Prog.RelaxedHoareSL2Prog.slRA_slsi. exact (Hsub o o' H).
    - exact (RelaxedHoareSLLRARead.sllra_no_rlhl2v_slRA si tw Hsub Hne I R G).
  Qed.

  (** ** MP is excluded when the client imposes the order by waiting

      The traces above need overlapping calls in one thread: the writer
      issues its second write before its first returns ([mpx]), or the
      reader issues its second read before its first returns ([mpr]).  A
      client that waits orders the calls by real time instead.  The writer
      waits for its first write.  The reader's second read depends on the
      first (for example, it is guarded by a test on the first result, and
      the object's dependency policy makes reads control-ordered).  Then
      clause (1) of [rhb], response before invocation, orders [W1 → W2] and
      [R2 → R1] whatever the semi-independence relation is, and MP is
      excluded.  This order comes from the program, not from [slx]; the
      object's relation only governs overlapping calls. *)

  Local Abbreviation selF si := (@PrefixView.sel (F2 si)).

  (** An MP trace in which [W1] returns before [W2] is invoked and [R2]
      returns before [R1] is invoked. *)
  Definition mp_rt_shaped {si : FOp -> FOp -> Prop} (s : list (ThreadEvent (F2 si))) : Prop :=
    exists tw tr hw1 hw2 hr2 hr1 i1 k1 i2 j2 k2 j1,
      NoDup (map (@RelaxedTraceLin.op_key (F2 si)) (SX.mp_ops si tw tr hw1 hw2 hr2 hr1)) /\
      (forall e, In e s -> In e (SX.evs_of (SX.mp_ops si tw tr hw1 hw2 hr2 hr1))) /\
      RelaxedTraceLin.inv_at (selF si) s i1 (tw, hw1) (fW 1 1 1) /\
      RelaxedTraceLin.res_at (selF si) s k1 (tw, hw1) (fW 1 1 1) tt /\
      RelaxedTraceLin.inv_at (selF si) s i2 (tw, hw2) (fW 2 1 1) /\ k1 < i2 /\
      RelaxedTraceLin.inv_at (selF si) s j2 (tr, hr2) (fR 2) /\
      RelaxedTraceLin.res_at (selF si) s k2 (tr, hr2) (fR 2) (1, 1) /\
      RelaxedTraceLin.inv_at (selF si) s j1 (tr, hr1) (fR 1) /\ k2 < j1.

  (** Such a trace is relaxed-linearizable under NO relation: real time
      gives [W1 < W2] and [R2 < R1] in every witness; legality gives
      [W2 < R2] ([R2] returns the new pair of instance 2) and [R1 < W1]
      ([R1] returns the initial pair of instance 1): a cycle. *)
  Theorem mp_rt_not_rel_lin si indep (s : list (ThreadEvent (F2 si))) :
    mp_rt_shaped s ->
    ~ RelaxedTraceLin.rel_lin (selF si) s indep (RelaxedHoareSpec.seq_legal (F := F2 si) δF A0).
  Proof.
    intros (tw & tr & hw1 & hw2 & hr2 & hr1 & i1 & k1 & i2 & j2 & k2 & j1 &
            Hk & Hs & I1 & K1 & I2 & H12 & J2 & K2 & J1 & H21)
           (W & (A' & Hrun) & HndW & Hocc & Hall & Hord).
    set (oa := @RelaxedTraceLin.Build_Op (F2 si) (tw, hw1) (fW 1 1 1) tt) in *.
    set (ob := @RelaxedTraceLin.Build_Op (F2 si) (tw, hw2) (fW 2 1 1) tt) in *.
    set (oc := @RelaxedTraceLin.Build_Op (F2 si) (tr, hr2) (fR 2) (1, 1)) in *.
    set (od := @RelaxedTraceLin.Build_Op (F2 si) (tr, hr1) (fR 1) (0, 0)) in *.
    assert (HW : forall o, In o W -> In o [oa; ob; oc; od])
      by (intros o Ho; exact (SX.occurs_in_ops s _ o Hs (Hocc o Ho))).
    assert (Hin : forall x i, In x [oa; ob; oc; od] ->
                    RelaxedTraceLin.inv_at (selF si) s i (RelaxedTraceLin.op_key x) (RelaxedTraceLin.op_op x) -> In x W).
    { intros x i Hx Hi. destruct (Hall _ _ _ Hi) as (o & Ho & Hko).
      assert (o = x) as <- by exact (SX.nodup_map_eq _ _ o x Hk (HW o Ho) Hx Hko). exact Ho. }
    assert (Ha : In oa W) by (apply (Hin oa i1); [cbn; tauto | exact I1]).
    assert (Hb : In ob W) by (apply (Hin ob i2); [cbn; tauto | exact I2]).
    assert (Hc : In oc W) by (apply (Hin oc j2); [cbn; tauto | exact J2]).
    assert (Hd : In od W) by (apply (Hin od j1); [cbn; tauto | exact J1]).
    assert (Hab : RelaxedTraceLin.before W oa ob).
    { apply Hord; [exact Ha | exact Hb |]. left. exists k1, i2. auto. }
    assert (Hcd : RelaxedTraceLin.before W oc od).
    { apply Hord; [exact Hc | exact Hd |]. left. exists k2, j1. auto. }
    pose proof (NoDup_map_inv _ _ HndW) as Hnd.
    destruct (In_nth_error _ _ Ha) as (ia & Hia). destruct (In_nth_error _ _ Hb) as (ib & Hib).
    destruct (In_nth_error _ _ Hc) as (ic & Hic). destruct (In_nth_error _ _ Hd) as (id' & Hid).
    pose proof (SX.before_idx W _ _ _ _ Hnd Hab Hia Hib). pose proof (SX.before_idx W _ _ _ _ Hnd Hcd Hic Hid).
    assert (ib < ic).
    { apply (SX.leg_write_before A0 W A' ic ib _ _ 2 Hnd Hrun Hic Hib eq_refl ltac:(cbn; discriminate)).
      intros o ux uy Ho Hop. destruct (HW o Ho) as [<- | [<- | [<- | [<- | []]]]]; cbn in Hop;
        first [reflexivity | discriminate Hop]. }
    assert (id' < ia).
    { apply (SX.leg_read_before A0 W A' id' ia _ _ 1 1 1 Hrun Hid Hia eq_refl eq_refl).
      intros o ux uy Ho Hop. destruct (HW o Ho) as [<- | [<- | [<- | [<- | []]]]]; cbn in Hop;
        try discriminate Hop; injection Hop as <- <-; cbn; discriminate. }
    lia.
  Qed.

  (** Hence no complete trace of the module has this shape, at every
      [si ⊇ slx] (through the main theorem). *)
  Corollary sllra_no_waiting_mp si tw s :
    (forall o o', slx o o' -> si o o') ->
    RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := E_L) δS) (M2w si tw) (regs0, []) s ->
    PrefixView.complete s -> ~ mp_rt_shaped s.
  Proof.
    intros Hsi Hm Hc Hmp.
    exact (mp_rt_not_rel_lin si si s Hmp (RelaxedHoareSLLRARead.sllra_rel_lin si tw s Hsi Hm Hc)).
  Qed.

  (** Non-vacuity: the sequential MP trace of SL2 has this shape, so it is
      not a complete trace of the module. *)
  Lemma mp2_trace_rt_shaped si tw tr : mp_rt_shaped (SX.mp2_trace si tw tr).
  Proof.
    exists tw, tr, 0, 1, 2, 3, 0, 1, 2, 4, 5, 6. split; [nodup_keys |]. split.
    - intros e He. cbn in He. repeat (destruct He as [<- | He]; [in_tac |]). destruct He.
    - repeat split; first [lia | inv_here].
  Qed.

  (** For every writer map [tw] and every writer thread [w] and reader
      thread [r]. *)
  Corollary sllra_mp2_not_trace si tw w r :
    (forall o o', slx o o' -> si o o') ->
    ~ RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := E_L) δS) (M2w si tw) (regs0, []) (SX.mp2_trace si w r).
  Proof.
    intros Hsi Hm.
    exact (sllra_no_waiting_mp si tw _ Hsi Hm (SX.mp2_trace_complete si w r) (mp2_trace_rt_shaped si w r)).
  Qed.

End RelaxedHoareSLLRAMP.
