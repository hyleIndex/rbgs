(** * RelaxedHoareSLLRAOOTA: load buffering is allowed and out-of-thin-air
      is excluded at the SeqLock interface

    The LB/OOTA contrast of Fig. [fig:decompose-po-variants] of the
    paper, one level up:
    memory locations become SeqLock instances, and reads and writes
    become the SeqLock calls [fR] and [fW].

    ** Main results
    - Trace level.  [oota_shaped s]: the events of [s] are those of
      [R1 = (t1, fR 1) -> (1,1)], [W2 = (t1, fW 2 1 1)],
      [R2 = (t2, fR 2) -> (1,1)] and [W1 = (t2, fW 1 1 1)], with distinct
      keys; [R1] responds before [W2] is invoked, and [R2] responds
      before [W1] is invoked.
      - [oota_not_rel_lin]: such a trace is relaxed-linearizable under NO
        relation.  Real time gives [R1 < W2] and [R2 < W1]; legality
        gives [W1 < R1] and [W2 < R2]; this is a cycle.
      - [sllra_no_oota]: no complete trace of [M2w si tw] over [EI δS] is
        OOTA-shaped, for every [si ⊇ slx] and every [tw].
        [sllra_oota_not_trace]: so the sequential OOTA trace
        [oota_trace] is not a module trace.
      - Contrast [lb_not_oota]: the LB trace
        [RelaxedHoareSL2Exec.lb2_trace] is a complete module trace, is
        relaxed-linearizable at [si], and is not OOTA-shaped (a write is
        invoked before its thread's read responds).
    - Client level.  Clients of the SeqLock interface [F2 slx] with one
      method [cl i j]: read instance [j], write (1,1) into instance [i],
      return the pair read.  They are [run] machines.
      - [lb_client]: [r <- fR j; fW i 1 1; return r].  The write has no
        tag ([lb_write_untagged]).
      - [oota_client]: [r <- fR j; if r = (1,1) then fW i 1 1; return r].
        The write is tagged with the read ([oota_write_tagged]): the
        control dependency of a control-ordered operation.  Every run has
        one of two shapes ([oota_trace_shape]); in a run that writes, the
        tag of the write invocation is exactly the read's handle.
      - [lb_client_lb] (over the specification [EI δF] from [A0]) and
        [lb_client_lb_lra] (over the SeqLock module over LRA memory, by
        semantic layering through [RelaxedHoareLayer.ModLTS]): a complete
        execution in which [cl 1 2] (thread [t2]) and [cl 2 1] (thread
        [t1]) both return (1,1).  Thread [t2]'s untagged write overtakes
        its own read; thread [t1] runs in program order.  At the LRA
        level the SeqLock trace used ([lb_under_lra]) is sequential: the
        overlap comes from the interface's semi-independence relation
        [slx], not from relaxed behavior inside the LRA memory.
      - Non-vacuity of the negatives: [oota_client_nonvac_ei],
        [oota_client_nonvac_lra]
        (complete executions of [oota_client] over [EI δF] and over the LRA
        module, every [tw], in which both calls return (0,0) and nothing is
        written), and [oota_prod11] (the (1,1) branch, with its write, has
        a run).  So the exclusion comes from scheduling, not from an empty
        client or an empty branch.
      - [oota_client_no_11], [oota_client_no_11_lra]: in no execution of
        [oota_client], over [EI δF] or over the LRA module (every [tw]),
        does a call return (1,1).  [oota_client_no_oota],
        [oota_client_no_oota_lra]: in particular, the OOTA outcome is
        excluded.  The generic result is [oota_client_never_11], for
        every underlay with [NoThinAir] (along a path without write
        invocations, no read returns (1,1)).
      - Control experiment: [cond_client] has the branch of
        [oota_client] but no tag.  [cond_client_oota],
        [cond_client_oota_lra]: it produces the OOTA outcome.  So the
        tag, not the branch, excludes OOTA.
    - MP is allowed as well: [RelaxedHoareSLLRAMP.mpx_exec], [mpr_exec].

    ** The argument for [oota_client]
    The invariant [CInv] of a module execution states three facts.  No
    write has been emitted.  Every queued write invocation has, queued
    before it on its thread, a read response (1,1) whose handle is in its
    tag.  Every active call that committed to (1,1) has such a response
    queued.  The scheduler cannot emit such a write: the
    frontier constraint (F3) of [select_frontier_tagged] (a response
    precedes every invocation tagged with it) blocks it.  This is the
    constraint behind [RelaxedModuleSemantics.module_dependency_soundness]
    (Lemma [lem:wsc-dep] of the TR); the proof applies the constraint
    directly.  The scheduler cannot emit the response (1,1)
    either, by [NoThinAir].  So no write is ever emitted, and no call
    returns (1,1).  This argument is about the first write, not the
    four-operation cycle of [oota_not_rel_lin], and it covers any number
    of calls, threads and instances.  [NoThinAir] holds for [EI δF]
    ([ei_no_thin_air]).  It holds for the LRA module ([lra_no_thin_air])
    through [RelaxedHoareSLLRARead.sllra_complin] and an invariant of the
    copy-cat over [EI δF] ([cc_no_thin_air]).

    ** Scope
    - The tags of [lb_client] and [oota_client] are those of the paper's
      dependency policy (writes are control-ordered, reads are not;
      [lb_write_untagged], [oota_write_tagged]); [cond_client] is
      [oota_client] with the write's tag removed ([cond_write_untagged]).
    - The client interface [FC] has the empty relation.
    - The client-level exclusion is proved directly on client
      executions, independently of the trace-level [oota_shaped]
      results.
    - The trace-level results fix instances 1 and 2 and the value (1,1);
      the client-level exclusion holds for all [i] and [j].

    ** K / S / P / R
    - K: [Print Assumptions], Rocq 9.2.0, 2026-11-10: 55 of 61 results
      are closed under the global context, among them the non-vacuity
      results [oota_client_nonvac_ei], [oota_client_nonvac_lra],
      [oota_prod11], and [oota_not_rel_lin],
      [lb2_not_oota_shaped], [lb_client_lb], [lb_client_lb_lra],
      [oota_trace_shape], [oota_client_no_oota] and
      [cond_client_oota_lra].  [sllra_no_oota], [sllra_oota_not_trace]
      and [lb_not_oota] use [classic] and [eq_rect_eq] (through
      [RelaxedHoareSLLRARead.sllra_rel_lin]).  [lra_no_thin_air],
      [oota_client_no_11_lra] and [oota_client_no_oota_lra] use
      [classic] (through [RelaxedHoareSLLRARead.sllra_complin]).
    - S: as above.
    - P: Fig. [fig:decompose-po-variants] and Fig. [fig:po-inv-ret] of
      the paper, in §[sec:intro] (in the guarded variant each write's
      invocation follows its read's response, which rules out OOTA);
      Lemma [lem:wsc-dep] of the TR; the memory policy
      [ctrlops_Mem = {wrt}] (§[app:impl-sources] of the TR);
      §[app:rlhl-lra-litmus] of the TR, the paragraph on
      out-of-thin-air, which cites [lb_client_lb], [cond_client_oota],
      [oota_client_no_11], [oota_client_no_oota] and [oota_not_rel_lin]
      of this file.
    - R: the composed SeqLocks admit LB, and a client with the
      dependency excludes OOTA. *)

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
Require Import examples.Relaxed.RelaxedHoareSLLRAProg.
Require Import examples.Relaxed.RelaxedHoareSLLRAExec.
Require Import examples.Relaxed.RelaxedHoareSLLRARead.

Import ListNotations.

Module RelaxedHoareSLLRAOOTA.
  Import LinCCALBase.
  Import RelaxedSig.
  Import RelaxedLTSSpec.
  Import RelaxedLang.
  Import RelaxedSemantics.
  Import RelaxedHoareRun.
  Import RelaxedHoareSLLRAProg.

  Module SX := RelaxedHoareSL2Exec.RelaxedHoareSL2Exec.
  Module MS := RelaxedModuleSemantics.

  Local Abbreviation FSig := RelaxedHoareSL2Prog.RelaxedHoareSL2Prog.FSig.
  Local Abbreviation selF si := (@PrefixView.sel (F2 si)).

  (** ** Part 1. The trace level *)

  (** The four operations of the OOTA shape: [t1] reads (1,1) from
      instance 1 and writes (1,1) into instance 2; [t2] reads (1,1) from
      instance 2 and writes (1,1) into instance 1. *)
  Definition oota_ops (si : FOp -> FOp -> Prop) (t1 t2 : tid) (hr1 hw2 hr2 hw1 : nat) :
      list (RelaxedTraceLin.Op (F2 si)) :=
    [@RelaxedTraceLin.Build_Op (F2 si) (t1, hr1) (fR 1) (1, 1); @RelaxedTraceLin.Build_Op (F2 si) (t1, hw2) (fW 2 1 1) tt;
     @RelaxedTraceLin.Build_Op (F2 si) (t2, hr2) (fR 2) (1, 1); @RelaxedTraceLin.Build_Op (F2 si) (t2, hw1) (fW 1 1 1) tt].

  (** [oota_shaped s]: the events of [s] are those of the four OOTA
      operations, with distinct keys; [R1] responds before [W2] is
      invoked and [R2] responds before [W1] is invoked.  This is the
      order that a client imposes when each write depends on its
      thread's read: the read's response precedes the dependent write's
      invocation. *)
  Definition oota_shaped {si : FOp -> FOp -> Prop} (s : list (ThreadEvent (F2 si))) : Prop :=
    exists t1 t2 hr1 hw2 hr2 hw1 jr1 kr1 iw2 jr2 kr2 iw1,
      NoDup (map (@RelaxedTraceLin.op_key (F2 si)) (oota_ops si t1 t2 hr1 hw2 hr2 hw1)) /\
      (forall e, In e s -> In e (SX.evs_of (oota_ops si t1 t2 hr1 hw2 hr2 hw1))) /\
      RelaxedTraceLin.inv_at (selF si) s jr1 (t1, hr1) (fR 1) /\
      RelaxedTraceLin.res_at (selF si) s kr1 (t1, hr1) (fR 1) (1, 1) /\
      RelaxedTraceLin.inv_at (selF si) s iw2 (t1, hw2) (fW 2 1 1) /\ kr1 < iw2 /\
      RelaxedTraceLin.inv_at (selF si) s jr2 (t2, hr2) (fR 2) /\
      RelaxedTraceLin.res_at (selF si) s kr2 (t2, hr2) (fR 2) (1, 1) /\
      RelaxedTraceLin.inv_at (selF si) s iw1 (t2, hw1) (fW 1 1 1) /\ kr2 < iw1.

  (** Such a trace is relaxed-linearizable under NO relation.  Real time
      (clause (1) of [rhb]) gives [R1 < W2] and [R2 < W1] in every
      witness.  Legality gives [W1 < R1] ([W1] is the only write of
      instance 1, and [R1] returns a pair other than [A0 1]) and
      [W2 < R2].  This is a cycle. *)
  Theorem oota_not_rel_lin si indep (s : list (ThreadEvent (F2 si))) :
    oota_shaped s ->
    ~ RelaxedTraceLin.rel_lin (selF si) s indep (RelaxedHoareSpec.seq_legal (F := F2 si) δF A0).
  Proof.
    intros (t1 & t2 & hr1 & hw2 & hr2 & hw1 & jr1 & kr1 & iw2 & jr2 & kr2 & iw1 &
            Hk & Hs & J1 & K1 & I2 & H12 & J2 & K2 & I1 & H21)
           (W & (A' & Hrun) & HndW & Hocc & Hall & Hord).
    set (oa := @RelaxedTraceLin.Build_Op (F2 si) (t1, hr1) (fR 1) (1, 1)) in *.
    set (ob := @RelaxedTraceLin.Build_Op (F2 si) (t1, hw2) (fW 2 1 1) tt) in *.
    set (oc := @RelaxedTraceLin.Build_Op (F2 si) (t2, hr2) (fR 2) (1, 1)) in *.
    set (od := @RelaxedTraceLin.Build_Op (F2 si) (t2, hw1) (fW 1 1 1) tt) in *.
    assert (HW : forall o, In o W -> In o [oa; ob; oc; od])
      by (intros o Ho; exact (SX.occurs_in_ops s _ o Hs (Hocc o Ho))).
    assert (Hin : forall x i, In x [oa; ob; oc; od] ->
                    RelaxedTraceLin.inv_at (selF si) s i (RelaxedTraceLin.op_key x) (RelaxedTraceLin.op_op x) -> In x W).
    { intros x i Hx Hi. destruct (Hall _ _ _ Hi) as (o & Ho & Hko).
      assert (o = x) as <- by exact (SX.nodup_map_eq _ _ o x Hk (HW o Ho) Hx Hko). exact Ho. }
    assert (Ha : In oa W) by (apply (Hin oa jr1); [cbn; tauto | exact J1]).
    assert (Hb : In ob W) by (apply (Hin ob iw2); [cbn; tauto | exact I2]).
    assert (Hc : In oc W) by (apply (Hin oc jr2); [cbn; tauto | exact J2]).
    assert (Hd : In od W) by (apply (Hin od iw1); [cbn; tauto | exact I1]).
    assert (Hab : RelaxedTraceLin.before W oa ob).
    { apply Hord; [exact Ha | exact Hb |]. left. exists kr1, iw2. auto. }
    assert (Hcd : RelaxedTraceLin.before W oc od).
    { apply Hord; [exact Hc | exact Hd |]. left. exists kr2, iw1. auto. }
    pose proof (NoDup_map_inv _ _ HndW) as Hnd.
    destruct (In_nth_error _ _ Ha) as (ia & Hia). destruct (In_nth_error _ _ Hb) as (ib & Hib).
    destruct (In_nth_error _ _ Hc) as (ic & Hic). destruct (In_nth_error _ _ Hd) as (id' & Hid).
    pose proof (SX.before_idx W _ _ _ _ Hnd Hab Hia Hib). pose proof (SX.before_idx W _ _ _ _ Hnd Hcd Hic Hid).
    assert (id' < ia).
    { apply (SX.leg_write_before A0 W A' ia id' oa od 1 Hnd Hrun Hia Hid eq_refl ltac:(cbn; discriminate)).
      intros o ux uy Ho Hop. destruct (HW o Ho) as [<- | [<- | [<- | [<- | []]]]]; cbn in Hop;
        first [reflexivity | discriminate Hop]. }
    assert (ib < ic).
    { apply (SX.leg_write_before A0 W A' ic ib oc ob 2 Hnd Hrun Hic Hib eq_refl ltac:(cbn; discriminate)).
      intros o ux uy Ho Hop. destruct (HW o Ho) as [<- | [<- | [<- | [<- | []]]]]; cbn in Hop;
        first [reflexivity | discriminate Hop]. }
    lia.
  Qed.

  (** Hence no complete trace of the SeqLock module over LRA memory has
      this shape, at every [si ⊇ slx] (through the main theorem). *)
  Corollary sllra_no_oota si tw s :
    (forall o o', slx o o' -> si o o') ->
    RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := E_L) δS) (M2w si tw) (regs0, []) s ->
    PrefixView.complete s -> ~ oota_shaped s.
  Proof.
    intros Hsi Hm Hc Ho.
    exact (oota_not_rel_lin si si s Ho (RelaxedHoareSLLRARead.sllra_rel_lin si tw s Hsi Hm Hc)).
  Qed.

  (** *** Non-vacuity: the sequential OOTA trace *)

  Local Ltac in_tac := cbn; solve [repeat (first [left; reflexivity | right])].
  Local Ltac nodup_keys := cbn; repeat constructor; cbn; let H := fresh in intros H;
    repeat (destruct H as [H | H]; [discriminate H |]); exact H.
  Local Ltac inv_here := eexists; split; reflexivity.
  Local Ltac find_res :=
    first [ solve [exists 0; eexists; inv_here] | solve [exists 1; eexists; inv_here]
          | solve [exists 2; eexists; inv_here] | solve [exists 3; eexists; inv_here]
          | solve [exists 4; eexists; inv_here] | solve [exists 5; eexists; inv_here]
          | solve [exists 6; eexists; inv_here] | solve [exists 7; eexists; inv_here] ].
  Local Tactic Notation "complete_n" int_or_var(n) :=
    let i := fresh "i" in let kt := fresh "kt" in let kh := fresh "kh" in let op := fresh "op" in
    let x := fresh "x" in let Hn := fresh "Hn" in let Hs := fresh "Hs" in
    intros i [kt kh] op (x & Hn & Hs);
    do n (destruct i as [| i];
            [ cbn in Hn; injection Hn as <-; unfold PrefixView.sel in Hs;
              first [ discriminate Hs | injection Hs as <- <- <-; find_res ]
            | ]);
    destruct i; cbn in Hn; discriminate Hn.

  (** The OOTA outcome as a sequential trace: [t1] reads (1,1) from
      instance 1 and then writes instance 2; [t2] reads (1,1) from
      instance 2 and then writes instance 1. *)
  Definition oota_trace (si : FOp -> FOp -> Prop) (t1 t2 : tid) : list (ThreadEvent (F2 si)) :=
    [Build_ThreadEvent t1 (@InvEv (F2 si) 0 (fR 1)); Build_ThreadEvent t1 (@ResEv (F2 si) 0 (fR 1) (1, 1));
     Build_ThreadEvent t1 (@InvEv (F2 si) 1 (fW 2 1 1)); Build_ThreadEvent t1 (@ResEv (F2 si) 1 (fW 2 1 1) tt);
     Build_ThreadEvent t2 (@InvEv (F2 si) 2 (fR 2)); Build_ThreadEvent t2 (@ResEv (F2 si) 2 (fR 2) (1, 1));
     Build_ThreadEvent t2 (@InvEv (F2 si) 3 (fW 1 1 1)); Build_ThreadEvent t2 (@ResEv (F2 si) 3 (fW 1 1 1) tt)].

  Lemma oota_trace_shaped si t1 t2 : oota_shaped (oota_trace si t1 t2).
  Proof.
    exists t1, t2, 0, 1, 2, 3, 0, 1, 2, 4, 5, 6. split; [nodup_keys |]. split.
    - intros e He. cbn in He. repeat (destruct He as [<- | He]; [in_tac |]). destruct He.
    - repeat split; first [lia | inv_here].
  Qed.

  Lemma oota_trace_complete si t1 t2 : PrefixView.complete (oota_trace si t1 t2).
  Proof. complete_n 8. Qed.

  (** So the sequential OOTA trace is not a trace of the module, for any
      writer map and any threads. *)
  Corollary sllra_oota_not_trace si tw t1 t2 :
    (forall o o', slx o o' -> si o o') ->
    ~ RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := E_L) δS) (M2w si tw) (regs0, []) (oota_trace si t1 t2).
  Proof.
    intros Hsi Hm.
    exact (sllra_no_oota si tw _ Hsi Hm (oota_trace_complete si t1 t2) (oota_trace_shaped si t1 t2)).
  Qed.

  (** *** The contrast: LB is not OOTA-shaped *)

  (** In [RelaxedHoareSL2Exec.lb2_trace], [t2] invokes its write of
      instance 1 (position 1) before its read of instance 2 responds
      (position 7).  So the trace is not OOTA-shaped. *)
  Lemma lb2_not_oota_shaped si t1 t2 : ~ oota_shaped (SX.lb2_trace si t1 t2).
  Proof.
    intros (u1 & u2 & hr1 & hw2 & hr2 & hw1 & jr1 & kr1 & iw2 & jr2 & kr2 & iw1 &
            _ & _ & _ & _ & _ & _ & _ & K2 & I1 & H21).
    destruct (SX.lb2_inv_cases si t1 t2 _ _ _ I1) as [(_ & _ & Ho) | [(-> & _ & _) | [(_ & _ & Ho) | (_ & _ & Ho)]]];
      try discriminate Ho.
    assert (kr2 = 0) as -> by lia.
    destruct K2 as (x & Hx & Hs). cbn in Hx. injection Hx as <-. unfold PrefixView.sel in Hs. discriminate Hs.
  Qed.

  (** LB is a complete trace of the module, relaxed-linearizable at every
      [si ⊇ slx], and not OOTA-shaped. *)
  Theorem lb_not_oota si tw t1 t2 :
    (forall o o', slx o o' -> si o o') -> t1 <> t2 -> tw 1 = t2 -> tw 2 = t1 ->
    RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := E_L) δS) (M2w si tw) (regs0, []) (SX.lb2_trace si t1 t2) /\
    PrefixView.complete (SX.lb2_trace si t1 t2) /\
    RelaxedTraceLin.rel_lin (selF si) (SX.lb2_trace si t1 t2) si (RelaxedHoareSpec.seq_legal (F := F2 si) δF A0) /\
    ~ oota_shaped (SX.lb2_trace si t1 t2).
  Proof.
    intros Hsi Ht H1 H2. destruct (RelaxedHoareSLLRAExec.lbx_exec si tw t1 t2 Ht H1 H2) as [Hm Hc].
    split; [exact Hm |]. split; [exact Hc |]. split.
    - exact (RelaxedHoareSLLRARead.sllra_rel_lin si tw _ Hsi Hm Hc).
    - apply lb2_not_oota_shaped.
  Qed.

  (** ** Part 2. Clients of the SeqLock interface *)

  (** The client interface: one method [cl i j] per thread role; it
      returns the pair its read of instance [j] returned. *)
  Inductive COp : Type := cl (i j : nat).

  Definition car (o : COp) : Type := (nat * nat)%type.

  Definition CSig : Sig.t := {| Sig.op := COp; Sig.ar := car |}.

  Definition FC : RelaxedSig.t :=
    {| effect := CSig; handle := nat; semi_independent := fun _ _ => False; mode := fun _ => Local |}.

  Definition ck (t : tid) (h : nat) : CallKey FC := (t, h).

  Definition pair11 (r : nat * nat) : bool := Nat.eqb (fst r) 1 && Nat.eqb (snd r) 1.

  Lemma pair11_true r : pair11 r = true -> r = (1, 1).
  Proof.
    destruct r as [a b]. unfold pair11. cbn. rewrite andb_true_iff, !Nat.eqb_eq. intros [-> ->]. reflexivity.
  Qed.

  Lemma pair11_11 : pair11 (1, 1) = true.
  Proof. reflexivity. Qed.

  Arguments pair11 : simpl never.

  (** [lb_client]: [r <- fR j; fW i 1 1; return r].  The write carries
      no tag ([dix = []]). *)
  Inductive LSt : Type := L0 | L1 (r : nat * nat) | L2 (r : nat * nat).

  Definition lb_next (i j : nat) (st : LSt) : SStep FSig LSt (nat * nat) :=
    match st with
    | L0 => SCall (fR j) [] (fun r => L1 r)
    | L1 r => SCall (fW i 1 1) [] (fun _ => L2 r)
    | L2 r => SDone r
    end.

  (** [oota_client]: [r <- fR j; if r = (1,1) then fW i 1 1; return r].
      The write is tagged with the read ([dix = [0]]): the control
      dependency of a control-ordered operation. *)
  Inductive OSt : Type := O0 | O1 (r : nat * nat) | O2 (r : nat * nat).

  Definition oota_next (i j : nat) (st : OSt) : SStep FSig OSt (nat * nat) :=
    match st with
    | O0 => SCall (fR j) [] (fun r => if pair11 r then O1 r else O2 r)
    | O1 r => SCall (fW i 1 1) [0] (fun _ => O2 r)
    | O2 r => SDone r
    end.

  Definition lb_client : RelaxedModuleImpl (F2 slx) FC :=
    fun op _ => match op as o return Prog (F2 slx) (car o) with
                | cl i j => run (G := F2 slx) (lb_next i j) [] L0
                end.

  Definition oota_client : RelaxedModuleImpl (F2 slx) FC :=
    fun op _ => match op as o return Prog (F2 slx) (car o) with
                | cl i j => run (G := F2 slx) (oota_next i j) [] O0
                end.

  (** [cond_client], a control experiment: the branch of [oota_client]
      without the tag ([dix = []]).  It shows that the tag, not the
      branch, excludes OOTA. *)
  Definition cond_next (i j : nat) (st : OSt) : SStep FSig OSt (nat * nat) :=
    match st with
    | O0 => SCall (fR j) [] (fun r => if pair11 r then O1 r else O2 r)
    | O1 r => SCall (fW i 1 1) [] (fun _ => O2 r)
    | O2 r => SDone r
    end.

  Definition cond_client : RelaxedModuleImpl (F2 slx) FC :=
    fun op _ => match op as o return Prog (F2 slx) (car o) with
                | cl i j => run (G := F2 slx) (cond_next i j) [] O0
                end.

  (** The program text: the write of [lb_client] and of [cond_client] has
      no tag; the write of [oota_client] is tagged with call 0, its
      read. *)
  Lemma lb_write_untagged i j r : exists k, lb_next i j (L1 r) = SCall (fW i 1 1) [] k.
  Proof. eexists. reflexivity. Qed.

  Lemma cond_write_untagged i j r : exists k, cond_next i j (O1 r) = SCall (fW i 1 1) [] k.
  Proof. eexists. reflexivity. Qed.

  Lemma oota_write_tagged i j r : exists k, oota_next i j (O1 r) = SCall (fW i 1 1) [0] k.
  Proof. eexists. reflexivity. Qed.

  (** *** [lb_client] admits LB over the SeqLock specification *)

  (** [LBProd M]: [M (cl i j)] has a run whose read returns (1,1) on
      underlay handle [h] and whose write follows on handle [h + 1]; no
      event carries a tag. *)
  Definition LBProd (M : RelaxedModuleImpl (F2 slx) FC) : Prop :=
    forall t i j h,
      exists tr, program_produces_tagged t (M (cl i j) t) tr (1, 1) /\
        map untag tr = [Build_ThreadEvent t (@InvEv (F2 slx) h (fR j));
                        Build_ThreadEvent t (@ResEv (F2 slx) h (fR j) (1, 1));
                        Build_ThreadEvent t (@InvEv (F2 slx) (h + 1) (fW i 1 1));
                        Build_ThreadEvent t (@ResEv (F2 slx) (h + 1) (fW i 1 1) tt)] /\
        Forall (fun m : TaggedEvent (F2 slx) => forall q, ~ tev_deps m q) tr.

  Lemma lb_prod : LBProd lb_client.
  Proof.
    intros t i j h. eexists. split; [eexists; split |].
    - unfold initial_program. cbn [lb_client].
      ex_step h (1, 1). ex_step (h + 1) tt. ex_done.
    - constructor. repeat constructor.
    - split; [reflexivity | deps_none].
  Qed.

  Lemma cond_prod : LBProd cond_client.
  Proof.
    intros t i j h. eexists. split; [eexists; split |].
    - unfold initial_program. cbn [cond_client].
      ex_step h (1, 1). rewrite pair11_11. ex_step (h + 1) tt. ex_done.
    - constructor. repeat constructor.
    - split; [reflexivity | deps_none].
  Qed.

  Local Ltac fresh_call := cbn; let H := fresh in intros H; repeat (destruct H as [H | H]; [discriminate H |]); exact H.

  Local Ltac fresh_used Hk Hu :=
    cbn [map app] in Hu; untag_rw_in Hu; cbn in Hk, Hu;
    repeat (destruct Hk as [<- | Hk]; [repeat (destruct Hu as [Hu | Hu]; [discriminate Hu |]); exact Hu |]); exact Hk.

  Local Ltac res0 := ei_res (@nil (RelaxedTraceLin.Op (F2 slx))).

  (** Two invocations on different instances are [slx]-related. *)
  Local Ltac slx_ok :=
    let Hn := fresh "Hn" in let He := fresh "He" in
    intros Hn; apply Hn; intros He; cbn in He; discriminate He.

  Local Ltac cross_c :=
    first
      [ left; cbn [MS.ts_event]; untag_rw; cbn; first [discriminate | assumption | congruence]
      | right; split; [cbn [MS.ts_event]; untag_rw; reflexivity |];
        unfold MS.must_precede; cbn [MS.ts_event]; untag_rw; cbn;
        first
          [ solve [discriminate]
          | solve [let H := fresh in intros H; exact H]
          | solve [slx_ok]
          | solve [match goal with Hd : forall q, ~ tev_deps ?m q |- ~ tev_deps ?m _ => apply Hd end] ] ].

  Local Ltac c_next := apply MS.tagged_select_next; [cross_c |].

  (** The client-level LB outcome: [t2] calls [cl 1 2] (read instance 2,
      write instance 1) and [t1] calls [cl 2 1]; both calls return
      (1,1), the results of their reads. *)
  Definition lbc_trace (t1 t2 : tid) : list (ThreadEvent FC) :=
    [Build_ThreadEvent t2 (@InvEv FC 0 (cl 1 2)); Build_ThreadEvent t1 (@InvEv FC 1 (cl 2 1));
     Build_ThreadEvent t1 (@ResEv FC 1 (cl 2 1) (1, 1)); Build_ThreadEvent t2 (@ResEv FC 0 (cl 1 2) (1, 1))].

  (** The underlay trace of the client-level LB execution, in emission
      order: [t2]'s write of instance 1, [t1]'s read of instance 1 and
      write of instance 2, and [t2]'s read of instance 2.  Seen by the
      SeqLock, this is a sequential trace. *)
  Definition lb_under (t1 t2 : tid) : list (ThreadEvent (F2 slx)) :=
    [Build_ThreadEvent t2 (@InvEv (F2 slx) 1 (fW 1 1 1)); Build_ThreadEvent t2 (@ResEv (F2 slx) 1 (fW 1 1 1) tt);
     Build_ThreadEvent t1 (@InvEv (F2 slx) 2 (fR 1)); Build_ThreadEvent t1 (@ResEv (F2 slx) 2 (fR 1) (1, 1));
     Build_ThreadEvent t1 (@InvEv (F2 slx) 3 (fW 2 1 1)); Build_ThreadEvent t1 (@ResEv (F2 slx) 3 (fW 2 1 1) tt);
     Build_ThreadEvent t2 (@InvEv (F2 slx) 0 (fR 2)); Build_ThreadEvent t2 (@ResEv (F2 slx) 0 (fR 2) (1, 1))].

  Lemma path_cons_inv {F : RelaxedSig.t} (V : LTS F) v e es v' :
    RelaxedGSim.vf_path V v (e :: es) v' -> exists v1, Step V e v v1 /\ RelaxedGSim.vf_path V v1 es v'.
  Proof. intros Hp. inversion Hp; subst. eauto. Qed.

  Local Ltac lts_ok S := cbn; untag_rw; exact S.

  (** The schedule, for every client with [LBProd] and every underlay [V]
      that has the path [lb_under]: [t2]'s untagged write of instance 1
      overtakes its older read of instance 2 (the pair is in [slx], and
      the write does not depend on the read's response); [t1] then reads
      (1,1) from instance 1 and writes instance 2; [t2]'s read runs last
      and reads (1,1).  Underlay handles: [t2] 0, 1; [t1] 2, 3. *)
  Theorem lbprod_lb_gen (M : RelaxedModuleImpl (F2 slx) FC) (V : LTS (F2 slx)) (v0 v' : State V) t1 t2 :
    LBProd M -> t1 <> t2 -> RelaxedGSim.vf_path V v0 (lb_under t1 t2) v' ->
    RelaxedHoareCompLin.MTraces V M v0 (lbc_trace t1 t2).
  Proof.
    intros HM Ht12 Hp. unfold lb_under in Hp.
    apply path_cons_inv in Hp as (v1 & S1 & Hp). apply path_cons_inv in Hp as (v2 & S2 & Hp).
    apply path_cons_inv in Hp as (v3 & S3 & Hp). apply path_cons_inv in Hp as (v4 & S4 & Hp).
    apply path_cons_inv in Hp as (v5 & S5 & Hp). apply path_cons_inv in Hp as (v6 & S6 & Hp).
    apply path_cons_inv in Hp as (v7 & S7 & Hp). apply path_cons_inv in Hp as (v8 & S8 & _).
    destruct (HM t2 1 2 0) as (tr2 & Hp2 & Hm2 & Hd2).
    destruct (HM t1 2 1 2) as (tr1 & Hp1 & Hm1 & Hd1).
    destruct tr2 as [|x0 [|x1 [|x2 [|x3 [|x4 tr2]]]]]; try discriminate Hm2.
    pose proof Hm2 as Hm2'. injection Hm2' as X0 X1 X2 X3.
    destruct tr1 as [|y0 [|y1 [|y2 [|y3 [|y4 tr1]]]]]; try discriminate Hm1.
    pose proof Hm1 as Hm1'. injection Hm1' as Y0 Y1 Y2 Y3.
    unpack_forall Hd2. unpack_forall Hd1.
    do 2 eexists. split.
    - eapply MS.tagged_module_execution_cons.
      { eapply MS.tagged_invoke with (t := t2) (h := 0); [intros [] | exact Hp2 |].
        rewrite Hm2. split; [cbn; repeat constructor; cbn; intuition discriminate | intros key _ []]. }
      cbn [app MS.schedule_trace_tagged map].
      (* t2's write of instance 1 overtakes its read of instance 2 *)
      m_step (ck t2 0) x2 ltac:(do 2 c_next; m_here) ltac:(lts_ok S1).
      m_step (ck t2 0) x3 ltac:(do 2 c_next; m_here) ltac:(lts_ok S2).
      eapply MS.tagged_module_execution_cons.
      { eapply MS.tagged_invoke with (t := t1) (h := 1); [fresh_call | exact Hp1 |].
        rewrite Hm1. split; [cbn; repeat constructor; cbn; intuition discriminate |].
        intros key Hk Hu. fresh_used Hk Hu. }
      cbn [app MS.schedule_trace_tagged map].
      (* t1 reads (1,1) from instance 1, then writes instance 2 *)
      m_step (ck t1 1) y0 ltac:(do 2 c_next; m_here) ltac:(lts_ok S3).
      m_step (ck t1 1) y1 ltac:(do 2 c_next; m_here) ltac:(lts_ok S4).
      m_step (ck t1 1) y2 ltac:(do 2 c_next; m_here) ltac:(lts_ok S5).
      m_step (ck t1 1) y3 ltac:(do 2 c_next; m_here) ltac:(lts_ok S6).
      m_return (cl 2 1).
      (* t2's read of instance 2 runs last and reads (1,1) *)
      m_step (ck t2 0) x0 m_here ltac:(lts_ok S7).
      m_step (ck t2 0) x1 m_here ltac:(lts_ok S8).
      m_return (cl 1 2).
      apply MS.tagged_module_execution_refl.
    - reflexivity.
  Qed.

  (** The path [lb_under] in the SeqLock specification. *)
  Lemma lb_under_ei t1 t2 :
    exists v', RelaxedGSim.vf_path (RelaxedHoareSpec.EI (F := F2 slx) δF) (A0, []) (lb_under t1 t2) v'.
  Proof.
    eexists. unfold lb_under.
    do 8 (econstructor; [first [ei_inv | res0] |]). constructor.
  Qed.

  Theorem lb_client_lb_mtraces t1 t2 :
    t1 <> t2 ->
    RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := F2 slx) δF) lb_client (A0, []) (lbc_trace t1 t2).
  Proof.
    intros Ht. destruct (lb_under_ei t1 t2) as (v' & Hp). exact (lbprod_lb_gen _ _ _ v' t1 t2 lb_prod Ht Hp).
  Qed.

  Lemma lbc_trace_complete t1 t2 : PrefixView.complete (lbc_trace t1 t2).
  Proof. complete_n 4. Qed.

  Theorem lb_client_lb t1 t2 :
    t1 <> t2 ->
    RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := F2 slx) δF) lb_client (A0, []) (lbc_trace t1 t2) /\
    PrefixView.complete (lbc_trace t1 t2).
  Proof. intros Ht. split; [exact (lb_client_lb_mtraces t1 t2 Ht) | apply lbc_trace_complete]. Qed.

  (** *** [lb_client] admits LB over the SeqLock module over LRA memory *)

  Local Ltac res0L := ei_res (@nil (RelaxedTraceLin.Op E_L)).

  (** [lb_under] is a trace of the SeqLock module over LRA memory: the
      four SeqLock calls run one after the other (writer map:
      [tw 1 = t2], [tw 2 = t1]).  Overlay handles 1, 2, 3, 0; underlay
      handles 0..4, 10..13, 20..24, 30..33. *)
  Lemma lb_under_lra tw t1 t2 :
    tw 1 = t2 -> tw 2 = t1 ->
    RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := E_L) δS) (M2w slx tw) (regs0, []) (lb_under t1 t2).
  Proof.
    intros Htw1 Htw2.
    destruct (wr_guard_prod slx tw t2 1 0 0 1 1 Htw1) as (trw1 & Hpw1 & Hmw1 & _).
    destruct (rd_prod slx t1 1 10 2 1 1 eq_refl) as (trr1 & Hpr1 & Hmr1 & _).
    destruct (wr_guard_prod slx tw t1 2 20 0 1 1 Htw2) as (trw2 & Hpw2 & Hmw2 & _).
    destruct (rd_prod slx t2 2 30 2 1 1 eq_refl) as (trr2 & Hpr2 & Hmr2 & _).
    destruct trw1 as [|w0 [|w1 [|w2 [|w3 [|w4 [|w5 [|w6 [|w7 [|w8 [|w9 [|w10 trw1]]]]]]]]]]]; try discriminate Hmw1.
    pose proof Hmw1 as Hmw1'. injection Hmw1' as V0 V1 V2 V3 V4 V5 V6 V7 V8 V9.
    destruct trr1 as [|r0 [|r1 [|r2 [|r3 [|r4 [|r5 [|r6 [|r7 [|r8 trr1]]]]]]]]]; try discriminate Hmr1.
    pose proof Hmr1 as Hmr1'. injection Hmr1' as R0 R1 R2 R3 R4 R5 R6 R7.
    destruct trw2 as [|u0 [|u1 [|u2 [|u3 [|u4 [|u5 [|u6 [|u7 [|u8 [|u9 [|u10 trw2]]]]]]]]]]]; try discriminate Hmw2.
    pose proof Hmw2 as Hmw2'. injection Hmw2' as U0 U1 U2 U3 U4 U5 U6 U7 U8 U9.
    destruct trr2 as [|x0 [|x1 [|x2 [|x3 [|x4 [|x5 [|x6 [|x7 [|x8 trr2]]]]]]]]]; try discriminate Hmr2.
    pose proof Hmr2 as Hmr2'. injection Hmr2' as X0 X1 X2 X3 X4 X5 X6 X7.
    do 2 eexists. split.
    - eapply MS.tagged_module_execution_cons.
      { eapply MS.tagged_invoke with (t := t2) (h := 1); [intros [] | exact Hpw1 |].
        rewrite Hmw1. split; [cbn; repeat constructor; cbn; intuition discriminate | intros key _ []]. }
      cbn [app MS.schedule_trace_tagged map].
      m_step (sk slx t2 1) w0 m_here ei_inv. m_step (sk slx t2 1) w1 m_here res0L.
      m_step (sk slx t2 1) w2 m_here ei_inv. m_step (sk slx t2 1) w3 m_here res0L.
      m_step (sk slx t2 1) w4 m_here ei_inv. m_step (sk slx t2 1) w5 m_here res0L.
      m_step (sk slx t2 1) w6 m_here ei_inv. m_step (sk slx t2 1) w7 m_here res0L.
      m_step (sk slx t2 1) w8 m_here ei_inv. m_step (sk slx t2 1) w9 m_here res0L.
      m_return (fW 1 1 1).
      eapply MS.tagged_module_execution_cons.
      { eapply MS.tagged_invoke with (t := t1) (h := 2); [fresh_call | exact Hpr1 |].
        rewrite Hmr1. split; [cbn; repeat constructor; cbn; intuition discriminate |].
        intros key Hk Hu. fresh_used Hk Hu. }
      cbn [app MS.schedule_trace_tagged map].
      m_step (sk slx t1 2) r0 m_here ei_inv. m_step (sk slx t1 2) r1 m_here res0L.
      m_step (sk slx t1 2) r2 m_here ei_inv. m_step (sk slx t1 2) r3 m_here res0L.
      m_step (sk slx t1 2) r4 m_here ei_inv. m_step (sk slx t1 2) r5 m_here res0L.
      m_step (sk slx t1 2) r6 m_here ei_inv. m_step (sk slx t1 2) r7 m_here res0L.
      m_return (fR 1).
      eapply MS.tagged_module_execution_cons.
      { eapply MS.tagged_invoke with (t := t1) (h := 3); [fresh_call | exact Hpw2 |].
        rewrite Hmw2. split; [cbn; repeat constructor; cbn; intuition discriminate |].
        intros key Hk Hu. fresh_used Hk Hu. }
      cbn [app MS.schedule_trace_tagged map].
      m_step (sk slx t1 3) u0 m_here ei_inv. m_step (sk slx t1 3) u1 m_here res0L.
      m_step (sk slx t1 3) u2 m_here ei_inv. m_step (sk slx t1 3) u3 m_here res0L.
      m_step (sk slx t1 3) u4 m_here ei_inv. m_step (sk slx t1 3) u5 m_here res0L.
      m_step (sk slx t1 3) u6 m_here ei_inv. m_step (sk slx t1 3) u7 m_here res0L.
      m_step (sk slx t1 3) u8 m_here ei_inv. m_step (sk slx t1 3) u9 m_here res0L.
      m_return (fW 2 1 1).
      eapply MS.tagged_module_execution_cons.
      { eapply MS.tagged_invoke with (t := t2) (h := 0); [fresh_call | exact Hpr2 |].
        rewrite Hmr2. split; [cbn; repeat constructor; cbn; intuition discriminate |].
        intros key Hk Hu. fresh_used Hk Hu. }
      cbn [app MS.schedule_trace_tagged map].
      m_step (sk slx t2 0) x0 m_here ei_inv. m_step (sk slx t2 0) x1 m_here res0L.
      m_step (sk slx t2 0) x2 m_here ei_inv. m_step (sk slx t2 0) x3 m_here res0L.
      m_step (sk slx t2 0) x4 m_here ei_inv. m_step (sk slx t2 0) x5 m_here res0L.
      m_step (sk slx t2 0) x6 m_here ei_inv. m_step (sk slx t2 0) x7 m_here res0L.
      m_return (fR 2).
      apply MS.tagged_module_execution_refl.
    - reflexivity.
  Qed.

  (** Client-level LB over the SeqLock module over per-instance LRA
      memory, by semantic layering ([RelaxedHoareLayer.ModLTS]). *)
  Theorem lb_client_lb_lra tw t1 t2 :
    t1 <> t2 -> tw 1 = t2 -> tw 2 = t1 ->
    RelaxedHoareCompLin.MTraces (RelaxedHoareLayer.ModLTS (RelaxedHoareSpec.EI (F := E_L) δS) (M2w slx tw))
      lb_client (@MS.initial_tagged_module E_L (F2 slx) (RelaxedHoareSpec.EI (F := E_L) δS) (regs0, []))
      (lbc_trace t1 t2).
  Proof.
    intros Ht H1 H2.
    destruct (proj2 (RelaxedHoareLayer.modlts_paths _ _ _ _) (lb_under_lra tw t1 t2 H1 H2)) as (v' & Hp).
    exact (lbprod_lb_gen _ _ _ v' t1 t2 lb_prod Ht Hp).
  Qed.

  (** *** Control experiment: the branch without the tag admits OOTA

      [cond_client] tests [r = (1,1)] before its write, as [oota_client]
      does, but does not tag the write.  A run that guesses the read
      result (1,1) then issues the write, and the scheduler may emit that
      write before the read responds.  So both calls return (1,1), over
      the specification and over the LRA module. *)
  Theorem cond_client_oota t1 t2 :
    t1 <> t2 ->
    RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := F2 slx) δF) cond_client (A0, []) (lbc_trace t1 t2).
  Proof.
    intros Ht. destruct (lb_under_ei t1 t2) as (v' & Hp). exact (lbprod_lb_gen _ _ _ v' t1 t2 cond_prod Ht Hp).
  Qed.

  Theorem cond_client_oota_lra tw t1 t2 :
    t1 <> t2 -> tw 1 = t2 -> tw 2 = t1 ->
    RelaxedHoareCompLin.MTraces (RelaxedHoareLayer.ModLTS (RelaxedHoareSpec.EI (F := E_L) δS) (M2w slx tw))
      cond_client (@MS.initial_tagged_module E_L (F2 slx) (RelaxedHoareSpec.EI (F := E_L) δS) (regs0, []))
      (lbc_trace t1 t2).
  Proof.
    intros Ht H1 H2.
    destruct (proj2 (RelaxedHoareLayer.modlts_paths _ _ _ _) (lb_under_lra tw t1 t2 H1 H2)) as (v' & Hp).
    exact (lbprod_lb_gen _ _ _ v' t1 t2 cond_prod Ht Hp).
  Qed.

  (** ** Part 3. Every run of [oota_client]

      The stage lemmas read a program through views computed by [match]
      ([futv], [waitv], [retv]), as [RelaxedHoareCompLin.cc_trace] does,
      so that no dependent equality is inverted.  Each lemma consumes one
      construct of the program from an execution that reaches a terminal
      configuration. *)

  Section Stages.
    Local Abbreviation G := (F2 slx).
    Context (t : tid) {R : Type}.

    Definition retv (v : R) (p : Prog G R) : Prop := match p with Ret y => y = v | _ => False end.

    Definition waitv (h0 : nat) (o0 : FOp) (Q : nat * nat -> Prog G R -> Prop) (p : Prog G R) : Prop :=
      match p with
      | Wait f k =>
          match f in FutureRef _ A return (A -> Prog G R) -> Prop with
          | MkFutureRef o h => fun k => h = h0 /\ o = o0 /\ forall x : Sig.ar o, Q (SX.rval o x) (k x)
          end k
      | _ => False
      end.

    Definition futv (o0 : FOp) (D : nat -> Prop) (Q : nat -> Prog G R -> Prop) (p : Prog G R) : Prop :=
      match p with
      | FutureD o d k => o = o0 /\ (forall q, d q <-> D q) /\ forall h, Q h (k (MkFutureRef o h))
      | _ => False
      end.

    Definition allres (H : FutureStore G) : Prop :=
      forall e, In e H -> match fe_cell G e with Resolved _ _ => True | Pending _ => False end.

    Lemma allres_nil : allres [].
    Proof. intros e []. Qed.

    Lemma allres_cons h o (x : Sig.ar o) H : allres H -> allres (Build_FutureEntry h (Resolved o x) :: H).
    Proof. intros Ha e [<- | He]; [exact Logic.I | exact (Ha e He)]. Qed.

    Lemma resolve_in h o (x : Sig.ar o) (H H' : FutureStore G) :
      resolve_store h o x H H' -> In (Build_FutureEntry h (Pending o)) H.
    Proof. induction 1; [left; reflexivity | right; assumption]. Qed.

    Lemma no_resolve h o (x : Sig.ar o) (H H' : FutureStore G) : allres H -> ~ resolve_store h o x H H'.
    Proof. intros Ha Hr. exact (Ha _ (resolve_in _ _ _ _ _ Hr)). Qed.

    Lemma resolve_head h o h1 o1 (x1 : Sig.ar o1) Hr H' :
      allres Hr -> resolve_store h1 o1 x1 (Build_FutureEntry h (Pending o) :: Hr) H' ->
      h1 = h /\ o1 = o /\ H' = Build_FutureEntry h1 (Resolved o1 x1) :: Hr.
    Proof.
      intros Ha Hres. inversion Hres as [tail | h' cell H1 H1' Hneq Hres']; subst.
      - auto.
      - exfalso. exact (no_resolve _ _ _ _ _ Ha Hres').
    Qed.

    Lemma resolved_at_head h o (x : Sig.ar o) o1 (x1 : Sig.ar o1) Hr :
      ~ In h (map (fe_handle G) Hr) ->
      resolved_at h o1 x1 (Build_FutureEntry h (Resolved o x) :: Hr) -> o = o1 /\ SX.rval o x = SX.rval o1 x1.
    Proof.
      intros Hn [He | He].
      - split; [exact (f_equal (fun e => match fe_cell G e with Resolved o' _ => o' | Pending o' => o' end) He) |].
        exact (f_equal (fun e => match fe_cell G e with Resolved o' x' => SX.rval o' x' | Pending _ => (0, 0) end) He).
      - exfalso. apply Hn. exact (in_map (fe_handle G) _ _ He).
    Qed.

    Lemma pending_resolved h o h' o' (x' : Sig.ar o') :
      Build_FutureEntry h (Pending o) <> Build_FutureEntry h' (@Resolved G o' x').
    Proof. intros Heq. apply (f_equal (fe_cell G)) in Heq. discriminate Heq. Qed.

    Lemma stage_ret v (c c' : ProgramConfig G R) tr r :
      program_execution_tagged t c tr c' -> program_terminal c' r -> retv v (pc_prog c) -> allres (pc_futures c) ->
      tr = [] /\ r = v.
    Proof.
      intros Hex Hterm Hv Hall. destruct Hex as [c | c1 c2 c3 tr Hstep Hex | c1 c2 c3 m tr Hstep Hex].
      - destruct Hterm as [H0 r0 _]. cbn in Hv. split; [reflexivity | exact Hv].
      - exfalso. remember (@TSilent G) as a eqn:Ha.
        destruct Hstep as [o1 k h1 H Hf | o1 d k h1 H Hf | o1 h1 x1 k H Hres | o1 h1 x1 k H H' Hres
                          | o1 h1 x1 p H H' Hres | p H];
          try discriminate Ha; cbn in Hv; exact Hv.
      - exfalso. remember (TEmit m) as a eqn:Ha.
        destruct Hstep as [o1 k h1 H Hf | o1 d k h1 H Hf | o1 h1 x1 k H Hres | o1 h1 x1 k H H' Hres
                          | o1 h1 x1 p H H' Hres | p H];
          try discriminate Ha; cbn in Hv, Hall; try contradiction.
        exact (no_resolve _ _ _ _ _ Hall Hres).
    Qed.

    Lemma stage_wait_res (h : nat) (o : FOp) (x : far o) Q (c c' : ProgramConfig G R) tr r (Hr : FutureStore G) :
      program_execution_tagged t c tr c' -> program_terminal c' r -> waitv h o Q (pc_prog c) ->
      pc_futures c = @Build_FutureEntry G h (@Resolved G o x) :: Hr -> allres Hr -> ~ In h (map (fe_handle G) Hr) ->
      exists c2, program_execution_tagged t c2 tr c' /\ Q (SX.rval o x) (pc_prog c2) /\ pc_futures c2 = pc_futures c.
    Proof.
      intros Hex Hterm Hv Hst Hall Hn. destruct Hex as [c | c1 c2 c3 tr Hstep Hex | c1 c2 c3 m tr Hstep Hex].
      - exfalso. destruct Hterm. exact Hv.
      - remember (@TSilent G) as a eqn:Ha.
        destruct Hstep as [o1 k h1 H Hf | o1 d k h1 H Hf | o1 h1 x1 k H Hres | o1 h1 x1 k H H' Hres
                          | o1 h1 x1 p H H' Hres | p H];
          try discriminate Ha; cbn in Hv, Hst; [| destruct Hv].
        destruct Hv as (-> & -> & HQ). subst H.
        destruct (resolved_at_head h o x o x1 Hr Hn Hres) as (_ & Hval).
        apply SX.rval_inj in Hval. subst x1.
        eexists. split; [exact Hex |]. split; [exact (HQ x) | reflexivity].
      - exfalso. remember (TEmit m) as a eqn:Ha.
        destruct Hstep as [o1 k h1 H Hf | o1 d k h1 H Hf | o1 h1 x1 k H Hres | o1 h1 x1 k H H' Hres
                          | o1 h1 x1 p H H' Hres | p H];
          try discriminate Ha; cbn in Hv, Hst; try contradiction; subst H;
          exact (no_resolve _ _ _ _ _ (allres_cons _ _ _ _ Hall) Hres).
    Qed.

    Lemma stage_wait (h : nat) (o : FOp) Q (c c' : ProgramConfig G R) tr r (Hr : FutureStore G) :
      program_execution_tagged t c tr c' -> program_terminal c' r -> waitv h o Q (pc_prog c) ->
      pc_futures c = @Build_FutureEntry G h (@Pending G o) :: Hr -> allres Hr -> ~ In h (map (fe_handle G) Hr) ->
      exists (x : far o) (c2 : ProgramConfig G R) tr',
        tr = Build_TaggedEvent (Build_ThreadEvent t (@ResEv G h o x)) no_deps :: tr' /\
        program_execution_tagged t c2 tr' c' /\ Q (SX.rval o x) (pc_prog c2) /\
        pc_futures c2 = @Build_FutureEntry G h (@Resolved G o x) :: Hr.
    Proof.
      intros Hex Hterm Hv Hst Hall Hn. destruct Hex as [c | c1 c2 c3 tr Hstep Hex | c1 c2 c3 m tr Hstep Hex].
      - exfalso. destruct Hterm. exact Hv.
      - exfalso. remember (@TSilent G) as a eqn:Ha.
        destruct Hstep as [o1 k h1 H Hf | o1 d k h1 H Hf | o1 h1 x1 k H Hres | o1 h1 x1 k H H' Hres
                          | o1 h1 x1 p H H' Hres | p H];
          try discriminate Ha; cbn in Hv, Hst; [| destruct Hv].
        destruct Hv as (-> & -> & _). subst H.
        destruct Hres as [He | He]; [exact (pending_resolved _ _ _ _ _ He) |].
        apply Hn. exact (in_map (fe_handle G) _ _ He).
      - remember (TEmit m) as a eqn:Ha.
        destruct Hstep as [o1 k h1 H Hf | o1 d k h1 H Hf | o1 h1 x1 k H Hres | o1 h1 x1 k H H' Hres
                          | o1 h1 x1 p H H' Hres | p H];
          try discriminate Ha; cbn in Hv, Hst; try contradiction; subst H; injection Ha as <-.
        + destruct Hv as (-> & -> & HQ).
          destruct (resolve_head h o h o x1 Hr H' Hall Hres) as (_ & _ & ->).
          exists x1. do 2 eexists. split; [reflexivity |]. split; [exact Hex |]. split; [exact (HQ x1) | reflexivity].
        + destruct (resolve_head h o h1 o1 x1 Hr H' Hall Hres) as (-> & -> & ->).
          destruct (stage_wait_res h o x1 Q _ _ tr r Hr Hex Hterm Hv eq_refl Hall Hn) as (c2 & Hex2 & HQ & Hst2).
          exists x1, c2, tr. split; [reflexivity |]. split; [exact Hex2 |]. split; [exact HQ | exact Hst2].
    Qed.

    Lemma stage_fut (o : FOp) D Q (c c' : ProgramConfig G R) tr r :
      program_execution_tagged t c tr c' -> program_terminal c' r -> futv o D Q (pc_prog c) -> allres (pc_futures c) ->
      exists h m (c2 : ProgramConfig G R) tr',
        tr = m :: tr' /\ untag m = Build_ThreadEvent t (@InvEv G h o) /\
        (forall q, tev_deps m q <-> D q /\ resolved_in (pc_futures c) q) /\
        ~ In h (map (fe_handle G) (pc_futures c)) /\
        program_execution_tagged t c2 tr' c' /\ Q h (pc_prog c2) /\
        pc_futures c2 = @Build_FutureEntry G h (@Pending G o) :: pc_futures c.
    Proof.
      intros Hex Hterm Hv Hall. destruct Hex as [c | c1 c2 c3 tr Hstep Hex | c1 c2 c3 m tr Hstep Hex].
      - exfalso. destruct Hterm. exact Hv.
      - exfalso. remember (@TSilent G) as a eqn:Ha.
        destruct Hstep as [o1 k h1 H Hf | o1 d k h1 H Hf | o1 h1 x1 k H Hres | o1 h1 x1 k H H' Hres
                          | o1 h1 x1 p H H' Hres | p H];
          try discriminate Ha; cbn in Hv; exact Hv.
      - remember (TEmit m) as a eqn:Ha.
        destruct Hstep as [o1 k h1 H Hf | o1 d k h1 H Hf | o1 h1 x1 k H Hres | o1 h1 x1 k H H' Hres
                          | o1 h1 x1 p H H' Hres | p H];
          try discriminate Ha; cbn in Hv, Hall |- *; try contradiction.
        + injection Ha as <-. destruct Hv as (-> & HD & HQ).
          do 4 eexists. split; [reflexivity |]. split; [reflexivity |]. split.
          * intros q. cbn. split; intros [Hd1 Hd2]; (split; [apply HD; exact Hd1 | exact Hd2]).
          * split; [exact Hf |]. split; [exact Hex |]. split; [exact (HQ h1) | reflexivity].
        + exfalso. exact (no_resolve _ _ _ _ _ Hall Hres).
    Qed.
  End Stages.

  (** The view of [oota_client] after its read returned [v]. *)
  Definition oota_after_read (i h1 : nat) (v : nat * nat) (p : Prog (F2 slx) (nat * nat)) : Prop :=
    if pair11 v
    then futv (fW i 1 1) (fun q => q = h1) (fun h2 p2 => waitv h2 (fW i 1 1) (fun _ p3 => retv v p3) p2) p
    else retv v p.

  Lemma oota_prog_view t i j :
    futv (fR j) (fun _ => False) (fun h1 p1 => waitv h1 (fR j) (fun v p2 => oota_after_read i h1 v p2) p1)
      (oota_client (cl i j) t).
  Proof.
    cbn [oota_client]. rewrite run_unfold. cbn -[run].
    split; [reflexivity |]. split; [intros q; split; [intros (ix & [] & _) | intros []] |].
    intros h. split; [reflexivity |]. split; [reflexivity |]. intros x.
    unfold oota_after_read. destruct (pair11 x) eqn:E.
    - rewrite run_unfold. cbn -[run]. split; [reflexivity |]. split.
      + intros q. split.
        * intros (ix & [<- | []] & Hn). cbn in Hn. injection Hn as <-. reflexivity.
        * intros ->. exists 0. split; [left; reflexivity | reflexivity].
      + intros h2. split; [reflexivity |]. split; [reflexivity |]. intros _.
        rewrite run_unfold. cbn -[run]. reflexivity.
    - rewrite run_unfold. cbn -[run]. reflexivity.
  Qed.

  (** Every run of [oota_client (cl i j)] is one of two: the read returns
      a pair other than (1,1) and the call returns it; or the read
      returns (1,1), the write follows, its invocation is tagged with
      exactly the read's handle, and the call returns (1,1). *)
  Theorem oota_trace_shape t i j tr (r : nat * nat) :
    program_produces_tagged t (oota_client (cl i j) t) tr r ->
    (exists h1 m0 m1, tr = [m0; m1] /\ pair11 r = false /\
       untag m0 = Build_ThreadEvent t (@InvEv (F2 slx) h1 (fR j)) /\
       untag m1 = Build_ThreadEvent t (@ResEv (F2 slx) h1 (fR j) r)) \/
    (exists h1 h2 m0 m1 m2 m3, tr = [m0; m1; m2; m3] /\ r = (1, 1) /\
       untag m0 = Build_ThreadEvent t (@InvEv (F2 slx) h1 (fR j)) /\
       untag m1 = Build_ThreadEvent t (@ResEv (F2 slx) h1 (fR j) (1, 1)) /\
       untag m2 = Build_ThreadEvent t (@InvEv (F2 slx) h2 (fW i 1 1)) /\
       untag m3 = Build_ThreadEvent t (@ResEv (F2 slx) h2 (fW i 1 1) tt) /\
       (forall q, tev_deps m2 q <-> q = h1) /\ h2 <> h1).
  Proof.
    intros (c' & Hex & Hterm). unfold initial_program in Hex.
    destruct (stage_fut t _ _ _ _ _ tr r Hex Hterm (oota_prog_view t i j) allres_nil)
      as (h1 & m0 & c1 & tr1 & -> & E0 & _ & _ & Hex1 & Hv1 & Hst1).
    cbn in Hst1.
    destruct (stage_wait t h1 (fR j) _ c1 c' tr1 r [] Hex1 Hterm Hv1 Hst1 allres_nil (fun H => H))
      as (x & c2 & tr2 & -> & Hex2 & Hv2 & Hst2).
    change (SX.rval (fR j) x) with x in Hv2. unfold oota_after_read in Hv2.
    destruct (pair11 x) eqn:E.
    - assert (Hall2 : allres (pc_futures c2)) by (rewrite Hst2; exact (allres_cons _ _ _ _ allres_nil)).
      destruct (stage_fut t _ _ _ _ _ tr2 r Hex2 Hterm Hv2 Hall2)
        as (h2 & m2 & c3 & tr3 & -> & E2 & HD & Hn2 & Hex3 & Hv3 & Hst3).
      rewrite Hst2 in Hn2, HD, Hst3.
      destruct (stage_wait t h2 (fW i 1 1) _ c3 c' tr3 r _ Hex3 Hterm Hv3 Hst3
                  (allres_cons _ _ _ _ allres_nil) Hn2)
        as (y & c4 & tr4 & -> & Hex4 & Hv4 & Hst4).
      assert (Hall4 : allres (pc_futures c4))
        by (rewrite Hst4; exact (allres_cons _ _ _ _ (allres_cons _ _ _ _ allres_nil))).
      destruct (stage_ret t x c4 c' tr4 r Hex4 Hterm Hv4 Hall4) as (-> & ->).
      apply pair11_true in E. subst x. destruct y.
      right. exists h1, h2, m0, (Build_TaggedEvent (Build_ThreadEvent t (@ResEv (F2 slx) h1 (fR j) (1, 1))) no_deps),
        m2, (Build_TaggedEvent (Build_ThreadEvent t (@ResEv (F2 slx) h2 (fW i 1 1) tt)) no_deps).
      split; [reflexivity |]. split; [reflexivity |]. split; [exact E0 |]. split; [reflexivity |].
      split; [exact E2 |]. split; [reflexivity |]. split.
      + intros q. rewrite HD. split; [intros [-> _]; reflexivity |].
        intros ->. split; [reflexivity |]. exists (fR j), (1, 1). left. reflexivity.
      + intros Heq. apply Hn2. left. symmetry. exact Heq.
    - assert (Hall2 : allres (pc_futures c2)) by (rewrite Hst2; exact (allres_cons _ _ _ _ allres_nil)).
      destruct (stage_ret t x c2 c' tr2 r Hex2 Hterm Hv2 Hall2) as (-> & ->).
      left. exists h1, m0, (Build_TaggedEvent (Build_ThreadEvent t (@ResEv (F2 slx) h1 (fR j) x)) no_deps).
      split; [reflexivity |]. split; [exact E |]. split; [exact E0 | reflexivity].
  Qed.

  (** The produced-trace counterpart of [lb_write_untagged]: in the run of
      [lb_client] used for LB, no event carries a tag ([lb_prod]); in every
      run of [oota_client] that writes, the write is tagged with exactly
      its read's handle ([oota_trace_shape]). *)

  (** ** Part 4. No out-of-thin-air values for [oota_client] *)

  Definition is_wr_inv (e : ThreadEvent (F2 slx)) : Prop :=
    match te_ev _ e with
    | InvEv _ o => match o with fW _ _ _ => True | fR _ => False end
    | ResEv _ _ _ => False
    end.

  (** A response with the value (1,1) (necessarily of a read). *)
  Definition is_res11 (e : ThreadEvent (F2 slx)) : Prop :=
    match te_ev _ e with ResEv _ o r => SX.rval o r = (1, 1) | InvEv _ _ => False end.

  Definition cres (o : COp) : car o -> nat * nat := fun r => r.

  (** A client call returning (1,1). *)
  Definition client_res11 (e : ThreadEvent FC) : Prop :=
    match te_ev _ e with ResEv _ o r => cres o r = (1, 1) | InvEv _ _ => False end.

  (** The underlay hypothesis: along every path from [v0] without a write
      invocation, no read returns (1,1).  The values (1,1) can only come
      from a write. *)
  Definition NoThinAir (V : LTS (F2 slx)) (v0 : State V) : Prop :=
    forall u v, RelaxedGSim.vf_path V v0 u v -> (forall e, In e u -> ~ is_wr_inv e) ->
      forall e, In e u -> ~ is_res11 e.

  Lemma fin_source {F : RelaxedSig.t} t h op ret (pool pool' : MS.CallPool F) :
    MS.finish_call t h op ret pool pool' -> In (MS.Build_CallEntry t h (MS.ActiveCall op ret)) pool.
  Proof. induction 1; cbn; auto. Qed.

  Lemma fin_active {F : RelaxedSig.t} t h op ret (pool pool' : MS.CallPool F) :
    MS.finish_call t h op ret pool pool' ->
    forall e, In e pool' -> MS.ce_cell F e = MS.DeadCall \/ In e pool.
  Proof.
    induction 1 as [tail | t0 h0 cell pool pool' Hneq Hfin IH]; intros e He; cbn in He.
    - destruct He as [<- | He]; [left; reflexivity | right; right; exact He].
    - destruct He as [<- | He]; [right; left; reflexivity |].
      destruct (IH e He) as [H | H]; [left; exact H | right; right; exact H].
  Qed.

  Definition uevs {E F : RelaxedSig.t} (evs : list (MS.ModuleEvent E F)) : list (ThreadEvent E) :=
    flat_map (fun ev => match ev with MS.UnderlayEvent e => [e] | MS.OverlayEvent _ => [] end) evs.

  Section ClientInv.
    Context (V : LTS (F2 slx)) (v0 : State V) (Hnta : NoThinAir V v0).
    Local Abbreviation Cfg := (@MS.TaggedModuleConfig (F2 slx) FC V).
    Local Abbreviation QEv := (MS.TaggedScheduledEvent (F2 slx) FC).

    Definition qev (m : QEv) : ThreadEvent (F2 slx) := untag (MS.ts_event m).

    Definition cell11 (cell : MS.CallCell FC) : Prop :=
      match cell with MS.ActiveCall o r => cres o r = (1, 1) | MS.DeadCall => False end.

    (** The invariant, with [u] the underlay events emitted so far:
        no write was emitted; every queued write invocation has, queued
        before it on its thread, a response (1,1) whose handle is in its
        tag; every active call committed to return (1,1) has such a
        response queued. *)
    Record CInv (u : list (ThreadEvent (F2 slx))) (c : Cfg) : Prop := {
      ci_path : RelaxedGSim.vf_path V v0 u (MS.tm_lts_state c);
      ci_nowr : forall e, In e u -> ~ is_wr_inv e;
      ci_queue : forall n m, nth_error (MS.tm_queue c) n = Some m -> is_wr_inv (qev m) ->
        exists n' r q, n' < n /\ nth_error (MS.tm_queue c) n' = Some r /\
          te_tid _ (qev r) = te_tid _ (qev m) /\ is_res11 (qev r) /\ is_response_of q (qev r) /\
          tev_deps (MS.ts_event m) q;
      ci_pool : forall e, In e (MS.tm_calls c) -> cell11 (MS.ce_cell FC e) ->
        exists r, In r (MS.tm_queue c) /\ MS.ts_owner r = MS.call_key e /\ is_res11 (qev r);
    }.

    Lemma cinv_init : CInv [] (MS.initial_tagged_module V v0).
    Proof.
      constructor; cbn.
      - constructor.
      - intros e [].
      - intros n m Hn. destruct n; discriminate Hn.
      - intros e [].
    Qed.

    (** The scheduler never emits a write: the response it depends on is
        queued before it on its thread, and the frontier constraint (F3)
        (a response precedes every invocation tagged with it, the fact
        behind [RelaxedModuleSemantics.module_dependency_soundness])
        forbids overtaking it.  It never emits a response (1,1) either:
        that would contradict [NoThinAir]. *)
    Lemma cinv_step u c ev c' :
      CInv u c -> MS.module_step_tagged V oota_client ev c c' ->
      CInv (u ++ uevs [ev]) c' /\ (forall e, In e (RelaxedGSim.overlay_events [ev]) -> ~ client_res11 e).
    Proof.
      intros Hi Hst. revert Hi.
      destruct Hst as [t h op q pool queue used trace ret Hfc Hm Hft | cand q q' pool queue queue' used Hsel Hlts
                      | t h op ret q pool pool' queue used Hfin Hdone]; intros Hi.
      - (* invocation of a client call *)
        destruct op as [i j].
        pose proof (oota_trace_shape t i j trace ret Hm) as Hshape.
        cbn [uevs flat_map]. rewrite app_nil_r. split.
        + constructor; cbn [MS.tm_lts_state MS.tm_queue MS.tm_calls].
          * exact (ci_path _ _ Hi).
          * exact (ci_nowr _ _ Hi).
          * intros n m Hn Hw.
            destruct (Nat.lt_ge_cases n (length queue)) as [Hlt | Hge].
            -- rewrite nth_error_app1 in Hn by exact Hlt.
               destruct (ci_queue _ _ Hi n m Hn Hw) as (n' & r & q0 & Hn' & Hr & Ht & H11 & Hresp & Hdep).
               exists n', r, q0. split; [exact Hn' |]. split; [rewrite nth_error_app1 by lia; exact Hr |]. auto.
            -- rewrite nth_error_app2 in Hn by exact Hge. unfold MS.schedule_trace_tagged in Hn.
               rewrite nth_error_map in Hn.
               destruct Hshape as [(h1 & m0 & m1 & -> & _ & E0 & E1)
                                  | (h1 & h2 & m0 & m1 & m2 & m3 & -> & _ & E0 & E1 & E2 & E3 & HD & _)].
               ++ destruct (n - length queue) as [| [| k]] eqn:Hk; cbn in Hn; try (destruct k; discriminate Hn);
                    injection Hn as <-; unfold qev in Hw; cbn [MS.ts_event] in Hw;
                    first [rewrite E0 in Hw | rewrite E1 in Hw]; exact (False_ind _ Hw).
               ++ destruct (n - length queue) as [| [| [| [| k]]]] eqn:Hk; cbn in Hn; try (destruct k; discriminate Hn);
                    injection Hn as <-; unfold qev in Hw; cbn [MS.ts_event] in Hw;
                    try (rewrite E0 in Hw; exact (False_ind _ Hw)); try (rewrite E1 in Hw; exact (False_ind _ Hw));
                    try (rewrite E3 in Hw; exact (False_ind _ Hw)).
                  exists (length queue + 1), (MS.Build_TaggedScheduledEvent (t, h) m1), h1.
                  split; [lia |]. split.
                  { rewrite nth_error_app2 by lia. replace (length queue + 1 - length queue) with 1 by lia.
                    reflexivity. }
                  unfold qev. cbn [MS.ts_event]. rewrite E1, E2.
                  split; [reflexivity |]. split; [exact eq_refl |]. split; [exact eq_refl |].
                  apply HD. reflexivity.
          * intros e [<- | He] H11.
            -- cbn in H11. destruct Hshape as [(h1 & m0 & m1 & _ & Hp & _) | (h1 & h2 & m0 & m1 & m2 & m3 & -> & _ & E0 & E1 & _)].
               ++ exfalso. unfold cres in H11. rewrite H11, pair11_11 in Hp. discriminate Hp.
               ++ exists (MS.Build_TaggedScheduledEvent (t, h) m1). split.
                  { apply in_or_app. right. right. left. reflexivity. }
                  split; [reflexivity |]. unfold qev. cbn [MS.ts_event]. rewrite E1. exact eq_refl.
            -- destruct (ci_pool _ _ Hi e He H11) as (r & Hr & Ho & H11').
               exists r. split; [apply in_or_app; left; exact Hr |]. auto.
        + intros e [<- | []]. cbn. exact (fun H => H).
      - (* an underlay event *)
        destruct (MS.select_frontier_tagged_split _ _ _ Hsel) as (pre & post & Hq & Hq' & Hcross).
        set (e := untag (MS.ts_event cand)).
        assert (Hcand : nth_error queue (length pre) = Some cand).
        { rewrite Hq, nth_error_app2, Nat.sub_diag by lia. reflexivity. }
        assert (Hnw : ~ is_wr_inv e).
        { intros Hw. destruct (ci_queue _ _ Hi (length pre) cand Hcand Hw)
            as (n' & r & q0 & Hn' & Hr & Ht & _ & Hresp & Hdep).
          cbn [MS.tm_queue] in Hr. rewrite Hq, nth_error_app1 in Hr by exact Hn'.
          rewrite Forall_forall in Hcross. specialize (Hcross r (nth_error_In _ _ Hr)).
          destruct Hcross as [Hne | [_ Hno]]; [exact (Hne Ht) |].
          apply Hno. unfold MS.must_precede. unfold qev, is_response_of in Hresp. unfold e, is_wr_inv in Hw.
          destruct (te_ev _ (untag (MS.ts_event r))) as [h' o' | h' o' x']; [destruct Hresp |].
          destruct (te_ev _ (untag (MS.ts_event cand))) as [h2 o2 | h2 o2 x2]; [| destruct Hw].
          subst h'. exact Hdep. }
        assert (Hpath : RelaxedGSim.vf_path V v0 (u ++ [e]) q')
          by exact (RelaxedGSim.vf_path_snoc V v0 u q e q' (ci_path _ _ Hi) Hlts).
        assert (Hnowr : forall e', In e' (u ++ [e]) -> ~ is_wr_inv e').
        { intros e' He'. apply in_app_or in He' as [He' | [<- | []]]; [exact (ci_nowr _ _ Hi e' He') | exact Hnw]. }
        assert (Hn11 : ~ is_res11 e).
        { apply (Hnta (u ++ [e]) q' Hpath Hnowr). apply in_or_app. right. left. reflexivity. }
        cbn [uevs flat_map]. rewrite app_nil_r. split.
        + constructor; cbn [MS.tm_lts_state MS.tm_queue MS.tm_calls].
          * exact Hpath.
          * exact Hnowr.
          * intros n m Hn Hw. rewrite Hq' in Hn.
            destruct (MS.nth_error_remove_middle pre post cand n m Hn) as [[Hlt Hn0] | [Hge Hn0]];
              rewrite <- Hq in Hn0;
              destruct (ci_queue _ _ Hi _ m Hn0 Hw) as (n' & r & q0 & Hn' & Hr & Ht & H11 & Hresp & Hdep);
              cbn [MS.tm_queue] in Hr; rewrite Hq in Hr;
              destruct (MS.nth_error_middle_cases pre post cand n' r Hr) as [[Hlt2 Hr'] | [[Heq Hrc] | [Hgt Hr']]];
              first
                [ solve [subst r; exfalso; exact (Hn11 H11)]
                | solve [lia]
                | solve [exists n', r, q0; rewrite Hq'; split; [lia |]; split; [exact Hr' |]; auto]
                | solve [exists (n' - 1), r, q0; rewrite Hq'; split; [lia |]; split; [exact Hr' |]; auto] ].
          * intros e0 He0 H11. destruct (ci_pool _ _ Hi e0 He0 H11) as (r & Hr & Ho & Hr11).
            exists r. split; [| auto]. rewrite Hq'. rewrite Hq in Hr.
            apply in_app_or in Hr as [Hr | [<- | Hr]]; [apply in_or_app; left; exact Hr | | apply in_or_app; right; exact Hr].
            exfalso. exact (Hn11 Hr11).
        + intros e0 [].
      - (* a client call returns *)
        assert (Hn11 : ~ client_res11 (Build_ThreadEvent t (@ResEv FC h op ret))).
        { intros H11. destruct (ci_pool _ _ Hi _ (fin_source _ _ _ _ _ _ Hfin) H11) as (r & Hr & Ho & _).
          apply Hdone. apply in_map_iff. exists r. split; [exact Ho | exact Hr]. }
        cbn [uevs flat_map]. rewrite app_nil_r. split.
        + constructor; cbn [MS.tm_lts_state MS.tm_queue MS.tm_calls].
          * exact (ci_path _ _ Hi).
          * exact (ci_nowr _ _ Hi).
          * exact (ci_queue _ _ Hi).
          * intros e He H11. destruct (fin_active _ _ _ _ _ _ Hfin e He) as [Hd | Hin].
            -- rewrite Hd in H11. destruct H11.
            -- exact (ci_pool _ _ Hi e Hin H11).
        + intros e [<- | []]. exact Hn11.
    Qed.

    Lemma cinv_exec u c evs c' :
      CInv u c -> MS.module_execution_tagged V oota_client c evs c' ->
      CInv (u ++ uevs evs) c' /\ (forall e, In e (RelaxedGSim.overlay_events evs) -> ~ client_res11 e).
    Proof.
      intros Hi Hex. revert u Hi. induction Hex as [c | c1 c2 c3 ev evs Hst Hex IH]; intros u Hi.
      - cbn. rewrite app_nil_r. split; [exact Hi | intros e []].
      - destruct (cinv_step u c1 ev c2 Hi Hst) as [Hi2 Ho2].
        destruct (IH _ Hi2) as [Hi3 Ho3]. split.
        + replace (u ++ uevs (ev :: evs)) with ((u ++ uevs [ev]) ++ uevs evs); [exact Hi3 |].
          unfold uevs. cbn. rewrite app_nil_r, app_assoc. reflexivity.
        + intros e He. unfold RelaxedGSim.overlay_events in He. cbn in He. apply in_app_or in He as [He | He].
          * apply Ho2. unfold RelaxedGSim.overlay_events. cbn. rewrite app_nil_r. exact He.
          * exact (Ho3 e He).
    Qed.

    (** No call of [oota_client] ever returns (1,1). *)
    Theorem oota_client_never_11 s :
      RelaxedHoareCompLin.MTraces V oota_client v0 s -> forall e, In e s -> ~ client_res11 e.
    Proof.
      intros (evs & c & Hex & <-). exact (proj2 (cinv_exec [] _ evs c cinv_init Hex)).
    Qed.
  End ClientInv.

  (** *** Over the SeqLock specification [EI δF] *)

  Definition ei_ok (σ : AS * list (RelaxedTraceLin.Op (F2 slx))) : Prop :=
    fst σ = A0 /\ forall o, In o (snd σ) -> SX.rval (RelaxedTraceLin.op_op o) (RelaxedTraceLin.op_ret o) = (0, 0).

  Lemma ei_ok_step e σ σ' :
    ei_ok σ -> ~ is_wr_inv e -> Step (RelaxedHoareSpec.EI (F := F2 slx) δF) e σ σ' -> ei_ok σ' /\ ~ is_res11 e.
  Proof.
    intros [HA Hrec] Hw Hs. destruct e as [t ev]. destruct ev as [h o | h o x]; cbn in Hs, Hw |- *.
    - destruct o as [i vx vy | j]; [exfalso; exact (Hw Logic.I) |].
      destruct Hs as (r & st' & [-> ->] & ->). split; [| exact (fun H => H)].
      split; [exact HA |]. intros o' [<- | Ho]; [cbn; rewrite HA; reflexivity | exact (Hrec o' Ho)].
    - destruct Hs as (P1 & P2 & Hsn & ->). split.
      + split; [exact HA |]. intros o' Ho. apply Hrec. rewrite Hsn. apply in_app_or in Ho as [Ho | Ho];
          apply in_or_app; [left | right; right]; exact Ho.
      + intros H11. assert (Hin : In (@RelaxedTraceLin.Build_Op (F2 slx) (t, h) o x) (snd σ))
          by (rewrite Hsn; apply in_or_app; right; left; reflexivity).
        pose proof (Hrec _ Hin) as H0. cbn in H0. rewrite H0 in H11. discriminate H11.
  Qed.

  Lemma ei_no_thin_air : NoThinAir (RelaxedHoareSpec.EI (F := F2 slx) δF) (A0, []).
  Proof.
    intros u v Hp.
    assert (Hgen : forall σ u v, RelaxedGSim.vf_path (RelaxedHoareSpec.EI (F := F2 slx) δF) σ u v -> ei_ok σ ->
                     (forall e, In e u -> ~ is_wr_inv e) -> forall e, In e u -> ~ is_res11 e).
    { clear. induction 1 as [σ | σ ev σ1 evs σ2 Hs Hp IH]; intros Hok Hw e He; [destruct He |].
      destruct (ei_ok_step ev σ σ1 Hok (Hw ev (or_introl eq_refl)) Hs) as [Hok1 Hn].
      destruct He as [<- | He]; [exact Hn |].
      exact (IH Hok1 (fun e' He' => Hw e' (or_intror He')) e He). }
    exact (Hgen _ _ _ Hp (conj eq_refl (fun o (Ho : In o []) => match Ho with end))).
  Qed.

  Theorem oota_client_no_11 s :
    RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := F2 slx) δF) oota_client (A0, []) s ->
    forall e, In e s -> ~ client_res11 e.
  Proof. exact (oota_client_never_11 _ _ ei_no_thin_air s). Qed.

  (** The client-level OOTA outcome is excluded: no execution of
      [oota_client] over the SeqLock specification has a call [cl 2 1]
      and a call [cl 1 2] that both return (1,1). *)
  Corollary oota_client_no_oota s :
    RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := F2 slx) δF) oota_client (A0, []) s ->
    ~ exists t1 h1 t2 h2,
        In (Build_ThreadEvent t1 (@ResEv FC h1 (cl 2 1) (1, 1))) s /\
        In (Build_ThreadEvent t2 (@ResEv FC h2 (cl 1 2) (1, 1))) s.
  Proof. intros Hm (t1 & h1 & t2 & h2 & H1 & _). exact (oota_client_no_11 s Hm _ H1 eq_refl). Qed.

  (** *** Over the SeqLock module over LRA memory

      By semantic layering: the SeqLock module as an LTS
      ([RelaxedHoareLayer.ModLTS]).  Its paths are its module traces
      ([modlts_paths]), hence copy-cat traces of [EI δF]
      ([RelaxedHoareSLLRARead.sllra_complin]); and copy-cat traces of
      [EI δF] satisfy [NoThinAir] ([cc_no_thin_air]). *)

  Section CopyCat.
    Local Abbreviation VF := (RelaxedHoareSpec.EI (F := F2 slx) δF).
    Local Abbreviation CCfg := (@MS.TaggedModuleConfig (F2 slx) (F2 slx) VF).

    Definition ccell11 (cell : MS.CallCell (F2 slx)) : Prop :=
      match cell with MS.ActiveCall o r => SX.rval o r = (1, 1) | MS.DeadCall => False end.

    (** While no write is invoked: the pair state is [A0], every pending
        record holds (0,0), no write is queued, and every active call
        committed to (1,1) has its response queued. *)
    Record CCInv (c : CCfg) : Prop := {
      cc_ok : ei_ok (MS.tm_lts_state c);
      cc_nowr : forall m, In m (MS.tm_queue c) -> ~ is_wr_inv (untag (MS.ts_event m));
      cc_pool : forall e, In e (MS.tm_calls c) -> ccell11 (MS.ce_cell (F2 slx) e) ->
        exists r, In r (MS.tm_queue c) /\ MS.ts_owner r = MS.call_key e /\ is_res11 (untag (MS.ts_event r));
    }.

    Lemma ccinv_step c ev c' :
      CCInv c -> MS.module_step_tagged VF RelaxedHoareCompLin.idF ev c c' ->
      (forall e, In e (RelaxedGSim.overlay_events [ev]) -> ~ is_wr_inv e) ->
      CCInv c' /\ (forall e, In e (RelaxedGSim.overlay_events [ev]) -> ~ is_res11 e).
    Proof.
      intros Hi Hst. revert Hi.
      destruct Hst as [t h op q pool queue used trace ret Hfc Hm Hft | cand q q' pool queue queue' used Hsel Hlts
                      | t h op ret q pool pool' queue used Hfin Hdone]; intros Hi Hw.
      - assert (Hop : ~ is_wr_inv (Build_ThreadEvent t (@InvEv (F2 slx) h op))) by (apply Hw; left; reflexivity).
        destruct (RelaxedHoareCompLin.cc_trace (F := F2 slx) t op trace ret Hm) as (h' & ->).
        split.
        + constructor; cbn [MS.tm_lts_state MS.tm_queue MS.tm_calls].
          * exact (cc_ok _ Hi).
          * intros m Hm'. apply in_app_or in Hm' as [Hm' | Hm']; [exact (cc_nowr _ Hi m Hm') |].
            cbn in Hm'. destruct Hm' as [<- | [<- | []]]; cbn; [exact Hop | exact (fun H => H)].
          * intros e [<- | He] H11.
            -- exists (MS.Build_TaggedScheduledEvent (t, h) (RelaxedHoareCompLin.cc_res_ev t h' op ret)).
               split; [apply in_or_app; right; right; left; reflexivity |]. split; [reflexivity | exact H11].
            -- destruct (cc_pool _ Hi e He H11) as (r & Hr & Ho & Hr11).
               exists r. split; [apply in_or_app; left; exact Hr | auto].
        + intros e [<- | []]. cbn. exact (fun H => H).
      - destruct (MS.select_frontier_tagged_split _ _ _ Hsel) as (pre & post & Hq & Hq' & _).
        assert (Hin : In cand queue) by (rewrite Hq; apply in_or_app; right; left; reflexivity).
        destruct (ei_ok_step _ _ _ (cc_ok _ Hi) (cc_nowr _ Hi cand Hin) Hlts) as [Hok Hn11].
        split.
        + constructor; cbn [MS.tm_lts_state MS.tm_queue MS.tm_calls].
          * exact Hok.
          * intros m Hm. apply (cc_nowr _ Hi m). rewrite Hq. rewrite Hq' in Hm.
            apply in_app_or in Hm as [Hm | Hm]; apply in_or_app; [left | right; right]; exact Hm.
          * intros e He H11. destruct (cc_pool _ Hi e He H11) as (r & Hr & Ho & Hr11).
            exists r. split; [| auto]. rewrite Hq'. rewrite Hq in Hr.
            apply in_app_or in Hr as [Hr | [<- | Hr]];
              [apply in_or_app; left; exact Hr | exfalso; exact (Hn11 Hr11) | apply in_or_app; right; exact Hr].
        + intros e [].
      - assert (Hn11 : ~ is_res11 (Build_ThreadEvent t (@ResEv (F2 slx) h op ret))).
        { intros H11. destruct (cc_pool _ Hi _ (fin_source _ _ _ _ _ _ Hfin) H11) as (r & Hr & Ho & _).
          apply Hdone. apply in_map_iff. exists r. split; [exact Ho | exact Hr]. }
        split.
        + constructor; cbn [MS.tm_lts_state MS.tm_queue MS.tm_calls].
          * exact (cc_ok _ Hi).
          * exact (cc_nowr _ Hi).
          * intros e He H11. destruct (fin_active _ _ _ _ _ _ Hfin e He) as [Hd | Hin].
            -- rewrite Hd in H11. destruct H11.
            -- exact (cc_pool _ Hi e Hin H11).
        + intros e [<- | []]. exact Hn11.
    Qed.

    Lemma ccinv_exec c evs c' :
      CCInv c -> MS.module_execution_tagged VF RelaxedHoareCompLin.idF c evs c' ->
      (forall e, In e (RelaxedGSim.overlay_events evs) -> ~ is_wr_inv e) ->
      CCInv c' /\ (forall e, In e (RelaxedGSim.overlay_events evs) -> ~ is_res11 e).
    Proof.
      intros Hi Hex. revert Hi. induction Hex as [c | c1 c2 c3 ev evs Hst Hex IH]; intros Hi Hw.
      - split; [exact Hi | intros e []].
      - assert (Hsplit : forall e, In e (RelaxedGSim.overlay_events (ev :: evs)) <->
                           In e (RelaxedGSim.overlay_events [ev]) \/ In e (RelaxedGSim.overlay_events evs)).
        { intros e. unfold RelaxedGSim.overlay_events. cbn. rewrite app_nil_r.
          split; [apply in_app_or | apply in_or_app]. }
        destruct (ccinv_step c1 ev c2 Hi Hst (fun e He => Hw e (proj2 (Hsplit e) (or_introl He)))) as [Hi2 Ho2].
        destruct (IH Hi2 (fun e He => Hw e (proj2 (Hsplit e) (or_intror He)))) as [Hi3 Ho3].
        split; [exact Hi3 |]. intros e He. apply Hsplit in He as [He | He]; [exact (Ho2 e He) | exact (Ho3 e He)].
    Qed.

    (** Copy-cat traces of [EI δF] without a write invocation have no
        read returning (1,1). *)
    Lemma cc_no_thin_air u :
      RelaxedHoareCompLin.RTraces VF (A0, []) u ->
      (forall e, In e u -> ~ is_wr_inv e) -> forall e, In e u -> ~ is_res11 e.
    Proof.
      intros (evs & c & Hex & <-) Hw.
      assert (Hi0 : CCInv (MS.initial_tagged_module VF (A0, []))).
      { constructor; cbn.
        - split; [reflexivity | intros o []].
        - intros m [].
        - intros e []. }
      exact (proj2 (ccinv_exec _ _ _ Hi0 Hex Hw)).
    Qed.
  End CopyCat.

  Lemma lra_no_thin_air tw :
    NoThinAir (RelaxedHoareLayer.ModLTS (RelaxedHoareSpec.EI (F := E_L) δS) (M2w slx tw))
      (@MS.initial_tagged_module E_L (F2 slx) (RelaxedHoareSpec.EI (F := E_L) δS) (regs0, [])).
  Proof.
    intros u v Hp Hw.
    assert (Hm : RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := E_L) δS) (M2w slx tw) (regs0, []) u)
      by (apply RelaxedHoareLayer.modlts_paths; exists v; exact Hp).
    exact (cc_no_thin_air u (RelaxedHoareSLLRARead.sllra_complin slx tw (fun _ _ H => H) u Hm) Hw).
  Qed.

  (** [oota_client] over the SeqLock module over per-instance LRA memory:
      no call returns (1,1), for every writer map [tw]. *)
  Theorem oota_client_no_11_lra tw s :
    RelaxedHoareCompLin.MTraces (RelaxedHoareLayer.ModLTS (RelaxedHoareSpec.EI (F := E_L) δS) (M2w slx tw))
      oota_client (@MS.initial_tagged_module E_L (F2 slx) (RelaxedHoareSpec.EI (F := E_L) δS) (regs0, [])) s ->
    forall e, In e s -> ~ client_res11 e.
  Proof. exact (oota_client_never_11 _ _ (lra_no_thin_air tw) s). Qed.

  Corollary oota_client_no_oota_lra tw s :
    RelaxedHoareCompLin.MTraces (RelaxedHoareLayer.ModLTS (RelaxedHoareSpec.EI (F := E_L) δS) (M2w slx tw))
      oota_client (@MS.initial_tagged_module E_L (F2 slx) (RelaxedHoareSpec.EI (F := E_L) δS) (regs0, [])) s ->
    ~ exists t1 h1 t2 h2,
        In (Build_ThreadEvent t1 (@ResEv FC h1 (cl 2 1) (1, 1))) s /\
        In (Build_ThreadEvent t2 (@ResEv FC h2 (cl 1 2) (1, 1))) s.
  Proof. intros Hm (t1 & h1 & t2 & h2 & H1 & _). exact (oota_client_no_11_lra tw s Hm _ H1 eq_refl). Qed.

  (** ** Non-vacuity of the negatives

      [oota_client] has complete executions, over the specification and
      over the LRA module, in which both calls read (0,0) and do not
      write; and its (1,1) branch, which writes, has a method run.  So
      [oota_client_no_11] and [oota_client_no_11_lra] exclude a reachable
      branch by scheduling, not an empty set of traces. *)

  Definition oc00 (t1 t2 : tid) : list (ThreadEvent FC) :=
    [Build_ThreadEvent t2 (@InvEv FC 0 (cl 1 2)); Build_ThreadEvent t1 (@InvEv FC 1 (cl 2 1));
     Build_ThreadEvent t1 (@ResEv FC 1 (cl 2 1) (0, 0)); Build_ThreadEvent t2 (@ResEv FC 0 (cl 1 2) (0, 0))].

  Definition u00 (t1 t2 : tid) : list (ThreadEvent (F2 slx)) :=
    [Build_ThreadEvent t2 (@InvEv (F2 slx) 0 (fR 2)); Build_ThreadEvent t2 (@ResEv (F2 slx) 0 (fR 2) (0, 0));
     Build_ThreadEvent t1 (@InvEv (F2 slx) 2 (fR 1)); Build_ThreadEvent t1 (@ResEv (F2 slx) 2 (fR 1) (0, 0))].

  Lemma pair11_00 : pair11 (0, 0) = false.
  Proof. reflexivity. Qed.

  Lemma oota_prod00 t i j h :
    exists tr, program_produces_tagged t (oota_client (cl i j) t) tr (0, 0) /\
      map untag tr = [Build_ThreadEvent t (@InvEv (F2 slx) h (fR j));
                      Build_ThreadEvent t (@ResEv (F2 slx) h (fR j) (0, 0))].
  Proof.
    eexists. split; [eexists; split |].
    - unfold initial_program. cbn [oota_client].
      ex_step h (0, 0). rewrite pair11_00. ex_done.
    - constructor. repeat constructor.
    - reflexivity.
  Qed.

  (** The (1,1) branch of [oota_client] has a run (with its tagged write). *)
  Lemma oota_prod11 t i j h :
    exists tr, program_produces_tagged t (oota_client (cl i j) t) tr (1, 1) /\
      map untag tr = [Build_ThreadEvent t (@InvEv (F2 slx) h (fR j));
                      Build_ThreadEvent t (@ResEv (F2 slx) h (fR j) (1, 1));
                      Build_ThreadEvent t (@InvEv (F2 slx) (h + 1) (fW i 1 1));
                      Build_ThreadEvent t (@ResEv (F2 slx) (h + 1) (fW i 1 1) tt)].
  Proof.
    eexists. split; [eexists; split |].
    - unfold initial_program. cbn [oota_client].
      ex_step h (1, 1). rewrite pair11_11. ex_step (h + 1) tt. ex_done.
    - constructor. repeat constructor.
    - reflexivity.
  Qed.

  Theorem oota_00_gen (V : LTS (F2 slx)) (v0 v' : State V) t1 t2 :
    t1 <> t2 -> RelaxedGSim.vf_path V v0 (u00 t1 t2) v' ->
    RelaxedHoareCompLin.MTraces V oota_client v0 (oc00 t1 t2).
  Proof.
    intros Ht12 Hp. unfold u00 in Hp.
    apply path_cons_inv in Hp as (v1 & S1 & Hp). apply path_cons_inv in Hp as (v2 & S2 & Hp).
    apply path_cons_inv in Hp as (v3 & S3 & Hp). apply path_cons_inv in Hp as (v4 & S4 & _).
    destruct (oota_prod00 t2 1 2 0) as (tr2 & Hp2 & Hm2).
    destruct (oota_prod00 t1 2 1 2) as (tr1 & Hp1 & Hm1).
    destruct tr2 as [|x0 [|x1 [|x2 tr2]]]; try discriminate Hm2.
    pose proof Hm2 as Hm2'. injection Hm2' as X0 X1.
    destruct tr1 as [|y0 [|y1 [|y2 tr1]]]; try discriminate Hm1.
    pose proof Hm1 as Hm1'. injection Hm1' as Y0 Y1.
    do 2 eexists. split.
    - eapply MS.tagged_module_execution_cons.
      { eapply MS.tagged_invoke with (t := t2) (h := 0); [intros [] | exact Hp2 |].
        rewrite Hm2. split; [cbn; repeat constructor; cbn; intuition discriminate | intros key _ []]. }
      eapply MS.tagged_module_execution_cons.
      { eapply MS.tagged_invoke with (t := t1) (h := 1); [fresh_call | exact Hp1 |].
        rewrite Hm1. split; [cbn; repeat constructor; cbn; intuition discriminate |].
        intros key Hk Hu. fresh_used Hk Hu. }
      cbn [app MS.schedule_trace_tagged map].
      m_step (ck t2 0) x0 m_here ltac:(lts_ok S1).
      m_step (ck t2 0) x1 m_here ltac:(lts_ok S2).
      m_step (ck t1 1) y0 m_here ltac:(lts_ok S3).
      m_step (ck t1 1) y1 m_here ltac:(lts_ok S4).
      m_return (cl 2 1).
      m_return (cl 1 2).
      apply MS.tagged_module_execution_refl.
    - reflexivity.
  Qed.

  Lemma u00_ei t1 t2 :
    exists v', RelaxedGSim.vf_path (RelaxedHoareSpec.EI (F := F2 slx) δF) (A0, []) (u00 t1 t2) v'.
  Proof.
    eexists. unfold u00.
    do 4 (econstructor; [first [ei_inv | ei_res (@nil (RelaxedTraceLin.Op (F2 slx)))] |]). constructor.
  Qed.

  Theorem oota_client_nonvac_ei t1 t2 :
    t1 <> t2 ->
    RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := F2 slx) δF) oota_client (A0, []) (oc00 t1 t2).
  Proof.
    intros Ht. destruct (u00_ei t1 t2) as (v' & Hp). exact (oota_00_gen _ _ v' t1 t2 Ht Hp).
  Qed.

  Lemma u00_lra tw t1 t2 :
    RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := E_L) δS) (M2w slx tw) (regs0, []) (u00 t1 t2).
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
      m_step (sk slx t2 0) x0 m_here ei_inv. m_step (sk slx t2 0) x1 m_here res0L.
      m_step (sk slx t2 0) x2 m_here ei_inv. m_step (sk slx t2 0) x3 m_here res0L.
      m_step (sk slx t2 0) x4 m_here ei_inv. m_step (sk slx t2 0) x5 m_here res0L.
      m_step (sk slx t2 0) x6 m_here ei_inv. m_step (sk slx t2 0) x7 m_here res0L.
      m_return (fR 2).
      eapply MS.tagged_module_execution_cons.
      { eapply MS.tagged_invoke with (t := t1) (h := 2); [fresh_call | exact Hpr1 |].
        rewrite Hmr1. split; [cbn; repeat constructor; cbn; intuition discriminate |].
        intros key Hk Hu. fresh_used Hk Hu. }
      cbn [app MS.schedule_trace_tagged map].
      m_step (sk slx t1 2) r0 m_here ei_inv. m_step (sk slx t1 2) r1 m_here res0L.
      m_step (sk slx t1 2) r2 m_here ei_inv. m_step (sk slx t1 2) r3 m_here res0L.
      m_step (sk slx t1 2) r4 m_here ei_inv. m_step (sk slx t1 2) r5 m_here res0L.
      m_step (sk slx t1 2) r6 m_here ei_inv. m_step (sk slx t1 2) r7 m_here res0L.
      m_return (fR 1).
      apply MS.tagged_module_execution_refl.
    - reflexivity.
  Qed.

  Theorem oota_client_nonvac_lra tw t1 t2 :
    t1 <> t2 ->
    RelaxedHoareCompLin.MTraces (RelaxedHoareLayer.ModLTS (RelaxedHoareSpec.EI (F := E_L) δS) (M2w slx tw))
      oota_client (@MS.initial_tagged_module E_L (F2 slx) (RelaxedHoareSpec.EI (F := E_L) δS) (regs0, []))
      (oc00 t1 t2).
  Proof.
    intros Ht. destruct (proj2 (RelaxedHoareLayer.modlts_paths _ _ _ _) (u00_lra tw t1 t2)) as (v' & Hp).
    exact (oota_00_gen _ _ v' t1 t2 Ht Hp).
  Qed.

End RelaxedHoareSLLRAOOTA.
