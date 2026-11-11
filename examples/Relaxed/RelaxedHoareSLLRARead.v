(** * RelaxedHoareSLLRARead: the RLHL derivation of the SeqLock reader over
      per-instance LRA memory, the main theorem and its corollaries

    Plan: [.rocq-review/tasks/RLHL-seqlock-lra.md] §2 (proof design),
    §3 (targets) and §4 steps 5-6 (the read half, the main theorem, the
    negatives).  This file ports [RelaxedHoareSL2Read] ("RLHL in full":
    every method is a [MethodProvable] derivation through
    [run_method_provable]/[rp_run]; no direct [MethodSem] proof, no
    renaming shortcut) to the program of [RelaxedHoareSLLRAProg].  The
    frozen [Isl]/[Rsl]/[Gsl]/[Osl]/[Qrd] ([RelaxedHoareSLLRAInv]), their
    lifts [IslV]/[RslV]/[GslV]/[QrdV] and the reader kit (Parts 5-6 of
    [RelaxedHoareSLLRAInvLog]), the write derivation
    ([RelaxedHoareSLLRAWrite]) and the LB execution
    ([RelaxedHoareSLLRAExec]) are used unchanged.  This file only adds.

    The reader [rnext i] (no call is tagged):
    [s <- rd Sq_i; a <- rd Sx_i; c <- rd Sy_i; s' <- rd Sq_i;
     if rok s s' then ret (a, c) else loop], where
    [rok s s' = even s && (s =? s')].

    ** Main results
    - [read_provable_v si tw Hsi : SLLRAReadV si tw], for every [tw] and
      every [si ⊇ slx].  For every thread [t] and instance [i] it gives a
      syntactic derivation
      [MethodProvable IslV RslV GslV (M2w si tw) t (fR i) (Osl tw t (fR i))
       (fun h r s => QrdV (t, h) i r s /\ True)]
      over [VE := EIhlv δS], [VF := EI δF], through
      [RelaxedHoareSLLRAInvLog.sllra_read_run_provable_v] (hence
      [run_method_provable], [rp_run], [RProvable_coind]) with the machine
      invariant [rinv]; every [RunStepOK] is discharged by [rstep_ok].
      [read_provable_vti] is the same for fixed [t] and [i].
    - [sllra_main : sllra_prov_target_v] (the derivation-carrying target
      of [RelaxedHoareSLLRAInvLog]), from [read_provable_v] and
      [RelaxedHoareSLLRAWrite.write_provable] through
      [RelaxedHoareSLLRAInvLog.sllra_v_of_methods].  For every
      [si ⊇ slx] and every [tw] there are [I], [R], [G] (namely [IslV],
      [RslV], [GslV]) with [MethodProvable] derivations of every method
      over [EIhlv δS], and [RLHL2Hyps] over [EIhlv δS] for [M2w si tw].
    - [sllra_complin : sllra_complin_target].  For every [si ⊇ slx],
      [RCompLin (M2w si tw) (EI δS) (regs0, []) (EI δF) (A0, [])]: every
      overlay trace of the module, complete or not, is a trace of the
      copy-cat over the sequential specification.
    - [sllra_rel_lin : sllra_relin_target].  Every complete trace of
      [M2w si tw] over [EI δS] is relaxed-linearizable at [si], for every
      [si ⊇ slx].
    - Part 10: [rlhl2_v_of_reads_inst] (the premise of
      [RelaxedHoareSLLRAWrite.rlhl2_v_of_reads] discharged);
      [sllra_complin_unguarded], [sllra_rel_lin_unguarded] (P1 as a
      precondition for the unguarded [M2 si]).
    - Part 11 (load buffering):
      - [sllra_lb_trace_rel_lin]: the cross-SeqLock LB trace
        [RelaxedHoareSL2Exec.lb2_trace si t1 t2] is a complete trace of
        [M2w si tw] ([RelaxedHoareSLLRAExec.lbx_exec]; [t1 ≠ t2],
        [tw 1 = t2], [tw 2 = t1]) and is relaxed-linearizable at every
        [si ⊇ slx], by [sllra_rel_lin];
      - [sllra_no_rlhl2v_slRA]: for every [si ⊆ slRA] and every [tw] with
        [tw 1 ≠ tw 2], no [I], [R], [G] satisfy [RLHL2Hyps] over
        [EIhlv δS] for [M2w si tw] (soundness
        [RelaxedHoareLog.rlhl_eihlv_rel_lin] would make the LB trace
        relaxed-linearizable at [si], which
        [RelaxedHoareSLLRAExec.lbx_not_rel_lin_slRA] refutes); instances
        [sllra_no_rlhl2v_empty] (∅) and [sllra_no_rlhl2v_slRA_self]
        ([slRA]); [sllra_slx_vs_slRA] puts the positive at [slx] and the
        negative at [slRA] side by side.

    ** The derivation
    - Positions.  Call [c] of a run has its invocation slot at [2 c] and
      its response slot at [2 c + 1].  Iteration [m] is calls
      [4 m .. 4 m + 3] (G, X, Y, T: [rd Sq_i], [rd Sx_i], [rd Sy_i], the
      final [rd Sq_i]), at positions [8 m .. 8 m + 7].  The calls of any
      run, for any number of iterations, are a prefix of this pattern
      ([RCallsR]: call [c] has operation [rop (c mod 4)] and no tag).
    - The own dag (Part 2), from [RelaxedHoareRun.dprec_run].  All calls
      are reads of instance [i], and reads of one instance never cross
      ([RelaxedHoareSLLRAProg.rd_rd_blocking]; [nsi_all]).  So every pair
      of invocations has a direct (F2) edge ([dp_inv]), every invocation
      precedes every later slot ([bef_inv], [bef_pos]), and no edge leaves
      a response ([res_no_out], [res_bef]: there is no tag).
    - Slots (Part 4).  The slot at position [j] is [rslot L j ev].  Its
      start, in-edges, post and guarantee are determined by [j mod 8], by
      its event (own handle and value), and by the handles of the
      iteration's G, X, Y and the value of G's response, read from the
      events [L] below [j] ([ghat], [gvat]).  [SlotsOK]: every slot of the
      context is canonical.  The in-edges that carry facts ([FE]):
      - [T] of the previous iteration [-> G]: [KHas];
      - [G -> X], [G -> Y]: [EdgeG], [KHas];
      - [X -> T], [Y -> T]: [EdgeD], [KHas];
      - [T ->] its response: [PkgT] or "owns an [rd Sq_i]", only when the
        response value validates.
      The posts are the kit's; a read's response logs its value ([KRd]).
    - Guarantees: [GslV k] at G and at T (each may be the linearization
      point); [liftGL (GslFix k)] at X and Y; [liftGL (GslRes k)] at the
      responses.
    - Interference: one lemma, [rnew], gives every [NewSlotOK].  Each
      assertion has a stability class ([kcls]):
      - 0 (logged values): stable under every own guarantee;
      - 1 ([KHas], with [EdgeG]/[EdgeD]): stable under [GslFix] and
        [GslRes];
      - 2 ([PkgT] or "owns an [rd Sq_i]"): stable under [GslRes] only.
      The order fact [fe_le] shows that no G or T invocation lies strictly
      between the ends of a fact edge, and that every invocation before
      the target of the class-2 edge precedes its source.  So every
      [ns_if_new_in] premise is a stability fact or is refuted by the order
      ([bef_pos]).  Every [ns_if_old_*] premise about an older invocation
      slot is refuted by [bef_pos]; the only older non-invocation slot with
      a non-[True] in-edge is a validating final response, and [NoLoop]
      (the completed iterations did not validate) excludes it.
    - Updates (Part 5): one per position, each an instance of a kit lemma
      by [evupdate_conseq]: [rd_G_update_weak], [rd_X_update],
      [rd_Y_update], [rd_T_update], [rd_resT_update],
      [rd_res_logged_update].
    - One call (Part 6, [rcall]): [RunCallOK] from the two updates, as in
      SL2Read (the invocation slot is checked in the run context completed
      by a dummy response, [rsar_inh]).
    - The loop and the return (Part 7).  [rinv st cs Γ H]: [RCallsR cs];
      [SlotsOK Γ]; [NoLoop]; the position in the iteration
      ([length cs mod 4]) matches the machine state; the values carried by
      the state are the values of the response slots at the corresponding
      positions.  [rclose]: [Close] by [close_done]; the [fin]s are
      nontrivial only at the four response slots of the validating (last)
      iteration, at positions [2 |cs| - 8 .. 2 |cs| - 1] ([rfin]);
      [bw_sum] is [RelaxedHoareSLLRAInvLog.sl_read_close_rd] (the logged
      values of the four reads, with the keys of the package by
      [hat_pair]; [rok s s' = true] from [rinv]; [PkgT] or "owns an
      [rd Sq_i]", the latter turned into [¬ NoOwn] by [owns_not_noown]).
      The footprint [Osl] ([RdShape]) is [rdshape_calls].

    ** Changes from [RelaxedHoareSL2Read]
    - No parameter [rc]; the underlay is [E_L]; [IE t h o].  The read
      section and every result that depends on the linearization point
      take [Hsi : si ⊇ slx] (SL2: [si ⊇ slRA]).
    - Four calls per iteration instead of six (no [rmb]); positions
      modulo 8 instead of 12.  [rop], [RCallsR], [rin_k], [rpost_k],
      [FE], [rguar_q], [rinv], [rfin], [chunk4] (SL2: [chunk6]) are
      re-indexed.
    - The own dag is total on invocations: [nsi_rmb_l], [nsi_rmb_r],
      [nsi_ord] and [dp_ord] are replaced by [nsi_all] and [dp_inv];
      [bef_inv] and [bef_pos] lose the [rd Sx_i]/[rd Sy_i] exception.
      New: [res_no_out], [res_bef].
    - Slot kinds: [RKA], [RKN], [RKB] are gone (no [rmb], no [RecNB]);
      [RKG] loses its [KRecNB] conjunct.  The linearization point moved
      from [rmb_b] to the final [rd Sq_i], so T's post ([RKT1]) is
      [rd_T_update]'s [PkgT ∨ KOwns k (isRdSq i)], and the class-2 in-edge
      is only [T ->] its response ([rin_cls2] gives [q = 7]; SL2 also had
      [B -> T]).  [rin_fe1] (needed in SL2 to exclude the [RecNB] edge
      [G -> B]) is not needed.
    - [upd_A], [upd_B], [upd_res_rmb] are dropped; [upd_G] uses
      [rd_G_update_weak] (guarantee [GslV], premise [Hsi]: the first
      [rd Sq_i] may be the linearization point on paths the ghost does not
      follow, the role of SL2's [rmb_a]); [upd_T] uses the LP instance
      [rd_T_update].
    - [rnew]'s [ns_if_old_in] needs no case analysis on the new slot's
      guarantee (every older invocation precedes it).
    - Part 9: [sl2_main], [sl2_complin], [sl2_rel_lin] become [sllra_main],
      [sllra_complin], [sllra_rel_lin].  [lb2_not_trace_rd] is inverted:
      LB is a trace here ([sllra_lb_trace_rel_lin]).  [sl2_no_mp] and
      [sbo_not_trace_rd] have no counterpart: MP is allowed for
      overlapping calls (see Design), and [sbo_not_trace_rd] is an
      [slRA] fact.  New: the negatives of Part 11.

    ** K / S / P / R
    - K (Print Assumptions, Rocq 9.2.0, 2026-11-10): 64 of the 73
      [Lemma]/[Theorem]/[Corollary] results are closed under the global
      context, among them [read_provable_v], [read_provable_vti], [rnew],
      [rcall], [rclose], [rstep_ok], [sllra_main] and
      [rlhl2_v_of_reads_inst].
      - [sllra_complin] and [sllra_complin_unguarded] use
        [Classical_Prop.classic], inherited from
        [RelaxedHoareCompLin.rlhl_complin_ei] through
        [RelaxedHoareLog.rlhl_complin_eihlv].
      - [sllra_rel_lin], [sllra_rel_lin_unguarded],
        [sllra_lb_trace_rel_lin], [sllra_no_rlhl2v_slRA],
        [sllra_no_rlhl2v_empty], [sllra_no_rlhl2v_slRA_self] and
        [sllra_slx_vs_slRA] use [classic] and
        [Eqdep.Eq_rect_eq.eq_rect_eq], the latter inherited from
        [RelaxedGSim.gsim_rel_lin] through [cc_rel_lin]
        ([RelaxedHoareLog.rlhl_eihlv_rel_lin]).
      No proof here uses an axiom directly; there is no [vm_compute] or
      [native_compute].
    - S: [read_provable_v] and [sllra_main] hold for every [tw] and every
      [si ⊇ slx].  [slx] is used only at the linearization points: the
      read's ([rd_G_update_weak], [rd_T_update], through
      [RelaxedHoareSLLRAInv.isl_read_lp]) and the write's
      ([RelaxedHoareSLLRAWrite.write_provable]).  No irreflexivity of
      [si] is assumed (the plan's class "[si ⊇ slx], irreflexive on each
      instance" is a subclass).  [sllra_complin] is [RCompLin] over the
      plain [EI δS] (every trace, complete or not); [sllra_rel_lin] is
      relaxed linearizability of every complete trace.  The negatives hold for every [si ⊆ slRA] and
      every [tw] with [tw 1 ≠ tw 2]; they negate the [RLHL2Hyps] over
      [EIhlv δS] from [((((regs0, []), []), []))], for all [I], [R], [G].
      Scope, as stated in [RelaxedHoareSLLRAProg]:
      - the underlay is the sequential, multi-copy-atomic register file
        with the relation [sindep] (the tensor ⊗_i LRA[L_i] with [Local]
        modes, encoded as one signature);
      - the overlay specification is effect-at-invocation [EI δF];
      - one writer per instance (P1: writes on other threads diverge; the
        precondition form for the unguarded [M2] is
        [sllra_complin_unguarded]);
      - the writer reuses the value of its opening read for its closing
        increment (cached [v]).
      The derivations are over the history presentation [EIhlv]; the
      conclusions are over [EI δS] ([RelaxedHoareLog.loglift_ei]).
    - P: the technical report, App. app:rlhl-lra-proof
      (Appendix/rlhl-lra-seqlock.tex), which states [sllra_main],
      [sllra_complin] and [sllra_rel_lin] for every overlay relation
      containing I_× ([slx]), and the negative
      [RelaxedHoareSLLRAMP.sllra_no_rlhl2v_slRA_any]; App.
      app:rlhl-lra-litmus for load buffering.  The design is the proposal
      [Claude outputs/lra-seqlock-proposal-2026-11-10.md] of the paper
      repository.  The rules are the mechanized RLHL of [RelaxedHoare] in
      the run-interpreter form of [RelaxedHoareRun]; the history
      presentation restores the underlay projection of the paper's proof
      state (as in SL2Read).
    - R: reviewer W1 (the abstract claim that the RLHL SeqLock allows LB).
      [sllra_lb_trace_rel_lin] and [sllra_slx_vs_slRA] are the
      RLHL-verified form of that claim for this object, with the scope
      above: LB is a complete trace of the module, RLHL proves the module
      relaxed-linearizable at [slx], and no RLHL proof exists at any
      [si ⊆ slRA] when [tw 1 ≠ tw 2] ([sllra_no_rlhl2v_slRA]); for every
      [tw], see [RelaxedHoareSLLRAMP.sllra_no_rlhl2v_slRA_any].  The
      object is verified directly, as one module over one signature,
      independently of the composition theorem (paper Prop. 5.7).

    ** Design
    - The read's linearization point is chosen through the ghost (the
      final [rd Sq_i] after which the read owns no [rd Sq_i]): the
      single-possibility, ghost-prophetic linearization point of SL2Read
      (future-dependent; sound by run-to-completion).
    - The run-context order facts ([bef_inv], [bef_pos], [res_bef],
      [hat_pair], [fe_kin_edge]) are proved for the reader's call
      pattern, for any number of iterations.
    - MP is allowed for overlapping calls (SL2 excludes it,
      [sl2_no_mp]).  [RelaxedHoareSLLRAMP] gives MP executions on the
      writer side and on the reader side.  Both are complete module
      traces, both are relaxed-linearizable at every [si ⊇ slx], and
      neither is relaxed-linearizable under any relation inside [slsi].
      This follows from the all-[Local] modes, which give no
      cross-instance order to overlapping calls of one thread.  A client
      that waits excludes MP ([RelaxedHoareSLLRAMP.sllra_no_waiting_mp]). *)

From Stdlib Require Import List Bool Arith.PeanoNat PArith.PArith micromega.Lia Relations.Relation_Operators.
Require Import models.EffectSignatures.
Require Import models.RelaxedSignature.
Require Import models.LinCCAL.
Require Import models.simlin.RelaxedLTS.
Require Import models.simlin.RelaxedLang.
Require Import models.simlin.RelaxedSemantics.
Require Import models.simlin.RelaxedModuleSemantics.
Require Import models.simlin.RelaxedPossibility.
Require Import models.simlin.RelaxedTraceLin.
Require Import models.view.PrefixView.
Require Import models.simlin.RelaxedHoareBase.
Require Import models.simlin.RelaxedHoareDag.
Require Import models.simlin.RelaxedHoare.
Require Import models.simlin.RelaxedHoareSound.
Require Import models.simlin.RelaxedHoareSpec.
Require Import models.simlin.RelaxedHoareCompLin.
Require Import models.simlin.RelaxedHoareCompLinSpec.
Require Import models.simlin.RelaxedHoareInherit.
Require Import models.simlin.RelaxedHoareRun.
Require Import models.simlin.RelaxedHoareReady.
Require Import models.simlin.RelaxedHoareLog.
Require Import examples.Relaxed.RelaxedHoareSL2Prog.
Require Import examples.Relaxed.RelaxedHoareSLLRAProg.
Require Import examples.Relaxed.RelaxedHoareSLLRAInv.
Require Import examples.Relaxed.RelaxedHoareSLLRAInvLog.
Require Import examples.Relaxed.RelaxedHoareSLLRAWrite.
Require Import examples.Relaxed.RelaxedHoareSLLRAExec.
Require examples.Relaxed.RelaxedHoareSL2Exec.

Import ListNotations.

Module RelaxedHoareSLLRARead.
  Import LinCCALBase.
  Import RelaxedSig.
  Import RelaxedLTSSpec.
  Import RelaxedLang.
  Import RelaxedSemantics.
  Import RelaxedModuleSemantics.
  Import RelaxedPossibility.
  Import RelaxedHoareCompLinSpec.
  Import RelaxedHoareBase.
  Import RelaxedHoareDag.
  Import RelaxedHoare.
  Import RelaxedHoareSound.
  Import RelaxedHoareRun.
  Import RelaxedHoareReady.
  Import RelaxedHoareLog.
  Import RelaxedHoareSLLRAProg.
  Import RelaxedHoareSLLRAInv.
  Import RelaxedHoareSLLRAInvLog.

  (** ** Part 0. Arithmetic: division and remainder by a constant *)

  (** [lia] does not reason about [x mod c] and [x / c]; [dlia] first
      replaces each such term by a fresh variable constrained by
      [x = c * (x / c) + x mod c] and [x mod c < c]. *)
  Ltac dm1 x c :=
    let r := fresh "r" in let q := fresh "q" in
    pose proof (Nat.div_mod_eq x c); pose proof (Nat.mod_upper_bound x c ltac:(discriminate));
    set (r := x mod c) in *; set (q := x / c) in *; clearbody r q.

  Ltac divmod := repeat match goal with
    | H : context [?x mod ?c] |- _ => dm1 x c
    | |- context [?x mod ?c] => dm1 x c
    | H : context [?x / ?c] |- _ => dm1 x c
    | |- context [?x / ?c] => dm1 x c
    end.

  Ltac dlia := divmod; lia.

  (** ** Part 1. Events by position *)

  Section Acc.
    Local Abbreviation ES := E_L.

    (** The value of a response of [o]: the result of a read, [0]
        otherwise. *)
    Definition sval (o : SOp) : sar o -> nat :=
      match o as o0 return sar o0 -> nat with sRd _ => fun r => r | _ => fun _ => 0 end.

    Definition evh (e : TaggedEvent ES) : nat := event_handle (te_ev ES (untag e)).

    Definition evv (e : TaggedEvent ES) : nat :=
      match te_ev ES (untag e) with ResEv _ o r => sval o r | InvEv _ _ => 0 end.

    (** The handle and the value of the event at position [p]. *)
    Definition hat (L : list (TaggedEvent ES)) (p : nat) : nat :=
      match nth_error L p with Some e => evh e | None => 0 end.

    Definition vat (L : list (TaggedEvent ES)) (p : nat) : nat :=
      match nth_error L p with Some e => evv e | None => 0 end.

    (** The same, read only below position [j] (what a slot appended at
        position [j] can see). *)
    Definition ghat (L : list (TaggedEvent ES)) (j p : nat) : nat := if p <? j then hat L p else 0.
    Definition gvat (L : list (TaggedEvent ES)) (j p : nat) : nat := if p <? j then vat L p else 0.

    Lemma hat_app (L L' : list (TaggedEvent ES)) p : p < length L -> hat (L ++ L') p = hat L p.
    Proof. intros Hp. unfold hat. rewrite nth_error_app1 by exact Hp. reflexivity. Qed.

    Lemma vat_app (L L' : list (TaggedEvent ES)) p : p < length L -> vat (L ++ L') p = vat L p.
    Proof. intros Hp. unfold vat. rewrite nth_error_app1 by exact Hp. reflexivity. Qed.

    Lemma ghat_app (L L' : list (TaggedEvent ES)) j p : j <= length L -> ghat (L ++ L') j p = ghat L j p.
    Proof.
      intros Hj. unfold ghat. destruct (Nat.ltb_spec p j); [apply hat_app; lia | reflexivity].
    Qed.

    Lemma gvat_app (L L' : list (TaggedEvent ES)) j p : j <= length L -> gvat (L ++ L') j p = gvat L j p.
    Proof.
      intros Hj. unfold gvat. destruct (Nat.ltb_spec p j); [apply vat_app; lia | reflexivity].
    Qed.

    Lemma ghat_lt (L : list (TaggedEvent ES)) j p : p < j -> ghat L j p = hat L p.
    Proof. intros Hp. unfold ghat. destruct (Nat.ltb_spec p j); [reflexivity | lia]. Qed.

    Lemma gvat_lt (L : list (TaggedEvent ES)) j p : p < j -> gvat L j p = vat L p.
    Proof. intros Hp. unfold gvat. destruct (Nat.ltb_spec p j); [reflexivity | lia]. Qed.

    Lemma hat_evs {F} {VE : LTS ES} {VF : LTS F} (Γ : list (Slot VE VF)) p sp :
      nth_error Γ p = Some sp -> hat (evs Γ) p = evh (sl_ev sp).
    Proof. intros Hp. unfold hat. rewrite nth_error_evs, Hp. reflexivity. Qed.

    Lemma vat_evs {F} {VE : LTS ES} {VF : LTS F} (Γ : list (Slot VE VF)) p sp :
      nth_error Γ p = Some sp -> vat (evs Γ) p = evv (sl_ev sp).
    Proof. intros Hp. unfold vat. rewrite nth_error_evs, Hp. reflexivity. Qed.
  End Acc.

  (** ** Part 2. The calls of the reader and its dependency dag *)

  Section Dag.
    Context (si : FOp -> FOp -> Prop) (i : nat).

    Local Abbreviation ES := E_L.
    Local Abbreviation FS := (F2 si).
    Local Abbreviation V := (EIhlv (E := E_L) δS).
    Local Abbreviation VF := (RelaxedHoareSpec.EI (F := F2 si) δF).

    (** The operation of the [c]-th call of the reader is [rop (c mod 4)]:
        an iteration is [rd Sq_i; rd Sx_i; rd Sy_i; rd Sq_i]. *)
    Definition rop (q : nat) : SOp :=
      match q with 0 => sRd (Sq i) | 1 => sRd (Sx i) | 2 => sRd (Sy i) | _ => sRd (Sq i) end.

    (** The calls [cs] of a run of the reader (any number of iterations):
        the [c]-th has operation [rop (c mod 4)] and no tag. *)
    Definition RCallsR (cs : list (RCall ES)) : Prop :=
      forall c x, nth_error cs c = Some x -> rc_op x = rop (c mod 4) /\ rc_dix x = [].

    Lemma rcalls_nil : RCallsR [].
    Proof. intros c x Hc. destruct c; discriminate. Qed.

    Lemma rcalls_snoc cs hu : RCallsR cs -> RCallsR (cs ++ [@mkRCall ES hu (rop (length cs mod 4)) []]).
    Proof.
      intros Hr c x Hc. destruct (nth_error_snoc_cases _ _ _ _ Hc) as [(_ & Hc') | (-> & ->)]; [exact (Hr c x Hc') |].
      split; reflexivity.
    Qed.

    (** Every call of the reader is a read of instance [i]. *)
    Lemma rop_rd q : exists l, rop q = sRd l /\ linst l = i.
    Proof. destruct q as [|[|[|q]]]; cbn [rop]; eexists; split; reflexivity. Qed.

    (** No two calls of the reader are semi-independent: reads of one
        instance never cross ([RelaxedHoareSLLRAProg.rd_rd_blocking]). *)
    Lemma nsi_all qa qj : ~ sindep (rop qa) (rop qj).
    Proof.
      destruct (rop_rd qa) as (la & -> & Ea). destruct (rop_rd qj) as (lj & -> & Ej).
      apply rd_rd_blocking. congruence.
    Qed.

    Section Ctx.
      Context (k : CallKey FS).

      (** An (F2) edge between the invocations of any two calls [a < j]. *)
      Lemma dp_inv (Γ : list (Slot V VF)) H cs a j :
        RunCtx k Γ H cs -> RCallsR cs -> a < j -> j < length cs -> dprec (evs Γ) (2 * a) (2 * j).
      Proof.
        intros Hc Hr Ha Hj.
        destruct (nth_error cs j) as [c |] eqn:Ej; [| apply nth_error_None in Ej; lia].
        destruct (nth_error cs a) as [ca |] eqn:Ea; [| apply nth_error_None in Ea; lia].
        apply (proj2 (dprec_run k Γ H cs (2 * a) (2 * j) Hc)).
        exists j, c. split; [exact Ej |]. left. split; [reflexivity |].
        exists a, ca. split; [exact Ea |]. split; [exact Ha |]. left. split; [reflexivity |].
        rewrite (proj1 (Hr a ca Ea)), (proj1 (Hr j c Ej)). apply nsi_all.
      Qed.

      (** The edge from an invocation to its own response. *)
      Lemma dp_res (Γ : list (Slot V VF)) H cs j : RunCtx k Γ H cs -> j < length cs -> dprec (evs Γ) (2 * j) (S (2 * j)).
      Proof.
        intros Hc Hj. destruct (nth_error cs j) as [c |] eqn:Ej; [| apply nth_error_None in Ej; lia].
        apply (proj2 (dprec_run k Γ H cs (2 * j) (S (2 * j)) Hc)).
        exists j, c. split; [exact Ej |]. right. split; reflexivity.
      Qed.

      (** Every pair of invocations is ordered (unlike SL2, where an
          [rd Sx_i] did not precede the next [rd Sy_i]). *)
      Lemma bef_inv (Γ : list (Slot V VF)) H cs a j :
        RunCtx k Γ H cs -> RCallsR cs -> a <= j -> j < length cs -> before (evs Γ) (2 * a) (2 * j).
      Proof.
        intros Hc Hr Haj Hj. destruct (Nat.eq_dec a j) as [-> | Hne]; [apply before_refl |].
        apply before_dprec. apply (dp_inv Γ H cs a j Hc Hr); lia.
      Qed.

      (** The same, by slot position: an invocation slot [y] precedes
          every later slot [n]. *)
      Lemma bef_pos (Γ : list (Slot V VF)) H cs y n :
        RunCtx k Γ H cs -> RCallsR cs -> y mod 2 = 0 -> y <= n -> n < length Γ -> before (evs Γ) y n.
      Proof.
        intros Hc Hr Hy Hyn Hn. pose proof (runctx_len k Γ H cs Hc) as Hl.
        assert (Ha : exists a, y = 2 * a) by (exists (y / 2); dlia). destruct Ha as [a ->].
        assert (Hj : exists j, n = 2 * j \/ n = S (2 * j)) by (exists (n / 2); dlia).
        destruct Hj as [j [-> | ->]].
        - apply (bef_inv Γ H cs a j Hc Hr); lia.
        - apply (before_step _ _ (2 * j)); [| apply (dp_res Γ H cs j Hc); lia].
          apply (bef_inv Γ H cs a j Hc Hr); lia.
      Qed.

      (** No edge leaves a response slot: the reader's calls carry no tag,
          and (F2) edges join invocations only. *)
      Lemma res_no_out (Γ : list (Slot V VF)) H cs j n :
        RunCtx k Γ H cs -> RCallsR cs -> ~ dprec (evs Γ) (S (2 * j)) n.
      Proof.
        intros Hc Hr Hd. apply (proj1 (dprec_run k Γ H cs (S (2 * j)) n Hc)) in Hd.
        destruct Hd as (j' & c & Hj' & [(_ & a & ca & Ha & _ & [(E & _) | (_ & Hin)]) | (_ & E)]).
        - lia.
        - rewrite (proj2 (Hr j' c Hj')) in Hin. destruct Hin.
        - lia.
      Qed.

      (** So a response precedes only itself.  (Not used below: the
          interference premises against responses are discharged by
          stability under [GslRes], not by the order.) *)
      Lemma res_bef (Γ : list (Slot V VF)) H cs j n :
        RunCtx k Γ H cs -> RCallsR cs -> before (evs Γ) (S (2 * j)) n -> n = S (2 * j).
      Proof.
        intros Hc Hr Hb. induction Hb as [| y z Hyz Hb IH]; [reflexivity |].
        subst y. exfalso. exact (res_no_out Γ H cs j z Hc Hr Hyz).
      Qed.

      (** The invocation and the response of one call have the same handle. *)
      Lemma hat_pair (Γ : list (Slot V VF)) H cs j :
        RunCtx k Γ H cs -> j < length cs -> hat (evs Γ) (2 * j) = hat (evs Γ) (S (2 * j)).
      Proof.
        intros Hc Hj. destruct (nth_error cs j) as [c |] eqn:Ej; [| apply nth_error_None in Ej; lia].
        destruct (runctx_inv_at k Γ H cs j c Hc Ej) as (s1 & H1 & E1 & _).
        destruct (runctx_res_at k Γ H cs j c Hc Ej) as (s2 & v & H2 & E2).
        rewrite (hat_evs Γ _ _ H1), (hat_evs Γ _ _ H2). unfold evh. rewrite E1, E2. reflexivity.
      Qed.
    End Ctx.
  End Dag.

  (** ** Part 3. Slot kinds, in-edges and the order facts they need *)

  (** The kinds of slot assertions (interpreted by [ka] below). *)
  Inductive RK : Type :=
  | RKT                                     (* True *)
  | RKH                                     (* KHas: the read is in the pool *)
  | RKG (hG : nat)                          (* post of the first rd Sq_i: EdgeG *)
  | RKX (hG hX : nat)                       (* post of rd Sx_i: EdgeD *)
  | RKY (hG hY : nat)                       (* post of rd Sy_i: EdgeD *)
  | RKT1 (hG hX hY hT : nat)                (* post of the final rd Sq_i: PkgT or owns an rd Sq_i *)
  | RKF (hG hX hY hT : nat)                 (* PkgT or owns an rd Sq_i *)
  | RKFR (hG hX hY hT v : nat)              (* the same, and the logged value of the final read *)
  | RKR (l : SLoc) (hu v : nat).            (* a logged read value *)

  (** Stability class: 0 under every own guarantee, 1 under every
      guarantee that keeps the possibility, 2 only under guarantees that
      also keep the ghost. *)
  Definition kcls (x : RK) : nat :=
    match x with
    | RKT | RKR _ _ _ => 0
    | RKH | RKG _ | RKX _ _ | RKY _ _ => 1
    | RKT1 _ _ _ _ | RKF _ _ _ _ | RKFR _ _ _ _ _ => 2
    end.

  Lemma rk_triv (x : RK) : x = RKT \/ x <> RKT.
  Proof. destruct x; [left; reflexivity | right; discriminate ..]. Qed.

  (** The in-edge into the slot at position [j] (position [q = j mod 8]
      in its iteration, which starts at [b]) from position [d].  The
      parameters are the handles of the iteration's first [rd Sq_i]
      ([hG]), [rd Sx_i] ([hX]), [rd Sy_i] ([hY]), the value [sv] of the
      first [rd Sq_i], and the slot's own handle [hO] and value [vO]. *)
  Definition rin_k (q j b hG hX hY sv hO vO d : nat) : RK :=
    match q with
    | 0 => if (0 <? j) && (d =? j - 2) then RKH else RKT
    | 2 | 4 => if d =? b then RKG hG else RKT
    | 6 => if d =? b + 2 then RKX hG hX else if d =? b + 4 then RKY hG hY else RKT
    | 7 => if (d =? b + 6) && rok sv vO then RKF hG hX hY hO else RKT
    | _ => RKT
    end.

  (** The postcondition of the slot at position [q] of an iteration. *)
  Definition rpost_k (i q hG hX hY sv hO vO : nat) : RK :=
    match q with
    | 0 => RKG hO
    | 1 => RKR (Sq i) hO vO
    | 2 => RKX hG hO
    | 3 => RKR (Sx i) hO vO
    | 4 => RKY hG hO
    | 5 => RKR (Sy i) hO vO
    | 6 => RKT1 hG hX hY hO
    | 7 => if rok sv vO then RKFR hG hX hY hO vO else RKR (Sq i) hO vO
    | _ => RKT
    end.

  (** The in-edges that carry a fact. *)
  Definition FE (q j b d : nat) : Prop :=
    (q = 0 /\ 0 < j /\ d = j - 2) \/ ((q = 2 \/ q = 4) /\ d = b) \/
    (q = 6 /\ (d = b + 2 \/ d = b + 4)) \/ (q = 7 /\ d = b + 6).

  Ltac eqb_cases H :=
    repeat match type of H with
           | context [?a =? ?b] => destruct (Nat.eqb_spec a b)
           | context [?a <? ?b] => destruct (Nat.ltb_spec a b)
           | context [rok ?a ?b] => destruct (rok a b) eqn:?
           end; cbn in H.

  Lemma rin_fe q j b hG hX hY sv hO vO d : rin_k q j b hG hX hY sv hO vO d <> RKT -> FE q j b d.
  Proof.
    unfold rin_k, FE. intros Hne.
    destruct q as [|[|[|[|[|[|[|[|q]]]]]]]]; eqb_cases Hne;
      try (exfalso; apply Hne; reflexivity); lia.
  Qed.

  Lemma rin_cls2 q j b hG hX hY sv hO vO d : kcls (rin_k q j b hG hX hY sv hO vO d) = 2 -> q = 7.
  Proof.
    unfold rin_k. intros Hne.
    destruct q as [|[|[|[|[|[|[|[|q]]]]]]]]; eqb_cases Hne; cbn in Hne; lia.
  Qed.

  Lemma rin_q7 j b hG hX hY sv hO vO d : rin_k 7 j b hG hX hY sv hO vO d <> RKT -> rok sv vO = true.
  Proof. unfold rin_k. intros Hne. destruct (rok sv vO); [reflexivity |]. rewrite andb_false_r in Hne. contradiction. Qed.

  (** Order facts on the fact-carrying edges: no first or final
      [rd Sq_i] (the slots that may be the linearization point) lies
      strictly between source and target, and before the final read's
      response no invocation does. *)
  Lemma fe_le n d g :
    FE (n mod 8) n (n - n mod 8) d -> g < n ->
    (g mod 8 = 0 \/ g mod 8 = 6 \/ (n mod 8 = 7 /\ g mod 2 = 0)) ->
    g <= d /\ d mod 2 = 0 /\ d < n.
  Proof. unfold FE. intros. dlia. Qed.

  Lemma fe_inv n d :
    FE (n mod 8) n (n - n mod 8) d -> n mod 8 <> 7 -> exists a j, n = 2 * j /\ d = 2 * a /\ a < j.
  Proof. unfold FE. intros H1 H2. exists (d / 2), (n / 2). dlia. Qed.

  Lemma fe_res n d : FE (n mod 8) n (n - n mod 8) d -> n mod 8 = 7 -> exists j, n = S (2 * j) /\ d = 2 * j.
  Proof. unfold FE. intros H1 H2. exists (n / 2). dlia. Qed.

  Lemma fe_d n d : FE (n mod 8) n (n - n mod 8) d -> d < n /\ d mod 2 = 0.
  Proof. unfold FE. intros. dlia. Qed.

  Lemma fe_kin_edge si i (k : CallKey (F2 si)) (Γx : list (Slot (EIhlv (E := E_L) δS) (RelaxedHoareSpec.EI (F := F2 si) δF)))
      Hx csx n d :
    RunCtx k Γx Hx csx -> RCallsR i csx -> n < length Γx -> FE (n mod 8) n (n - n mod 8) d -> dprec (evs Γx) d n.
  Proof.
    intros Hc Hr Hn Hfe. pose proof (runctx_len k Γx Hx csx Hc) as Hl.
    destruct (Nat.eq_dec (n mod 8) 7) as [E7 | N7].
    - destruct (fe_res n d Hfe E7) as (j & -> & ->). apply (dp_res si k Γx Hx csx j Hc). lia.
    - destruct (fe_inv n d Hfe N7) as (a & j & -> & -> & Haj). apply (dp_inv si i k Γx Hx csx a j Hc Hr Haj). lia.
  Qed.

  (** *** The footprint of a finished run: [RdShape] *)

  Fixpoint chunk4 (l : list nat) : list (nat * nat * nat * nat) :=
    match l with
    | a :: b :: c :: d :: r => (a, b, c, d) :: chunk4 r
    | _ => []
    end.

  Lemma rcalls_shift4 i (c0 c1 c2 c3 : RCall E_L) rest :
    RCallsR i (c0 :: c1 :: c2 :: c3 :: rest) -> RCallsR i rest.
  Proof.
    intros Hr c x Hx. destruct (Hr (4 + c) x Hx) as [Ho Hd]. split; [| exact Hd].
    rewrite Ho. f_equal. dlia.
  Qed.

  Lemma chunk4_calls (t : tid) i n : forall cs : list (RCall E_L),
    length cs = 4 * n -> RCallsR i cs ->
    map (fun c => Build_ThreadEvent t (@InvEv E_L (rc_h c) (rc_op c))) cs =
      flat_map (rd_iter t i) (chunk4 (map rc_h cs)) /\
    flat_map hs_list (chunk4 (map rc_h cs)) = map rc_h cs.
  Proof.
    induction n as [| n IH]; intros cs Hl Hr.
    - destruct cs; [split; reflexivity | discriminate Hl].
    - destruct cs as [| c0 [| c1 [| c2 [| c3 rest]]]]; cbn in Hl; try lia.
      destruct (IH rest ltac:(lia) (rcalls_shift4 i c0 c1 c2 c3 rest Hr)) as [E1 E2].
      cbn [map chunk4 flat_map rd_iter hs_list app].
      rewrite (proj1 (Hr 0 c0 eq_refl)), (proj1 (Hr 1 c1 eq_refl)), (proj1 (Hr 2 c2 eq_refl)),
        (proj1 (Hr 3 c3 eq_refl)).
      rewrite E1, E2. split; reflexivity.
  Qed.

  Lemma rdshape_calls (t : tid) i (cs : list (RCall E_L)) :
    RCallsR i cs -> length cs mod 4 = 0 -> 0 < length cs -> NoDup (map rc_h cs) ->
    RdShape t i (map (fun c => Build_ThreadEvent t (@InvEv E_L (rc_h c) (rc_op c))) cs).
  Proof.
    intros Hr Hm Hp Hnd.
    destruct (chunk4_calls t i (length cs / 4) cs ltac:(dlia) Hr) as [E1 E2].
    exists (chunk4 (map rc_h cs)). split; [| split; [rewrite E2; exact Hnd | exact E1]].
    destruct cs as [| c0 [| c1 [| c2 [| c3 rest]]]]; cbn in Hp, Hm |- *; try lia; discriminate.
  Qed.

  (** ** Part 4. The slots of a read call *)

  Section Read.
    Context (si : FOp -> FOp -> Prop) (tw : nat -> tid).
    Context (Hsi : forall o o', slx o o' -> si o o').
    Context (t : tid) (i : nat).

    Local Abbreviation ES := E_L.
    Local Abbreviation FS := (F2 si).
    Local Abbreviation V := (EIhlv (E := E_L) δS).
    Local Abbreviation VF := (RelaxedHoareSpec.EI (F := F2 si) δF).
    Local Abbreviation IV := (IslV si tw).
    Local Abbreviation RV := (RslV si).
    Local Abbreviation GV := (GslV si).

    Section Call.
      Context (h : nat).
      Local Abbreviation k := (@pair tid (handle FS) t h).
      Local Abbreviation Pinit := (PostInvoke IV k (fR i) (Osl tw t (fR i) h)).

      (** *** The assertions *)

      Definition KH : Assn V VF := KHas si k (fR i).

      Definition ka (x : RK) : Assn V VF :=
        match x with
        | RKT => fun _ => True
        | RKH => KH
        | RKG hG => fun s => EdgeG si i (t, hG) s /\ KH s
        | RKX hG hX => fun s => EdgeD si i (t, hG) (t, hX) (Sx i) fst s /\ KH s
        | RKY hG hY => fun s => EdgeD si i (t, hG) (t, hY) (Sy i) snd s /\ KH s
        | RKT1 hG hX hY hT =>
            fun s => (PkgT si k i (t, hG) (t, hX) (t, hY) (t, hT) s \/ liftA (KOwns si k (isRdSq i)) s) /\ KH s
        | RKF hG hX hY hT => fun s => PkgT si k i (t, hG) (t, hX) (t, hY) (t, hT) s \/ liftA (KOwns si k (isRdSq i)) s
        | RKFR hG hX hY hT v =>
            fun s => (PkgT si k i (t, hG) (t, hX) (t, hY) (t, hT) s \/ liftA (KOwns si k (isRdSq i)) s) /\
                     KRd si (t, hT) (Sq i) v s
        | RKR l hu v => KRd si (t, hu) l v
        end.

      (** *** The guarantees: [GslV] at the two [rd Sq_i] of an iteration
          (each may be the linearization point), a guarantee keeping the
          possibility ([GslFix]) at the data reads, and one keeping also
          the ghost ([GslRes]) at the responses. *)
      Definition GN : PRel V VF := liftGL (GslFix si k).
      Definition GR : PRel V VF := liftGL (GslRes si k).

      Definition rguar_q (q : nat) : PRel V VF :=
        match q with 0 | 6 => GV k | 1 | 3 | 5 | 7 => GR | _ => GN end.

      Lemma rguar_gv q s s' : rguar_q q s s' -> GV k s s'.
      Proof.
        do 8 (destruct q as [| q]; [cbn [rguar_q]; first [exact (fun H => H) | apply gslfixV_gslV | apply gslresV_gslV] |]).
        cbn [rguar_q]. apply gslfixV_gslV.
      Qed.

      Lemma rguar_pos n :
        (rguar_q (n mod 8) = GV k /\ (n mod 8 = 0 \/ n mod 8 = 6)) \/
        (rguar_q (n mod 8) = GR /\ n mod 2 = 1) \/
        (rguar_q (n mod 8) = GN /\ n mod 2 = 0 /\ n mod 8 <> 0 /\ n mod 8 <> 6).
      Proof.
        assert (Hm : n mod 8 < 8) by (apply Nat.mod_upper_bound; discriminate).
        assert (H2 : n mod 2 = (n mod 8) mod 2) by dlia. rewrite H2.
        destruct (n mod 8) as [|[|[|[|[|[|[|[|q]]]]]]]]; cbn [rguar_q];
          first [ left; split; [reflexivity | lia] | right; left; split; reflexivity
                | right; right; split; [reflexivity | split; [reflexivity | lia]] | lia ].
      Qed.

      (** *** Stability *)

      Lemma ka_stable_r x : Stable IV (RV k) (ka x).
      Proof.
        destruct x; cbn [ka]; unfold KH;
          repeat first [ apply Stable_and | apply Stable_or_v | apply Stable_true
                       | apply khas_stable_r | apply edgeG_stable_r | apply edgeD_stable_r
                       | apply pkgT_stable_r | apply kownsV_stable_r | apply krd_stable_r ].
      Qed.

      Lemma ka_stable_gr x : Stable IV GR (ka x).
      Proof.
        destruct x; cbn [ka]; unfold KH, GR;
          repeat first [ apply Stable_and | apply Stable_or_v | apply Stable_true
                       | apply pkgT_stable_res | apply kownsV_stable_res | apply krd_stable
                       | apply (stable_res_of_fix si tw k);
                         first [ apply khas_stable_fix
                               | apply stable_g_of_fix; first [ apply edgeG_stable_g | apply edgeD_stable_g ] ] ].
      Qed.

      Lemma ka_stable_gn x : kcls x <= 1 -> Stable IV GN (ka x).
      Proof.
        destruct x; cbn [kcls]; intros Hx; try lia; cbn [ka]; unfold KH, GN;
          repeat first [ apply Stable_and | apply Stable_true | apply krd_stable | apply khas_stable_fix
                       | apply stable_g_of_fix; first [ apply edgeG_stable_g | apply edgeD_stable_g ] ].
      Qed.

      Lemma ka_stable_gv x : kcls x = 0 -> Stable IV (GV k) (ka x).
      Proof.
        destruct x; cbn [kcls]; intros Hx; try lia; cbn [ka];
          first [ apply Stable_true | apply krd_stable_g ].
      Qed.

      (** *** The canonical slots *)

      (** The start of the first call: the read is in the pool. *)
      Definition rstart (j : nat) : Assn V VF := if j =? 0 then KH else fun _ => True.

      (** The slot at position [j] (invocation of call [c] at [2 c], its
          response at [2 c + 1]; iteration [j / 8] starts at
          [j - j mod 8]), with event [ev], appended after the events
          [L]. *)
      Definition rslot (L : list (TaggedEvent ES)) (j : nat) (ev : TaggedEvent ES) : Slot V VF :=
        mkSlot ev (rstart j)
          (fun d => ka (rin_k (j mod 8) j (j - j mod 8) (ghat L j (j - j mod 8)) (ghat L j (j - j mod 8 + 2))
                          (ghat L j (j - j mod 8 + 4)) (gvat L j (j - j mod 8 + 1)) (evh ev) (evv ev) d))
          (ka (rpost_k i (j mod 8) (ghat L j (j - j mod 8)) (ghat L j (j - j mod 8 + 2))
                 (ghat L j (j - j mod 8 + 4)) (gvat L j (j - j mod 8 + 1)) (evh ev) (evv ev)))
          (rguar_q (j mod 8)).

      (** Every slot is the canonical one for its position. *)
      Definition SlotsOK (Γ : list (Slot V VF)) : Prop :=
        forall j sj, nth_error Γ j = Some sj -> sj = rslot (evs Γ) j (sl_ev sj).

      (** The iterations whose final response is below [N] did not
          validate (the machine looped): the in-edge of that response is
          [True]. *)
      Definition NoLoop (Γ : list (Slot V VF)) (N : nat) : Prop :=
        forall y, y < N -> y mod 8 = 7 -> rok (vat (evs Γ) (y - 6)) (vat (evs Γ) y) = false.

      Lemma rslot_app L L' j ev : j <= length L -> rslot (L ++ L') j ev = rslot L j ev.
      Proof. intros Hj. unfold rslot. rewrite !ghat_app, !gvat_app by exact Hj. reflexivity. Qed.

      Lemma slotsok_nil : SlotsOK [].
      Proof. intros j sj Hj. destruct j; discriminate. Qed.

      Lemma slotsok_snoc Γ ev : SlotsOK Γ -> SlotsOK (Γ ++ [rslot (evs Γ) (length Γ) ev]).
      Proof.
        intros Hok j sj Hj. rewrite evs_app.
        destruct (nth_error_snoc_cases _ _ _ _ Hj) as [(Hlt & Hj') | (-> & ->)].
        - rewrite rslot_app by (rewrite length_evs; lia). exact (Hok j sj Hj').
        - rewrite rslot_app by (rewrite length_evs; lia). reflexivity.
      Qed.

      Lemma noloop_nil : NoLoop [] 0.
      Proof. intros y Hy. lia. Qed.

      Lemma noloop_snoc Γ sl N : NoLoop Γ N -> N <= length Γ -> NoLoop (Γ ++ [sl]) N.
      Proof.
        intros Hn HN y Hy Hq. rewrite evs_app, !vat_app by (rewrite length_evs; lia). exact (Hn y Hy Hq).
      Qed.

      Lemma noloop_ext Γ N N' : NoLoop Γ N -> (forall y, N <= y < N' -> y mod 8 <> 7) -> NoLoop Γ N'.
      Proof.
        intros Hn Hx y Hy Hq. destruct (Nat.lt_ge_cases y N) as [Hl | Hl]; [exact (Hn y Hl Hq) |].
        exfalso. exact (Hx y ltac:(lia) Hq).
      Qed.

      Lemma noloop_add Γ N N' :
        NoLoop Γ N -> (forall y, N <= y < N' -> y mod 8 = 7 -> rok (vat (evs Γ) (y - 6)) (vat (evs Γ) y) = false) ->
        NoLoop Γ N'.
      Proof.
        intros Hn Hx y Hy Hq. destruct (Nat.lt_ge_cases y N) as [Hl | Hl]; [exact (Hn y Hl Hq) |].
        exact (Hx y ltac:(lia) Hq).
      Qed.

      (** What the call knows at its start. *)
      Lemma pinit_kh : Impl IV Pinit KH.
      Proof.
        intros s _ Hp. destruct (postinvoke_lift (LogOK (E := ES) δS) (Isl si tw) k (fR i) _ s Hp) as [Hp' _].
        destruct (pinit_facts si tw t h (fR i) (dropS s) Hp') as [(A & Pf & P & Hpp & Hl) _].
        exists A, Pf, P. split; [exact Hpp |]. exists (@ls_inv FS (fR i)). split; [exact Hl | reflexivity].
      Qed.

      (** The postcondition of the source of a fact edge implies the
          in-edge (parameters read at the two positions agree). *)
      Lemma ka_eq x y : x = y -> Impl IV (ka x) (ka y).
      Proof. intros -> s _ H. exact H. Qed.

      Ltac eqb_simpl := repeat match goal with
        | |- context [?a =? ?b] => first [ rewrite (proj2 (Nat.eqb_eq a b)) by dlia | rewrite (proj2 (Nat.eqb_neq a b)) by dlia ]
        | |- context [?a <? ?b] => first [ rewrite (proj2 (Nat.ltb_lt a b)) by dlia | rewrite (proj2 (Nat.ltb_ge a b)) by dlia ]
        end; cbn [andb].

      Lemma est_in (L : list (TaggedEvent ES)) n d (evd ev : TaggedEvent ES) :
        FE (n mod 8) n (n - n mod 8) d -> hat L d = evh evd -> (n mod 8 = 7 -> evh evd = evh ev) ->
        Impl IV (ka (rpost_k i (d mod 8) (ghat L d (d - d mod 8)) (ghat L d (d - d mod 8 + 2))
                       (ghat L d (d - d mod 8 + 4)) (gvat L d (d - d mod 8 + 1)) (evh evd) (evv evd)))
                (ka (rin_k (n mod 8) n (n - n mod 8) (ghat L n (n - n mod 8)) (ghat L n (n - n mod 8 + 2))
                       (ghat L n (n - n mod 8 + 4)) (gvat L n (n - n mod 8 + 1)) (evh ev) (evv ev) d)).
      Proof.
        intros Hfe Hed H7. pose proof (fe_d n d Hfe) as [Hdn _].
        assert (Hb : exists b, b = n - n mod 8 /\ b mod 8 = 0 /\ b <= n) by (exists (n - n mod 8); dlia).
        destruct Hb as (b & Eb & Hb0 & Hbn). rewrite <- Eb in *. unfold FE in Hfe.
        destruct Hfe as [(Hq & Hn0 & ->) | [([Hq | Hq] & ->) | [(Hq & [-> | ->]) | (Hq & ->)]]];
          rewrite Hq in *.
        - (* T_{m-1} -> G_m *)
          replace ((n - 2) mod 8) with 6 by dlia. cbn [rpost_k rin_k]. eqb_simpl.
          intros s _ [_ H]. exact H.
        - (* G -> X *)
          rewrite Hb0. cbn [rpost_k rin_k]. eqb_simpl.
          apply ka_eq. f_equal. rewrite ghat_lt by lia. symmetry. exact Hed.
        - (* G -> Y *)
          rewrite Hb0. cbn [rpost_k rin_k]. eqb_simpl.
          apply ka_eq. f_equal. rewrite ghat_lt by lia. symmetry. exact Hed.
        - (* X -> T *)
          replace ((b + 2) mod 8) with 2 by dlia. cbn [rpost_k rin_k]. eqb_simpl.
          apply ka_eq. rewrite !ghat_lt by lia. rewrite Hed. f_equal. f_equal. lia.
        - (* Y -> T *)
          replace ((b + 4) mod 8) with 4 by dlia. cbn [rpost_k rin_k]. eqb_simpl.
          apply ka_eq. rewrite !ghat_lt by lia. rewrite Hed. f_equal. f_equal. lia.
        - (* T -> its response *)
          replace ((b + 6) mod 8) with 6 by dlia. cbn [rpost_k rin_k]. eqb_simpl.
          destruct (rok _ _); [| intros s _ _; exact Logic.I].
          rewrite !ghat_lt by lia. rewrite <- (H7 eq_refl).
          replace (b + 6 - 6) with b by lia. intros s _ [H _]. exact H.
      Qed.

      (** *** One lemma for every [NewSlotOK]

          A slot [rslot (evs Γ) (length Γ) ev] appended to a context of
          canonical slots satisfies [NewSlotOK], given its event update
          from its start and all its in-edges.  [Γx] is a run context of
          the reader extending [Γ ++ [sl]]: the order facts are read off it
          ([fe_kin_edge], [bef_pos]).  The interference premises hold by
          the stability classes of the assertions and by the order facts
          [fe_le]; every [ns_if_old_*] premise about an invocation slot is
          refuted by [bef_pos] (every invocation precedes every later
          slot). *)
      Lemma rnew (Γ : list (Slot V VF)) (ev : TaggedEvent ES) (Γx : list (Slot V VF)) (Hx : FutureStore ES)
          (csx : list (RCall ES)) (rest : list (Slot V VF)) :
        RunCtx k Γx Hx csx -> RCallsR i csx -> Γx = (Γ ++ [rslot (evs Γ) (length Γ) ev]) ++ rest ->
        SlotsOK Γ -> NoLoop Γ (length Γ) ->
        EvUpdate IV (sl_guar (rslot (evs Γ) (length Γ) ev)) k (untag ev)
          (fun s => sl_start (rslot (evs Γ) (length Γ) ev) s /\ forall d, sl_in (rslot (evs Γ) (length Γ) ev) d s)
          (sl_post (rslot (evs Γ) (length Γ) ev)) ->
        NewSlotOK IV RV GV k Pinit Γ (rslot (evs Γ) (length Γ) ev).
      Proof.
        intros Hc Hr HΓx Hok Hnl Hupd.
        pose proof (runctx_len k Γx Hx csx Hc) as Hlen.
        assert (Hlx : length Γ < length Γx) by (rewrite HΓx, !length_app; cbn; lia).
        assert (Hbx : forall a b, b <= length Γ -> before (evs Γx) a b ->
                        before (evs (Γ ++ [rslot (evs Γ) (length Γ) ev])) a b).
        { intros a b Hb Hbf. rewrite HΓx, evs_app in Hbf.
          apply (before_app_iff (evs (Γ ++ [rslot (evs Γ) (length Γ) ev])) (evs rest) a b) in Hbf; [exact Hbf | rewrite length_evs, length_app; cbn; lia]. }
        assert (Hbo : forall a b, b < length Γ -> before (evs Γx) a b -> before (evs Γ) a b).
        { intros a b Hb Hbf. apply Hbx in Hbf; [| lia]. rewrite evs_app in Hbf.
          apply (before_app_iff (evs Γ) (evs [rslot (evs Γ) (length Γ) ev]) a b) in Hbf; [exact Hbf | rewrite length_evs; exact Hb]. }
        assert (Hdx : forall a b, b <= length Γ -> dprec (evs Γx) a b ->
                        dprec (evs (Γ ++ [rslot (evs Γ) (length Γ) ev])) a b).
        { intros a b Hb Hd. rewrite HΓx, evs_app in Hd.
          apply (dprec_app_iff (evs (Γ ++ [rslot (evs Γ) (length Γ) ev])) (evs rest) a b) in Hd; [exact Hd | rewrite length_evs, length_app; cbn; lia]. }
        assert (Hevx : evs Γx = evs Γ ++ ev :: evs rest) by (rewrite HΓx, !evs_app, <- app_assoc; reflexivity).
        assert (Hhat : forall p, p < length Γ -> hat (evs Γx) p = hat (evs Γ) p).
        { intros p Hp. rewrite Hevx. apply hat_app. rewrite length_evs. exact Hp. }
        assert (Hhn : hat (evs Γx) (length Γ) = evh ev).
        { rewrite Hevx. unfold hat. rewrite nth_error_app2 by (rewrite length_evs; lia).
          rewrite length_evs, Nat.sub_diag. reflexivity. }
        assert (Hjn : forall j sj, nth_error Γ j = Some sj -> j < length Γ)
          by (intros j sj Hj; apply nth_error_Some; rewrite Hj; discriminate).
        (* the in-edge kind of the new slot *)
        set (xin := fun d => rin_k (length Γ mod 8) (length Γ) (length Γ - length Γ mod 8)
                               (ghat (evs Γ) (length Γ) (length Γ - length Γ mod 8))
                               (ghat (evs Γ) (length Γ) (length Γ - length Γ mod 8 + 2))
                               (ghat (evs Γ) (length Γ) (length Γ - length Γ mod 8 + 4))
                               (gvat (evs Γ) (length Γ) (length Γ - length Γ mod 8 + 1)) (evh ev) (evv ev) d).
        assert (Hin : forall d, sl_in (rslot (evs Γ) (length Γ) ev) d = ka (xin d)) by reflexivity.
        constructor.
        - (* ns_guar *) intros s s' Hg. exact (rguar_gv _ s s' Hg).
        - (* ns_update *)
          intros σ p γ γ' [Hst Hpre] HI Hge σ' Hs. apply (Hupd σ p γ γ'); [| exact HI | exact Hge | exact Hs].
          split; [exact Hst |]. intros d. rewrite Hin.
          destruct (rk_triv (xin d)) as [E | Hne]; [rewrite E; exact Logic.I |].
          rewrite <- Hin. apply Hpre. apply Hdx; [lia |]. apply (fe_kin_edge si i k Γx Hx csx); [exact Hc | exact Hr | exact Hlx |].
          exact (rin_fe _ _ _ _ _ _ _ _ _ _ Hne).
        - (* ns_est_start *)
          cbn [rslot sl_start]. unfold rstart. destruct (length Γ =? 0); [exact pinit_kh | intros s _ _; exact Logic.I].
        - (* ns_est_in *)
          intros d sd Hd Hsd. rewrite Hin. rewrite (Hok d sd Hsd). cbn [rslot sl_post].
          destruct (rk_triv (xin d)) as [E | Hne]; [rewrite E; intros s _ _; exact Logic.I |].
          pose proof (rin_fe _ _ _ _ _ _ _ _ _ _ Hne) as Hfe.
          pose proof (Hjn d sd Hsd) as Hdn.
          assert (Hed : hat (evs Γ) d = evh (sl_ev sd)) by exact (hat_evs Γ d sd Hsd).
          apply est_in; [exact Hfe | exact Hed |].
          intros E7. destruct (fe_res _ _ Hfe E7) as (j & Hnj & ->).
          rewrite <- Hed, <- (Hhat (2 * j)) by lia. rewrite (hat_pair si k Γx Hx csx j Hc) by lia.
          rewrite <- Hnj. exact Hhn.
        - (* ns_R_start *)
          cbn [rslot sl_start]. unfold rstart. destruct (length Γ =? 0); [apply khas_stable_r | apply Stable_true].
        - (* ns_R_in *) intros d _. rewrite Hin. apply ka_stable_r.
        - (* ns_if_new_start *)
          intros g sg Hg. cbn [rslot sl_start]. unfold rstart.
          destruct (Nat.eqb_spec (length Γ) 0) as [E | _]; [| apply Stable_true].
          apply length_zero_iff_nil in E. subst Γ. destruct g; discriminate Hg.
        - (* ns_if_new_in *)
          intros d g sg Hd Hg Hnb. rewrite Hin. rewrite (Hok g sg Hg). cbn [rslot sl_guar].
          pose proof (Hjn g sg Hg) as Hgn.
          destruct (rk_triv (xin d)) as [E | Hne]; [rewrite E; apply Stable_true |].
          pose proof (rin_fe _ _ _ _ _ _ _ _ _ _ Hne) as Hfe.
          assert (Hbef : (g mod 8 = 0 \/ g mod 8 = 6 \/ (length Γ mod 8 = 7 /\ g mod 2 = 0)) -> False).
          { intros Hcase. destruct (fe_le (length Γ) d g Hfe Hgn Hcase) as (Hgd & Hde & Hdn).
            apply Hnb. apply Hbo; [exact Hdn |].
            apply (bef_pos si i k Γx Hx csx g d Hc Hr); [| exact Hgd | lia].
            destruct Hcase as [E | [E | [_ E]]]; [dlia | dlia | exact E]. }
          destruct (rguar_pos g) as [(-> & Hg06) | [(-> & _) | (-> & Hg2 & _)]].
          + exfalso. apply Hbef. destruct Hg06; auto.
          + apply ka_stable_gr.
          + destruct (Nat.le_gt_cases (kcls (xin d)) 1) as [L1 | G1]; [exact (ka_stable_gn _ L1) |].
            assert (E2 : kcls (xin d) = 2) by (destruct (xin d); cbn in G1 |- *; lia).
            exfalso. apply Hbef. right; right. split; [exact (rin_cls2 _ _ _ _ _ _ _ _ _ _ E2) | exact Hg2].
        - (* ns_if_old_start *)
          intros y sy Hy Hnb. rewrite (Hok y sy Hy). cbn [rslot sl_start sl_guar]. unfold rstart.
          destruct (Nat.eqb_spec y 0) as [-> | _]; [| apply Stable_true].
          exfalso. apply Hnb. apply Hbx; [lia |].
          apply (bef_pos si i k Γx Hx csx 0 (length Γ) Hc Hr); [reflexivity | lia | lia].
        - (* ns_if_old_in *)
          intros y sy d Hy Hnb Hd. rewrite (Hok y sy Hy). cbn [rslot sl_in sl_guar].
          pose proof (Hjn y sy Hy) as Hyn.
          set (xy := rin_k (y mod 8) y (y - y mod 8) (ghat (evs Γ) y (y - y mod 8)) (ghat (evs Γ) y (y - y mod 8 + 2))
                       (ghat (evs Γ) y (y - y mod 8 + 4)) (gvat (evs Γ) y (y - y mod 8 + 1)) (evh (sl_ev sy)) (evv (sl_ev sy)) d).
          destruct (rk_triv xy) as [E | Hne]; [rewrite E; apply Stable_true |].
          pose proof (rin_fe _ _ _ _ _ _ _ _ _ _ Hne) as Hfe.
          destruct (Nat.eq_dec (y mod 8) 7) as [E7 | N7].
          { exfalso. unfold xy in Hne. rewrite E7 in Hne. pose proof (rin_q7 _ _ _ _ _ _ _ _ _ Hne) as Hok7.
            rewrite gvat_lt in Hok7 by dlia. rewrite <- (vat_evs Γ y sy Hy) in Hok7.
            replace (y - 7 + 1) with (y - 6) in Hok7 by dlia.
            rewrite (Hnl y Hyn E7) in Hok7. discriminate Hok7. }
          assert (Hye : y mod 2 = 0) by (unfold FE in Hfe; dlia).
          exfalso. apply Hnb. apply Hbx; [lia |].
          apply (bef_pos si i k Γx Hx csx y (length Γ) Hc Hr Hye); lia.
      Qed.


      (** ** Part 5. The event updates, one per slot position *)

      (** The [ns_update] premise of [rnew] for the slot at position [n]
          with event [ev] after the events [L]. *)
      Definition SUpd (L : list (TaggedEvent ES)) (n : nat) (ev : TaggedEvent ES) : Prop :=
        EvUpdate IV (sl_guar (rslot L n ev)) k (untag ev)
          (fun s => sl_start (rslot L n ev) s /\ forall d, sl_in (rslot L n ev) d s) (sl_post (rslot L n ev)).

      (** The first [rd Sq_i] of an iteration ([rd_G_update_weak]; it may
          be the linearization point only on paths the ghost does not
          follow); [KHas] comes from the start (first iteration) or from
          the previous iteration's final [rd Sq_i]. *)
      Lemma upd_G L n ev hu : n mod 8 = 0 -> untag ev = IE t hu (sRd (Sq i)) -> SUpd L n ev.
      Proof.
        intros Hq Hu. assert (Hh : evh ev = hu) by (unfold evh; rewrite Hu; reflexivity).
        unfold SUpd. cbn [rslot sl_guar sl_start sl_in sl_post]. rewrite Hq, Hu, Hh. cbn [rguar_q rpost_k rin_k].
        eapply evupdate_conseq; [exact (rd_G_update_weak si tw Hsi t h i hu) | | intros s Hs; exact Hs].
        intros s [Hst Hin]. split; [exact Logic.I |].
        unfold rstart in Hst. destruct (Nat.eqb_spec n 0) as [-> | Hn0]; [exact Hst |].
        specialize (Hin (n - 2)). rewrite (proj2 (Nat.ltb_lt 0 n)) in Hin by lia. rewrite Nat.eqb_refl in Hin. exact Hin.
      Qed.

      (** A response of a read ([rd_res_logged_update]): the post logs the
          value.  The final read's response when the validation fails is
          one of them. *)
      Lemma upd_res_rd L n ev hu l (v : nat) :
        untag ev = Build_ThreadEvent t (@ResEv ES hu (sRd l) v) ->
        (n mod 8 = 1 /\ l = Sq i) \/ (n mod 8 = 3 /\ l = Sx i) \/ (n mod 8 = 5 /\ l = Sy i) \/
        (n mod 8 = 7 /\ l = Sq i /\ rok (gvat L n (n - n mod 8 + 1)) v = false) ->
        SUpd L n ev.
      Proof.
        intros Hu Hq.
        assert (Hh : evh ev = hu) by (unfold evh; rewrite Hu; reflexivity).
        assert (Hv : evv ev = v) by (unfold evv; rewrite Hu; reflexivity).
        assert (Hupd : EvUpdate IV GR k (Build_ThreadEvent t (@ResEv ES hu (sRd l) v)) (fun _ => True) (ka (RKR l hu v))).
        { eapply evupdate_conseq;
            [exact (rd_res_logged_update si tw k t hu l v (fun _ => True) (fun _ _ _ _ _ _ => Logic.I)) | |].
          - intros s _. exact Logic.I.
          - intros s [_ Hs]. exact Hs. }
        unfold SUpd. cbn [rslot sl_guar sl_start sl_in sl_post]. rewrite Hu, Hh, Hv.
        destruct Hq as [(Hq & ->) | [(Hq & ->) | [(Hq & ->) | (Hq & -> & Hr)]]]; rewrite Hq in *; cbn [rguar_q rpost_k];
          [ | | | rewrite Hr ]; (eapply evupdate_conseq; [exact Hupd | intros; exact Logic.I | intros s Hs; exact Hs]).
      Qed.

      (** The data reads ([rd_X_update], [rd_Y_update]); their in-edge
          comes from the iteration's first [rd Sq_i]. *)
      Lemma upd_X L n ev hu : n mod 8 = 2 -> untag ev = IE t hu (sRd (Sx i)) -> SUpd L n ev.
      Proof.
        intros Hq Hu. assert (Hh : evh ev = hu) by (unfold evh; rewrite Hu; reflexivity).
        unfold SUpd. cbn [rslot sl_guar sl_start sl_in sl_post]. rewrite Hq, Hu, Hh. cbn [rguar_q rpost_k rin_k].
        eapply evupdate_conseq; [exact (rd_X_update si tw t h i (ghat L n (n - 2)) hu) | |].
        - intros s [_ Hin]. specialize (Hin (n - 2)). rewrite Nat.eqb_refl in Hin. exact Hin.
        - intros s Hs. exact Hs.
      Qed.

      Lemma upd_Y L n ev hu : n mod 8 = 4 -> untag ev = IE t hu (sRd (Sy i)) -> SUpd L n ev.
      Proof.
        intros Hq Hu. assert (Hh : evh ev = hu) by (unfold evh; rewrite Hu; reflexivity).
        unfold SUpd. cbn [rslot sl_guar sl_start sl_in sl_post]. rewrite Hq, Hu, Hh. cbn [rguar_q rpost_k rin_k].
        eapply evupdate_conseq; [exact (rd_Y_update si tw t h i (ghat L n (n - 4)) hu) | |].
        - intros s [_ Hin]. specialize (Hin (n - 4)). rewrite Nat.eqb_refl in Hin. exact Hin.
        - intros s Hs. exact Hs.
      Qed.

      (** The final [rd Sq_i] ([rd_T_update]): the linearization point
          when the read owns no [rd Sq_i] afterwards ([PkgT]); otherwise
          it owns one afterwards. *)
      Lemma upd_T L n ev hu : n mod 8 = 6 -> untag ev = IE t hu (sRd (Sq i)) -> SUpd L n ev.
      Proof.
        intros Hq Hu. assert (Hh : evh ev = hu) by (unfold evh; rewrite Hu; reflexivity).
        unfold SUpd. cbn [rslot sl_guar sl_start sl_in sl_post]. rewrite Hq, Hu, Hh. cbn [rguar_q rpost_k rin_k].
        eapply evupdate_conseq;
          [exact (rd_T_update si tw Hsi t h i (ghat L n (n - 6)) hu (t, ghat L n (n - 6 + 2)) (t, ghat L n (n - 6 + 4))) | |].
        - intros s [_ Hin].
          pose proof (Hin (n - 6 + 2)) as H2. rewrite Nat.eqb_refl in H2.
          pose proof (Hin (n - 6 + 4)) as H4.
          rewrite (proj2 (Nat.eqb_neq (n - 6 + 4) (n - 6 + 2))), Nat.eqb_refl in H4 by lia.
          cbn [ka] in H2, H4. destruct H2 as [Hx Hk]. destruct H4 as [Hy _].
          split; [split; [exact Hx | exact Hy] |]. split; [exact Logic.I | exact Hk].
        - intros s (Hp & _ & Hk). split; [exact Hp | exact Hk].
      Qed.

      (** The response of the final [rd Sq_i] when the validation succeeds
          ([rd_resT_update]; only then does its in-edge carry the
          package). *)
      Lemma upd_rT L n ev hu (v : nat) :
        n mod 8 = 7 -> untag ev = Build_ThreadEvent t (@ResEv ES hu (sRd (Sq i)) v) ->
        rok (gvat L n (n - n mod 8 + 1)) v = true -> SUpd L n ev.
      Proof.
        intros Hq Hu Hr. assert (Hh : evh ev = hu) by (unfold evh; rewrite Hu; reflexivity).
        assert (Hv : evv ev = v) by (unfold evv; rewrite Hu; reflexivity).
        unfold SUpd. cbn [rslot sl_guar sl_start sl_in sl_post]. rewrite Hq in *. rewrite Hu, Hh, Hv.
        cbn [rguar_q rpost_k rin_k]. rewrite Hr.
        eapply evupdate_conseq;
          [exact (rd_resT_update si tw k i (t, ghat L n (n - 7)) (t, ghat L n (n - 7 + 2)) (t, ghat L n (n - 7 + 4)) t hu v) | |].
        - intros s [_ Hin]. specialize (Hin (n - 7 + 6)). rewrite Nat.eqb_refl in Hin. cbn [andb] in Hin. exact Hin.
        - intros s Hs. exact Hs.
      Qed.

      (** ** Part 6. One call of the machine *)

      Definition rsi (Γ : list (Slot V VF)) (H : FutureStore ES) (cs : list (RCall ES)) (op : SOp) (hu : nat) : Slot V VF :=
        rslot (evs Γ) (length Γ) (invD_tev (E := ES) k H (dep_of (map rc_h cs) []) hu op).

      Definition rsr (Γ : list (Slot V VF)) (H : FutureStore ES) (cs : list (RCall ES)) (op : SOp) (hu : nat) (v : sar op) :
          Slot V VF :=
        rslot (evs (Γ ++ [rsi Γ H cs op hu])) (length (Γ ++ [rsi Γ H cs op hu])) (res_tev (E := ES) k hu op v).

      Definition rsar_inh (o : SOp) : sar o := match o with sRd _ => 0 | _ => tt end.

      (** [RunCallOK] for a call of the reader, from the two updates and
          the machine invariant after the call.  The invocation slot's
          [NewSlotOK] is checked in a run context completed by a dummy
          response ([rsar_inh]). *)
      Lemma rcall (Inv : RSt -> list (RCall ES) -> list (Slot V VF) -> FutureStore ES -> Prop) cs Γ H op
          (kc : sar op -> RSt) :
        RunCtx k Γ H cs -> RCallsR i cs -> SlotsOK Γ -> NoLoop Γ (length Γ) -> op = rop i (length cs mod 4) ->
        (forall hu, SUpd (evs Γ) (length Γ) (invD_tev (E := ES) k H (dep_of (map rc_h cs) []) hu op)) ->
        (forall hu (v : sar op), SUpd (evs (Γ ++ [rsi Γ H cs op hu])) (length (Γ ++ [rsi Γ H cs op hu]))
                                   (res_tev (E := ES) k hu op v)) ->
        (forall hu (v : sar op) H', handle_fresh hu H -> resolve_store hu op v (add_pending hu op H) H' ->
           RunCtx k ((Γ ++ [rsi Γ H cs op hu]) ++ [rsr Γ H cs op hu v]) H' (cs ++ [@mkRCall ES hu op []]) ->
           Inv (kc v) (cs ++ [@mkRCall ES hu op []]) ((Γ ++ [rsi Γ H cs op hu]) ++ [rsr Γ H cs op hu v]) H') ->
        RunCallOK IV RV GV k Pinit Inv cs Γ H op [] kc (rsi Γ H cs op) (rsr Γ H cs op).
      Proof.
        intros Hc Hr Hok Hnl Hop Hui Hur Hinv.
        pose proof (runctx_len k Γ H cs Hc) as HlΓ.
        assert (Hctx : forall hu (v : sar op), handle_fresh hu H ->
                  RunCtx k ((Γ ++ [rsi Γ H cs op hu]) ++ [rsr Γ H cs op hu v]) (Build_FutureEntry hu (@Resolved ES op v) :: H)
                    (cs ++ [@mkRCall ES hu op []])).
        { intros hu v Hf. apply (runctx_snoc k Γ H cs _ _ hu op [] v _ Hc Hf); [reflexivity | reflexivity | apply resolve_here]. }
        assert (Hr' : forall hu, RCallsR i (cs ++ [@mkRCall ES hu op []])) by (intros hu; rewrite Hop; apply rcalls_snoc; exact Hr).
        assert (Hok' : forall hu, SlotsOK (Γ ++ [rsi Γ H cs op hu])) by (intros hu; apply slotsok_snoc; exact Hok).
        assert (Hnl' : forall hu, NoLoop (Γ ++ [rsi Γ H cs op hu]) (length (Γ ++ [rsi Γ H cs op hu]))).
        { intros hu. apply (noloop_ext _ (length Γ)); [apply noloop_snoc; [exact Hnl | lia] |].
          intros y Hy. rewrite length_app in Hy. cbn [length] in Hy. rewrite HlΓ in Hy. dlia. }
        split; [| split; [| split; [| split]]].
        - intros hu. reflexivity.
        - intros hu Hf. exact (rnew Γ _ _ _ _ [rsr Γ H cs op hu (rsar_inh op)] (Hctx hu _ Hf) (Hr' hu) eq_refl Hok Hnl (Hui hu)).
        - intros hu v. reflexivity.
        - intros hu v Hf.
          exact (rnew (Γ ++ [rsi Γ H cs op hu]) _ _ _ _ [] (Hctx hu v Hf) (Hr' hu) (eq_sym (app_nil_r _)) (Hok' hu) (Hnl' hu)
                   (Hur hu v)).
        - intros hu v H' Hf Hres Hc'. exact (Hinv hu v H' Hf Hres Hc').
      Qed.


      (** ** Part 7. The machine invariant, the steps, the return *)

      (** After the calls [cs]: they are a prefix of the reader's calls
          ([RCallsR]), every slot is canonical ([SlotsOK]), the completed
          iterations did not validate ([NoLoop]), and the machine state
          records the position in the iteration ([length cs mod 4]) and
          the values read so far in it, which are the values of the
          response slots at the corresponding positions.  Any number of
          iterations. *)
      Definition rinv (st : RSt) (cs : list (RCall ES)) (Γ : list (Slot V VF)) (H : FutureStore ES) : Prop :=
        RCallsR i cs /\ SlotsOK Γ /\
        match st with
        | RG => NoLoop Γ (length Γ) /\ length cs mod 4 = 0
        | RX s => NoLoop Γ (length Γ) /\ length cs mod 4 = 1 /\ vat (evs Γ) (2 * length cs - 1) = s
        | RY s a => NoLoop Γ (length Γ) /\ length cs mod 4 = 2 /\ vat (evs Γ) (2 * length cs - 3) = s /\
                    vat (evs Γ) (2 * length cs - 1) = a
        | RT s a c => NoLoop Γ (length Γ) /\ length cs mod 4 = 3 /\ vat (evs Γ) (2 * length cs - 5) = s /\
                      vat (evs Γ) (2 * length cs - 3) = a /\ vat (evs Γ) (2 * length cs - 1) = c
        | RD a c => NoLoop Γ (length Γ - 1) /\ length cs mod 4 = 0 /\ 0 < length cs /\
                    rok (vat (evs Γ) (2 * length cs - 7)) (vat (evs Γ) (2 * length cs - 1)) = true /\
                    vat (evs Γ) (2 * length cs - 5) = a /\ vat (evs Γ) (2 * length cs - 3) = c
        end.

      Lemma rinv_init : rinv RG [] [] empty_store.
      Proof. split; [apply rcalls_nil |]. split; [apply slotsok_nil |]. split; [apply noloop_nil | reflexivity]. Qed.

      (** The context after one call. *)
      Lemma call_facts cs Γ H op hu (v : sar op) :
        RunCtx k Γ H cs -> RCallsR i cs -> SlotsOK Γ -> op = rop i (length cs mod 4) ->
        RCallsR i (cs ++ [@mkRCall ES hu op []]) /\
        SlotsOK ((Γ ++ [rsi Γ H cs op hu]) ++ [rsr Γ H cs op hu v]) /\
        length ((Γ ++ [rsi Γ H cs op hu]) ++ [rsr Γ H cs op hu v]) = S (S (length Γ)) /\
        length (cs ++ [@mkRCall ES hu op []]) = S (length cs) /\
        (forall p, p < length Γ -> vat (evs ((Γ ++ [rsi Γ H cs op hu]) ++ [rsr Γ H cs op hu v])) p = vat (evs Γ) p) /\
        vat (evs ((Γ ++ [rsi Γ H cs op hu]) ++ [rsr Γ H cs op hu v])) (S (length Γ)) = sval op v /\
        (forall N, NoLoop Γ N -> N <= length Γ -> NoLoop ((Γ ++ [rsi Γ H cs op hu]) ++ [rsr Γ H cs op hu v]) N).
      Proof.
        intros Hc Hr Hok Hop.
        split; [rewrite Hop; apply rcalls_snoc; exact Hr |].
        split; [apply slotsok_snoc; apply slotsok_snoc; exact Hok |].
        split; [rewrite !length_app; cbn; lia |].
        split; [rewrite length_app; cbn; lia |].
        split; [intros p Hp; rewrite !evs_app, !vat_app by (rewrite ?length_app, !length_evs; cbn; lia); reflexivity |].
        split.
        - rewrite evs_app. unfold vat. rewrite nth_error_app2 by (rewrite length_evs, length_app; cbn; lia).
          rewrite length_evs, length_app. cbn [length]. replace (S (length Γ) - (length Γ + 1)) with 0 by lia. reflexivity.
        - intros N Hn HN. apply noloop_snoc; [apply noloop_snoc; [exact Hn | exact HN] | rewrite length_app; cbn; lia].
      Qed.

      (** The value of the iteration's first read, as the final read's
          response slot sees it. *)
      Lemma gvat_first cs Γ H op hu p :
        p < length Γ -> gvat (evs (Γ ++ [rsi Γ H cs op hu])) (length (Γ ++ [rsi Γ H cs op hu])) p = vat (evs Γ) p.
      Proof.
        intros Hp. rewrite gvat_lt by (rewrite length_app; cbn; lia). rewrite evs_app, vat_app by (rewrite length_evs; exact Hp).
        reflexivity.
      Qed.

      (** The fins at the return: the four response slots of the
          validating iteration, which starts at [b]. *)
      Definition rfin (L : list (TaggedEvent ES)) (b d : nat) : Assn V VF :=
        if d =? b + 1 then ka (RKR (Sq i) (hat L (b + 1)) (vat L (b + 1)))
        else if d =? b + 3 then ka (RKR (Sx i) (hat L (b + 3)) (vat L (b + 3)))
        else if d =? b + 5 then ka (RKR (Sy i) (hat L (b + 5)) (vat L (b + 5)))
        else if d =? b + 7 then ka (RKFR (hat L b) (hat L (b + 2)) (hat L (b + 4)) (hat L (b + 7)) (vat L (b + 7)))
        else fun _ => True.

      (** The return: [Close] with the B-6 postcondition [QrdV]
          ([sl_read_close_rd]: the logged values of the four reads and the
          package of the linearization point, or the read owns an
          [rd Sq_i]), and the footprint. *)
      Lemma rclose cs Γ H a c :
        RunCtx k Γ H cs -> rinv (RD a c) cs Γ H ->
        Close IV RV GV k Pinit (fun r s => QrdV si k i r s /\ True) (a, c) Γ H /\ Osl tw t (fR i) h (own_invs Γ).
      Proof.
        intros Hc (Hr & Hok & _ & Hm & Hpos & Hrok & Ha & Hcv).
        pose proof (runctx_len k Γ H cs Hc) as HlΓ.
        destruct (runctx_store k Γ H cs Hc) as (_ & Hall & Hnd).
        assert (Hjn : forall j sj, nth_error Γ j = Some sj -> j < length Γ)
          by (intros j sj Hj; apply nth_error_Some; rewrite Hj; discriminate).
        remember (2 * length cs - 8) as b eqn:Eb.
        split.
        - apply (close_done IV RV GV k Pinit (fun r s => QrdV si k i r s /\ True) (a, c) Γ H (rfin (evs Γ) b) (fun _ => True) Hall).
          constructor.
          + (* bw_est *)
            intros d sd Hd s _ Hp. rewrite (Hok d sd Hd) in Hp. cbn [rslot sl_post] in Hp.
            pose proof (hat_evs Γ d sd Hd) as Ehd. pose proof (vat_evs Γ d sd Hd) as Evd. pose proof (Hjn d sd Hd) as Hdl.
            unfold rfin.
            destruct (Nat.eqb_spec d (b + 1)) as [-> | N1].
            { replace ((b + 1) mod 8) with 1 in Hp by dlia. cbn [rpost_k] in Hp. rewrite Ehd, Evd. exact Hp. }
            destruct (Nat.eqb_spec d (b + 3)) as [-> | N3].
            { replace ((b + 3) mod 8) with 3 in Hp by dlia. cbn [rpost_k] in Hp. rewrite Ehd, Evd. exact Hp. }
            destruct (Nat.eqb_spec d (b + 5)) as [-> | N5].
            { replace ((b + 5) mod 8) with 5 in Hp by dlia. cbn [rpost_k] in Hp. rewrite Ehd, Evd. exact Hp. }
            destruct (Nat.eqb_spec d (b + 7)) as [-> | N7]; [| exact Logic.I].
            replace ((b + 7) mod 8) with 7 in Hp by dlia. cbn [rpost_k] in Hp.
            replace (b + 7 - 7) with b in Hp by lia.
            rewrite gvat_lt, !ghat_lt in Hp by lia. rewrite <- Ehd, <- Evd in Hp.
            assert (Hrok' : rok (vat (evs Γ) (b + 1)) (vat (evs Γ) (b + 7)) = true).
            { replace (b + 1) with (2 * length cs - 7) by dlia. replace (b + 7) with (2 * length cs - 1) by dlia. exact Hrok. }
            rewrite Hrok' in Hp. exact Hp.
          + (* bw_est0 *) intros s _ _. exact Logic.I.
          + (* bw_if *)
            intros d g sg Hdl Hg Hnb. rewrite (Hok g sg Hg). cbn [rslot sl_guar]. pose proof (Hjn g sg Hg) as Hgl.
            assert (Hany : forall x, kcls x = 0 -> Stable IV (rguar_q (g mod 8)) (ka x)).
            { intros x Hx. destruct (rguar_pos g) as [(-> & _) | [(-> & _) | (-> & _)]];
                [exact (ka_stable_gv x Hx) | apply ka_stable_gr | apply ka_stable_gn; lia]. }
            unfold rfin.
            destruct (Nat.eqb_spec d (b + 1)); [apply Hany; reflexivity |].
            destruct (Nat.eqb_spec d (b + 3)); [apply Hany; reflexivity |].
            destruct (Nat.eqb_spec d (b + 5)); [apply Hany; reflexivity |].
            destruct (Nat.eqb_spec d (b + 7)) as [-> | _]; [| apply Stable_true].
            destruct (rguar_pos g) as [(-> & Hg06) | [(-> & _) | (-> & Hg2 & _)]]; [| apply ka_stable_gr |];
              exfalso; apply Hnb; apply (bef_pos si i k Γ H cs g (b + 7) Hc Hr); dlia.
          + (* bw_if0 *) intros g sg _. apply Stable_true.
          + (* bw_R *)
            intros d. unfold rfin.
            repeat match goal with |- context [if ?x then _ else _] => destruct x end; first [apply ka_stable_r | apply Stable_true].
          + (* bw_R0 *) apply Stable_true.
          + (* bw_sum *)
            intros s HI _ Hfin.
            assert (Hres : forall j, j < length cs ->
                             exists sd, nth_error Γ (S (2 * j)) = Some sd /\ is_response (untag (sl_ev sd))).
            { intros j Hj. destruct (nth_error cs j) as [c0 |] eqn:Ej; [| apply nth_error_None in Ej; lia].
              destruct (runctx_res_at k Γ H cs j c0 Hc Ej) as (sr & v & Hsr & Hev). exists sr. split; [exact Hsr |].
              unfold is_response. rewrite Hev. exact Logic.I. }
            destruct (Hres (length cs - 4)) as (s1 & H1 & R1); [dlia |].
            destruct (Hres (length cs - 3)) as (s3 & H3 & R3); [dlia |].
            destruct (Hres (length cs - 2)) as (s5 & H5 & R5); [dlia |].
            destruct (Hres (length cs - 1)) as (s7 & H7 & R7); [dlia |].
            pose proof (Hfin _ _ H1 R1) as F1. pose proof (Hfin _ _ H3 R3) as F3.
            pose proof (Hfin _ _ H5 R5) as F5. pose proof (Hfin _ _ H7 R7) as F7.
            replace (S (2 * (length cs - 4))) with (b + 1) in F1 by dlia.
            replace (S (2 * (length cs - 3))) with (b + 3) in F3 by dlia.
            replace (S (2 * (length cs - 2))) with (b + 5) in F5 by dlia.
            replace (S (2 * (length cs - 1))) with (b + 7) in F7 by dlia.
            unfold rfin in F1, F3, F5, F7.
            rewrite Nat.eqb_refl in F1.
            rewrite (proj2 (Nat.eqb_neq (b + 3) (b + 1))), Nat.eqb_refl in F3 by lia.
            rewrite (proj2 (Nat.eqb_neq (b + 5) (b + 1))), (proj2 (Nat.eqb_neq (b + 5) (b + 3))), Nat.eqb_refl in F5 by lia.
            rewrite (proj2 (Nat.eqb_neq (b + 7) (b + 1))), (proj2 (Nat.eqb_neq (b + 7) (b + 3))),
              (proj2 (Nat.eqb_neq (b + 7) (b + 5))), Nat.eqb_refl in F7 by lia.
            cbn [ka] in F1, F3, F5, F7. destruct F7 as [Hpk HT].
            assert (P1 : hat (evs Γ) b = hat (evs Γ) (b + 1)).
            { pose proof (hat_pair si k Γ H cs (length cs - 4) Hc ltac:(dlia)) as E.
              replace (2 * (length cs - 4)) with b in E by dlia. rewrite E. f_equal. lia. }
            assert (P3 : hat (evs Γ) (b + 2) = hat (evs Γ) (b + 3)).
            { pose proof (hat_pair si k Γ H cs (length cs - 3) Hc ltac:(dlia)) as E.
              replace (2 * (length cs - 3)) with (b + 2) in E by dlia. rewrite E. f_equal. lia. }
            assert (P5 : hat (evs Γ) (b + 4) = hat (evs Γ) (b + 5)).
            { pose proof (hat_pair si k Γ H cs (length cs - 2) Hc ltac:(dlia)) as E.
              replace (2 * (length cs - 2)) with (b + 4) in E by dlia. rewrite E. f_equal. lia. }
            rewrite <- P1 in F1. rewrite <- P3 in F3. rewrite <- P5 in F5.
            replace (b + 3) with (2 * length cs - 5) in F3 by dlia. rewrite Ha in F3.
            replace (b + 5) with (2 * length cs - 3) in F5 by dlia. rewrite Hcv in F5.
            split; [| exact Logic.I].
            apply (sl_read_close_rd si tw k i (t, hat (evs Γ) b) (t, hat (evs Γ) (b + 2)) (t, hat (evs Γ) (b + 4))
                     (t, hat (evs Γ) (b + 7)) s (vat (evs Γ) (b + 1)) a c (vat (evs Γ) (b + 7)) HI);
              [| exact F1 | exact F3 | exact F5 | exact HT |].
            * destruct Hpk as [Hpk | Hown]; [left; exact Hpk | right; exact (owns_not_noown si k (isRdSq i) _ Hown)].
            * replace (b + 1) with (2 * length cs - 7) by dlia. replace (b + 7) with (2 * length cs - 1) by dlia. exact Hrok.
        - (* the footprint *)
          cbn [Osl]. rewrite (own_invs_run k Γ H cs Hc). exact (rdshape_calls t i cs Hr Hm Hpos Hnd).
      Qed.

      (** Every machine step satisfies [RunStepOK]. *)
      Lemma rstep_ok st cs Γ H :
        RunCtx k Γ H cs -> rinv st cs Γ H ->
        RunStepOK IV RV GV k Pinit rinv
          (fun a Γ' H' => Close IV RV GV k Pinit (fun r s => QrdV si k i r s /\ True) a Γ' H' /\
                          Osl tw t (fR i) h (own_invs Γ'))
          cs Γ H (rnext i st).
      Proof.
        intros Hc Hi. pose proof (runctx_len k Γ H cs Hc) as HlΓ.
        destruct st as [| s0 | s0 a0 | s0 a0 c0 | a0 c0]; cbn [rnext RunStepOK].
        - (* RG: the first [rd Sq_i] of an iteration *)
          destruct Hi as (Hr & Hok & Hnl & Hm).
          exists (rsi Γ H cs (sRd (Sq i))), (rsr Γ H cs (sRd (Sq i))).
          assert (Hop : sRd (Sq i) = rop i (length cs mod 4)) by (rewrite Hm; reflexivity).
          apply (rcall rinv cs Γ H (sRd (Sq i)) (fun s => RX s) Hc Hr Hok Hnl Hop).
          + intros hu. apply (upd_G _ _ _ hu); [rewrite HlΓ; dlia | reflexivity].
          + intros hu v. apply (upd_res_rd _ _ _ hu (Sq i) v); [reflexivity |]. left.
            split; [rewrite length_app; cbn [length]; rewrite HlΓ; dlia | reflexivity].
          + intros hu v H' _ _ Hc'.
            destruct (call_facts cs Γ H _ hu v Hc Hr Hok Hop) as (Hr2 & Hok2 & Hl2 & Hlc & Hold & Hnew & Hnl2).
            split; [exact Hr2 |]. split; [exact Hok2 |]. rewrite Hl2, Hlc.
            split; [apply (noloop_ext _ (length Γ)); [exact (Hnl2 _ Hnl (le_n _)) | intros y Hy; rewrite HlΓ in Hy; dlia] |].
            split; [dlia |]. replace (2 * S (length cs) - 1) with (S (length Γ)) by lia. exact Hnew.
        - (* RX s: [rd Sx_i] *)
          destruct Hi as (Hr & Hok & Hnl & Hm & Hs).
          exists (rsi Γ H cs (sRd (Sx i))), (rsr Γ H cs (sRd (Sx i))).
          assert (Hop : sRd (Sx i) = rop i (length cs mod 4)) by (rewrite Hm; reflexivity).
          apply (rcall rinv cs Γ H (sRd (Sx i)) (fun a => RY s0 a) Hc Hr Hok Hnl Hop).
          + intros hu. apply (upd_X _ _ _ hu); [rewrite HlΓ; dlia | reflexivity].
          + intros hu v. apply (upd_res_rd _ _ _ hu (Sx i) v); [reflexivity |]. right; left.
            split; [rewrite length_app; cbn [length]; rewrite HlΓ; dlia | reflexivity].
          + intros hu v H' _ _ Hc'.
            destruct (call_facts cs Γ H _ hu v Hc Hr Hok Hop) as (Hr2 & Hok2 & Hl2 & Hlc & Hold & Hnew & Hnl2).
            split; [exact Hr2 |]. split; [exact Hok2 |]. rewrite Hl2, Hlc.
            split; [apply (noloop_ext _ (length Γ)); [exact (Hnl2 _ Hnl (le_n _)) | intros y Hy; rewrite HlΓ in Hy; dlia] |].
            split; [dlia |]. split; [rewrite Hold by dlia; rewrite <- Hs; f_equal; lia |].
            replace (2 * S (length cs) - 1) with (S (length Γ)) by lia. exact Hnew.
        - (* RY s a: [rd Sy_i] *)
          destruct Hi as (Hr & Hok & Hnl & Hm & Hs & Ha).
          exists (rsi Γ H cs (sRd (Sy i))), (rsr Γ H cs (sRd (Sy i))).
          assert (Hop : sRd (Sy i) = rop i (length cs mod 4)) by (rewrite Hm; reflexivity).
          apply (rcall rinv cs Γ H (sRd (Sy i)) (fun c => RT s0 a0 c) Hc Hr Hok Hnl Hop).
          + intros hu. apply (upd_Y _ _ _ hu); [rewrite HlΓ; dlia | reflexivity].
          + intros hu v. apply (upd_res_rd _ _ _ hu (Sy i) v); [reflexivity |]. right; right; left.
            split; [rewrite length_app; cbn [length]; rewrite HlΓ; dlia | reflexivity].
          + intros hu v H' _ _ Hc'.
            destruct (call_facts cs Γ H _ hu v Hc Hr Hok Hop) as (Hr2 & Hok2 & Hl2 & Hlc & Hold & Hnew & Hnl2).
            split; [exact Hr2 |]. split; [exact Hok2 |]. rewrite Hl2, Hlc.
            split; [apply (noloop_ext _ (length Γ)); [exact (Hnl2 _ Hnl (le_n _)) | intros y Hy; rewrite HlΓ in Hy; dlia] |].
            split; [dlia |]. split; [rewrite Hold by dlia; rewrite <- Hs; f_equal; lia |].
            split; [rewrite Hold by dlia; rewrite <- Ha; f_equal; lia |].
            replace (2 * S (length cs) - 1) with (S (length Γ)) by lia. exact Hnew.
        - (* RT s a c: the final [rd Sq_i] and the validation *)
          destruct Hi as (Hr & Hok & Hnl & Hm & Hs & Ha & Hcv).
          exists (rsi Γ H cs (sRd (Sq i))), (rsr Γ H cs (sRd (Sq i))).
          assert (Hop : sRd (Sq i) = rop i (length cs mod 4)) by (rewrite Hm; reflexivity).
          apply (rcall rinv cs Γ H (sRd (Sq i)) (fun s' => if rok s0 s' then RD a0 c0 else RG) Hc Hr Hok Hnl Hop).
          + intros hu. apply (upd_T _ _ _ hu); [rewrite HlΓ; dlia | reflexivity].
          + intros hu v.
            assert (Hl1 : length (Γ ++ [rsi Γ H cs (sRd (Sq i)) hu]) = S (length Γ)) by (rewrite length_app; cbn; lia).
            assert (Hq : length (Γ ++ [rsi Γ H cs (sRd (Sq i)) hu]) mod 8 = 7) by (rewrite Hl1, HlΓ; dlia).
            assert (Hg : gvat (evs (Γ ++ [rsi Γ H cs (sRd (Sq i)) hu])) (length (Γ ++ [rsi Γ H cs (sRd (Sq i)) hu]))
                           (length (Γ ++ [rsi Γ H cs (sRd (Sq i)) hu]) - length (Γ ++ [rsi Γ H cs (sRd (Sq i)) hu]) mod 8 + 1) = s0).
            { rewrite Hq, gvat_first by (rewrite Hl1, HlΓ; dlia). rewrite <- Hs. f_equal. rewrite Hl1, HlΓ. dlia. }
            destruct (rok s0 v) eqn:Er.
            * apply (upd_rT _ _ _ hu v Hq); [reflexivity |]. rewrite Hg. exact Er.
            * apply (upd_res_rd _ _ _ hu (Sq i) v); [reflexivity |]. right; right; right.
              split; [exact Hq |]. split; [reflexivity |]. rewrite Hg. exact Er.
          + intros hu v H' _ _ Hc'.
            destruct (call_facts cs Γ H _ hu v Hc Hr Hok Hop) as (Hr2 & Hok2 & Hl2 & Hlc & Hold & Hnew & Hnl2).
            cbn [sval] in Hnew.
            destruct (rok s0 v) eqn:Er.
            * split; [exact Hr2 |]. split; [exact Hok2 |]. rewrite Hl2, Hlc.
              split; [apply (noloop_ext _ (length Γ)); [exact (Hnl2 _ Hnl (le_n _)) | intros y Hy; rewrite HlΓ in Hy; dlia] |].
              split; [dlia |]. split; [lia |].
              split; [rewrite Hold by dlia; replace (2 * S (length cs) - 1) with (S (length Γ)) by lia; rewrite Hnew;
                      replace (2 * S (length cs) - 7) with (2 * length cs - 5) by dlia; rewrite Hs; exact Er |].
              split; [rewrite Hold by dlia; rewrite <- Ha; f_equal; lia |].
              rewrite Hold by dlia; rewrite <- Hcv; f_equal; lia.
            * split; [exact Hr2 |]. split; [exact Hok2 |]. rewrite Hl2, Hlc.
              split; [| dlia].
              apply (noloop_add _ (S (length Γ))).
              -- intros y Hy Hy7. destruct (Nat.eq_dec y (length Γ)) as [-> | Hne].
                 ++ exfalso. rewrite HlΓ in Hy7. dlia.
                 ++ exact (Hnl2 _ Hnl (le_n _) y ltac:(lia) Hy7).
              -- intros y Hy Hy7. assert (y = S (length Γ)) as -> by lia. rewrite Hnew.
                 rewrite Hold by (rewrite HlΓ; dlia). replace (S (length Γ) - 6) with (2 * length cs - 5) by (rewrite HlΓ; dlia).
                 rewrite Hs. exact Er.
        - (* RD a c: the return *)
          exact (rclose cs Γ H a0 c0 Hc Hi).
      Qed.
    End Call.

    (** ** Part 8. The derivation of the read over [EIhlv] *)

    (** The read [fR i] on thread [t]: a syntactic derivation through
        [RelaxedHoareSLLRAInvLog.sllra_read_run_provable_v] (hence
        [run_method_provable], [rp_run], [RProvable_coind]) with the
        machine invariant [rinv], every [RunStepOK] discharged
        ([rstep_ok]); postcondition [QrdV ∧ True]. *)
    Theorem read_provable_vti :
      MethodProvable IV RV GV (M2w si tw) t (fR i) (fun h => Osl tw t (fR i) h)
        (fun h r s => QrdV si (t, h) i r s /\ True).
    Proof.
      apply (sllra_read_run_provable_v si tw t i (fun _ _ _ => True) rinv).
      - intros h. exact (rinv_init h).
      - intros h st cs Γ H Hc Hi. exact (rstep_ok h st cs Γ H Hc Hi).
    Qed.
  End Read.

  (** [SLLRAReadV] (the read premise of the assembly
      [RelaxedHoareSLLRAInvLog.sllra_v_of_methods]) for every [tw] and
      every [si ⊇ slx]. *)
  Theorem read_provable_v si tw (Hsi : forall o o', slx o o' -> si o o') : SLLRAReadV si tw.
  Proof. intros t i. exists (fun _ _ _ => True). exact (read_provable_vti si tw Hsi t i). Qed.

  (** ** Part 9. The main theorem and its corollaries *)

  (** The derivation-carrying target over [EIhlv]: both methods are
      syntactic [MethodProvable] derivations over [EIhlv δS] (the read
      here, the write in [RelaxedHoareSLLRAWrite], lifted by
      [methodprovable_lift] inside [RelaxedHoareSLLRAInvLog.sllra_v_of_methods]),
      and [RLHL2Hyps] over [EIhlv δS] from [((((regs0, []), []), []))]
      for [M2w si tw], for every [tw] and every [si ⊇ slx]. *)
  Theorem sllra_main : sllra_prov_target_v.
  Proof.
    apply sllra_v_of_methods. intros si tw Hsi. split.
    - exact (read_provable_v si tw Hsi).
    - intros i vx vy. exact (RelaxedHoareSLLRAWrite.write_provable si tw Hsi i vx vy).
  Qed.

  (** Copy-cat inclusion over the plain [EI δS], for every overlay trace
      of [M2w si tw], complete or not ([RelaxedHoareLog.rlhl_complin_eihlv]). *)
  Corollary sllra_complin : sllra_complin_target.
  Proof. exact (sllra_complin_of_target_v sllra_main). Qed.

  (** Relaxed linearizability of every complete trace at [si]
      ([RelaxedHoareLog.rlhl_eihlv_rel_lin], hence [cc_rel_lin]). *)
  Corollary sllra_rel_lin : sllra_relin_target.
  Proof. exact (sllra_relin_of_target_v sllra_main). Qed.

  (** ** Part 10. Further corollaries *)

  (** The read derivations discharge the premise of
      [RelaxedHoareSLLRAWrite.rlhl2_v_of_reads]: [RLHL2Hyps] over
      [EIhlv δS] with the lifted [Isl]/[Rsl]/[Gsl], for every
      [si ⊇ slx].  [sllra_main] reaches the same conclusion through
      [RelaxedHoareSLLRAInvLog.sllra_v_of_methods]; this instance checks
      that the write-side combination of [RelaxedHoareSLLRAWrite] fits
      too. *)
  Corollary rlhl2_v_of_reads_inst si tw (Hsi : forall o o', slx o o' -> si o o') :
    RLHL2Hyps (RelaxedHoareLog.liftIV (E := E_L) (F := F2 si) δS δF (Isl si tw))
      (RelaxedHoareLog.liftGLk (Rsl si)) (RelaxedHoareLog.liftGLk (Gsl si))
      (M2w si tw) ((((regs0, []), []), [])) (A0, []).
  Proof.
    apply (RelaxedHoareSLLRAWrite.rlhl2_v_of_reads si tw Hsi). intros t i.
    destruct (read_provable_v si tw Hsi t i) as (X & HX). exact (ex_intro _ _ (ex_intro _ _ HX)).
  Qed.

  (** The precondition form of P1: for the unguarded module [M2] (any
      thread may write any instance), every overlay trace that satisfies
      [P1 tw] is a trace of the copy-cat over the sequential
      specification, for every [si ⊇ slx]. *)
  Corollary sllra_complin_unguarded si tw s :
    (forall o o', slx o o' -> si o o') ->
    RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := E_L) δS) (M2 si) (regs0, []) s ->
    P1 tw s ->
    RelaxedHoareCompLin.RTraces (RelaxedHoareSpec.EI (F := F2 si) δF) (A0, []) s.
  Proof. intros Hsi Htr HP. apply (sllra_complin si tw Hsi). exact (mtraces_guard si tw _ _ s Htr HP). Qed.

  (** The same for complete traces and [rel_lin]. *)
  Corollary sllra_rel_lin_unguarded si tw s :
    (forall o o', slx o o' -> si o o') ->
    RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := E_L) δS) (M2 si) (regs0, []) s ->
    P1 tw s -> PrefixView.complete s ->
    RelaxedTraceLin.rel_lin (@PrefixView.sel (F2 si)) s si (RelaxedHoareSpec.seq_legal (F := F2 si) δF A0).
  Proof. intros Hsi Htr HP Hc. exact (sllra_rel_lin si tw s Hsi (mtraces_guard si tw _ _ s Htr HP) Hc). Qed.

  (** ** Part 11. Load buffering, through the main theorem *)

  (** The cross-SeqLock LB trace is a complete trace of the module
      ([RelaxedHoareSLLRAExec.lbx_exec]) and, by [sllra_rel_lin], it is
      relaxed-linearizable at every [si ⊇ slx].  (At [slx] itself this is
      also [RelaxedHoareSLLRAExec.lbx_rel_lin_slx], proved at trace level;
      here it is a consequence of the RLHL derivations.) *)
  Corollary sllra_lb_trace_rel_lin si tw t1 t2 :
    (forall o o', slx o o' -> si o o') -> t1 <> t2 -> tw 1 = t2 -> tw 2 = t1 ->
    RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := E_L) δS) (M2w si tw) (regs0, [])
      (RelaxedHoareSL2Exec.RelaxedHoareSL2Exec.lb2_trace si t1 t2) /\
    PrefixView.complete (RelaxedHoareSL2Exec.RelaxedHoareSL2Exec.lb2_trace si t1 t2) /\
    RelaxedTraceLin.rel_lin (@PrefixView.sel (F2 si)) (RelaxedHoareSL2Exec.RelaxedHoareSL2Exec.lb2_trace si t1 t2) si
      (RelaxedHoareSpec.seq_legal (F := F2 si) δF A0).
  Proof.
    intros Hsi Ht Htw1 Htw2. destruct (RelaxedHoareSLLRAExec.lbx_exec si tw t1 t2 Ht Htw1 Htw2) as [Hm Hc].
    split; [exact Hm |]. split; [exact Hc |]. exact (sllra_rel_lin si tw _ Hsi Hm Hc).
  Qed.

  (** The negative: for every [si ⊆ slRA] and every [tw] with two
      distinct writer threads for instances 1 and 2, no [I], [R], [G]
      satisfy [RLHL2Hyps] over [EIhlv δS] for [M2w si tw].  Such
      hypotheses would make every complete trace relaxed-linearizable at
      [si] ([RelaxedHoareLog.rlhl_eihlv_rel_lin]); the LB trace is a
      complete trace ([RelaxedHoareSLLRAExec.lbx_exec], with
      [t1 := tw 2], [t2 := tw 1]) that is not relaxed-linearizable at any
      relation contained in [slRA]
      ([RelaxedHoareSLLRAExec.lbx_not_rel_lin_slRA]). *)
  Theorem sllra_no_rlhl2v_slRA si tw :
    (forall o o', si o o' -> slRA o o') -> tw 1 <> tw 2 ->
    forall (I : Assn (EIhlv (E := E_L) δS) (RelaxedHoareSpec.EI (F := F2 si) δF))
           (R G : CallKey (F2 si) -> PRel (EIhlv (E := E_L) δS) (RelaxedHoareSpec.EI (F := F2 si) δF)),
      ~ RLHL2Hyps (VE := EIhlv (E := E_L) δS) (VF := RelaxedHoareSpec.EI (F := F2 si) δF)
          I R G (M2w si tw) ((((regs0, []), []), [])) (A0, []).
  Proof.
    intros Hsub Htw I R G HH.
    destruct (RelaxedHoareSLLRAExec.lbx_exec si tw (tw 2) (tw 1) (not_eq_sym Htw) eq_refl eq_refl) as [Hm Hc].
    exact (RelaxedHoareSLLRAExec.lbx_not_rel_lin_slRA si si (tw 2) (tw 1) Hsub
             (rlhl_eihlv_rel_lin (E := E_L) (F := F2 si) δS δF A0 I R G (M2w si tw) (regs0, []) HH _ Hm Hc)).
  Qed.

  (** Its two instances named in the plan: the empty relation and
      [slRA] itself. *)
  Corollary sllra_no_rlhl2v_empty tw :
    tw 1 <> tw 2 ->
    forall (I : Assn (EIhlv (E := E_L) δS) (RelaxedHoareSpec.EI (F := F2 (fun _ _ => False)) δF))
           (R G : CallKey (F2 (fun _ _ => False)) ->
                  PRel (EIhlv (E := E_L) δS) (RelaxedHoareSpec.EI (F := F2 (fun _ _ => False)) δF)),
      ~ RLHL2Hyps (VE := EIhlv (E := E_L) δS) (VF := RelaxedHoareSpec.EI (F := F2 (fun _ _ => False)) δF)
          I R G (M2w (fun _ _ => False) tw) ((((regs0, []), []), [])) (A0, []).
  Proof. intros Htw. exact (sllra_no_rlhl2v_slRA (fun _ _ => False) tw (fun _ _ H => False_ind _ H) Htw). Qed.

  Corollary sllra_no_rlhl2v_slRA_self tw :
    tw 1 <> tw 2 ->
    forall (I : Assn (EIhlv (E := E_L) δS) (RelaxedHoareSpec.EI (F := F2 slRA) δF))
           (R G : CallKey (F2 slRA) -> PRel (EIhlv (E := E_L) δS) (RelaxedHoareSpec.EI (F := F2 slRA) δF)),
      ~ RLHL2Hyps (VE := EIhlv (E := E_L) δS) (VF := RelaxedHoareSpec.EI (F := F2 slRA) δF)
          I R G (M2w slRA tw) ((((regs0, []), []), [])) (A0, []).
  Proof. intros Htw. exact (sllra_no_rlhl2v_slRA slRA tw (fun _ _ H => H) Htw). Qed.

  (** The contrast in one statement: with two distinct writer threads,
      the RLHL hypotheses over [EIhlv δS] hold at [slx] ([sllra_main])
      and fail at [slRA] ([sllra_no_rlhl2v_slRA_self]). *)
  Corollary sllra_slx_vs_slRA tw :
    tw 1 <> tw 2 ->
    (exists I R G, RLHL2Hyps (VE := EIhlv (E := E_L) δS) (VF := RelaxedHoareSpec.EI (F := F2 slx) δF)
                     I R G (M2w slx tw) ((((regs0, []), []), [])) (A0, [])) /\
    (forall I R G, ~ RLHL2Hyps (VE := EIhlv (E := E_L) δS) (VF := RelaxedHoareSpec.EI (F := F2 slRA) δF)
                       I R G (M2w slRA tw) ((((regs0, []), []), [])) (A0, [])).
  Proof.
    intros Htw. split.
    - destruct (sllra_main slx tw (fun _ _ H => H)) as (I & R & G & _ & HH). exists I, R, G. exact HH.
    - exact (sllra_no_rlhl2v_slRA_self tw Htw).
  Qed.
End RelaxedHoareSLLRARead.
