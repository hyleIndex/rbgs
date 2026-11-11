(** * RelaxedHoareSLTKRead: the RLHL derivation of the SeqLock reader of
      Fig. 4 (ticket lock inlined) over per-instance LRA memory with
      fetch-and-add, the main theorem and its corollaries

    Plan: [.rocq-review/tasks/RLHL-seqlock-ticket-lra.md] §2.2-§2.3
    (footprints, linearization points), §2.11 (the read derivation), §3
    (targets) and §4 step 8.  This file is the TK (ticket lock)
    counterpart of [RelaxedHoareSLLRARead] for the reader [rnext i] of
    [RelaxedHoareSLTKProg]: every method is a [MethodProvable] derivation
    through [run_method_provable]/[rp_run], over the history presentation
    [EIhlv δS], overlay [EI δF].  The frozen [Isl]/[Rsl]/[Gsl]/[Osl]/[Qrd]
    ([RelaxedHoareSLTKInv]), their lifts [IslV]/[RslV]/[GslV]/[QrdV] and
    the reader kit (Parts 1-6 of [RelaxedHoareSLTKInvLog]), the write
    derivation ([RelaxedHoareSLTKWrite]) and the LB execution
    ([RelaxedHoareSLTKExec]) are used as they are.  This file adds
    definitions and lemmas and changes no definition of those files.

    The reader [rnext i] (Fig. 4's, no call is tagged):
    [repeat { s <- rd owner_i; if s odd: continue; a <- rd x_i;
    c <- rd y_i; s' <- rd owner_i; if s = s': return (a, c) }].  An
    iteration is skipped (one call: the odd first read, Fig. 4's early
    [continue]) or full (four calls: G, X, Y, T, i.e. [rd owner_i],
    [rd x_i], [rd y_i] and the validating [rd owner_i]).

    ** Main results
    - [read_provable_v si tw Hsi : SLTKReadV si tw], for every [tw] and
      every [si ⊇ slx].  For every thread [t] and instance [i] it gives a
      syntactic derivation
      [MethodProvable IslV RslV GslV (M2w si tw) t (fR i) (Osl tw t (fR i))
       (fun h r s => QrdV (t, h) i r s /\ True)]
      over [VE := EIhlv δS], [VF := EI δF], through
      [RelaxedHoareSLTKInvLog.sltk_read_run_provable_v] (hence
      [run_method_provable], [rp_run], [RProvable_coind]) with the machine
      invariant [rinv]; every [RunStepOK] is discharged by [rstep_ok].
      The derivation covers every number of skipped and full iterations.
      [read_provable_vti] is the same for fixed [t] and [i].
    - [sltk_main : sltk_prov_target_v] (the derivation-carrying target of
      [RelaxedHoareSLTKInvLog]), from [read_provable_v] and
      [RelaxedHoareSLTKWrite.write_provable] (the premise [SLTKWriteB])
      through [RelaxedHoareSLTKInvLog.sltk_v_of_methods].  For every
      [si ⊇ slx] and every [tw] there are [I], [R], [G] (namely [IslV],
      [RslV], [GslV]) with [MethodProvable] derivations of every method
      over [EIhlv δS], and [RLHL2Hyps] over [EIhlv δS] for [M2w si tw].
    - [sltk_complin : sltk_complin_target].  For every [si ⊇ slx],
      [RCompLin (M2w si tw) (EI δS) (regs0, []) (EI δF) (A0, [])]: every
      overlay trace of the module, complete or not, is a trace of the
      copy-cat over the sequential specification.
    - [sltk_rel_lin : sltk_relin_target].  Every complete trace of
      [M2w si tw] over [EI δS] is relaxed-linearizable at [si], for every
      [si ⊇ slx].
    - Part 10: [rlhl2_v_of_reads_inst] (the premise of
      [RelaxedHoareSLTKWrite.rlhl2_v_of_reads] discharged);
      [sltk_complin_unguarded], [sltk_rel_lin_unguarded] (P1 as a
      precondition for the unguarded [M2 si]).
    - Part 11 (load buffering):
      - [sltk_lb_trace_rel_lin]: the cross-SeqLock LB trace
        [RelaxedHoareSL2Exec.lb2_trace si t1 t2] is a complete trace of
        [M2w si tw] ([RelaxedHoareSLTKExec.lbx_exec]; [t1 ≠ t2],
        [tw 1 = t2], [tw 2 = t1]) and is relaxed-linearizable at every
        [si ⊇ slx], by [sltk_rel_lin];
      - [sltk_no_rlhl2v_slRA]: for every [si ⊆ slRA] and every [tw] with
        [tw 1 ≠ tw 2], no [I], [R], [G] satisfy [RLHL2Hyps] over
        [EIhlv δS] for [M2w si tw] (soundness
        [RelaxedHoareLog.rlhl_eihlv_rel_lin] would make the LB trace
        relaxed-linearizable at [si], which
        [RelaxedHoareSLTKExec.lbx_not_rel_lin_slRA] refutes); instances
        [sltk_no_rlhl2v_empty] (∅) and [sltk_no_rlhl2v_slRA_self]
        ([slRA]); [sltk_slx_vs_slRA] puts the positive at [slx] and the
        negative at [slRA] side by side.
    These are the statements of the [sllra_*] results of
    [RelaxedHoareSLLRARead] over the TK objects ([E_L], [δS], [regs0],
    [M2], [M2w], [Isl], [Osl], ...); the overlay ([F2 si], [δF], [A0],
    [slx], [slRA], [P1]) is literally SLLRA's.

    ** The derivation
    - Positions.  Call [c] of a run has its invocation slot at [2 c] and
      its response slot at [2 c + 1].  The machine carries a ghost kind
      list [ks] (Part 0): [kat ks c ∈ {KG, KX, KY, KT}] is the kind of
      call [c], and [KsOK ks] says that each kind has the right
      predecessor (G first, or after G or T; X after G; Y after X; T after
      Y).  [RCallsK i ks cs]: [|ks| = |cs|], [KsOK ks], and call [c] has
      operation [ropk i (kat ks c)] ([rd owner_i] for G and T, [rd x_i],
      [rd y_i]) and no tag.  The position of slot [j] in its iteration is
      [qpos ks j := 2 * koff (kat ks (j / 2)) + j mod 2 ∈ 0..7], and the
      iteration starts at [j - qpos ks j], a G invocation, with the slots
      in between at the positions [0 .. qpos ks j] ([qpos_iter]).  A
      skipped iteration has the positions 0 and 1; a full one 0 .. 7.
    - The own dag (Part 2), from [RelaxedHoareRun.dprec_run].  Every call
      is an untagged read of instance [i] ([RReads], from [RCallsK]), and
      reads of one instance never cross
      ([RelaxedHoareSLTKProg.rd_rd_blocking]; [nsi_all]).  So every pair
      of invocations has a direct (F2) edge ([dp_inv]), every invocation
      precedes every later slot ([bef_inv], [bef_pos]), and no edge leaves
      a response ([res_no_out], [res_bef]: there is no tag).
    - Slots (Part 4).  The slot at position [j] is [rslot ks L j ev]: the
      slot of [RelaxedHoareSLLRARead] with [qpos ks j] in place of
      [j mod 8].  Its start, in-edges, post and guarantee are determined
      by [qpos ks j], by its event (own handle and value), and by the
      handles of the iteration's G, X, Y and the value of G's response,
      read from the events [L] below [j] ([ghat], [gvat]).  [ks] occurs
      in the closed subterm [qpos ks j], so [rslot_ext] rewrites it under
      the in-edge binder: the slots of a context stay canonical when [ks]
      grows ([slotsok_extend]).  [SlotsOK ks]: every slot of the context
      is canonical.  The in-edges that carry facts ([FE]):
      - the previous call's invocation [-> G]: [KHas]; that call is a G
        (a skipped iteration) or a T (a full one), and both posts contain
        [KHas] ([fe_src], [qpos_G_prev]);
      - [G -> X], [G -> Y]: [EdgeG], [KHas];
      - [X -> T], [Y -> T]: [EdgeD], [KHas];
      - [T ->] its response: [PkgT] or "owns an [rd owner_i]", when the
        response value validates.
      The posts are the kit's; a read's response logs its value ([KRd]).
    - Guarantees: [GslV k] at every [rd owner_i] invocation (positions 0
      and 6: each may be the linearization point); [liftGL (GslFix k)] at
      X and Y; [liftGL (GslRes k)] at the responses.
    - Interference: one lemma, [rnew], gives every [NewSlotOK].  Each
      assertion has a stability class ([kcls]):
      - 0 (logged values): stable under every own guarantee;
      - 1 ([KHas], with [EdgeG]/[EdgeD]): stable under [GslFix] and
        [GslRes];
      - 2 ([PkgT] or "owns an [rd owner_i]"): stable under [GslRes].
      The order fact [fe_le] shows that no G or T invocation lies strictly
      between the ends of a fact edge, and that every invocation before
      the target of the class-2 edge precedes its source.  So every
      [ns_if_new_in] premise is a stability fact or is refuted by the order
      ([bef_pos]).  Every [ns_if_old_*] premise about an older invocation
      slot is refuted by [bef_pos]; the older non-invocation slots with a
      non-[True] in-edge are validating final responses, and [NoLoop]
      (the completed full iterations did not validate) excludes them.
    - Updates (Part 5): one per position, each an instance of a kit lemma
      by [evupdate_conseq]: [rd_G_update_weak] (the G of a skipped or a
      full iteration), [rd_X_update], [rd_Y_update], [rd_T_update],
      [rd_resT_update], [rd_res_logged_update].
    - One call (Part 6, [rcall]): [RunCallOK] for a call of kind [kd] from
      the two updates; its slots are made with [ks ++ [kd]], and
      [KsOK (ks ++ [kd])] follows from the last-kind fact [LastOK ks kd]
      ([ksok_snoc]).  The invocation slot is checked in the run context
      completed by a dummy response ([rsar_inh]).
    - The loop and the return (Part 7).  [rinv st cs Γ H]: for some [ks],
      [RCallsK i ks cs]; [SlotsOK ks Γ]; [NoLoop]; [LastOK ks] of the
      kind of the state's next call; the values carried by the state are
      the values of the response slots at the corresponding positions,
      the first one even.  [rstep_ok]: at [RG] an odd response goes back
      to [RG] (the early [continue]) and an even one to [RX]; at [RT] the
      machine's test [s =? s'] is [rok s s'] ([rok_eqb], [s] even).
      [rclose]: [Close] by [close_done]; the [fin]s are nontrivial at the
      four response slots of the validating (last) iteration, the last
      four calls, whose slots [2 |cs| - 8 .. 2 |cs| - 1] are at the
      positions [0 .. 7] ([ksok_tail_T]; [rfin]); [bw_sum] is
      [RelaxedHoareSLTKInvLog.sl_read_close_rd] (the logged values of the
      four reads, with the keys of the package by [hat_pair];
      [rok s s' = true] from [rinv]; [PkgT] or "owns an [rd owner_i]", the
      latter turned into [¬ NoOwn] by [owns_not_noown]).  The footprint
      [Osl] ([RdShape]: skipped iterations [RI1] and full ones [RI4],
      then a final full one) is [rdshape_calls], by the parser of Part 1:
      a well-formed kind list ending in [KT] is a sequence of blocks [KG]
      and [KG; KX; KY; KT], the last one full ([ks_blocks],
      [ks_its_final], [rdshape_gen]).
    - The linearization point of a read is the emission of an
      [rd owner_i] after which the read owns no pending [rd owner_i]
      ([rd_G_update_weak] and [rd_T_update], through
      [RelaxedHoareSLTKInv.isl_read_lp]).

    ** Changes from [RelaxedHoareSLLRARead]
    - SLLRARead's Parts 0-1 ([dlia], the accessors [sval], [hat], [vat],
      [ghat], [gvat], ...) are [RelaxedHoareSLTKInv] Part 10.  Part 0 here
      is the kind list and the arithmetic of [qpos], Part 1 the parser;
      both are copied from the spike [.rocq-review/scripts/RLHLtk_spike_qpos.v]
      (its Parts 1-6), with [qpos_at_inv], [qpos_at_res] and [lastok_len]
      added.
    - [j mod 8] becomes [qpos ks j]; [rop], [RCallsR] become [ropk],
      [RCallsK] (and [RReads] for the dag); [SlotsOK], [NoLoop], [SUpd],
      [rsi], [rsr] and every [upd_*] lemma take the kind list; [fe_le],
      [fe_inv], [fe_res], [fe_d] are stated with [qpos] and [KsOK]; new:
      [rslot_ext], [slotsok_extend], [noloop_extend], [noloop_step].
      [rcall] takes the kind of the call; [rinv] carries [ks].  [chunk4],
      [rcalls_shift4] and [chunk4_calls] become the [Blocks] parser.
    - [nsi_all] is stated for any two reads of instance [i].  [rsar_inh]
      has the fetch-and-add case.
    - Renamed (plan §0): [sllra_*] → [sltk_*], [Sq i] → [So i]
      ([owner_i]), [isRdSq] → [isRdSo].
    - The statements of Parts 8-11 are SLLRARead's over the TK objects.

    ** K / S / P / R
    - K (Print Assumptions, Rocq 9.2.0, 2026-11-10): 103 of the 112
      [Lemma]/[Theorem]/[Corollary] results are closed under the global
      context, among them [read_provable_v], [read_provable_vti], [rnew],
      [rcall], [rclose], [rstep_ok], [sltk_main], [rlhl2_v_of_reads_inst],
      [qpos_iter], [ks_blocks] and [rdshape_calls].
      - [sltk_complin] and [sltk_complin_unguarded] use
        [Classical_Prop.classic], inherited from
        [RelaxedHoareCompLin.rlhl_complin_ei] through
        [RelaxedHoareLog.rlhl_complin_eihlv].
      - [sltk_rel_lin], [sltk_rel_lin_unguarded],
        [sltk_lb_trace_rel_lin], [sltk_no_rlhl2v_slRA],
        [sltk_no_rlhl2v_empty], [sltk_no_rlhl2v_slRA_self] and
        [sltk_slx_vs_slRA] use [classic] and
        [Eqdep.Eq_rect_eq.eq_rect_eq], inherited through
        [RelaxedHoareLog.rlhl_eihlv_rel_lin].
      No proof here uses an axiom directly; there is no [vm_compute] or
      [native_compute].
    - S: [read_provable_v] and [sltk_main] hold for every [tw] and every
      [si ⊇ slx].  [slx] is used at the linearization points: the read's
      ([rd_G_update_weak], [rd_T_update], through
      [RelaxedHoareSLTKInv.isl_read_lp]) and the write's
      ([RelaxedHoareSLTKWrite.write_provable]).  The hypothesis on [si] is
      [slx ⊆ si], with no irreflexivity.  [sltk_complin] is [RCompLin]
      over the plain [EI δS] (every trace, complete or not);
      [sltk_rel_lin] is about every complete trace.  The negatives hold
      for every [si ⊆ slRA] and every [tw] with [tw 1 ≠ tw 2]; they negate
      the [RLHL2Hyps] over [EIhlv δS] from [((((regs0, []), []), []))],
      for all [I], [R], [G].  Scope (plan §3):
      - underlay: LRA of trace.tex Ex. ex:local-ra with fetch-and-add, a
        sequential, multi-copy-atomic register file with the relation
        [sindep]; it is the tensor ⊗_i LRA[{next_i, owner_i, x_i, y_i}]
        with [Local] modes, encoded as one signature;
      - overlay: [EI δF];
      - each SeqLock has one writer thread (P1, the guard of [M2w]): a
        write on another thread runs [div]; the precondition form for the
        unguarded [M2] is [sltk_complin_unguarded];
      - the reader derivation covers every number of skipped and full
        iterations; [RelaxedHoareSLTKExec.skip_exec] is a module execution
        whose read skips an iteration (its first read of [owner_1] is odd)
        and then validates;
      - the writer derivation covers every number of spins
        ([RelaxedHoareSLTKWrite]);
      - the tags are the paper's dependency policy applied to the inlined
        body of decision 1, written by hand ([RelaxedHoareSLTKProg.wnext],
        [RelaxedHoareSLTKProg.wnext_tags]); the reader is untagged.
      The derivations are over the history presentation [EIhlv]; the
      conclusions are over [EI δS] ([RelaxedHoareLog.loglift_ei]).
    - P: paper (the PLDI draft at
      [async-ccal/POPL2027/relaxed linearizability/PLDI]; line numbers of
      2026-11-10): Fig. 4 (figures/OverviewComposition.tex l.24-36), its
      reader with the early [continue], with the ticket lock of implex.tex
      §6.3 (l.228-239) inlined; the RLHL write takes effect at the
      acquire, VLHL's at the release (l.212); the dependency policy,
      Appendix/implementation-details.tex l.99-111, with κ per method body
      (l.298-303), and the tags are this policy applied to the inlined
      body; LRA, trace.tex Ex. ex:local-ra (l.248-255).  The paper's LRA
      is over the register specification of Ex. ex:mem-cell (l.72-83),
      with [rd] and [wrt]; fetch-and-add is an operation of RCMem
      (l.198-206).  This development adds fetch-and-add to LRA as a [δS]
      case, with I_RA unchanged and mode [Local].  The rules are the
      mechanized RLHL of [RelaxedHoare] in the run-interpreter form of
      [RelaxedHoareRun]; the history presentation [EIhlv δS] restores the
      underlay projection of the paper's proof state, as in
      [RelaxedHoareSL2Read].
    - R: reviewer W1 (the abstract claim that the RLHL SeqLock admits LB),
      for the SeqLock of Fig. 4 itself (author decision 2026-11-10).
      [sltk_lb_trace_rel_lin] and [sltk_slx_vs_slRA] are the
      RLHL-verified form of that claim for this object, with the scope
      above: LB is a complete trace of the module, RLHL proves the module
      relaxed-linearizable at [slx], and for every [si ⊆ slRA] and every
      [tw] with [tw 1 ≠ tw 2] no [I], [R], [G] satisfy [RLHL2Hyps] over
      [EIhlv δS] for [M2w si tw] ([sltk_no_rlhl2v_slRA]).  The object is
      verified directly as one module over one signature. *)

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
Require Import examples.Relaxed.RelaxedHoareSLTKProg.
Require Import examples.Relaxed.RelaxedHoareSLTKInv.
Require Import examples.Relaxed.RelaxedHoareSLTKInvLog.
Require Import examples.Relaxed.RelaxedHoareSLTKWriteKit.
Require Import examples.Relaxed.RelaxedHoareSLTKWrite.
Require Import examples.Relaxed.RelaxedHoareSLTKExec.
Require examples.Relaxed.RelaxedHoareSL2Exec.

Import ListNotations.

Module RelaxedHoareSLTKRead.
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
  Import RelaxedHoareSLTKProg.
  Import RelaxedHoareSLTKInv.
  Import RelaxedHoareSLTKInvLog.

  (** ** Part 0. The kind list and the positions of the slots

      Copied from the spike [.rocq-review/scripts/RLHLtk_spike_qpos.v]
      (Parts 1-5 there); [dlia] is [RelaxedHoareSLTKInv]'s (Part 10), and
      [nth_error_snoc_last], [nth_error_snoc_cases] are
      [RelaxedHoareDag]'s.  [qpos_at_inv], [qpos_at_res] and
      [lastok_len] are added here. *)

  (** The kind of a reader call: the first [rd owner_i] of an iteration
      (G), [rd x_i] (X), [rd y_i] (Y), the validating [rd owner_i] (T). *)
  Inductive RKd := KG | KX | KY | KT.

  (** The offset of a call of that kind in its iteration. *)
  Definition koff x := match x with KG => 0 | KX => 1 | KY => 2 | KT => 3 end.

  (** The kind of call [c]; [KG] beyond the list. *)
  Definition kat (ks : list RKd) c := nth c ks KG.

  (** The position of slot [j] in its iteration (call [j / 2]; invocation
      at even, response at odd [j]).  It plays the role of SLLRA's
      [j mod 8]. *)
  Definition qpos ks j := 2 * koff (kat ks (j / 2)) + j mod 2.

  (** Each call kind has the right predecessor. *)
  Definition KsOK ks := forall c x, nth_error ks c = Some x -> match x with
    | KG => c = 0 \/ nth_error ks (c-1) = Some KG \/ nth_error ks (c-1) = Some KT
    | KX => 1 <= c /\ nth_error ks (c-1) = Some KG
    | KY => 1 <= c /\ nth_error ks (c-1) = Some KX
    | KT => 1 <= c /\ nth_error ks (c-1) = Some KY end.

  (** The fact-carrying in-edges [d -> j] of a slot at position [q] of an
      iteration starting at [b] (textually [RelaxedHoareSLLRARead.FE]). *)
  Definition FE (q j b d : nat) : Prop :=
    (q = 0 /\ 0 < j /\ d = j - 2) \/ ((q = 2 \/ q = 4) /\ d = b) \/
    (q = 6 /\ (d = b + 2 \/ d = b + 4)) \/ (q = 7 /\ d = b + 6).

  Lemma koff_le x : koff x <= 3.
  Proof. destruct x; cbn [koff]; lia. Qed.

  Lemma koff_0 x : koff x = 0 -> x = KG.
  Proof. destruct x; cbn [koff]; intros H; [reflexivity | discriminate H ..]. Qed.

  Lemma kat_of ks c x : nth_error ks c = Some x -> kat ks c = x.
  Proof. intros H. unfold kat. apply nth_error_nth. exact H. Qed.

  Lemma kat_some ks c : c < length ks -> nth_error ks c = Some (kat ks c).
  Proof. intros H. unfold kat. apply nth_error_nth'. exact H. Qed.

  Lemma kat_none ks c : length ks <= c -> kat ks c = KG.
  Proof. intros H. unfold kat. apply nth_overflow. exact H. Qed.

  Lemma kat_app ks ks' c : c < length ks -> kat (ks ++ ks') c = kat ks c.
  Proof. intros H. unfold kat. apply app_nth1. exact H. Qed.

  Lemma kat_last ks x : kat (ks ++ [x]) (length ks) = x.
  Proof. unfold kat. rewrite app_nth2 by lia. rewrite Nat.sub_diag. reflexivity. Qed.

  (** The index half of [rslot_ext]: slots below the end of [ks] do not
      see an extension of [ks]. *)
  Lemma qpos_app ks ks' j : j / 2 < length ks -> qpos (ks ++ ks') j = qpos ks j.
  Proof. intros H. unfold qpos. rewrite kat_app by exact H. reflexivity. Qed.

  Lemma div2_lt j n : j < 2 * n -> j / 2 < n.
  Proof. intros H. dlia. Qed.

  Lemma nat_cr j : exists c r, r < 2 /\ j = 2 * c + r.
  Proof. exists (j / 2), (j mod 2). split; [apply Nat.mod_upper_bound; discriminate | apply Nat.div_mod_eq]. Qed.

  Lemma qpos_cr ks c r : r < 2 -> qpos ks (2 * c + r) = 2 * koff (kat ks c) + r.
  Proof.
    intros Hr. unfold qpos.
    assert (E1 : (2 * c + r) / 2 = c) by dlia.
    assert (E2 : (2 * c + r) mod 2 = r) by dlia.
    rewrite E1, E2. reflexivity.
  Qed.

  Lemma qpos_even ks c : qpos ks (2 * c) = 2 * koff (kat ks c).
  Proof. rewrite <- (Nat.add_0_r (2 * c)), (qpos_cr ks c 0) by lia. lia. Qed.

  Lemma qpos_odd ks c : qpos ks (S (2 * c)) = 2 * koff (kat ks c) + 1.
  Proof. rewrite <- Nat.add_1_r. apply qpos_cr. lia. Qed.

  Lemma qpos_lt8 ks j : qpos ks j < 8.
  Proof.
    unfold qpos. pose proof (koff_le (kat ks (j / 2))). pose proof (Nat.mod_upper_bound j 2 ltac:(discriminate)). lia.
  Qed.

  Lemma qpos_mod2 ks j : qpos ks j mod 2 = j mod 2.
  Proof. unfold qpos. dlia. Qed.

  (** The positions of the call appended to [ks]. *)
  Lemma qpos_last ks x r : r < 2 -> qpos (ks ++ [x]) (2 * length ks + r) = 2 * koff x + r.
  Proof. intros Hr. rewrite (qpos_cr _ _ _ Hr), kat_last. reflexivity. Qed.

  Lemma qpos_at_inv ks x n : n = 2 * length ks -> qpos (ks ++ [x]) n = 2 * koff x.
  Proof. intros ->. pose proof (qpos_last ks x 0 ltac:(lia)) as E. rewrite Nat.add_0_r in E. rewrite E. lia. Qed.

  Lemma qpos_at_res ks x n : n = 2 * length ks -> qpos (ks ++ [x]) (S n) = 2 * koff x + 1.
  Proof. intros ->. rewrite <- Nat.add_1_r. apply qpos_last. lia. Qed.

  (** The call [c] is the [koff (kat ks c)]-th of its iteration: the
      [m] calls before it have the offsets [koff (kat ks c) - m]. *)
  Lemma ksok_back ks c : KsOK ks ->
    koff (kat ks c) <= c /\ (forall m, m <= koff (kat ks c) -> koff (kat ks (c - m)) = koff (kat ks c) - m).
  Proof.
    intros Hok. destruct (Nat.lt_ge_cases c (length ks)) as [Hc | Hc].
    2: { rewrite (kat_none ks c Hc). cbn [koff]. split; [lia |]. intros m Hm.
         destruct m as [| m]; [| lia]. rewrite Nat.sub_0_r, (kat_none ks c Hc). reflexivity. }
    pose proof (Hok c (kat ks c) (kat_some ks c Hc)) as Hx. revert Hx.
    destruct (kat ks c) eqn:Ek; intros Hx; cbn [koff].
    - split; [lia |]. intros m Hm. destruct m as [| m]; [| lia]. rewrite Nat.sub_0_r, Ek. reflexivity.
    - destruct Hx as [H1 E1]. split; [lia |]. intros m Hm.
      destruct m as [| [| m]]; [rewrite Nat.sub_0_r, Ek; reflexivity | rewrite (kat_of _ _ _ E1); reflexivity | lia].
    - destruct Hx as [H1 E1]. destruct (Hok _ _ E1) as [H2 E2].
      split; [lia |]. intros m Hm.
      destruct m as [| [| [| m]]];
        [ rewrite Nat.sub_0_r, Ek; reflexivity
        | rewrite (kat_of _ _ _ E1); reflexivity
        | replace (c - 2) with (c - 1 - 1) by lia; rewrite (kat_of _ _ _ E2); reflexivity
        | lia ].
    - destruct Hx as [H1 E1]. destruct (Hok _ _ E1) as [H2 E2]. destruct (Hok _ _ E2) as [H3 E3].
      split; [lia |]. intros m Hm.
      destruct m as [| [| [| [| m]]]];
        [ rewrite Nat.sub_0_r, Ek; reflexivity
        | rewrite (kat_of _ _ _ E1); reflexivity
        | replace (c - 2) with (c - 1 - 1) by lia; rewrite (kat_of _ _ _ E2); reflexivity
        | replace (c - 3) with (c - 1 - 1 - 1) by lia; rewrite (kat_of _ _ _ E3); reflexivity
        | lia ].
  Qed.

  (** The core of [qpos_iter]: no premise on the length of [ks]. *)
  Lemma qpos_iter0 ks j : KsOK ks ->
    qpos ks j < 8 /\ (j - qpos ks j) mod 2 = 0 /\
    (forall p, j - qpos ks j <= p <= j -> qpos ks p = p - (j - qpos ks j)) /\ kat ks ((j - qpos ks j) / 2) = KG.
  Proof.
    intros Hok. destruct (nat_cr j) as (c & r & Hr & ->).
    rewrite (qpos_cr ks c r Hr).
    destruct (ksok_back ks c Hok) as [Hoc Hback].
    pose proof (koff_le (kat ks c)) as Ho3.
    set (o := koff (kat ks c)) in *. clearbody o.
    replace (2 * c + r - (2 * o + r)) with (2 * (c - o)) by lia.
    split; [lia |]. split; [dlia |]. split.
    - intros p Hp. destruct (nat_cr p) as (c' & r' & Hr' & ->).
      rewrite (qpos_cr ks c' r' Hr').
      assert (E : kat ks c' = kat ks (c - (c - c'))) by (f_equal; lia).
      rewrite E, (Hback (c - c')) by lia. lia.
    - assert (E : 2 * (c - o) / 2 = c - o) by dlia. rewrite E.
      apply koff_0. rewrite (Hback o) by lia. lia.
  Qed.

  (** Plan §2.11, as stated.  [q] is the position of slot [j] in its
      iteration and [b] the iteration's first slot (a G invocation); the
      slots [b .. j] are at the positions [0 .. q]. *)
  Lemma qpos_iter ks j : KsOK ks -> j / 2 < length ks ->
    let q := qpos ks j in let b := j - q in
    q < 8 /\ b mod 2 = 0 /\ (forall p, b <= p <= j -> qpos ks p = p - b) /\ kat ks (b / 2) = KG.
  Proof. intros Hok _. exact (qpos_iter0 ks j Hok). Qed.

  Lemma qpos_le ks j : KsOK ks -> qpos ks j <= j.
  Proof.
    intros Hok. destruct (qpos_iter0 ks j Hok) as (_ & _ & Hp & _).
    destruct (Nat.le_gt_cases (qpos ks j) j) as [H | H]; [exact H |].
    exfalso. assert (E : qpos ks j = j - (j - qpos ks j)) by (apply Hp; lia). lia.
  Qed.

  (** The call before a G call is a G call (the previous one was skipped)
      or a T call (the previous iteration failed to validate). *)
  Lemma qpos_G_prev ks n : KsOK ks -> n / 2 < length ks -> qpos ks n = 0 -> 0 < n ->
    n mod 2 = 0 /\ (qpos ks (n - 2) = 0 \/ qpos ks (n - 2) = 6).
  Proof.
    intros Hok Hl Hq Hn0. destruct (nat_cr n) as (c & r & Hr & ->).
    rewrite (qpos_cr ks c r Hr) in Hq.
    assert (Er : r = 0) by lia. subst r.
    assert (Ek : kat ks c = KG) by (apply koff_0; lia).
    assert (Ec : (2 * c + 0) / 2 = c) by dlia. rewrite Ec in Hl.
    split; [dlia |].
    pose proof (kat_some ks c Hl) as Hs. rewrite Ek in Hs.
    replace (2 * c + 0 - 2) with (2 * (c - 1) + 0) by lia. rewrite (qpos_cr ks (c - 1) 0) by lia.
    destruct (Hok c KG Hs) as [H0 | [E | E]].
    - lia.
    - rewrite (kat_of _ _ _ E). left. reflexivity.
    - rewrite (kat_of _ _ _ E). right. reflexivity.
  Qed.

  (** The validating iteration of a list ending in [KT]: the last eight
      slots are at the positions [0 .. 7]. *)
  Lemma ksok_tail_T ks0 : KsOK (ks0 ++ [KT]) ->
    3 <= length ks0 /\ forall p, p < 8 -> qpos (ks0 ++ [KT]) (2 * length ks0 - 6 + p) = p.
  Proof.
    intros Hok.
    assert (Hq : qpos (ks0 ++ [KT]) (2 * length ks0 + 1) = 7) by (rewrite qpos_last by lia; reflexivity).
    assert (Hl : (2 * length ks0 + 1) / 2 < length (ks0 ++ [KT])) by (rewrite length_app; cbn [length]; dlia).
    pose proof (qpos_le _ (2 * length ks0 + 1) Hok) as Hle. rewrite Hq in Hle.
    destruct (qpos_iter (ks0 ++ [KT]) (2 * length ks0 + 1) Hok Hl) as (_ & _ & Hp & _).
    rewrite Hq in Hp.
    split; [lia |]. intros p Hp8. rewrite Hp by lia. lia.
  Qed.

  (** [fe_d]: a fact edge goes from an earlier invocation. *)
  Lemma fe_d ks n d : KsOK ks -> FE (qpos ks n) n (n - qpos ks n) d -> d < n /\ d mod 2 = 0.
  Proof.
    intros Hok Hfe. pose proof (qpos_le ks n Hok) as Hle. pose proof (qpos_mod2 ks n) as Hn2.
    destruct (qpos_iter0 ks n Hok) as (_ & Hb & _ & _).
    unfold FE in Hfe.
    destruct Hfe as [(Hq & Hn0 & ->) | [([Hq | Hq] & ->) | [(Hq & [-> | ->]) | (Hq & ->)]]]; rewrite Hq in *; dlia.
  Qed.

  (** [fe_le]: no G or T invocation (the slots that may linearize) lies
      strictly between the ends of a fact edge, and below the T response
      no invocation does. *)
  Lemma fe_le ks n d g : KsOK ks ->
    FE (qpos ks n) n (n - qpos ks n) d -> g < n ->
    (qpos ks g = 0 \/ qpos ks g = 6 \/ (qpos ks n = 7 /\ g mod 2 = 0)) ->
    g <= d /\ d mod 2 = 0 /\ d < n.
  Proof.
    intros Hok Hfe Hgn Hg.
    destruct (fe_d ks n d Hok Hfe) as [Hdn Hd2].
    split; [| split; [exact Hd2 | exact Hdn]].
    pose proof (qpos_mod2 ks g) as Hg2. pose proof (qpos_mod2 ks n) as Hn2.
    pose proof (qpos_le ks n Hok) as Hle.
    destruct (qpos_iter0 ks n Hok) as (_ & Hb & Hp & _).
    assert (Hge : g mod 2 = 0).
    { destruct Hg as [E | [E | [_ E]]]; [rewrite E in Hg2; dlia | rewrite E in Hg2; dlia | exact E]. }
    unfold FE in Hfe.
    destruct Hfe as [(Hq & Hn0 & ->) | [([Hq | Hq] & ->) | [(Hq & [-> | ->]) | (Hq & ->)]]]; rewrite Hq in *.
    - dlia.
    - dlia.
    - (* Y invocation: the X invocation between is at position 2 *)
      assert (Hne : g <> n - 4 + 2).
      { intros ->. rewrite (Hp (n - 4 + 2)) in Hg by lia. lia. }
      dlia.
    - (* T invocation from X: the Y invocation between is at position 4 *)
      assert (Hne : g <> n - 6 + 4).
      { intros ->. rewrite (Hp (n - 6 + 4)) in Hg by lia. lia. }
      dlia.
    - dlia.
    - dlia.
  Qed.

  (** [fe_inv]: an edge into an invocation joins two invocations. *)
  Lemma fe_inv ks n d : KsOK ks -> FE (qpos ks n) n (n - qpos ks n) d -> qpos ks n <> 7 ->
    exists a j, n = 2 * j /\ d = 2 * a /\ a < j.
  Proof.
    intros Hok Hfe H7. destruct (fe_d ks n d Hok Hfe) as [Hdn Hd2].
    pose proof (qpos_mod2 ks n) as Hn2.
    assert (Hne : n mod 2 = 0).
    { unfold FE in Hfe.
      destruct Hfe as [(Hq & _) | [([Hq | Hq] & _) | [(Hq & _) | (Hq & _)]]]; rewrite Hq in Hn2;
        [dlia | dlia | dlia | dlia | contradiction]. }
    exists (d / 2), (n / 2). dlia.
  Qed.

  (** [fe_res]: an edge into a response comes from its own invocation. *)
  Lemma fe_res ks n d : KsOK ks -> FE (qpos ks n) n (n - qpos ks n) d -> qpos ks n = 7 ->
    exists j, n = S (2 * j) /\ d = 2 * j.
  Proof.
    intros Hok Hfe H7. pose proof (qpos_le ks n Hok) as Hle. pose proof (qpos_mod2 ks n) as Hn2.
    unfold FE in Hfe. rewrite H7 in *.
    destruct Hfe as [(Hq & _) | [([Hq | Hq] & _) | [(Hq & _) | (_ & ->)]]]; try discriminate Hq.
    exists (n / 2). dlia.
  Qed.

  (** [fe_src]: the index half of [est_in].  The source of an edge into a
      G invocation is a G or T invocation; every other source is in the
      target's iteration, at position [d - b]. *)
  Lemma fe_src ks n d : KsOK ks -> n / 2 < length ks -> FE (qpos ks n) n (n - qpos ks n) d ->
    (qpos ks n = 0 /\ (qpos ks d = 0 \/ qpos ks d = 6)) \/
    (qpos ks n <> 0 /\ n - qpos ks n <= d /\ qpos ks d = d - (n - qpos ks n)).
  Proof.
    intros Hok Hl Hfe. pose proof (qpos_le ks n Hok) as Hle.
    destruct (qpos_iter0 ks n Hok) as (_ & _ & Hp & _).
    unfold FE in Hfe.
    destruct Hfe as [(Hq & Hn0 & ->) | [([Hq | Hq] & ->) | [(Hq & [-> | ->]) | (Hq & ->)]]].
    - left. split; [exact Hq |]. exact (proj2 (qpos_G_prev ks n Hok Hl Hq Hn0)).
    - right. rewrite Hq in *. split; [discriminate | split; [lia | apply Hp; lia]].
    - right. rewrite Hq in *. split; [discriminate | split; [lia | apply Hp; lia]].
    - right. rewrite Hq in *. split; [discriminate | split; [lia | apply Hp; lia]].
    - right. rewrite Hq in *. split; [discriminate | split; [lia | apply Hp; lia]].
    - right. rewrite Hq in *. split; [discriminate | split; [lia | apply Hp; lia]].
  Qed.

  (** Growing a kind list by one call. *)
  Lemma nth_error_app_l {A} (l l' : list A) n a : nth_error l n = Some a -> nth_error (l ++ l') n = Some a.
  Proof. intros H. rewrite nth_error_app1; [exact H |]. apply nth_error_Some. rewrite H. discriminate. Qed.

  (** The kind of the last call of [ks] allows a next call of kind [x]
      (the last-kind facts of the machine invariant [rinv]). *)
  Definition LastOK (ks : list RKd) (x : RKd) : Prop :=
    match x with
    | KG => ks = [] \/ exists ks0, ks = ks0 ++ [KG] \/ ks = ks0 ++ [KT]
    | KX => exists ks0, ks = ks0 ++ [KG]
    | KY => exists ks0, ks = ks0 ++ [KX]
    | KT => exists ks0, ks = ks0 ++ [KY]
    end.

  Lemma ksok_nil : KsOK [].
  Proof. intros c x H. destruct c; discriminate H. Qed.

  Lemma ksok_prefix ks ks' : KsOK (ks ++ ks') -> KsOK ks.
  Proof.
    intros Hok c x Hc.
    assert (Hlt : c < length ks) by (apply nth_error_Some; rewrite Hc; discriminate).
    pose proof (Hok c x (nth_error_app_l ks ks' c x Hc)) as Hx.
    assert (E : nth_error (ks ++ ks') (c - 1) = nth_error ks (c - 1)) by (apply nth_error_app1; lia).
    destruct x; rewrite E in Hx; exact Hx.
  Qed.

  Lemma ksok_snoc ks x : KsOK ks -> LastOK ks x -> KsOK (ks ++ [x]).
  Proof.
    intros Hok Hl c y Hc.
    destruct (nth_error_snoc_cases ks x c y Hc) as [(Hlt & Hc') | (-> & ->)].
    - pose proof (Hok c y Hc') as Hy.
      destruct y.
      + destruct Hy as [Hy | [Hy | Hy]]; [left; exact Hy | right; left | right; right]; apply nth_error_app_l; exact Hy.
      + destruct Hy as [Hy1 Hy]. split; [exact Hy1 | apply nth_error_app_l; exact Hy].
      + destruct Hy as [Hy1 Hy]. split; [exact Hy1 | apply nth_error_app_l; exact Hy].
      + destruct Hy as [Hy1 Hy]. split; [exact Hy1 | apply nth_error_app_l; exact Hy].
    - destruct x; cbn [LastOK] in Hl.
      + destruct Hl as [-> | (ks0 & [-> | ->])]; [left; reflexivity | right; left | right; right];
          rewrite length_app; cbn [length]; replace (length ks0 + 1 - 1) with (length ks0) by lia;
          apply nth_error_app_l; apply nth_error_snoc_last.
      + destruct Hl as (ks0 & ->). rewrite length_app; cbn [length].
        split; [lia |]. replace (length ks0 + 1 - 1) with (length ks0) by lia.
        apply nth_error_app_l; apply nth_error_snoc_last.
      + destruct Hl as (ks0 & ->). rewrite length_app; cbn [length].
        split; [lia |]. replace (length ks0 + 1 - 1) with (length ks0) by lia.
        apply nth_error_app_l; apply nth_error_snoc_last.
      + destruct Hl as (ks0 & ->). rewrite length_app; cbn [length].
        split; [lia |]. replace (length ks0 + 1 - 1) with (length ks0) by lia.
        apply nth_error_app_l; apply nth_error_snoc_last.
  Qed.

  Lemma snoc_prev (ks : list RKd) y z : 1 <= length ks -> nth_error (ks ++ [y]) (length ks - 1) = Some z ->
    exists ks0, ks = ks0 ++ [z].
  Proof.
    intros Hl H.
    assert (Hne : ks <> []) by (intros ->; cbn in Hl; lia).
    destruct (exists_last Hne) as (ks0 & a & ->).
    exists ks0. rewrite length_app in H. cbn [length] in H. replace (length ks0 + 1 - 1) with (length ks0) in H by lia.
    rewrite <- app_assoc in H. rewrite nth_error_app2 in H by lia. rewrite Nat.sub_diag in H. cbn in H.
    injection H as ->. reflexivity.
  Qed.

  Lemma ksok_snoc_inv ks x : KsOK (ks ++ [x]) -> KsOK ks /\ LastOK ks x.
  Proof.
    intros Hok. split; [exact (ksok_prefix ks [x] Hok) |].
    pose proof (Hok (length ks) x (nth_error_snoc_last ks x)) as Hx.
    destruct x; cbn [LastOK].
    - destruct (Nat.eq_dec (length ks) 0) as [H0 | Hn]; [left; apply length_zero_iff_nil; exact H0 |].
      right. destruct Hx as [H0 | [E | E]]; [lia | |].
      + destruct (snoc_prev ks KG KG ltac:(lia) E) as (ks0 & ->). exists ks0. left. reflexivity.
      + destruct (snoc_prev ks KG KT ltac:(lia) E) as (ks0 & ->). exists ks0. right. reflexivity.
    - destruct Hx as [H1 E]. exact (snoc_prev ks KX KG H1 E).
    - destruct Hx as [H1 E]. exact (snoc_prev ks KY KX H1 E).
    - destruct Hx as [H1 E]. exact (snoc_prev ks KT KY H1 E).
  Qed.

  (** A call of kind [x] after [ks] is call [koff x] or later of the
      run. *)
  Lemma lastok_len ks x : KsOK ks -> LastOK ks x -> koff x <= length ks.
  Proof.
    intros Hok Hl. pose proof (qpos_le (ks ++ [x]) (2 * length ks) (ksok_snoc ks x Hok Hl)) as Hle.
    rewrite (qpos_at_inv ks x (2 * length ks) eq_refl) in Hle. lia.
  Qed.

  (** ** Part 1. The kind lists of finished runs (the parser half of
      [rdshape_calls]; spike Part 6) *)

  (** The kind lists of reader runs, built by snoc: skipped iterations
      (one G call) and full iterations (G X Y T). *)
  Inductive Blocks : list RKd -> Prop :=
  | BNil : Blocks []
  | BSkip ks : Blocks ks -> Blocks (ks ++ [KG])
  | BFull ks : Blocks ks -> Blocks (ks ++ [KG; KX; KY; KT]).

  (** Every well-formed kind list after which a G call may come is a
      sequence of blocks; strong induction on the length, from the end. *)
  Lemma ks_blocks_gen n : forall ks, length ks <= n -> KsOK ks -> LastOK ks KG -> Blocks ks.
  Proof.
    induction n as [| n IH]; intros ks Hl Hok Hlast.
    - destruct ks; [constructor | cbn in Hl; lia].
    - destruct Hlast as [-> | (ks0 & [-> | ->])]; [constructor | |].
      + destruct (ksok_snoc_inv ks0 KG Hok) as [Hok0 Hl0].
        apply BSkip. apply IH; [rewrite length_app in Hl; cbn in Hl; lia | exact Hok0 | exact Hl0].
      + destruct (ksok_snoc_inv ks0 KT Hok) as [Hok0 (ks1 & ->)].
        destruct (ksok_snoc_inv ks1 KY Hok0) as [Hok1 (ks2 & ->)].
        destruct (ksok_snoc_inv ks2 KX Hok1) as [Hok2 (ks3 & ->)].
        destruct (ksok_snoc_inv ks3 KG Hok2) as [Hok3 Hl3].
        replace ((((ks3 ++ [KG]) ++ [KX]) ++ [KY]) ++ [KT]) with (ks3 ++ [KG; KX; KY; KT])
          by (rewrite <- !app_assoc; reflexivity).
        apply BFull. apply IH; [rewrite !length_app in Hl; cbn in Hl; lia | exact Hok3 | exact Hl3].
  Qed.

  (** Plan §2.11/§4, as stated. *)
  Lemma ks_blocks ks : KsOK ks -> last ks KG = KT -> Blocks ks.
  Proof.
    intros Hok Hl. apply (ks_blocks_gen (length ks) ks (le_n _) Hok).
    assert (Hne : ks <> []) by (intros ->; discriminate Hl).
    destruct (exists_last Hne) as (ks0 & a & E). rewrite E, last_last in Hl. subst a.
    cbn [LastOK]. right. exists ks0. right. exact E.
  Qed.

  (** When the last kind is [KT], the last block is a full iteration. *)
  Lemma blocks_last_T ks : Blocks ks -> last ks KG = KT -> exists ks0, Blocks ks0 /\ ks = ks0 ++ [KG; KX; KY; KT].
  Proof.
    intros Hb. destruct Hb as [| ks0 Hb0 | ks0 Hb0]; intros Hl.
    - cbn in Hl. discriminate Hl.
    - rewrite last_last in Hl. discriminate Hl.
    - exists ks0. split; [exact Hb0 | reflexivity].
  Qed.

  (** The kinds of the calls of an iteration ([RIt], [it_hs]:
      [RelaxedHoareSLTKInv]). *)
  Definition it_ks (it : RIt) : list RKd := match it with RI1 _ => [KG] | RI4 _ _ _ _ => [KG; KX; KY; KT] end.

  Lemma it_len it : length (it_ks it) = length (it_hs it).
  Proof. destruct it; reflexivity. Qed.

  Lemma flat_len its : length (flat_map it_ks its) = length (flat_map it_hs its).
  Proof. induction its as [| it its IH]; [reflexivity |]. cbn [flat_map]. rewrite !length_app, it_len, IH. reflexivity. Qed.

  Lemma split_len {A} (l : list A) n : n <= length l -> exists l1 l2, l = l1 ++ l2 /\ length l1 = n.
  Proof.
    revert l. induction n as [| n IH]; intros l Hl.
    - exists [], l. split; reflexivity.
    - destruct l as [| a l]; cbn in Hl; [lia |].
      destruct (IH l ltac:(lia)) as (l1 & l2 & -> & E). exists (a :: l1), l2. split; [reflexivity | cbn; lia].
  Qed.

  (** A sequence of blocks with one handle per call is a list of
      iterations. *)
  Lemma blocks_its ks : Blocks ks -> forall hs, length hs = length ks ->
    exists its, ks = flat_map it_ks its /\ hs = flat_map it_hs its.
  Proof.
    induction 1 as [| ks Hb IH | ks Hb IH]; intros hs Hl.
    - exists []. split; [reflexivity |]. destruct hs; [reflexivity | discriminate Hl].
    - rewrite length_app in Hl. cbn [length] in Hl.
      destruct (split_len hs (length ks) ltac:(lia)) as (hs1 & hs2 & -> & E1).
      rewrite length_app in Hl.
      destruct hs2 as [| h [| h' hs2]]; cbn [length] in Hl; try lia.
      destruct (IH hs1 E1) as (its & -> & ->).
      exists (its ++ [RI1 h]). rewrite !flat_map_app. cbn [flat_map it_ks it_hs app]. split; reflexivity.
    - rewrite length_app in Hl. cbn [length] in Hl.
      destruct (split_len hs (length ks) ltac:(lia)) as (hs1 & hs2 & -> & E1).
      rewrite length_app in Hl.
      destruct hs2 as [| hG [| hX [| hY [| hT [| h' hs2]]]]]; cbn [length] in Hl; try lia.
      destruct (IH hs1 E1) as (its & -> & ->).
      exists (its ++ [RI4 hG hX hY hT]). rewrite !flat_map_app. cbn [flat_map it_ks it_hs app]. split; reflexivity.
  Qed.

  (** The footprint shape at the handle level: iterations, then a final
      full (validating) one. *)
  Lemma ks_its_final ks hs : KsOK ks -> last ks KG = KT -> length hs = length ks ->
    exists its hG hX hY hT, ks = flat_map it_ks its ++ [KG; KX; KY; KT] /\ hs = flat_map it_hs its ++ [hG; hX; hY; hT].
  Proof.
    intros Hok Hlast Hl.
    destruct (blocks_last_T ks (ks_blocks ks Hok Hlast) Hlast) as (ks0 & Hb0 & ->).
    rewrite length_app in Hl. cbn [length] in Hl.
    destruct (split_len hs (length ks0) ltac:(lia)) as (hs1 & hs2 & -> & E1).
    rewrite length_app in Hl.
    destruct hs2 as [| hG [| hX [| hY [| hT [| h' hs2]]]]]; cbn [length] in Hl; try lia.
    destruct (blocks_its ks0 Hb0 hs1 E1) as (its & -> & ->).
    exists its, hG, hX, hY, hT. split; reflexivity.
  Qed.

  (** One event per call, from its kind and its handle. *)
  Fixpoint zipk {A} (f : RKd -> nat -> A) (ks : list RKd) (hs : list nat) : list A :=
    match ks, hs with
    | x :: ks', h :: hs' => f x h :: zipk f ks' hs'
    | _, _ => []
    end.

  Lemma zipk_app {A} (f : RKd -> nat -> A) ks1 ks2 hs1 hs2 :
    length ks1 = length hs1 -> zipk f (ks1 ++ ks2) (hs1 ++ hs2) = zipk f ks1 hs1 ++ zipk f ks2 hs2.
  Proof.
    revert hs1. induction ks1 as [| x ks1 IH]; intros [| h hs1] Hl; cbn in Hl |- *; try discriminate Hl.
    - reflexivity.
    - rewrite IH by lia. reflexivity.
  Qed.

  Lemma zipk_flat {A} (f : RKd -> nat -> A) its :
    zipk f (flat_map it_ks its) (flat_map it_hs its) = flat_map (fun it => zipk f (it_ks it) (it_hs it)) its.
  Proof.
    induction its as [| it its IH]; [reflexivity |].
    cbn [flat_map]. rewrite zipk_app by apply it_len. rewrite IH. reflexivity.
  Qed.

  (** A per-call event map that agrees with [f] on the kind list. *)
  Lemma map_zipk {C A} (g : C -> A) (hof : C -> nat) (f : RKd -> nat -> A) ks (l : list C) :
    length ks = length l -> (forall c x, nth_error l c = Some x -> g x = f (kat ks c) (hof x)) ->
    map g l = zipk f ks (map hof l).
  Proof.
    revert ks. induction l as [| a l IH]; intros [| x ks] Hl Hg; cbn in Hl |- *; try discriminate Hl.
    - reflexivity.
    - f_equal.
      + exact (Hg 0 a eq_refl).
      + apply IH; [lia |]. intros c y Hc. exact (Hg (S c) y Hc).
  Qed.

  (** The parser half of [rdshape_calls], at the event level, for any
      calls [l], handles [hof] and per-call events [g]. *)
  Lemma rdshape_gen {C A} (g : C -> A) (hof : C -> nat) (f : RKd -> nat -> A) ks (l : list C) :
    KsOK ks -> last ks KG = KT -> length ks = length l ->
    (forall c x, nth_error l c = Some x -> g x = f (kat ks c) (hof x)) ->
    exists its hG hX hY hT,
      map hof l = flat_map it_hs its ++ [hG; hX; hY; hT] /\
      map g l = flat_map (fun it => zipk f (it_ks it) (it_hs it)) its ++ zipk f [KG; KX; KY; KT] [hG; hX; hY; hT].
  Proof.
    intros Hok Hlast Hl Hg.
    destruct (ks_its_final ks (map hof l) Hok Hlast ltac:(rewrite length_map; lia))
      as (its & hG & hX & hY & hT & Eks & Ehs).
    exists its, hG, hX, hY, hT. split; [exact Ehs |].
    rewrite (map_zipk g hof f ks l Hl Hg), Eks, Ehs.
    rewrite zipk_app by apply flat_len. rewrite zipk_flat. reflexivity.
  Qed.

  (** ** Part 2. The calls of the reader and its dependency dag *)

  Section Dag.
    Context (si : FOp -> FOp -> Prop) (i : nat).

    Local Abbreviation ES := E_L.
    Local Abbreviation FS := (F2 si).
    Local Abbreviation V := (EIhlv (E := E_L) δS).
    Local Abbreviation VF := (RelaxedHoareSpec.EI (F := F2 si) δF).

    (** The operation of a call of kind [x]. *)
    Definition ropk (x : RKd) : SOp :=
      match x with KG | KT => sRd (So i) | KX => sRd (Sx i) | KY => sRd (Sy i) end.

    (** Every call is an untagged read of instance [i]. *)
    Definition RReads (cs : list (RCall ES)) : Prop :=
      forall c x, nth_error cs c = Some x -> (exists l, rc_op x = sRd l /\ linst l = i) /\ rc_dix x = [].

    (** The calls [cs] of a run of the reader with kind list [ks]: call
        [c] has operation [ropk (kat ks c)] and no tag. *)
    Definition RCallsK (ks : list RKd) (cs : list (RCall ES)) : Prop :=
      length ks = length cs /\ KsOK ks /\
      forall c x, nth_error cs c = Some x -> rc_op x = ropk (kat ks c) /\ rc_dix x = [].

    Lemma ropk_rd x : exists l, ropk x = sRd l /\ linst l = i.
    Proof. destruct x; cbn [ropk]; eexists; split; reflexivity. Qed.

    Lemma rcallsk_reads ks cs : RCallsK ks cs -> RReads cs.
    Proof.
      intros (_ & _ & Hc) c x Hx. destruct (Hc c x Hx) as [Ho Hd]. split; [rewrite Ho; apply ropk_rd | exact Hd].
    Qed.

    Lemma rcallsk_nil : RCallsK [] [].
    Proof. split; [reflexivity |]. split; [exact ksok_nil |]. intros c x Hc. destruct c; discriminate. Qed.

    Lemma rcallsk_snoc ks kd cs hu :
      RCallsK ks cs -> LastOK ks kd -> RCallsK (ks ++ [kd]) (cs ++ [@mkRCall ES hu (ropk kd) []]).
    Proof.
      intros (Hl & Hok & Hc) Hlast. split; [rewrite !length_app, Hl; reflexivity |].
      split; [exact (ksok_snoc ks kd Hok Hlast) |].
      intros c x Hx. destruct (nth_error_snoc_cases _ _ _ _ Hx) as [(Hlt & Hx') | (-> & ->)].
      - rewrite kat_app by lia. exact (Hc c x Hx').
      - rewrite <- Hl, kat_last. split; reflexivity.
    Qed.

    (** No two calls of the reader are semi-independent: reads of one
        instance never cross ([RelaxedHoareSLTKProg.rd_rd_blocking]). *)
    Lemma nsi_all o o' : (exists l, o = sRd l /\ linst l = i) -> (exists l, o' = sRd l /\ linst l = i) -> ~ sindep o o'.
    Proof. intros (l & -> & El) (l' & -> & El'). apply rd_rd_blocking. congruence. Qed.

    Section Ctx.
      Context (k : CallKey FS).

      (** An (F2) edge between the invocations of any two calls [a < j]. *)
      Lemma dp_inv (Γ : list (Slot V VF)) H cs a j :
        RunCtx k Γ H cs -> RReads cs -> a < j -> j < length cs -> dprec (evs Γ) (2 * a) (2 * j).
      Proof.
        intros Hc Hr Ha Hj.
        destruct (nth_error cs j) as [c |] eqn:Ej; [| apply nth_error_None in Ej; lia].
        destruct (nth_error cs a) as [ca |] eqn:Ea; [| apply nth_error_None in Ea; lia].
        apply (proj2 (dprec_run k Γ H cs (2 * a) (2 * j) Hc)).
        exists j, c. split; [exact Ej |]. left. split; [reflexivity |].
        exists a, ca. split; [exact Ea |]. split; [exact Ha |]. left. split; [reflexivity |].
        exact (nsi_all _ _ (proj1 (Hr a ca Ea)) (proj1 (Hr j c Ej))).
      Qed.

      (** The edge from an invocation to its own response. *)
      Lemma dp_res (Γ : list (Slot V VF)) H cs j : RunCtx k Γ H cs -> j < length cs -> dprec (evs Γ) (2 * j) (S (2 * j)).
      Proof.
        intros Hc Hj. destruct (nth_error cs j) as [c |] eqn:Ej; [| apply nth_error_None in Ej; lia].
        apply (proj2 (dprec_run k Γ H cs (2 * j) (S (2 * j)) Hc)).
        exists j, c. split; [exact Ej |]. right. split; reflexivity.
      Qed.

      (** Every pair of invocations is ordered. *)
      Lemma bef_inv (Γ : list (Slot V VF)) H cs a j :
        RunCtx k Γ H cs -> RReads cs -> a <= j -> j < length cs -> before (evs Γ) (2 * a) (2 * j).
      Proof.
        intros Hc Hr Haj Hj. destruct (Nat.eq_dec a j) as [-> | Hne]; [apply before_refl |].
        apply before_dprec. apply (dp_inv Γ H cs a j Hc Hr); lia.
      Qed.

      (** The same, by slot position: an invocation slot [y] precedes
          every later slot [n]. *)
      Lemma bef_pos (Γ : list (Slot V VF)) H cs y n :
        RunCtx k Γ H cs -> RReads cs -> y mod 2 = 0 -> y <= n -> n < length Γ -> before (evs Γ) y n.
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
          and (F2) edges join invocations. *)
      Lemma res_no_out (Γ : list (Slot V VF)) H cs j n :
        RunCtx k Γ H cs -> RReads cs -> ~ dprec (evs Γ) (S (2 * j)) n.
      Proof.
        intros Hc Hr Hd. apply (proj1 (dprec_run k Γ H cs (S (2 * j)) n Hc)) in Hd.
        destruct Hd as (j' & c & Hj' & [(_ & a & ca & Ha & _ & [(E & _) | (_ & Hin)]) | (_ & E)]).
        - lia.
        - rewrite (proj2 (Hr j' c Hj')) in Hin. destruct Hin.
        - lia.
      Qed.

      (** So a response precedes itself and no other slot. *)
      Lemma res_bef (Γ : list (Slot V VF)) H cs j n :
        RunCtx k Γ H cs -> RReads cs -> before (evs Γ) (S (2 * j)) n -> n = S (2 * j).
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
  | RKG (hG : nat)                          (* post of the first rd owner_i: EdgeG *)
  | RKX (hG hX : nat)                       (* post of rd x_i: EdgeD *)
  | RKY (hG hY : nat)                       (* post of rd y_i: EdgeD *)
  | RKT1 (hG hX hY hT : nat)                (* post of the final rd owner_i: PkgT or owns an rd owner_i *)
  | RKF (hG hX hY hT : nat)                 (* PkgT or owns an rd owner_i *)
  | RKFR (hG hX hY hT v : nat)              (* the same, and the logged value of the final read *)
  | RKR (l : SLoc) (hu v : nat).            (* a logged read value *)

  (** Stability class: 0 under every own guarantee, 1 under every
      guarantee that keeps the possibility, 2 under guarantees that also
      keep the ghost. *)
  Definition kcls (x : RK) : nat :=
    match x with
    | RKT | RKR _ _ _ => 0
    | RKH | RKG _ | RKX _ _ | RKY _ _ => 1
    | RKT1 _ _ _ _ | RKF _ _ _ _ | RKFR _ _ _ _ _ => 2
    end.

  Lemma rk_triv (x : RK) : x = RKT \/ x <> RKT.
  Proof. destruct x; [left; reflexivity | right; discriminate ..]. Qed.

  (** The in-edge into the slot at position [j] (position [q = qpos ks j]
      in its iteration, which starts at [b]) from position [d].  The
      parameters are the handles of the iteration's first [rd owner_i]
      ([hG]), [rd x_i] ([hX]), [rd y_i] ([hY]), the value [sv] of the
      first [rd owner_i], and the slot's own handle [hO] and value [vO]. *)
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
    | 1 => RKR (So i) hO vO
    | 2 => RKX hG hO
    | 3 => RKR (Sx i) hO vO
    | 4 => RKY hG hO
    | 5 => RKR (Sy i) hO vO
    | 6 => RKT1 hG hX hY hO
    | 7 => if rok sv vO then RKFR hG hX hY hO vO else RKR (So i) hO vO
    | _ => RKT
    end.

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

  (** Every fact-carrying edge is an edge of the run's dag. *)
  Lemma fe_kin_edge si i (k : CallKey (F2 si)) (Γx : list (Slot (EIhlv (E := E_L) δS) (RelaxedHoareSpec.EI (F := F2 si) δF)))
      Hx csx ks n d :
    RunCtx k Γx Hx csx -> RReads i csx -> KsOK ks -> n < length Γx -> FE (qpos ks n) n (n - qpos ks n) d ->
    dprec (evs Γx) d n.
  Proof.
    intros Hc Hr Hks Hn Hfe. pose proof (runctx_len k Γx Hx csx Hc) as Hl.
    destruct (Nat.eq_dec (qpos ks n) 7) as [E7 | N7].
    - destruct (fe_res ks n d Hks Hfe E7) as (j & -> & ->). apply (dp_res si k Γx Hx csx j Hc). lia.
    - destruct (fe_inv ks n d Hks Hfe N7) as (a & j & -> & -> & Haj). apply (dp_inv si i k Γx Hx csx a j Hc Hr Haj). lia.
  Qed.

  (** *** The footprint of a finished run: [RdShape] *)

  Lemma rdshape_calls (t : tid) i ks (cs : list (RCall E_L)) :
    RCallsK i ks cs -> last ks KG = KT -> NoDup (map rc_h cs) ->
    RdShape t i (map (fun c => Build_ThreadEvent t (@InvEv E_L (rc_h c) (rc_op c))) cs).
  Proof.
    intros (Hl & Hok & Hc) Hlast Hnd.
    assert (Hg : forall c x, nth_error cs c = Some x ->
                   Build_ThreadEvent t (@InvEv E_L (rc_h x) (rc_op x)) = IE t (rc_h x) (ropk i (kat ks c))).
    { intros c x Hx. unfold IE. rewrite (proj1 (Hc c x Hx)). reflexivity. }
    destruct (rdshape_gen (fun c => Build_ThreadEvent t (@InvEv E_L (rc_h c) (rc_op c))) rc_h
                (fun x hu => IE t hu (ropk i x)) ks cs Hok Hlast Hl Hg) as (its & hG & hX & hY & hT & Eh & Ee).
    exists its, hG, hX, hY, hT. split; [rewrite <- Eh; exact Hnd |].
    rewrite Ee. apply (f_equal2 (@app _)); [| reflexivity].
    clear. induction its as [| it its IH]; [reflexivity |].
    cbn [flat_map]. rewrite IH. destruct it; reflexivity.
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
            fun s => (PkgT si k i (t, hG) (t, hX) (t, hY) (t, hT) s \/ liftA (KOwns si k (isRdSo i)) s) /\ KH s
        | RKF hG hX hY hT => fun s => PkgT si k i (t, hG) (t, hX) (t, hY) (t, hT) s \/ liftA (KOwns si k (isRdSo i)) s
        | RKFR hG hX hY hT v =>
            fun s => (PkgT si k i (t, hG) (t, hX) (t, hY) (t, hT) s \/ liftA (KOwns si k (isRdSo i)) s) /\
                     KRd si (t, hT) (So i) v s
        | RKR l hu v => KRd si (t, hu) l v
        end.

      (** *** The guarantees: [GslV] at the two [rd owner_i] of a full
          iteration and at the [rd owner_i] of a skipped one (each may be
          the linearization point), a guarantee keeping the possibility
          ([GslFix]) at the data reads, and one keeping also the ghost
          ([GslRes]) at the responses. *)
      Definition GN : PRel V VF := liftGL (GslFix si k).
      Definition GR : PRel V VF := liftGL (GslRes si k).

      Definition rguar_q (q : nat) : PRel V VF :=
        match q with 0 | 6 => GV k | 1 | 3 | 5 | 7 => GR | _ => GN end.

      Lemma rguar_gv q s s' : rguar_q q s s' -> GV k s s'.
      Proof.
        do 8 (destruct q as [| q]; [cbn [rguar_q]; first [exact (fun H => H) | apply gslfixV_gslV | apply gslresV_gslV] |]).
        cbn [rguar_q]. apply gslfixV_gslV.
      Qed.

      Lemma rguar_pos ks n :
        (rguar_q (qpos ks n) = GV k /\ (qpos ks n = 0 \/ qpos ks n = 6)) \/
        (rguar_q (qpos ks n) = GR /\ n mod 2 = 1) \/
        (rguar_q (qpos ks n) = GN /\ n mod 2 = 0 /\ qpos ks n <> 0 /\ qpos ks n <> 6).
      Proof.
        pose proof (qpos_lt8 ks n) as Hm. rewrite <- (qpos_mod2 ks n).
        destruct (qpos ks n) as [|[|[|[|[|[|[|[|q]]]]]]]]; cbn [rguar_q];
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
          response at [2 c + 1]; its iteration starts at [j - qpos ks j]),
          with event [ev], appended after the events [L].  [ks] occurs
          in the closed subterm [qpos ks j], also under the in-edge
          binder, where [rslot_ext] rewrites it. *)
      Definition rslot (ks : list RKd) (L : list (TaggedEvent ES)) (j : nat) (ev : TaggedEvent ES) : Slot V VF :=
        mkSlot ev (rstart j)
          (fun d => ka (rin_k (qpos ks j) j (j - qpos ks j) (ghat L j (j - qpos ks j)) (ghat L j (j - qpos ks j + 2))
                          (ghat L j (j - qpos ks j + 4)) (gvat L j (j - qpos ks j + 1)) (evh ev) (evv ev) d))
          (ka (rpost_k i (qpos ks j) (ghat L j (j - qpos ks j)) (ghat L j (j - qpos ks j + 2))
                 (ghat L j (j - qpos ks j + 4)) (gvat L j (j - qpos ks j + 1)) (evh ev) (evv ev)))
          (rguar_q (qpos ks j)).

      (** Every slot is the canonical one for its position. *)
      Definition SlotsOK (ks : list RKd) (Γ : list (Slot V VF)) : Prop :=
        forall j sj, nth_error Γ j = Some sj -> sj = rslot ks (evs Γ) j (sl_ev sj).

      (** The full iterations whose final response is below [N] did not
          validate (the machine looped): the in-edge of that response is
          [True]. *)
      Definition NoLoop (ks : list RKd) (Γ : list (Slot V VF)) (N : nat) : Prop :=
        forall y, y < N -> qpos ks y = 7 -> rok (vat (evs Γ) (y - 6)) (vat (evs Γ) y) = false.

      Lemma rslot_ext ks ks' L j ev : j / 2 < length ks -> rslot (ks ++ ks') L j ev = rslot ks L j ev.
      Proof. intros Hj. unfold rslot. rewrite (qpos_app ks ks' j Hj). reflexivity. Qed.

      Lemma rslot_app ks L L' j ev : j <= length L -> rslot ks (L ++ L') j ev = rslot ks L j ev.
      Proof. intros Hj. unfold rslot. rewrite !ghat_app, !gvat_app by exact Hj. reflexivity. Qed.

      Lemma slotsok_nil ks : SlotsOK ks [].
      Proof. intros j sj Hj. destruct j; discriminate. Qed.

      Lemma slotsok_extend ks ks' Γ : SlotsOK ks Γ -> length Γ <= 2 * length ks -> SlotsOK (ks ++ ks') Γ.
      Proof.
        intros Hok Hl j sj Hj. assert (Hjl : j < length Γ) by (apply nth_error_Some; rewrite Hj; discriminate).
        rewrite rslot_ext by (apply div2_lt; lia). exact (Hok j sj Hj).
      Qed.

      Lemma slotsok_snoc ks Γ ev : SlotsOK ks Γ -> SlotsOK ks (Γ ++ [rslot ks (evs Γ) (length Γ) ev]).
      Proof.
        intros Hok j sj Hj. rewrite evs_app.
        destruct (nth_error_snoc_cases _ _ _ _ Hj) as [(Hlt & Hj') | (-> & ->)].
        - rewrite rslot_app by (rewrite length_evs; lia). exact (Hok j sj Hj').
        - rewrite rslot_app by (rewrite length_evs; lia). reflexivity.
      Qed.

      Lemma noloop_nil ks : NoLoop ks [] 0.
      Proof. intros y Hy. lia. Qed.

      Lemma noloop_snoc ks Γ sl N : NoLoop ks Γ N -> N <= length Γ -> NoLoop ks (Γ ++ [sl]) N.
      Proof.
        intros Hn HN y Hy Hq. rewrite evs_app, !vat_app by (rewrite length_evs; lia). exact (Hn y Hy Hq).
      Qed.

      Lemma noloop_extend ks ks' Γ N : NoLoop ks Γ N -> N <= 2 * length ks -> NoLoop (ks ++ ks') Γ N.
      Proof. intros Hn HN y Hy Hq. rewrite qpos_app in Hq by (apply div2_lt; lia). exact (Hn y Hy Hq). Qed.

      Lemma noloop_ext ks Γ N N' : NoLoop ks Γ N -> (forall y, N <= y < N' -> qpos ks y <> 7) -> NoLoop ks Γ N'.
      Proof.
        intros Hn Hx y Hy Hq. destruct (Nat.lt_ge_cases y N) as [Hl | Hl]; [exact (Hn y Hl Hq) |].
        exfalso. exact (Hx y ltac:(lia) Hq).
      Qed.

      Lemma noloop_add ks Γ N N' :
        NoLoop ks Γ N -> (forall y, N <= y < N' -> qpos ks y = 7 -> rok (vat (evs Γ) (y - 6)) (vat (evs Γ) y) = false) ->
        NoLoop ks Γ N'.
      Proof.
        intros Hn Hx y Hy Hq. destruct (Nat.lt_ge_cases y N) as [Hl | Hl]; [exact (Hn y Hl Hq) |].
        exact (Hx y ltac:(lia) Hq).
      Qed.

      (** The two slots of a call of kind [kd <> KT] appended after
          [2 |ks|] slots are no validating responses. *)
      Lemma noloop_step ks kd Γ2 n :
        kd <> KT -> n = 2 * length ks -> NoLoop (ks ++ [kd]) Γ2 n -> NoLoop (ks ++ [kd]) Γ2 (S (S n)).
      Proof.
        intros Hkd En Hn. apply (noloop_ext _ _ n); [exact Hn |]. intros y Hy.
        destruct (Nat.eq_dec y n) as [-> | Hne].
        - rewrite (qpos_at_inv ks kd n En). lia.
        - replace y with (S n) by lia. rewrite (qpos_at_res ks kd n En).
          destruct kd; cbn [koff]; [lia | lia | lia | contradiction].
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

      Lemma est_in ks (L : list (TaggedEvent ES)) n d (evd ev : TaggedEvent ES) :
        KsOK ks -> n / 2 < length ks ->
        FE (qpos ks n) n (n - qpos ks n) d -> hat L d = evh evd -> (qpos ks n = 7 -> evh evd = evh ev) ->
        Impl IV (ka (rpost_k i (qpos ks d) (ghat L d (d - qpos ks d)) (ghat L d (d - qpos ks d + 2))
                       (ghat L d (d - qpos ks d + 4)) (gvat L d (d - qpos ks d + 1)) (evh evd) (evv evd)))
                (ka (rin_k (qpos ks n) n (n - qpos ks n) (ghat L n (n - qpos ks n)) (ghat L n (n - qpos ks n + 2))
                       (ghat L n (n - qpos ks n + 4)) (gvat L n (n - qpos ks n + 1)) (evh ev) (evv ev) d)).
      Proof.
        intros Hks Hl Hfe Hed H7. pose proof (fe_d ks n d Hks Hfe) as [Hdn _].
        pose proof (qpos_le ks n Hks) as Hle.
        destruct (fe_src ks n d Hks Hl Hfe) as [(Hq0 & Hd06) | (Hq0 & Hbd & Hqd)].
        - (* T of the previous iteration, or a skipped G, -> G *)
          unfold FE in Hfe. rewrite Hq0 in Hfe |- *.
          destruct Hfe as [(_ & Hn0 & ->) | [([Hq | Hq] & _) | [(Hq & _) | (Hq & _)]]]; try discriminate Hq.
          destruct Hd06 as [E | E]; rewrite E; cbn [rpost_k rin_k]; eqb_simpl; intros s _ [_ H]; exact H.
        - assert (Hb : exists b, b = n - qpos ks n) by (eexists; reflexivity). destruct Hb as (b & Eb).
          rewrite <- Eb in *. unfold FE in Hfe.
          destruct Hfe as [(Hq & _ & ->) | [([Hq | Hq] & ->) | [(Hq & [-> | ->]) | (Hq & ->)]]];
            [contradiction | | | | |]; rewrite Hq in *.
          + (* G -> X *)
            replace (b - b) with 0 in Hqd by lia. rewrite Hqd. cbn [rpost_k rin_k]. eqb_simpl.
            apply ka_eq. f_equal. rewrite ghat_lt by lia. symmetry. exact Hed.
          + (* G -> Y *)
            replace (b - b) with 0 in Hqd by lia. rewrite Hqd. cbn [rpost_k rin_k]. eqb_simpl.
            apply ka_eq. f_equal. rewrite ghat_lt by lia. symmetry. exact Hed.
          + (* X -> T *)
            replace (b + 2 - b) with 2 in Hqd by lia. rewrite Hqd. cbn [rpost_k rin_k]. eqb_simpl.
            apply ka_eq. rewrite !ghat_lt by lia. rewrite Hed. f_equal. f_equal. lia.
          + (* Y -> T *)
            replace (b + 4 - b) with 4 in Hqd by lia. rewrite Hqd. cbn [rpost_k rin_k]. eqb_simpl.
            apply ka_eq. rewrite !ghat_lt by lia. rewrite Hed. f_equal. f_equal. lia.
          + (* T -> its response *)
            replace (b + 6 - b) with 6 in Hqd by lia. rewrite Hqd. cbn [rpost_k rin_k]. eqb_simpl.
            destruct (rok _ _); [| intros s _ _; exact Logic.I].
            rewrite !ghat_lt by lia. rewrite <- (H7 eq_refl).
            replace (b + 6 - 6) with b by lia. intros s _ [H _]. exact H.
      Qed.

      (** *** One lemma for every [NewSlotOK]

          A slot [rslot ks (evs Γ) (length Γ) ev] appended to a context of
          canonical slots satisfies [NewSlotOK], given its event update
          from its start and all its in-edges.  [Γx] is a run context of
          the reader extending [Γ ++ [sl]], with kind list [ks]: the order
          facts are read off it ([fe_kin_edge], [bef_pos]).  The
          interference premises hold by the stability classes of the
          assertions and by the order facts [fe_le]; every
          [ns_if_old_*] premise about an invocation slot is refuted by
          [bef_pos] (every invocation precedes every later slot). *)
      Lemma rnew ks (Γ : list (Slot V VF)) (ev : TaggedEvent ES) (Γx : list (Slot V VF)) (Hx : FutureStore ES)
          (csx : list (RCall ES)) (rest : list (Slot V VF)) :
        RunCtx k Γx Hx csx -> RCallsK i ks csx -> Γx = (Γ ++ [rslot ks (evs Γ) (length Γ) ev]) ++ rest ->
        SlotsOK ks Γ -> NoLoop ks Γ (length Γ) ->
        EvUpdate IV (sl_guar (rslot ks (evs Γ) (length Γ) ev)) k (untag ev)
          (fun s => sl_start (rslot ks (evs Γ) (length Γ) ev) s /\ forall d, sl_in (rslot ks (evs Γ) (length Γ) ev) d s)
          (sl_post (rslot ks (evs Γ) (length Γ) ev)) ->
        NewSlotOK IV RV GV k Pinit Γ (rslot ks (evs Γ) (length Γ) ev).
      Proof.
        intros Hc Hrk HΓx Hok Hnl Hupd.
        pose proof (rcallsk_reads i ks csx Hrk) as Hr.
        destruct Hrk as (Hlk & Hks & _).
        pose proof (runctx_len k Γx Hx csx Hc) as Hlen.
        assert (Hlx : length Γ < length Γx) by (rewrite HΓx, !length_app; cbn; lia).
        assert (Hl2 : length Γ / 2 < length ks) by (apply div2_lt; lia).
        assert (Hbx : forall a b, b <= length Γ -> before (evs Γx) a b ->
                        before (evs (Γ ++ [rslot ks (evs Γ) (length Γ) ev])) a b).
        { intros a b Hb Hbf. rewrite HΓx, evs_app in Hbf.
          apply (before_app_iff (evs (Γ ++ [rslot ks (evs Γ) (length Γ) ev])) (evs rest) a b) in Hbf;
            [exact Hbf | rewrite length_evs, length_app; cbn; lia]. }
        assert (Hbo : forall a b, b < length Γ -> before (evs Γx) a b -> before (evs Γ) a b).
        { intros a b Hb Hbf. apply Hbx in Hbf; [| lia]. rewrite evs_app in Hbf.
          apply (before_app_iff (evs Γ) (evs [rslot ks (evs Γ) (length Γ) ev]) a b) in Hbf;
            [exact Hbf | rewrite length_evs; exact Hb]. }
        assert (Hdx : forall a b, b <= length Γ -> dprec (evs Γx) a b ->
                        dprec (evs (Γ ++ [rslot ks (evs Γ) (length Γ) ev])) a b).
        { intros a b Hb Hd. rewrite HΓx, evs_app in Hd.
          apply (dprec_app_iff (evs (Γ ++ [rslot ks (evs Γ) (length Γ) ev])) (evs rest) a b) in Hd;
            [exact Hd | rewrite length_evs, length_app; cbn; lia]. }
        assert (Hevx : evs Γx = evs Γ ++ ev :: evs rest) by (rewrite HΓx, !evs_app, <- app_assoc; reflexivity).
        assert (Hhat : forall p, p < length Γ -> hat (evs Γx) p = hat (evs Γ) p).
        { intros p Hp. rewrite Hevx. apply hat_app. rewrite length_evs. exact Hp. }
        assert (Hhn : hat (evs Γx) (length Γ) = evh ev).
        { rewrite Hevx. unfold hat. rewrite nth_error_app2 by (rewrite length_evs; lia).
          rewrite length_evs, Nat.sub_diag. reflexivity. }
        assert (Hjn : forall j sj, nth_error Γ j = Some sj -> j < length Γ)
          by (intros j sj Hj; apply nth_error_Some; rewrite Hj; discriminate).
        (* the in-edge kind of the new slot *)
        set (xin := fun d => rin_k (qpos ks (length Γ)) (length Γ) (length Γ - qpos ks (length Γ))
                               (ghat (evs Γ) (length Γ) (length Γ - qpos ks (length Γ)))
                               (ghat (evs Γ) (length Γ) (length Γ - qpos ks (length Γ) + 2))
                               (ghat (evs Γ) (length Γ) (length Γ - qpos ks (length Γ) + 4))
                               (gvat (evs Γ) (length Γ) (length Γ - qpos ks (length Γ) + 1)) (evh ev) (evv ev) d).
        assert (Hin : forall d, sl_in (rslot ks (evs Γ) (length Γ) ev) d = ka (xin d)) by reflexivity.
        constructor.
        - (* ns_guar *) intros s s' Hg. exact (rguar_gv _ s s' Hg).
        - (* ns_update *)
          intros σ p γ γ' [Hst Hpre] HI Hge σ' Hs. apply (Hupd σ p γ γ'); [| exact HI | exact Hge | exact Hs].
          split; [exact Hst |]. intros d. rewrite Hin.
          destruct (rk_triv (xin d)) as [E | Hne]; [rewrite E; exact Logic.I |].
          rewrite <- Hin. apply Hpre. apply Hdx; [lia |].
          apply (fe_kin_edge si i k Γx Hx csx ks); [exact Hc | exact Hr | exact Hks | exact Hlx |].
          exact (rin_fe _ _ _ _ _ _ _ _ _ _ Hne).
        - (* ns_est_start *)
          cbn [rslot sl_start]. unfold rstart. destruct (length Γ =? 0); [exact pinit_kh | intros s _ _; exact Logic.I].
        - (* ns_est_in *)
          intros d sd Hd Hsd. rewrite Hin. rewrite (Hok d sd Hsd). cbn [rslot sl_post].
          destruct (rk_triv (xin d)) as [E | Hne]; [rewrite E; intros s _ _; exact Logic.I |].
          pose proof (rin_fe _ _ _ _ _ _ _ _ _ _ Hne) as Hfe.
          pose proof (Hjn d sd Hsd) as Hdn.
          assert (Hed : hat (evs Γ) d = evh (sl_ev sd)) by exact (hat_evs Γ d sd Hsd).
          apply (est_in ks); [exact Hks | exact Hl2 | exact Hfe | exact Hed |].
          intros E7. destruct (fe_res ks _ _ Hks Hfe E7) as (j & Hnj & ->).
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
          assert (Hbef : (qpos ks g = 0 \/ qpos ks g = 6 \/ (qpos ks (length Γ) = 7 /\ g mod 2 = 0)) -> False).
          { intros Hcase. destruct (fe_le ks (length Γ) d g Hks Hfe Hgn Hcase) as (Hgd & Hde & Hdn).
            apply Hnb. apply Hbo; [exact Hdn |].
            apply (bef_pos si i k Γx Hx csx g d Hc Hr); [| exact Hgd | lia].
            pose proof (qpos_mod2 ks g) as Hm2.
            destruct Hcase as [E | [E | [_ E]]]; [rewrite E in Hm2; dlia | rewrite E in Hm2; dlia | exact E]. }
          destruct (rguar_pos ks g) as [(-> & Hg06) | [(-> & _) | (-> & Hg2 & _)]].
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
          set (xy := rin_k (qpos ks y) y (y - qpos ks y) (ghat (evs Γ) y (y - qpos ks y)) (ghat (evs Γ) y (y - qpos ks y + 2))
                       (ghat (evs Γ) y (y - qpos ks y + 4)) (gvat (evs Γ) y (y - qpos ks y + 1)) (evh (sl_ev sy))
                       (evv (sl_ev sy)) d).
          destruct (rk_triv xy) as [E | Hne]; [rewrite E; apply Stable_true |].
          pose proof (rin_fe _ _ _ _ _ _ _ _ _ _ Hne) as Hfe.
          destruct (Nat.eq_dec (qpos ks y) 7) as [E7 | N7].
          { exfalso. unfold xy in Hne. rewrite E7 in Hne. pose proof (rin_q7 _ _ _ _ _ _ _ _ _ Hne) as Hok7.
            pose proof (qpos_le ks y Hks) as Hle. rewrite E7 in Hle.
            rewrite gvat_lt in Hok7 by lia. rewrite <- (vat_evs Γ y sy Hy) in Hok7.
            replace (y - 7 + 1) with (y - 6) in Hok7 by lia.
            rewrite (Hnl y Hyn E7) in Hok7. discriminate Hok7. }
          destruct (fe_inv ks y d Hks Hfe N7) as (a & j & Ey & _ & _).
          exfalso. apply Hnb. apply Hbx; [lia |].
          apply (bef_pos si i k Γx Hx csx y (length Γ) Hc Hr); [rewrite Ey; dlia | lia | lia].
      Qed.

      (** ** Part 5. The event updates, one per slot position *)

      (** The [ns_update] premise of [rnew] for the slot at position [n]
          with event [ev] after the events [L]. *)
      Definition SUpd ks (L : list (TaggedEvent ES)) (n : nat) (ev : TaggedEvent ES) : Prop :=
        EvUpdate IV (sl_guar (rslot ks L n ev)) k (untag ev)
          (fun s => sl_start (rslot ks L n ev) s /\ forall d, sl_in (rslot ks L n ev) d s) (sl_post (rslot ks L n ev)).

      (** The first [rd owner_i] of an iteration, skipped or full
          ([rd_G_update_weak], guarantee [GslV k]: its emission may be the
          linearization point); [KHas] comes from the start (first
          iteration) or from the previous call, a G or a T invocation. *)
      Lemma upd_G ks L n ev hu : qpos ks n = 0 -> untag ev = IE t hu (sRd (So i)) -> SUpd ks L n ev.
      Proof.
        intros Hq Hu. assert (Hh : evh ev = hu) by (unfold evh; rewrite Hu; reflexivity).
        unfold SUpd. cbn [rslot sl_guar sl_start sl_in sl_post]. rewrite Hq, Hu, Hh. cbn [rguar_q rpost_k rin_k].
        eapply evupdate_conseq; [exact (rd_G_update_weak si tw Hsi t h i hu) | | intros s Hs; exact Hs].
        intros s [Hst Hin]. split; [exact Logic.I |].
        unfold rstart in Hst. destruct (Nat.eqb_spec n 0) as [-> | Hn0]; [exact Hst |].
        specialize (Hin (n - 2)). rewrite (proj2 (Nat.ltb_lt 0 n)) in Hin by lia. rewrite Nat.eqb_refl in Hin. exact Hin.
      Qed.

      (** A response of a read ([rd_res_logged_update]): the post logs the
          value.  The response of a skipped G, and that of a final read
          that fails the validation, are among them. *)
      Lemma upd_res_rd ks L n ev hu l (v : nat) :
        untag ev = Build_ThreadEvent t (@ResEv ES hu (sRd l) v) ->
        (qpos ks n = 1 /\ l = So i) \/ (qpos ks n = 3 /\ l = Sx i) \/ (qpos ks n = 5 /\ l = Sy i) \/
        (qpos ks n = 7 /\ l = So i /\ rok (gvat L n (n - qpos ks n + 1)) v = false) ->
        SUpd ks L n ev.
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
          comes from the iteration's first [rd owner_i]. *)
      Lemma upd_X ks L n ev hu : qpos ks n = 2 -> untag ev = IE t hu (sRd (Sx i)) -> SUpd ks L n ev.
      Proof.
        intros Hq Hu. assert (Hh : evh ev = hu) by (unfold evh; rewrite Hu; reflexivity).
        unfold SUpd. cbn [rslot sl_guar sl_start sl_in sl_post]. rewrite Hq, Hu, Hh. cbn [rguar_q rpost_k rin_k].
        eapply evupdate_conseq; [exact (rd_X_update si tw t h i (ghat L n (n - 2)) hu) | |].
        - intros s [_ Hin]. specialize (Hin (n - 2)). rewrite Nat.eqb_refl in Hin. exact Hin.
        - intros s Hs. exact Hs.
      Qed.

      Lemma upd_Y ks L n ev hu : qpos ks n = 4 -> untag ev = IE t hu (sRd (Sy i)) -> SUpd ks L n ev.
      Proof.
        intros Hq Hu. assert (Hh : evh ev = hu) by (unfold evh; rewrite Hu; reflexivity).
        unfold SUpd. cbn [rslot sl_guar sl_start sl_in sl_post]. rewrite Hq, Hu, Hh. cbn [rguar_q rpost_k rin_k].
        eapply evupdate_conseq; [exact (rd_Y_update si tw t h i (ghat L n (n - 4)) hu) | |].
        - intros s [_ Hin]. specialize (Hin (n - 4)). rewrite Nat.eqb_refl in Hin. exact Hin.
        - intros s Hs. exact Hs.
      Qed.

      (** The final [rd owner_i] of a full iteration ([rd_T_update]): the
          linearization point when the read owns no [rd owner_i]
          afterwards ([PkgT]); otherwise it still owns one. *)
      Lemma upd_T ks L n ev hu : qpos ks n = 6 -> untag ev = IE t hu (sRd (So i)) -> SUpd ks L n ev.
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

      (** The response of the final [rd owner_i] when the validation
          succeeds ([rd_resT_update]; then its in-edge carries the
          package). *)
      Lemma upd_rT ks L n ev hu (v : nat) :
        qpos ks n = 7 -> untag ev = Build_ThreadEvent t (@ResEv ES hu (sRd (So i)) v) ->
        rok (gvat L n (n - qpos ks n + 1)) v = true -> SUpd ks L n ev.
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

      Definition rsi ks (Γ : list (Slot V VF)) (H : FutureStore ES) (cs : list (RCall ES)) (op : SOp) (hu : nat) : Slot V VF :=
        rslot ks (evs Γ) (length Γ) (invD_tev (E := ES) k H (dep_of (map rc_h cs) []) hu op).

      Definition rsr ks (Γ : list (Slot V VF)) (H : FutureStore ES) (cs : list (RCall ES)) (op : SOp) (hu : nat)
          (v : sar op) : Slot V VF :=
        rslot ks (evs (Γ ++ [rsi ks Γ H cs op hu])) (length (Γ ++ [rsi ks Γ H cs op hu])) (res_tev (E := ES) k hu op v).

      Definition rsar_inh (o : SOp) : sar o :=
        match o as o0 return sar o0 with sRd _ => 0 | sWr _ _ => tt | sFaa _ _ => 0 end.

      (** [RunCallOK] for a call of kind [kd] of the reader, from the two
          updates and the machine invariant after the call.  The slots are
          made with the kind list [ks ++ [kd]].  The invocation slot's
          [NewSlotOK] is checked in a run context completed by a dummy
          response ([rsar_inh]). *)
      Lemma rcall (Inv : RSt -> list (RCall ES) -> list (Slot V VF) -> FutureStore ES -> Prop) ks kd cs Γ H op
          (kc : sar op -> RSt) :
        RunCtx k Γ H cs -> RCallsK i ks cs -> LastOK ks kd -> SlotsOK ks Γ -> NoLoop ks Γ (length Γ) ->
        op = ropk i kd ->
        (forall hu, SUpd (ks ++ [kd]) (evs Γ) (length Γ) (invD_tev (E := ES) k H (dep_of (map rc_h cs) []) hu op)) ->
        (forall hu (v : sar op), SUpd (ks ++ [kd]) (evs (Γ ++ [rsi (ks ++ [kd]) Γ H cs op hu]))
                                   (length (Γ ++ [rsi (ks ++ [kd]) Γ H cs op hu])) (res_tev (E := ES) k hu op v)) ->
        (forall hu (v : sar op) H', handle_fresh hu H -> resolve_store hu op v (add_pending hu op H) H' ->
           RunCtx k ((Γ ++ [rsi (ks ++ [kd]) Γ H cs op hu]) ++ [rsr (ks ++ [kd]) Γ H cs op hu v]) H'
             (cs ++ [@mkRCall ES hu op []]) ->
           Inv (kc v) (cs ++ [@mkRCall ES hu op []])
             ((Γ ++ [rsi (ks ++ [kd]) Γ H cs op hu]) ++ [rsr (ks ++ [kd]) Γ H cs op hu v]) H') ->
        RunCallOK IV RV GV k Pinit Inv cs Γ H op [] kc (rsi (ks ++ [kd]) Γ H cs op) (rsr (ks ++ [kd]) Γ H cs op).
      Proof.
        intros Hc Hrk Hlast Hok Hnl Hop Hui Hur Hinv.
        pose proof (runctx_len k Γ H cs Hc) as HlΓ.
        pose proof Hrk as (Hlk & _ & _).
        assert (Hctx : forall hu (v : sar op), handle_fresh hu H ->
                  RunCtx k ((Γ ++ [rsi (ks ++ [kd]) Γ H cs op hu]) ++ [rsr (ks ++ [kd]) Γ H cs op hu v])
                    (Build_FutureEntry hu (@Resolved ES op v) :: H) (cs ++ [@mkRCall ES hu op []])).
        { intros hu v Hf. apply (runctx_snoc k Γ H cs _ _ hu op [] v _ Hc Hf); [reflexivity | reflexivity | apply resolve_here]. }
        assert (Hr' : forall hu, RCallsK i (ks ++ [kd]) (cs ++ [@mkRCall ES hu op []]))
          by (intros hu; rewrite Hop; exact (rcallsk_snoc i ks kd cs hu Hrk Hlast)).
        assert (Hok1 : SlotsOK (ks ++ [kd]) Γ) by (apply slotsok_extend; [exact Hok | lia]).
        assert (Hnl1 : NoLoop (ks ++ [kd]) Γ (length Γ)) by (apply noloop_extend; [exact Hnl | lia]).
        assert (Hok' : forall hu, SlotsOK (ks ++ [kd]) (Γ ++ [rsi (ks ++ [kd]) Γ H cs op hu]))
          by (intros hu; apply slotsok_snoc; exact Hok1).
        assert (Hnl' : forall hu, NoLoop (ks ++ [kd]) (Γ ++ [rsi (ks ++ [kd]) Γ H cs op hu])
                                    (length (Γ ++ [rsi (ks ++ [kd]) Γ H cs op hu]))).
        { intros hu. apply (noloop_ext _ _ (length Γ)); [apply noloop_snoc; [exact Hnl1 | lia] |].
          intros y Hy. rewrite length_app in Hy. cbn [length] in Hy. assert (y = length Γ) as -> by lia.
          rewrite (qpos_at_inv ks kd (length Γ)) by lia. lia. }
        split; [| split; [| split; [| split]]].
        - intros hu. reflexivity.
        - intros hu Hf.
          exact (rnew (ks ++ [kd]) Γ _ _ _ _ [rsr (ks ++ [kd]) Γ H cs op hu (rsar_inh op)] (Hctx hu _ Hf) (Hr' hu) eq_refl
                   Hok1 Hnl1 (Hui hu)).
        - intros hu v. reflexivity.
        - intros hu v Hf.
          exact (rnew (ks ++ [kd]) (Γ ++ [rsi (ks ++ [kd]) Γ H cs op hu]) _ _ _ _ [] (Hctx hu v Hf) (Hr' hu)
                   (eq_sym (app_nil_r _)) (Hok' hu) (Hnl' hu) (Hur hu v)).
        - intros hu v H' Hf Hres Hc'. exact (Hinv hu v H' Hf Hres Hc').
      Qed.

      (** ** Part 7. The machine invariant, the steps, the return *)

      (** After the calls [cs], for some kind list [ks]: the calls follow
          [ks] ([RCallsK]), every slot is canonical for [ks] ([SlotsOK]),
          the completed full iterations did not validate ([NoLoop]), the
          last kind of [ks] allows the next call of the machine state
          ([LastOK]), and the values carried by the state are the values
          of the response slots at the corresponding positions, the first
          one even.  Any number of skipped and full iterations. *)
      Definition rinv (st : RSt) (cs : list (RCall ES)) (Γ : list (Slot V VF)) (H : FutureStore ES) : Prop :=
        exists ks, RCallsK i ks cs /\ SlotsOK ks Γ /\
        match st with
        | RG => NoLoop ks Γ (length Γ) /\ LastOK ks KG
        | RX s => NoLoop ks Γ (length Γ) /\ LastOK ks KX /\ vat (evs Γ) (2 * length cs - 1) = s /\ Nat.even s = true
        | RY s a => NoLoop ks Γ (length Γ) /\ LastOK ks KY /\ vat (evs Γ) (2 * length cs - 3) = s /\
                    Nat.even s = true /\ vat (evs Γ) (2 * length cs - 1) = a
        | RT s a c => NoLoop ks Γ (length Γ) /\ LastOK ks KT /\ vat (evs Γ) (2 * length cs - 5) = s /\
                      Nat.even s = true /\ vat (evs Γ) (2 * length cs - 3) = a /\ vat (evs Γ) (2 * length cs - 1) = c
        | RD a c => NoLoop ks Γ (length Γ - 1) /\ (exists ks0, ks = ks0 ++ [KT]) /\ 4 <= length cs /\
                    rok (vat (evs Γ) (2 * length cs - 7)) (vat (evs Γ) (2 * length cs - 1)) = true /\
                    vat (evs Γ) (2 * length cs - 5) = a /\ vat (evs Γ) (2 * length cs - 3) = c
        end.

      Lemma rinv_init : rinv RG [] [] empty_store.
      Proof.
        exists []. split; [exact (rcallsk_nil i) |]. split; [apply slotsok_nil |].
        split; [apply noloop_nil | left; reflexivity].
      Qed.

      (** The context after one call. *)
      Lemma call_facts ks kd cs Γ H op hu (v : sar op) :
        RunCtx k Γ H cs -> RCallsK i ks cs -> LastOK ks kd -> SlotsOK ks Γ -> op = ropk i kd ->
        RCallsK i (ks ++ [kd]) (cs ++ [@mkRCall ES hu op []]) /\
        SlotsOK (ks ++ [kd]) ((Γ ++ [rsi (ks ++ [kd]) Γ H cs op hu]) ++ [rsr (ks ++ [kd]) Γ H cs op hu v]) /\
        length ((Γ ++ [rsi (ks ++ [kd]) Γ H cs op hu]) ++ [rsr (ks ++ [kd]) Γ H cs op hu v]) = S (S (length Γ)) /\
        length (cs ++ [@mkRCall ES hu op []]) = S (length cs) /\
        (forall p, p < length Γ ->
           vat (evs ((Γ ++ [rsi (ks ++ [kd]) Γ H cs op hu]) ++ [rsr (ks ++ [kd]) Γ H cs op hu v])) p = vat (evs Γ) p) /\
        vat (evs ((Γ ++ [rsi (ks ++ [kd]) Γ H cs op hu]) ++ [rsr (ks ++ [kd]) Γ H cs op hu v])) (S (length Γ)) = sval op v /\
        (forall N, NoLoop ks Γ N -> N <= length Γ ->
           NoLoop (ks ++ [kd]) ((Γ ++ [rsi (ks ++ [kd]) Γ H cs op hu]) ++ [rsr (ks ++ [kd]) Γ H cs op hu v]) N).
      Proof.
        intros Hc Hrk Hlast Hok Hop.
        pose proof (runctx_len k Γ H cs Hc) as HlΓ. pose proof Hrk as (Hlk & _ & _).
        split; [rewrite Hop; exact (rcallsk_snoc i ks kd cs hu Hrk Hlast) |].
        split; [apply slotsok_snoc; apply slotsok_snoc; apply slotsok_extend; [exact Hok | lia] |].
        split; [rewrite !length_app; cbn; lia |].
        split; [rewrite length_app; cbn; lia |].
        split; [intros p Hp; rewrite !evs_app, !vat_app by (rewrite ?length_app, !length_evs; cbn; lia); reflexivity |].
        split.
        - rewrite evs_app. unfold vat. rewrite nth_error_app2 by (rewrite length_evs, length_app; cbn; lia).
          rewrite length_evs, length_app. cbn [length]. replace (S (length Γ) - (length Γ + 1)) with 0 by lia. reflexivity.
        - intros N Hn HN.
          apply noloop_snoc; [apply noloop_snoc; [apply noloop_extend; [exact Hn | lia] | exact HN] | rewrite length_app; cbn; lia].
      Qed.

      (** The value of the iteration's first read, as the final read's
          response slot sees it. *)
      Lemma gvat_first ks cs Γ H op hu p :
        p < length Γ -> gvat (evs (Γ ++ [rsi ks Γ H cs op hu])) (length (Γ ++ [rsi ks Γ H cs op hu])) p = vat (evs Γ) p.
      Proof.
        intros Hp. rewrite gvat_lt by (rewrite length_app; cbn; lia). rewrite evs_app, vat_app by (rewrite length_evs; exact Hp).
        reflexivity.
      Qed.

      (** The fins at the return: the four response slots of the
          validating iteration, which starts at [b]. *)
      Definition rfin (L : list (TaggedEvent ES)) (b d : nat) : Assn V VF :=
        if d =? b + 1 then ka (RKR (So i) (hat L (b + 1)) (vat L (b + 1)))
        else if d =? b + 3 then ka (RKR (Sx i) (hat L (b + 3)) (vat L (b + 3)))
        else if d =? b + 5 then ka (RKR (Sy i) (hat L (b + 5)) (vat L (b + 5)))
        else if d =? b + 7 then ka (RKFR (hat L b) (hat L (b + 2)) (hat L (b + 4)) (hat L (b + 7)) (vat L (b + 7)))
        else fun _ => True.

      (** The return: [Close] with the B-6 postcondition [QrdV]
          ([sl_read_close_rd]: the logged values of the four reads of the
          validating iteration and the package of the linearization point,
          or the read still owns an [rd owner_i]), and the footprint. *)
      Lemma rclose cs Γ H a c :
        RunCtx k Γ H cs -> rinv (RD a c) cs Γ H ->
        Close IV RV GV k Pinit (fun r s => QrdV si k i r s /\ True) (a, c) Γ H /\ Osl tw t (fR i) h (own_invs Γ).
      Proof.
        intros Hc (ks & Hrk & Hok & _ & (ks0 & Eks) & Hpos & Hrok & Ha & Hcv).
        pose proof (rcallsk_reads i ks cs Hrk) as Hr.
        pose proof Hrk as (Hlk & Hks & _).
        pose proof (runctx_len k Γ H cs Hc) as HlΓ.
        destruct (runctx_store k Γ H cs Hc) as (_ & Hall & Hnd).
        assert (Hjn : forall j sj, nth_error Γ j = Some sj -> j < length Γ)
          by (intros j sj Hj; apply nth_error_Some; rewrite Hj; discriminate).
        remember (2 * length cs - 8) as b eqn:Eb.
        assert (Hqb : forall p, p < 8 -> qpos ks (b + p) = p).
        { intros p Hp. rewrite Eks in Hks, Hlk |- *. destruct (ksok_tail_T ks0 Hks) as [H3 Hq].
          rewrite length_app in Hlk. cbn [length] in Hlk.
          replace (b + p) with (2 * length ks0 - 6 + p) by lia. exact (Hq p Hp). }
        split.
        - apply (close_done IV RV GV k Pinit (fun r s => QrdV si k i r s /\ True) (a, c) Γ H (rfin (evs Γ) b) (fun _ => True) Hall).
          constructor.
          + (* bw_est *)
            intros d sd Hd s _ Hp. rewrite (Hok d sd Hd) in Hp. cbn [rslot sl_post] in Hp.
            pose proof (hat_evs Γ d sd Hd) as Ehd. pose proof (vat_evs Γ d sd Hd) as Evd. pose proof (Hjn d sd Hd) as Hdl.
            unfold rfin.
            destruct (Nat.eqb_spec d (b + 1)) as [-> | N1].
            { rewrite (Hqb 1) in Hp by lia. cbn [rpost_k] in Hp. rewrite Ehd, Evd. exact Hp. }
            destruct (Nat.eqb_spec d (b + 3)) as [-> | N3].
            { rewrite (Hqb 3) in Hp by lia. cbn [rpost_k] in Hp. rewrite Ehd, Evd. exact Hp. }
            destruct (Nat.eqb_spec d (b + 5)) as [-> | N5].
            { rewrite (Hqb 5) in Hp by lia. cbn [rpost_k] in Hp. rewrite Ehd, Evd. exact Hp. }
            destruct (Nat.eqb_spec d (b + 7)) as [-> | N7]; [| exact Logic.I].
            rewrite (Hqb 7) in Hp by lia. cbn [rpost_k] in Hp.
            replace (b + 7 - 7) with b in Hp by lia.
            rewrite gvat_lt, !ghat_lt in Hp by lia. rewrite <- Ehd, <- Evd in Hp.
            assert (Hrok' : rok (vat (evs Γ) (b + 1)) (vat (evs Γ) (b + 7)) = true).
            { replace (b + 1) with (2 * length cs - 7) by lia. replace (b + 7) with (2 * length cs - 1) by lia. exact Hrok. }
            rewrite Hrok' in Hp. exact Hp.
          + (* bw_est0 *) intros s _ _. exact Logic.I.
          + (* bw_if *)
            intros d g sg Hdl Hg Hnb. rewrite (Hok g sg Hg). cbn [rslot sl_guar]. pose proof (Hjn g sg Hg) as Hgl.
            pose proof (qpos_mod2 ks g) as Hm2.
            assert (Hany : forall x, kcls x = 0 -> Stable IV (rguar_q (qpos ks g)) (ka x)).
            { intros x Hx. destruct (rguar_pos ks g) as [(-> & _) | [(-> & _) | (-> & _)]];
                [exact (ka_stable_gv x Hx) | apply ka_stable_gr | apply ka_stable_gn; lia]. }
            unfold rfin.
            destruct (Nat.eqb_spec d (b + 1)); [apply Hany; reflexivity |].
            destruct (Nat.eqb_spec d (b + 3)); [apply Hany; reflexivity |].
            destruct (Nat.eqb_spec d (b + 5)); [apply Hany; reflexivity |].
            destruct (Nat.eqb_spec d (b + 7)) as [-> | _]; [| apply Stable_true].
            destruct (rguar_pos ks g) as [(-> & Hg06) | [(-> & _) | (-> & Hg2 & _)]]; [| apply ka_stable_gr |];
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
            destruct (Hres (length cs - 4)) as (s1 & H1 & R1); [lia |].
            destruct (Hres (length cs - 3)) as (s3 & H3 & R3); [lia |].
            destruct (Hres (length cs - 2)) as (s5 & H5 & R5); [lia |].
            destruct (Hres (length cs - 1)) as (s7 & H7 & R7); [lia |].
            pose proof (Hfin _ _ H1 R1) as F1. pose proof (Hfin _ _ H3 R3) as F3.
            pose proof (Hfin _ _ H5 R5) as F5. pose proof (Hfin _ _ H7 R7) as F7.
            replace (S (2 * (length cs - 4))) with (b + 1) in F1 by lia.
            replace (S (2 * (length cs - 3))) with (b + 3) in F3 by lia.
            replace (S (2 * (length cs - 2))) with (b + 5) in F5 by lia.
            replace (S (2 * (length cs - 1))) with (b + 7) in F7 by lia.
            unfold rfin in F1, F3, F5, F7.
            rewrite Nat.eqb_refl in F1.
            rewrite (proj2 (Nat.eqb_neq (b + 3) (b + 1))), Nat.eqb_refl in F3 by lia.
            rewrite (proj2 (Nat.eqb_neq (b + 5) (b + 1))), (proj2 (Nat.eqb_neq (b + 5) (b + 3))), Nat.eqb_refl in F5 by lia.
            rewrite (proj2 (Nat.eqb_neq (b + 7) (b + 1))), (proj2 (Nat.eqb_neq (b + 7) (b + 3))),
              (proj2 (Nat.eqb_neq (b + 7) (b + 5))), Nat.eqb_refl in F7 by lia.
            cbn [ka] in F1, F3, F5, F7. destruct F7 as [Hpk HT].
            assert (P1 : hat (evs Γ) b = hat (evs Γ) (b + 1)).
            { pose proof (hat_pair si k Γ H cs (length cs - 4) Hc ltac:(lia)) as E.
              replace (2 * (length cs - 4)) with b in E by lia. rewrite E. f_equal. lia. }
            assert (P3 : hat (evs Γ) (b + 2) = hat (evs Γ) (b + 3)).
            { pose proof (hat_pair si k Γ H cs (length cs - 3) Hc ltac:(lia)) as E.
              replace (2 * (length cs - 3)) with (b + 2) in E by lia. rewrite E. f_equal. lia. }
            assert (P5 : hat (evs Γ) (b + 4) = hat (evs Γ) (b + 5)).
            { pose proof (hat_pair si k Γ H cs (length cs - 2) Hc ltac:(lia)) as E.
              replace (2 * (length cs - 2)) with (b + 4) in E by lia. rewrite E. f_equal. lia. }
            rewrite <- P1 in F1. rewrite <- P3 in F3. rewrite <- P5 in F5.
            replace (b + 3) with (2 * length cs - 5) in F3 by lia. rewrite Ha in F3.
            replace (b + 5) with (2 * length cs - 3) in F5 by lia. rewrite Hcv in F5.
            split; [| exact Logic.I].
            apply (sl_read_close_rd si tw k i (t, hat (evs Γ) b) (t, hat (evs Γ) (b + 2)) (t, hat (evs Γ) (b + 4))
                     (t, hat (evs Γ) (b + 7)) s (vat (evs Γ) (b + 1)) a c (vat (evs Γ) (b + 7)) HI);
              [| exact F1 | exact F3 | exact F5 | exact HT |].
            * destruct Hpk as [Hpk | Hown]; [left; exact Hpk | right; exact (owns_not_noown si k (isRdSo i) _ Hown)].
            * replace (b + 1) with (2 * length cs - 7) by lia. replace (b + 7) with (2 * length cs - 1) by lia. exact Hrok.
        - (* the footprint *)
          cbn [Osl]. rewrite (own_invs_run k Γ H cs Hc).
          apply (rdshape_calls t i ks cs Hrk); [rewrite Eks, last_last; reflexivity | exact Hnd].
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
        - (* RG: the first [rd owner_i] of an iteration *)
          destruct Hi as (ks & Hrk & Hok & Hnl & Hlast).
          pose proof Hrk as (Hlk & _ & _).
          exists (rsi (ks ++ [KG]) Γ H cs (sRd (So i))), (rsr (ks ++ [KG]) Γ H cs (sRd (So i))).
          apply (rcall rinv ks KG cs Γ H (sRd (So i)) (fun s => if Nat.even s then RX s else RG) Hc Hrk Hlast Hok Hnl eq_refl).
          + intros hu. apply (upd_G _ _ _ _ hu); [rewrite (qpos_at_inv ks KG) by lia; reflexivity | reflexivity].
          + intros hu v. apply (upd_res_rd _ _ _ _ hu (So i) v); [reflexivity |]. left.
            split; [rewrite length_app; cbn [length]; rewrite Nat.add_1_r, (qpos_at_res ks KG) by lia; reflexivity | reflexivity].
          + intros hu v H' _ _ Hc'.
            destruct (call_facts ks KG cs Γ H _ hu v Hc Hrk Hlast Hok eq_refl) as (Hr2 & Hok2 & Hl2 & Hlc & Hold & Hnew & Hnl2).
            cbn [sval] in Hnew.
            destruct (Nat.even v) eqn:Ev.
            * (* even: the full iteration goes on *)
              exists (ks ++ [KG]). split; [exact Hr2 |]. split; [exact Hok2 |]. rewrite Hl2, Hlc.
              split; [apply noloop_step; [discriminate | lia | exact (Hnl2 _ Hnl (le_n _))] |].
              split; [exists ks; reflexivity |].
              split; [replace (2 * S (length cs) - 1) with (S (length Γ)) by lia; exact Hnew | exact Ev].
            * (* odd: "continue", a skipped iteration *)
              exists (ks ++ [KG]). split; [exact Hr2 |]. split; [exact Hok2 |]. rewrite Hl2.
              split; [apply noloop_step; [discriminate | lia | exact (Hnl2 _ Hnl (le_n _))] |].
              right. exists ks. left. reflexivity.
        - (* RX s: [rd x_i] *)
          destruct Hi as (ks & Hrk & Hok & Hnl & Hlast & Hs & Hev).
          pose proof Hrk as (Hlk & Hks & _).
          pose proof (lastok_len ks KX Hks Hlast) as Hkl. cbn [koff] in Hkl.
          exists (rsi (ks ++ [KX]) Γ H cs (sRd (Sx i))), (rsr (ks ++ [KX]) Γ H cs (sRd (Sx i))).
          apply (rcall rinv ks KX cs Γ H (sRd (Sx i)) (fun a => RY s0 a) Hc Hrk Hlast Hok Hnl eq_refl).
          + intros hu. apply (upd_X _ _ _ _ hu); [rewrite (qpos_at_inv ks KX) by lia; reflexivity | reflexivity].
          + intros hu v. apply (upd_res_rd _ _ _ _ hu (Sx i) v); [reflexivity |]. right; left.
            split; [rewrite length_app; cbn [length]; rewrite Nat.add_1_r, (qpos_at_res ks KX) by lia; reflexivity | reflexivity].
          + intros hu v H' _ _ Hc'.
            destruct (call_facts ks KX cs Γ H _ hu v Hc Hrk Hlast Hok eq_refl) as (Hr2 & Hok2 & Hl2 & Hlc & Hold & Hnew & Hnl2).
            exists (ks ++ [KX]). split; [exact Hr2 |]. split; [exact Hok2 |]. rewrite Hl2, Hlc.
            split; [apply noloop_step; [discriminate | lia | exact (Hnl2 _ Hnl (le_n _))] |].
            split; [exists ks; reflexivity |].
            split; [rewrite Hold by lia; rewrite <- Hs; f_equal; lia |].
            split; [exact Hev |].
            replace (2 * S (length cs) - 1) with (S (length Γ)) by lia. exact Hnew.
        - (* RY s a: [rd y_i] *)
          destruct Hi as (ks & Hrk & Hok & Hnl & Hlast & Hs & Hev & Ha).
          pose proof Hrk as (Hlk & Hks & _).
          pose proof (lastok_len ks KY Hks Hlast) as Hkl. cbn [koff] in Hkl.
          exists (rsi (ks ++ [KY]) Γ H cs (sRd (Sy i))), (rsr (ks ++ [KY]) Γ H cs (sRd (Sy i))).
          apply (rcall rinv ks KY cs Γ H (sRd (Sy i)) (fun c => RT s0 a0 c) Hc Hrk Hlast Hok Hnl eq_refl).
          + intros hu. apply (upd_Y _ _ _ _ hu); [rewrite (qpos_at_inv ks KY) by lia; reflexivity | reflexivity].
          + intros hu v. apply (upd_res_rd _ _ _ _ hu (Sy i) v); [reflexivity |]. right; right; left.
            split; [rewrite length_app; cbn [length]; rewrite Nat.add_1_r, (qpos_at_res ks KY) by lia; reflexivity | reflexivity].
          + intros hu v H' _ _ Hc'.
            destruct (call_facts ks KY cs Γ H _ hu v Hc Hrk Hlast Hok eq_refl) as (Hr2 & Hok2 & Hl2 & Hlc & Hold & Hnew & Hnl2).
            exists (ks ++ [KY]). split; [exact Hr2 |]. split; [exact Hok2 |]. rewrite Hl2, Hlc.
            split; [apply noloop_step; [discriminate | lia | exact (Hnl2 _ Hnl (le_n _))] |].
            split; [exists ks; reflexivity |].
            split; [rewrite Hold by lia; rewrite <- Hs; f_equal; lia |].
            split; [exact Hev |].
            split; [rewrite Hold by lia; rewrite <- Ha; f_equal; lia |].
            replace (2 * S (length cs) - 1) with (S (length Γ)) by lia. exact Hnew.
        - (* RT s a c: the final [rd owner_i] and the validation *)
          destruct Hi as (ks & Hrk & Hok & Hnl & Hlast & Hs & Hev & Ha & Hcv).
          pose proof Hrk as (Hlk & Hks & _).
          pose proof (lastok_len ks KT Hks Hlast) as Hkl. cbn [koff] in Hkl.
          exists (rsi (ks ++ [KT]) Γ H cs (sRd (So i))), (rsr (ks ++ [KT]) Γ H cs (sRd (So i))).
          apply (rcall rinv ks KT cs Γ H (sRd (So i)) (fun s' => if Nat.eqb s0 s' then RD a0 c0 else RG) Hc Hrk Hlast Hok Hnl
                   eq_refl).
          + intros hu. apply (upd_T _ _ _ _ hu); [rewrite (qpos_at_inv ks KT) by lia; reflexivity | reflexivity].
          + intros hu v.
            assert (Hl1 : length (Γ ++ [rsi (ks ++ [KT]) Γ H cs (sRd (So i)) hu]) = S (length Γ))
              by (rewrite length_app; cbn; lia).
            assert (Hq : qpos (ks ++ [KT]) (length (Γ ++ [rsi (ks ++ [KT]) Γ H cs (sRd (So i)) hu])) = 7)
              by (rewrite Hl1, (qpos_at_res ks KT) by lia; reflexivity).
            assert (Hg : gvat (evs (Γ ++ [rsi (ks ++ [KT]) Γ H cs (sRd (So i)) hu]))
                           (length (Γ ++ [rsi (ks ++ [KT]) Γ H cs (sRd (So i)) hu]))
                           (length (Γ ++ [rsi (ks ++ [KT]) Γ H cs (sRd (So i)) hu]) -
                            qpos (ks ++ [KT]) (length (Γ ++ [rsi (ks ++ [KT]) Γ H cs (sRd (So i)) hu])) + 1) = s0).
            { rewrite Hq, gvat_first by (rewrite Hl1; lia). rewrite <- Hs. f_equal. rewrite Hl1. lia. }
            destruct (rok s0 v) eqn:Er.
            * apply (upd_rT _ _ _ _ hu v Hq); [reflexivity |]. rewrite Hg. exact Er.
            * apply (upd_res_rd _ _ _ _ hu (So i) v); [reflexivity |]. right; right; right.
              split; [exact Hq |]. split; [reflexivity |]. rewrite Hg. exact Er.
          + intros hu v H' _ _ Hc'.
            destruct (call_facts ks KT cs Γ H _ hu v Hc Hrk Hlast Hok eq_refl) as (Hr2 & Hok2 & Hl2 & Hlc & Hold & Hnew & Hnl2).
            cbn [sval] in Hnew.
            pose proof (rok_eqb s0 v Hev) as Erk.
            assert (Hnl3 : NoLoop (ks ++ [KT]) ((Γ ++ [rsi (ks ++ [KT]) Γ H cs (sRd (So i)) hu]) ++
                                                [rsr (ks ++ [KT]) Γ H cs (sRd (So i)) hu v]) (S (length Γ))).
            { apply (noloop_ext _ _ (length Γ)); [exact (Hnl2 _ Hnl (le_n _)) |].
              intros y Hy. assert (y = length Γ) as -> by lia. rewrite (qpos_at_inv ks KT) by lia. cbn [koff]. lia. }
            destruct (Nat.eqb s0 v) eqn:Er.
            * (* the validation succeeds: return *)
              exists (ks ++ [KT]). split; [exact Hr2 |]. split; [exact Hok2 |]. rewrite Hl2, Hlc.
              split; [replace (S (S (length Γ)) - 1) with (S (length Γ)) by lia; exact Hnl3 |].
              split; [exists ks; reflexivity |].
              split; [lia |].
              split; [replace (2 * S (length cs) - 1) with (S (length Γ)) by lia; rewrite Hnew;
                      replace (2 * S (length cs) - 7) with (2 * length cs - 5) by lia; rewrite Hold by lia;
                      rewrite Hs; exact Erk |].
              split; [rewrite Hold by lia; rewrite <- Ha; f_equal; lia |].
              rewrite Hold by lia; rewrite <- Hcv; f_equal; lia.
            * (* the validation fails: a new iteration *)
              exists (ks ++ [KT]). split; [exact Hr2 |]. split; [exact Hok2 |]. rewrite Hl2.
              split; [| right; exists ks; right; reflexivity].
              apply (noloop_add _ _ (S (length Γ))); [exact Hnl3 |].
              intros y Hy Hy7. assert (y = S (length Γ)) as -> by lia. rewrite Hnew.
              rewrite Hold by lia. replace (S (length Γ) - 6) with (2 * length cs - 5) by lia.
              rewrite Hs. exact Erk.
        - (* RD a c: the return *)
          exact (rclose cs Γ H a0 c0 Hc Hi).
      Qed.
    End Call.

    (** ** Part 8. The derivation of the read over [EIhlv] *)

    (** The read [fR i] on thread [t]: a syntactic derivation through
        [RelaxedHoareSLTKInvLog.sltk_read_run_provable_v] (hence
        [run_method_provable], [rp_run], [RProvable_coind]) with the
        machine invariant [rinv], every [RunStepOK] discharged
        ([rstep_ok]); postcondition [QrdV ∧ True]. *)
    Theorem read_provable_vti :
      MethodProvable IV RV GV (M2w si tw) t (fR i) (fun h => Osl tw t (fR i) h)
        (fun h r s => QrdV si (t, h) i r s /\ True).
    Proof.
      apply (sltk_read_run_provable_v si tw t i (fun _ _ _ => True) rinv).
      - intros h. exact (rinv_init h).
      - intros h st cs Γ H Hc Hi. exact (rstep_ok h st cs Γ H Hc Hi).
    Qed.
  End Read.

  (** [SLTKReadV] (the read premise of the assembly
      [RelaxedHoareSLTKInvLog.sltk_v_of_methods]) for every [tw] and
      every [si ⊇ slx]. *)
  Theorem read_provable_v si tw (Hsi : forall o o', slx o o' -> si o o') : SLTKReadV si tw.
  Proof. intros t i. exists (fun _ _ _ => True). exact (read_provable_vti si tw Hsi t i). Qed.

  (** ** Part 9. The main theorem and its corollaries *)

  (** The derivation-carrying target over [EIhlv]: both methods are
      syntactic [MethodProvable] derivations over [EIhlv δS] (the read
      here, the write in [RelaxedHoareSLTKWrite], lifted by
      [methodprovable_lift] inside [RelaxedHoareSLTKInvLog.sltk_v_of_methods]),
      and [RLHL2Hyps] over [EIhlv δS] from [((((regs0, []), []), []))]
      for [M2w si tw], for every [tw] and every [si ⊇ slx]. *)
  Theorem sltk_main : sltk_prov_target_v.
  Proof.
    apply sltk_v_of_methods. intros si tw Hsi. split.
    - exact (read_provable_v si tw Hsi).
    - intros i vx vy. exact (RelaxedHoareSLTKWrite.write_provable si tw Hsi i vx vy).
  Qed.

  (** Copy-cat inclusion over the plain [EI δS], for every overlay trace
      of [M2w si tw], complete or not ([RelaxedHoareLog.rlhl_complin_eihlv]). *)
  Corollary sltk_complin : sltk_complin_target.
  Proof. exact (sltk_complin_of_target_v sltk_main). Qed.

  (** Relaxed linearizability of every complete trace at [si]
      ([RelaxedHoareLog.rlhl_eihlv_rel_lin], hence [cc_rel_lin]). *)
  Corollary sltk_rel_lin : sltk_relin_target.
  Proof. exact (sltk_relin_of_target_v sltk_main). Qed.

  (** ** Part 10. Further corollaries *)

  (** The read derivations discharge the premise of
      [RelaxedHoareSLTKWrite.rlhl2_v_of_reads]: [RLHL2Hyps] over
      [EIhlv δS] with the lifted [Isl]/[Rsl]/[Gsl], for every
      [si ⊇ slx].  [sltk_main] reaches the same conclusion through
      [RelaxedHoareSLTKInvLog.sltk_v_of_methods]; this instance checks
      that the write-side combination of [RelaxedHoareSLTKWrite] fits
      as well. *)
  Corollary rlhl2_v_of_reads_inst si tw (Hsi : forall o o', slx o o' -> si o o') :
    RLHL2Hyps (RelaxedHoareLog.liftIV (E := E_L) (F := F2 si) δS δF (Isl si tw))
      (RelaxedHoareLog.liftGLk (Rsl si)) (RelaxedHoareLog.liftGLk (Gsl si))
      (M2w si tw) ((((regs0, []), []), [])) (A0, []).
  Proof.
    apply (RelaxedHoareSLTKWrite.rlhl2_v_of_reads si tw Hsi). intros t i.
    destruct (read_provable_v si tw Hsi t i) as (X & HX). exact (ex_intro _ _ (ex_intro _ _ HX)).
  Qed.

  (** The precondition form of P1: for the unguarded module [M2] (any
      thread may write any instance), every overlay trace that satisfies
      [P1 tw] is a trace of the copy-cat over the sequential
      specification, for every [si ⊇ slx]. *)
  Corollary sltk_complin_unguarded si tw s :
    (forall o o', slx o o' -> si o o') ->
    RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := E_L) δS) (M2 si) (regs0, []) s ->
    P1 tw s ->
    RelaxedHoareCompLin.RTraces (RelaxedHoareSpec.EI (F := F2 si) δF) (A0, []) s.
  Proof. intros Hsi Htr HP. apply (sltk_complin si tw Hsi). exact (mtraces_guard si tw _ _ s Htr HP). Qed.

  (** The same for complete traces and [rel_lin]. *)
  Corollary sltk_rel_lin_unguarded si tw s :
    (forall o o', slx o o' -> si o o') ->
    RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := E_L) δS) (M2 si) (regs0, []) s ->
    P1 tw s -> PrefixView.complete s ->
    RelaxedTraceLin.rel_lin (@PrefixView.sel (F2 si)) s si (RelaxedHoareSpec.seq_legal (F := F2 si) δF A0).
  Proof. intros Hsi Htr HP Hc. exact (sltk_rel_lin si tw s Hsi (mtraces_guard si tw _ _ s Htr HP) Hc). Qed.

  (** ** Part 11. Load buffering, through the main theorem *)

  (** The cross-SeqLock LB trace is a complete trace of the module
      ([RelaxedHoareSLTKExec.lbx_exec]) and, by [sltk_rel_lin], it is
      relaxed-linearizable at every [si ⊇ slx].  (At [slx] itself this is
      also [RelaxedHoareSLTKExec.lbx_rel_lin_slx], proved at trace level;
      here it is a consequence of the RLHL derivations.) *)
  Corollary sltk_lb_trace_rel_lin si tw t1 t2 :
    (forall o o', slx o o' -> si o o') -> t1 <> t2 -> tw 1 = t2 -> tw 2 = t1 ->
    RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := E_L) δS) (M2w si tw) (regs0, [])
      (RelaxedHoareSL2Exec.RelaxedHoareSL2Exec.lb2_trace si t1 t2) /\
    PrefixView.complete (RelaxedHoareSL2Exec.RelaxedHoareSL2Exec.lb2_trace si t1 t2) /\
    RelaxedTraceLin.rel_lin (@PrefixView.sel (F2 si)) (RelaxedHoareSL2Exec.RelaxedHoareSL2Exec.lb2_trace si t1 t2) si
      (RelaxedHoareSpec.seq_legal (F := F2 si) δF A0).
  Proof.
    intros Hsi Ht Htw1 Htw2. destruct (RelaxedHoareSLTKExec.lbx_exec si tw t1 t2 Ht Htw1 Htw2) as [Hm Hc].
    split; [exact Hm |]. split; [exact Hc |]. exact (sltk_rel_lin si tw _ Hsi Hm Hc).
  Qed.

  (** The negative: for every [si ⊆ slRA] and every [tw] with two
      distinct writer threads for instances 1 and 2, no [I], [R], [G]
      satisfy [RLHL2Hyps] over [EIhlv δS] for [M2w si tw].  Such
      hypotheses would make every complete trace relaxed-linearizable at
      [si] ([RelaxedHoareLog.rlhl_eihlv_rel_lin]); the LB trace is a
      complete trace ([RelaxedHoareSLTKExec.lbx_exec], with
      [t1 := tw 2], [t2 := tw 1]) that is relaxed-linearizable at no
      relation contained in [slRA]
      ([RelaxedHoareSLTKExec.lbx_not_rel_lin_slRA]). *)
  Theorem sltk_no_rlhl2v_slRA si tw :
    (forall o o', si o o' -> slRA o o') -> tw 1 <> tw 2 ->
    forall (I : Assn (EIhlv (E := E_L) δS) (RelaxedHoareSpec.EI (F := F2 si) δF))
           (R G : CallKey (F2 si) -> PRel (EIhlv (E := E_L) δS) (RelaxedHoareSpec.EI (F := F2 si) δF)),
      ~ RLHL2Hyps (VE := EIhlv (E := E_L) δS) (VF := RelaxedHoareSpec.EI (F := F2 si) δF)
          I R G (M2w si tw) ((((regs0, []), []), [])) (A0, []).
  Proof.
    intros Hsub Htw I R G HH.
    destruct (RelaxedHoareSLTKExec.lbx_exec si tw (tw 2) (tw 1) (not_eq_sym Htw) eq_refl eq_refl) as [Hm Hc].
    exact (RelaxedHoareSLTKExec.lbx_not_rel_lin_slRA si si (tw 2) (tw 1) Hsub
             (rlhl_eihlv_rel_lin (E := E_L) (F := F2 si) δS δF A0 I R G (M2w si tw) (regs0, []) HH _ Hm Hc)).
  Qed.

  (** Its two instances named in the plan: the empty relation and
      [slRA] itself. *)
  Corollary sltk_no_rlhl2v_empty tw :
    tw 1 <> tw 2 ->
    forall (I : Assn (EIhlv (E := E_L) δS) (RelaxedHoareSpec.EI (F := F2 (fun _ _ => False)) δF))
           (R G : CallKey (F2 (fun _ _ => False)) ->
                  PRel (EIhlv (E := E_L) δS) (RelaxedHoareSpec.EI (F := F2 (fun _ _ => False)) δF)),
      ~ RLHL2Hyps (VE := EIhlv (E := E_L) δS) (VF := RelaxedHoareSpec.EI (F := F2 (fun _ _ => False)) δF)
          I R G (M2w (fun _ _ => False) tw) ((((regs0, []), []), [])) (A0, []).
  Proof. intros Htw. exact (sltk_no_rlhl2v_slRA (fun _ _ => False) tw (fun _ _ H => False_ind _ H) Htw). Qed.

  Corollary sltk_no_rlhl2v_slRA_self tw :
    tw 1 <> tw 2 ->
    forall (I : Assn (EIhlv (E := E_L) δS) (RelaxedHoareSpec.EI (F := F2 slRA) δF))
           (R G : CallKey (F2 slRA) -> PRel (EIhlv (E := E_L) δS) (RelaxedHoareSpec.EI (F := F2 slRA) δF)),
      ~ RLHL2Hyps (VE := EIhlv (E := E_L) δS) (VF := RelaxedHoareSpec.EI (F := F2 slRA) δF)
          I R G (M2w slRA tw) ((((regs0, []), []), [])) (A0, []).
  Proof. intros Htw. exact (sltk_no_rlhl2v_slRA slRA tw (fun _ _ H => H) Htw). Qed.

  (** The contrast in one statement: with two distinct writer threads,
      the RLHL hypotheses over [EIhlv δS] hold at [slx] ([sltk_main])
      and fail at [slRA] ([sltk_no_rlhl2v_slRA_self]). *)
  Corollary sltk_slx_vs_slRA tw :
    tw 1 <> tw 2 ->
    (exists I R G, RLHL2Hyps (VE := EIhlv (E := E_L) δS) (VF := RelaxedHoareSpec.EI (F := F2 slx) δF)
                     I R G (M2w slx tw) ((((regs0, []), []), [])) (A0, [])) /\
    (forall I R G, ~ RLHL2Hyps (VE := EIhlv (E := E_L) δS) (VF := RelaxedHoareSpec.EI (F := F2 slRA) δF)
                       I R G (M2w slRA tw) ((((regs0, []), []), [])) (A0, [])).
  Proof.
    intros Htw. split.
    - destruct (sltk_main slx tw (fun _ _ H => H)) as (I & R & G & _ & HH). exists I, R, G. exact HH.
    - exact (sltk_no_rlhl2v_slRA_self tw Htw).
  Qed.
End RelaxedHoareSLTKRead.
