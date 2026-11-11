(** * RelaxedHoareSLLRAWrite: the RLHL derivation of the SeqLock writer
      over per-instance local release-acquire memory (LRA)

    Plan: [.rocq-review/tasks/RLHL-seqlock-lra.md], §4 step 5 (write
    half).  This file ports [RelaxedHoareSL2Write] to the program of
    [RelaxedHoareSLLRAProg] and the invariant, rely, guarantee, footprint
    and postcondition of [RelaxedHoareSLLRAInv]; nothing there is
    changed.  It imports neither [RelaxedHoareSLLRAInvLog] nor any other
    SL2 file than [RelaxedHoareSL2Prog] (the reused overlay).

    The writer [wnext i vx vy] (call indices 0-4):
    [v <- rd Sq_i; wr Sq_i (v+1) [dix 0]; wr Sx_i vx; wr Sy_i vy;
     wr Sq_i (v+2) [dix 0]], run by [M2w si tw] on thread [tw i] (single
    writer per instance, P1).  Its linearization point is the emission of
    [wr Sq_i (v+1)] ([isl_wr_lp]), as in SL2.

    ** Main results
    - [write_provable si tw Hsi i vx vy]: [MethodProvable Isl Rsl Gsl
      (M2w si tw) (tw i) (fW i vx vy) (Osl (tw i) (fW i vx vy))
      (Qsl (tw i, h) (fW i vx vy))], over [VE := EIhl δS], [VF := EI δF],
      for every [si] with [Hsi : ∀ o o', slx o o' → si o o'] and every
      [tw], [i], [vx], [vy].  A syntactic derivation:
      [RelaxedHoareSLLRAInv.sllra_write_run_provable] (hence
      [run_method_provable], [rp_run], [RProvable_coind]) with the
      machine invariant [winv] below, every [RunStepOK] discharged
      ([wstep_ok]).  [Qop k (fW ..) = Qsl k (fW ..)] (Part 9 of
      [RelaxedHoareSLLRAInv]), so this is also the [Qop] shape.
    - [write_provable_v si tw Hsi i vx vy]: the same derivation over
      [EIhlv δS = Log (EIhl δS)], by [RelaxedHoareLog.methodprovable_lift]
      with [J := LogOK δS]: invariant [liftIV δS δF Isl], rely and
      guarantee [liftGLk Rsl], [liftGLk Gsl], postcondition [liftA Qsl],
      footprint [Osl].  These are the [I], [R], [G] that the [Hprov]
      premise of [RelaxedHoareLog.rlhl2_eihlv_of_provable] expects for
      [I := Isl], [R := Rsl], [G := Gsl].
    - [write_other_provable_v si tw i vx vy t] (writes on [t ≠ tw i],
      [div]; no hypothesis on [si]) and [write_fits_eihlv si tw Hsi i vx vy
      t] (every write, every thread, in [Hprov]'s [∃ Ω Q] shape).
    - [rlhl2_v_of_reads si tw Hsi]: given lifted read derivations on every
      thread (the premise, discharged for every [si ⊇ slx] by
      [RelaxedHoareSLLRARead.rlhl2_v_of_reads_inst]), [write_fits_eihlv] and the
      side fields of [RelaxedHoareSLLRAInv] ([gsl_rsl], [invoke_rely],
      [return_rely], [isl_ok], [isl_init]) instantiate
      [rlhl2_eihlv_of_provable]: [RLHL2Hyps] over [EIhlv δS] for
      [M2w si tw] from [((((regs0, []), []), []))].

    ** The premise [Hsi : slx ⊆ si]
    In SL2 the write needed no hypothesis on [si]: at its linearization
    point an older same-thread [ls_inv] write was blocked directly by its
    pending [wmb], and an older [ls_inv] read by its pending [rmb], which
    blocked the writer's earlier [rd Sq_i] (recorded by [RecNB])
    ([RelaxedHoareSL2Inv.ready_write]).  Here there are no barriers.  An older [ls_inv]
    call of the writer's thread on another instance [j ≠ i] is not
    blocked by the underlay (calls of different instances are always
    semi-independent, [cross_inst_sindep]); it is crossed through the
    overlay relation instead, which needs [slx ⊆ si]
    ([RelaxedHoareSLLRAInv.ready_lp], used by [isl_wr_lp]).  The premise
    enters only at the linearization point ([upd2]) and is carried to
    every result above that depends on it.

    ** The derivation
    Slots: call [c] has its invocation slot at position [2 c] and its
    response slot at [2 c + 1]; the slot at position [j] is
    [wslot v hu0 j ev] ([v]: the value returned by call 0, [hu0]: its
    handle).  The own dag of a run of the writer ([kin_edge], [wbefore],
    from [RelaxedHoareRun.dprec_run]):
    - (F2) edges: every pair of invocations is ordered.  0→2 and 0→8 (same
      location [Sq_i]); 0→4 and 0→6 (a read before a younger write of the
      same instance, [rd_wr_blocking]); 2→4, 2→6, 2→8, 4→6, 4→8, 6→8
      (writes of one instance never cross, [wr_wr_blocking]; 2→8 is also
      same-location).  (F3) edges 1→2 and 1→8 (the tag [dix [0]]).  Each
      response follows its invocation.
    - So the invocations form the chain 0 → 2 → 4 → 6 → 8
      ([RelaxedHoareSLLRAProg.wr_order]); the response of call 0
      (position 1) precedes the linearization point (2) through the tag;
      the responses of calls 1-3 (3, 5, 7) have no outgoing edge and float
      past every later slot.
    Assertions ([wka], of the kinds [kin]/[kpost]): [WStart] (start of call
    0: [k] at [ls_inv], its ghost entries are its footprint, from
    [pinit_facts]); [A1] (after [rd Sq_i]: the call owns its record of
    value [w = Sq_i] ([read_inv_mine]), holds instance [i] with
    [Sq_i = w], owns two pending writes of [Sq_i]); [A2 v] (after the
    response: [w = v] by [eihl_mine_res]); [AW v bx by] (after the
    linearization point: [KLin] (at [ls_lini] with its record), holder
    with [Sq_i = v+1], [A i = (vx, vy)], [v] even, and [Sx_i = vx],
    [Sy_i = vy] once written); [KLin] (to [Close], hence [Qsl]).  Only six
    in-edges carry facts (0→1, 1→2, 2→4, 4→6, 6→8, 8→9), one per link of
    the chain; every other in-edge and start is [True].
    Guarantees: [Gsl k] at the linearization point (2) and at the last
    write of [Sq_i] (8); every other slot [GF]: [Gsl k], the abstract
    state unchanged, ghost entries only removed and the pending writes of
    [Sq_i] kept, [Sq_i] unchanged, [Sx_i]/[Sy_i] unchanged or set to
    [vx]/[vy].  Every in-edge and post assertion ([wka]) is [Rsl k]-stable
    (the stability kit of [RelaxedHoareSLLRAInv], and [klin_stable_r],
    [ktwo_stable_r]) and [GF]-stable ([wka_stable_f]); the start [WStart]
    is [Rsl k]-stable only ([wstart_stable_r]).
    Updates: [upd0] ([isl_inv_noreg]; the write's coupling after its
    [rd Sq_i] is its pending [wr Sq_i (v+1)]), [upd1] ([isl_response],
    [eihl_mine_res]), [upd2] ([isl_wr_lp], readiness by [ready_write],
    premise [Hsi]), [upd_data] ([isl_wr_data]), [upd4] ([isl_wr_end]),
    [upd_res] ([isl_response]).  One generic lemma [wnew] proves every
    [NewSlotOK] from its update.  Machine invariant [winv]: after [n]
    calls, the calls are the first [n] of [wnext] ([WCalls]) and every
    slot is the canonical one for its position ([SlotsOK]), for some [v]
    and [hu0].

    ** Order facts that replace the barriers
    In SL2 the data writes were placed after the linearization point and
    before the last write of [Sq_i] by the two [wmb] (edges LP→wmb→data
    and data→wmb→last).  Here the same placement comes from the in-call
    order of the underlay relation itself: [wr_wr_blocking] (writes of one
    instance never cross) gives the (F2) edges 2→4 ([wr Sq_i (v+1)] before
    [wr Sx_i]), 4→6 ([wr Sx_i] before [wr Sy_i]) and 6→8 ([wr Sy_i] before
    [wr Sq_i (v+2)]) ([kin_edge]).  So every data write happens after the
    linearization point, while [Sq_i = v+1] is odd and [k] is the holder
    (the facts [isl_wr_data] needs, carried by [AW] along these edges),
    and both data writes precede the last write of [Sq_i] (the facts
    [isl_wr_end] needs).  Holder uniqueness is [RelaxedHoareSLLRAInv]'s
    [holder_unique] (from [WOrd] and P1); it uses no barrier.

    ** Which own-interference premises ([ns_if_*], [bw_if]) are genuine
    Genuine (an own event that may really occur in between): only the
    floating responses of calls 1-3 (positions 3, 5, 7), against every
    later fact-carrying edge whose source they do not precede (2→4, 4→6,
    6→8, 8→9; [ns_if_new_in]), and against the final assertion of the
    response of call 4 ([bw_if]).  No [ns_if_old_in] premise is genuine:
    every older slot that is not before a new slot is one of these
    responses, whose in-edges are [True].  A response changes no
    register, pool entry or ghost entry, so these are frame facts
    ([GF]).  SL2's genuine interference
    between the two unordered data writes is gone: they are ordered
    (edge 4→6).  [GF] lets [Sx_i]/[Sy_i] move to [vx]/[vy] because
    the data-write slots themselves use [GF] as their guarantee.
    Vacuous by the order ([wbefore]; the hypothesis [~ before] is
    refuted): every premise against the start [WStart] of call 0
    ([ns_if_old_start]: call 0 precedes everything), and every premise
    against the guarantees [Gsl k] of the linearization point and of the
    last write of [Sq_i] ([ns_if_new_in], [ns_if_old_in], [bw_if]).
    Trivial: the premises on [True] assertions.  The premises against the
    [GF] slots are discharged by [GF]-stability without using the order.

    ** Changes from [RelaxedHoareSL2Write]
    - Five calls instead of seven (no [wmb]); positions 0-9 instead of
      0-13.  [wop], [wdix], [WCalls], [kin], [kpost], [kin_cases],
      [kin_post], [kin_shape], [kin_edge], [wbefore], [wguar] (the [Gsl]
      slots are 2 and 8), [winv], [wnxt], [wcall], [wclose] are
      re-indexed.  The fact-carrying edges follow the chain (six instead
      of nine); [aw_merge] (joining the two unordered data-write facts at
      the second [wmb]) is not needed and is dropped.
    - [upd_wmb] is dropped (no barrier); [upd6] becomes [upd4].
    - No [RecNB]: [A1] and [A2] lose their [KRecNB] conjunct, and
      [krecnb_stable_f] is dropped; [upd2] calls [isl_wr_lp] without
      [h0]/[RecNB] and with [Hsi].
    - [upd0]: the write's coupling after its [rd Sq_i] is "owns a pending
      access to [Sq_i]" (its [wr Sq_i (v+1)]); SL2 also needed the
      pending [wmb].
    - New premise [Hsi : slx ⊆ si] (see above) on [upd2], [wcall],
      [wstep_ok], [write_provable], [write_provable_v],
      [write_fits_eihlv] and [rlhl2_v_of_reads].
    - No parameter [rc]; the underlay is [E_L].
    - The nine-edge [ns_if_*] case analysis of [wnew] is re-done for the
      six chain edges; [nsi] uses [sindep_same_loc], [wr_wr_blocking] and
      [rd_wr_blocking] instead of SL2's [wr_order].

    ** K / S / P / R
    - K: all 58 [Lemma]/[Theorem] results of this file are closed under
      the global context ([Print Assumptions], Rocq 9.2, 2026-11-10),
      among them [write_provable], [write_provable_v],
      [write_other_provable_v], [write_fits_eihlv] and
      [rlhl2_v_of_reads].  No axiom, no [vm_compute]/[native_compute].
      The statements fit the Read port: [RelaxedHoareSLLRARead.sllra_main]
      and [RelaxedHoareSLLRARead.rlhl2_v_of_reads_inst] are built on them.
    - S: [write_provable] is a derivation for the write on its writer
      thread, for every [si ⊇ slx], [tw], [i], [vx], [vy], with the frozen
      [Isl]/[Rsl]/[Gsl]/[Osl]/[Qsl] of [RelaxedHoareSLLRAInv];
      [write_provable_v] is its lift (admissibility of the existing rules,
      no log fact used).  With the read derivation
      ([RelaxedHoareSLLRARead.read_provable_v]) they give
      [RelaxedHoareSLLRARead.sllra_main], [sllra_complin] and
      [sllra_rel_lin].  [rlhl2_v_of_reads] has the read derivations as a
      hypothesis, which [RelaxedHoareSLLRARead.rlhl2_v_of_reads_inst]
      discharges for every [si ⊇ slx].  Scope:
      - underlay: the sequential register file with [sindep] of
        [RelaxedHoareSLLRAProg] (scope as stated there); overlay:
        [EI δF];
      - each SeqLock instance has one writer thread (P1, the [M2w]
        guard): a write on another thread runs [div]
        ([write_other_provable_v]);
      - cached-[v] writer: the closing increment reuses the opening read;
      - [write_provable_v] is the [EIhl] derivation transported by
        [methodprovable_lift], with no history fact; the Read port uses
        the same lifted invariant, rely and guarantee
        ([RelaxedHoareSLLRARead.rlhl2_v_of_reads_inst]).
    - P: the technical report, App. app:rlhl-lra-proof
      (Appendix/rlhl-lra-seqlock.tex): a write linearizes at its first
      write of q_i, and an older call of the same thread on another
      instance is crossed through I_× ([slx]).  The design is the
      proposal [Claude outputs/lra-seqlock-proposal-2026-11-10.md] of the
      paper repository; the rules are the mechanized RLHL of
      [RelaxedHoare] in the run-interpreter form of [RelaxedHoareRun].
    - R: the writer half of the groundwork for reviewer W1 (the abstract
      claim that the RLHL SeqLock admits LB); the RLHL-verified form of
      that claim, [RelaxedHoareSLLRARead.sllra_lb_trace_rel_lin] and
      [RelaxedHoareSLLRARead.sllra_slx_vs_slRA], is built on it. *)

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
Require Import models.simlin.RelaxedHoareBase.
Require Import models.simlin.RelaxedHoareDag.
Require Import models.simlin.RelaxedHoare.
Require Import models.simlin.RelaxedHoareSound.
Require Import models.simlin.RelaxedHoareSpec.
Require Import models.simlin.RelaxedHoareCompLinSpec.
Require Import models.simlin.RelaxedHoareInherit.
Require Import models.simlin.RelaxedHoareRun.
Require Import models.simlin.RelaxedHoareReady.
Require Import models.simlin.RelaxedHoareLog.
Require Import examples.Relaxed.RelaxedHoareSL2Prog.
Require Import examples.Relaxed.RelaxedHoareSLLRAProg.
Require Import examples.Relaxed.RelaxedHoareSLLRAInv.

Import ListNotations.

Module RelaxedHoareSLLRAWrite.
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
  Import RelaxedHoareSLLRAProg.
  Import RelaxedHoareSLLRAInv.

  (** The kinds of slot assertions (Part 4 of the section below). *)
  Inductive WK : Type := WKT | WK1 | WK2 | WKW (bx by_ : bool) | WKL.

  (** [kin j d]: the kind of the in-edge assertion from position [d] into
      the slot at position [j] (invocation of call [c] at [2 c], its
      response at [2 c + 1]); [WKT] ([True]) except on the six edges of
      the chain that carry facts. *)
  Definition kin (j d : nat) : WK :=
    match j with
    | 1 => match d with 0 => WK1 | _ => WKT end
    | 2 => match d with 1 => WK2 | _ => WKT end
    | 4 => match d with 2 => WKW false false | _ => WKT end
    | 6 => match d with 4 => WKW true false | _ => WKT end
    | 8 => match d with 6 => WKW true true | _ => WKT end
    | 9 => match d with 8 => WKL | _ => WKT end
    | _ => WKT
    end.

  (** [kpost j]: the kind of the postcondition of the slot at position [j]. *)
  Definition kpost (j : nat) : WK :=
    match j with
    | 0 => WK1
    | 1 => WK2
    | 2 => WKW false false
    | 4 => WKW true false
    | 6 => WKW true true
    | 8 => WKL
    | 9 => WKL
    | _ => WKT
    end.

  Lemma kin_cases n d :
    kin n d = WKT \/ (n = 1 /\ d = 0) \/ (n = 2 /\ d = 1) \/ (n = 4 /\ d = 2) \/ (n = 6 /\ d = 4) \/
    (n = 8 /\ d = 6) \/ (n = 9 /\ d = 8).
  Proof.
    destruct (kin n d) eqn:E; [left; reflexivity | right .. ]; unfold kin in E;
      repeat match type of E with
             | context [match ?x with _ => _ end] => is_var x; destruct x; cbn in E
             end; try discriminate E; lia.
  Qed.

  (** On every edge that carries a fact, the in-edge assertion is the
      postcondition of its source. *)
  Lemma kin_post n d : kin n d = WKT \/ kin n d = kpost d.
  Proof.
    destruct (kin_cases n d) as [E | H]; [left; exact E | right].
    repeat destruct H as [H | H]; destruct H as [-> ->]; reflexivity.
  Qed.

  Section Write.
    Context (si : FOp -> FOp -> Prop) (tw : nat -> tid).

    (** The overlay relation contains every cross-instance pair; used only
        at the linearization point ([upd2], through [isl_wr_lp]). *)
    Context (Hsi : forall o o', slx o o' -> si o o').

    Local Abbreviation ES := E_L.
    Local Abbreviation FS := (F2 si).
    Local Abbreviation VE := (EIhl (E := E_L) δS).
    Local Abbreviation VF := (RelaxedHoareSpec.EI (F := F2 si) δF).
    Local Abbreviation POk v pool := (@PossOk FS VF v pool).
    Local Abbreviation IS := (Isl si tw).
    Local Abbreviation RS := (Rsl si).
    Local Abbreviation GS := (Gsl si).
    Local Abbreviation rg := (regs si).

    (** The write [fW i vx vy] by its writer [tw i]. *)
    Context (i vx vy : nat).
    Local Abbreviation wt := (tw i).
    Local Abbreviation wop0 := (fW i vx vy).

    (** ** Part 1. The calls of the writer *)

    (** The operation and the tag indices of the [j]-th call of the writer
        whose [rd Sq_i] returned [v] ([wnext]). *)
    Definition wop (v j : nat) : SOp :=
      match j with
      | 0 => sRd (Sq i)
      | 1 => sWr (Sq i) (v + 1)
      | 2 => sWr (Sx i) vx
      | 3 => sWr (Sy i) vy
      | _ => sWr (Sq i) (v + 2)
      end.

    Definition wdix (j : nat) : list nat :=
      match j with 1 | 4 => [0] | _ => [] end.

    (** The calls [cs] of a run of the writer are a prefix of its five
        calls. *)
    Definition WCalls (v : nat) (cs : list (RCall ES)) : Prop :=
      length cs <= 5 /\ forall j c, nth_error cs j = Some c -> rc_op c = wop v j /\ rc_dix c = wdix j.

    Section Call.
      Context (h : nat).
      Local Abbreviation k := (@pair tid (handle FS) wt h).
      Local Abbreviation Pinit := (PostInvoke IS k wop0 (Osl tw wt wop0 h)).

      (** ** Part 2. The slot assertions *)

      (** [k]'s ghost entries are exactly the invocations [L]. *)
      Definition KGh (L : list (ThreadEvent ES)) : Assn VE VF := fun s =>
        forall e : ScheduledEvent ES FS, se_owner e = k -> (In e (ps_ghost s) <-> exists ev, In ev L /\ e = Build_ScheduledEvent k ev).

      (** The start of the first call: [k] is at [ls_inv], and its ghost
          entries are its footprint. *)
      Definition WStart : Assn VE VF := fun s =>
        KLook si k (@ls_inv FS wop0) s /\ exists evs, Osl tw wt wop0 h evs /\ KGh evs s.

      (** [k] owns two distinct pending writes of [Sq_i]. *)
      Definition KTwo : Assn VE VF := fun s =>
        exists e1 e2 : ScheduledEvent ES FS, e1 <> e2 /\ In e1 (ps_ghost s) /\ In e2 (ps_ghost s) /\ se_owner e1 = k /\ se_owner e2 = k /\
          isWrSq i (gop si e1) /\ isWrSq i (gop si e2).

      (** [k] has linearized (at [ls_lini]) and its record is in the
          abstract history: the second disjunct of [Qsl]. *)
      Definition KLin : Assn VE VF := fun s =>
        exists A Pf P, ps_poss s = POk (A, Pf) P /\ lin_lookup k (@ls_lini FS wop0) P /\
          In (@RelaxedTraceLin.Build_Op FS k wop0 tt) Pf.

      (** After the emission of [rd Sq_i] (handle [hu0]): the call owns its
          record, whose value [w] is [Sq_i], and holds instance [i].
          (SL2 also kept [KRecNB] of the read; there is no [RecNB] here.) *)
      Definition A1 (hu0 : nat) : Assn VE VF := fun s =>
        exists w, KMine si (wt, hu0) (@RelaxedTraceLin.Build_Op ES (wt, hu0) (sRd (Sq i)) w) s /\
          KHeld si i k (fun q _ _ _ => q = w) s /\ KLook si k (@ls_inv FS wop0) s /\ KTwo s.

      (** After the response [v] of [rd Sq_i]. *)
      Definition A2 (v : nat) : Assn VE VF := fun s =>
        KHeld si i k (fun q _ _ _ => q = v) s /\ KLook si k (@ls_inv FS wop0) s /\ KTwo s.

      (** After the linearization point: linearized, holder, [Sq_i = v+1],
          the abstract pair is [(vx, vy)], and (if [bx], [by]) the data
          registers already hold [vx], [vy]. *)
      Definition AW (v : nat) (bx by_ : bool) : Assn VE VF := fun s =>
        KLin s /\
        KHeld si i k (fun q x y a => q = v + 1 /\ (bx = true -> x = vx) /\ (by_ = true -> y = vy) /\ a = (vx, vy)) s /\
        Nat.even v = true.

      (** The guarantee of every slot except the linearization point and
          the last write: the abstract state is unchanged, ghost entries
          are only removed and the pending writes of [Sq_i] are kept,
          [Sq_i] is unchanged and [Sx_i], [Sy_i] change only to [vx],
          [vy]. *)
      Definition GF : PRel VE VF := fun s s' =>
        GS k s s' /\ ps_poss s' = ps_poss s /\ incl (ps_ghost s') (ps_ghost s) /\
        (forall e : ScheduledEvent ES FS, In e (ps_ghost s) -> se_owner e = k -> isWrSq i (gop si e) -> In e (ps_ghost s')) /\
        rg s' (Sq i) = rg s (Sq i) /\
        (rg s' (Sx i) = rg s (Sx i) \/ rg s' (Sx i) = vx) /\
        (rg s' (Sy i) = rg s (Sy i) \/ rg s' (Sy i) = vy).

      (** *** Stability *)

      Lemma klin_stable_r : Stable IS (RS k) KLin.
      Proof.
        intros s s' (A & Pf & P & Hp & Hl & Hr) (_ & A1' & Pf1 & P1 & A1'' & Pf1' & P1' & Hp1 & Hp1' & Hlk & Hrec & _) _.
        rewrite Hp in Hp1. injection Hp1 as E1 E2 E3. subst A1' Pf1 P1. exists A1'', Pf1', P1'.
        split; [exact Hp1' |]. split; [exact (Hlk _ Hl) | exact (Hrec _ (eq_refl : RelaxedTraceLin.op_key (@RelaxedTraceLin.Build_Op FS k wop0 tt) = k) Hr)].
      Qed.

      Lemma klin_stable_f : Stable IS GF KLin.
      Proof.
        intros s s' (A & Pf & P & Hp & Hl & Hr) (_ & Hp' & _) _. exists A, Pf, P. rewrite Hp', Hp. auto.
      Qed.

      Lemma ktwo_stable_r : Stable IS (RS k) KTwo.
      Proof.
        intros s s' (e1 & e2 & Hne & H1 & H2 & Ho1 & Ho2 & Hq1 & Hq2) (_ & A1' & Pf1 & P1 & A1'' & Pf1' & P1' & _ & _ & _ & _ & Hgh & _) _.
        exists e1, e2. split; [exact Hne |]. split; [apply (Hgh e1 Ho1); exact H1 |]. split; [apply (Hgh e2 Ho2); exact H2 |]. auto.
      Qed.

      Lemma ktwo_stable_f : Stable IS GF KTwo.
      Proof.
        intros s s' (e1 & e2 & Hne & H1 & H2 & Ho1 & Ho2 & Hq1 & Hq2) (_ & _ & _ & Hkeep & _) _.
        exists e1, e2. split; [exact Hne |]. split; [exact (Hkeep e1 H1 Ho1 Hq1) |]. split; [exact (Hkeep e2 H2 Ho2 Hq2) |]. auto.
      Qed.

      Lemma kgh_stable_r L : Stable IS (RS k) (KGh L).
      Proof.
        intros s s' Hg (_ & A1' & Pf1 & P1 & A1'' & Pf1' & P1' & _ & _ & _ & _ & Hgh & _) _ e Ho.
        rewrite <- (Hgh e Ho). exact (Hg e Ho).
      Qed.

      Lemma wstart_stable_r : Stable IS (RS k) WStart.
      Proof.
        intros s s' (Hl & evs & HΩ & Hg) Hr HI. split; [exact (klook_stable si tw k _ s s' Hl Hr HI) |].
        exists evs. split; [exact HΩ | exact (kgh_stable_r evs s s' Hg Hr HI)].
      Qed.

      (** [KHeld] under [GF]: the holder is kept (no write of [Sq_i] is
          removed, the pool is unchanged), [Sq_i] and the abstract state
          are unchanged; [φ] must survive the data registers moving to
          [vx], [vy]. *)
      Lemma kheld_stable_f (φ : nat -> nat -> nat -> nat * nat -> Prop) :
        (forall q x y a x' y', φ q x y a -> (x' = x \/ x' = vx) -> (y' = y \/ y' = vy) -> φ q x' y' a) ->
        Stable IS GF (KHeld si i k φ).
      Proof.
        intros Hφ s s' (A & Pf & P & Hp & (Hw & Hr & Hs) & Hf) (_ & Hp' & Hincl & Hkeep & Hq & Hx & Hy) _.
        exists A, Pf, P. split; [rewrite Hp'; exact Hp |]. split.
        - split; [exact Hw |]. split.
          + intros Hown. apply Hr. exact (owns_incl si k _ _ _ Hincl Hown).
          + destruct Hs as (e & He & Ho & Hq'). exists e. split; [exact (Hkeep e He Ho Hq') |]. auto.
        - rewrite Hq. exact (Hφ _ _ _ _ _ _ Hf Hx Hy).
      Qed.

      Lemma kmine_stable_f key x0 : Stable IS GF (KMine si key x0).
      Proof. intros s s' Hs [Hg _] HI. exact (kmine_stable_g si tw k key x0 s s' Hs Hg HI). Qed.

      Lemma klook_stable_f ls : Stable IS GF (KLook si k ls).
      Proof. intros s s' (A & Pf & P & Hp & Hl) (_ & Hp' & _) _. exists A, Pf, P. rewrite Hp', Hp. auto. Qed.

      Lemma a1_stable_r hu0 : Stable IS (RS k) (A1 hu0).
      Proof.
        intros s s' (w & Hm & Hh & Hl & H2) Hr HI. exists w.
        split; [exact (kmine_stable_r si tw k _ _ s s' Hm Hr HI) |].
        split; [exact (kheld_stable si tw k i _ s s' Hh Hr HI) |].
        split; [exact (klook_stable si tw k _ s s' Hl Hr HI) | exact (ktwo_stable_r s s' H2 Hr HI)].
      Qed.

      Lemma a1_stable_f hu0 : Stable IS GF (A1 hu0).
      Proof.
        intros s s' (w & Hm & Hh & Hl & H2) Hr HI. exists w.
        split; [exact (kmine_stable_f _ _ s s' Hm Hr HI) |].
        split; [apply (kheld_stable_f (fun q _ _ _ => q = w) (fun q x y a x' y' Hq _ _ => Hq) s s' Hh Hr HI) |].
        split; [exact (klook_stable_f _ s s' Hl Hr HI) | exact (ktwo_stable_f s s' H2 Hr HI)].
      Qed.

      Lemma a2_stable_r v : Stable IS (RS k) (A2 v).
      Proof.
        intros s s' (Hh & Hl & H2) Hr HI.
        split; [exact (kheld_stable si tw k i _ s s' Hh Hr HI) |].
        split; [exact (klook_stable si tw k _ s s' Hl Hr HI) | exact (ktwo_stable_r s s' H2 Hr HI)].
      Qed.

      Lemma a2_stable_f v : Stable IS GF (A2 v).
      Proof.
        intros s s' (Hh & Hl & H2) Hr HI.
        split; [apply (kheld_stable_f (fun q _ _ _ => q = v) (fun q x y a x' y' Hq _ _ => Hq) s s' Hh Hr HI) |].
        split; [exact (klook_stable_f _ s s' Hl Hr HI) | exact (ktwo_stable_f s s' H2 Hr HI)].
      Qed.

      Lemma aw_stable_r v bx by_ : Stable IS (RS k) (AW v bx by_).
      Proof.
        intros s s' (Hl & Hh & Ev) Hr HI.
        split; [exact (klin_stable_r s s' Hl Hr HI) |]. split; [exact (kheld_stable si tw k i _ s s' Hh Hr HI) | exact Ev].
      Qed.

      Lemma aw_stable_f v bx by_ : Stable IS GF (AW v bx by_).
      Proof.
        intros s s' (Hl & Hh & Ev) Hr HI.
        split; [exact (klin_stable_f s s' Hl Hr HI) |]. split; [| exact Ev].
        refine (kheld_stable_f _ _ s s' Hh Hr HI).
        intros q x y a x' y' (Hq & Hx & Hy & Ha) Hx' Hy'. split; [exact Hq |]. split; [| split; [| exact Ha]].
        - intros Hb. destruct Hx' as [-> | ->]; [exact (Hx Hb) | reflexivity].
        - intros Hb. destruct Hy' as [-> | ->]; [exact (Hy Hb) | reflexivity].
      Qed.

      (** ** Part 3. The dependency dag of the writer *)

      (** Two calls of the writer are ordered by the underlay relation:
          same location, two writes of one instance, or a read before a
          younger write of one instance. *)
      Ltac nsi := cbn [wop];
        first [ apply sindep_same_loc; reflexivity
              | apply wr_wr_blocking; reflexivity
              | apply rd_wr_blocking; reflexivity ].

      (** An (F2) edge between the invocations of calls [a < j]. *)
      Lemma wdp_inv (Γ : list (Slot VE VF)) (H : FutureStore ES) (cs : list (RCall ES)) v a j :
        RunCtx k Γ H cs -> WCalls v cs -> j < length cs -> a < j -> ~ sindep (wop v a) (wop v j) ->
        dprec (evs Γ) (2 * a) (2 * j).
      Proof.
        intros Hc [_ Hw] Hj Ha Hn.
        destruct (nth_error cs j) as [c |] eqn:Ej; [| apply nth_error_None in Ej; lia].
        destruct (nth_error cs a) as [ca |] eqn:Ea; [| apply nth_error_None in Ea; lia].
        apply (proj2 (dprec_run k Γ H cs (2 * a) (2 * j) Hc)).
        exists j, c. split; [exact Ej |]. left. split; [reflexivity |].
        exists a, ca. split; [exact Ea |]. split; [exact Ha |]. left. split; [reflexivity |].
        rewrite (proj1 (Hw a ca Ea)), (proj1 (Hw j c Ej)). exact Hn.
      Qed.

      (** An (F3) edge: the response of call [a] into the invocation of a
          call [j] whose tag names [a]. *)
      Lemma wdp_dix (Γ : list (Slot VE VF)) (H : FutureStore ES) (cs : list (RCall ES)) v a j :
        RunCtx k Γ H cs -> WCalls v cs -> j < length cs -> a < j -> In a (wdix j) ->
        dprec (evs Γ) (S (2 * a)) (2 * j).
      Proof.
        intros Hc [_ Hw] Hj Ha Hn.
        destruct (nth_error cs j) as [c |] eqn:Ej; [| apply nth_error_None in Ej; lia].
        destruct (nth_error cs a) as [ca |] eqn:Ea; [| apply nth_error_None in Ea; lia].
        apply (proj2 (dprec_run k Γ H cs (S (2 * a)) (2 * j) Hc)).
        exists j, c. split; [exact Ej |]. left. split; [reflexivity |].
        exists a, ca. split; [exact Ea |]. split; [exact Ha |]. right. split; [reflexivity |].
        rewrite (proj2 (Hw j c Ej)). exact Hn.
      Qed.

      (** The edge from an invocation to its own response. *)
      Lemma wdp_res (Γ : list (Slot VE VF)) (H : FutureStore ES) (cs : list (RCall ES)) j : RunCtx k Γ H cs -> j < length cs -> dprec (evs Γ) (2 * j) (S (2 * j)).
      Proof.
        intros Hc Hj. destruct (nth_error cs j) as [c |] eqn:Ej; [| apply nth_error_None in Ej; lia].
        apply (proj2 (dprec_run k Γ H cs (2 * j) (S (2 * j)) Hc)).
        exists j, c. split; [exact Ej |]. right. split; reflexivity.
      Qed.

      (** The six edges that carry facts are edges of every run context
          long enough.  The three edges 2→4, 4→6, 6→8 between writes come
          from [wr_wr_blocking] (in SL2 the corresponding order went
          through the two [wmb]). *)
      Lemma kin_edge (Γ : list (Slot VE VF)) (H : FutureStore ES) (cs : list (RCall ES)) v n d :
        RunCtx k Γ H cs -> WCalls v cs -> n < length Γ ->
        (n = 1 /\ d = 0) \/ (n = 2 /\ d = 1) \/ (n = 4 /\ d = 2) \/ (n = 6 /\ d = 4) \/
        (n = 8 /\ d = 6) \/ (n = 9 /\ d = 8) ->
        dprec (evs Γ) d n.
      Proof.
        intros Hc Hw Hn Hnd. pose proof (runctx_len k Γ H cs Hc) as Hl.
        destruct Hnd as [[-> ->] | [[-> ->] | [[-> ->] | [[-> ->] | [[-> ->] | [-> ->]]]]]].
        - exact (wdp_res Γ H cs 0 Hc ltac:(lia)).
        - exact (wdp_dix Γ H cs v 0 1 Hc Hw ltac:(lia) ltac:(lia) ltac:(cbn; auto)).
        - exact (wdp_inv Γ H cs v 1 2 Hc Hw ltac:(lia) ltac:(lia) ltac:(nsi)).
        - exact (wdp_inv Γ H cs v 2 3 Hc Hw ltac:(lia) ltac:(lia) ltac:(nsi)).
        - exact (wdp_inv Γ H cs v 3 4 Hc Hw ltac:(lia) ltac:(lia) ltac:(nsi)).
        - exact (wdp_res Γ H cs 4 Hc ltac:(lia)).
      Qed.

      (** The order facts the derivation uses: the first call, its
          response and the linearization point precede every later slot;
          the data writes precede the last write of [Sq_i]; the last write
          precedes its response. *)
      Lemma wbefore (Γ : list (Slot VE VF)) (H : FutureStore ES) (cs : list (RCall ES)) v b :
        RunCtx k Γ H cs -> WCalls v cs -> b < length Γ ->
        before (evs Γ) 0 b /\ (2 <= b -> before (evs Γ) 1 b /\ before (evs Γ) 2 b) /\
        (b = 8 -> before (evs Γ) 4 b /\ before (evs Γ) 6 b) /\
        (b = 9 -> before (evs Γ) 8 b).
      Proof.
        intros Hc Hw Hb. pose proof (runctx_len k Γ H cs Hc) as Hl. pose proof (proj1 Hw) as H5.
        assert (I0 : forall a j, j < length cs -> a < j -> ~ sindep (wop v a) (wop v j) -> dprec (evs Γ) (2 * a) (2 * j))
          by (intros a j; exact (wdp_inv Γ H cs v a j Hc Hw)).
        assert (R0 : forall j, j < length cs -> dprec (evs Γ) (2 * j) (S (2 * j))) by (intros j; exact (wdp_res Γ H cs j Hc)).
        assert (B4 : 4 < length Γ -> before (evs Γ) 2 4) by (intros; apply before_dprec; exact (I0 1 2 ltac:(lia) ltac:(lia) ltac:(nsi))).
        assert (B6 : 6 < length Γ -> before (evs Γ) 2 6) by (intros; apply before_dprec; exact (I0 1 3 ltac:(lia) ltac:(lia) ltac:(nsi))).
        assert (B8 : 8 < length Γ -> before (evs Γ) 2 8) by (intros; apply before_dprec; exact (I0 1 4 ltac:(lia) ltac:(lia) ltac:(nsi))).
        assert (B2 : forall b, 2 <= b -> b < length Γ -> before (evs Γ) 2 b).
        { intros b' H2 Hb'.
          destruct b' as [|[|[|[|[|[|[|[|[|[| b']]]]]]]]]]; try lia.
          - apply before_refl.
          - apply before_dprec. exact (R0 1 ltac:(lia)).
          - exact (B4 ltac:(lia)).
          - apply (before_step _ _ 4); [exact (B4 ltac:(lia)) | exact (R0 2 ltac:(lia))].
          - exact (B6 ltac:(lia)).
          - apply (before_step _ _ 6); [exact (B6 ltac:(lia)) | exact (R0 3 ltac:(lia))].
          - exact (B8 ltac:(lia)).
          - apply (before_step _ _ 8); [exact (B8 ltac:(lia)) | exact (R0 4 ltac:(lia))]. }
        split; [| split; [| split]].
        - destruct b as [| [| b]]; [apply before_refl | apply before_dprec; exact (R0 0 ltac:(lia)) |].
          apply (before_trans _ 0 2); [apply before_dprec; exact (I0 0 1 ltac:(lia) ltac:(lia) ltac:(nsi)) | apply B2; lia].
        - intros H2. split; [| apply B2; lia].
          apply (before_trans _ 1 2); [apply before_dprec; exact (wdp_dix Γ H cs v 0 1 Hc Hw ltac:(lia) ltac:(lia) ltac:(cbn; auto)) |].
          apply B2; lia.
        - intros ->. split.
          + apply before_dprec. exact (I0 2 4 ltac:(lia) ltac:(lia) ltac:(nsi)).
          + apply before_dprec. exact (I0 3 4 ltac:(lia) ltac:(lia) ltac:(nsi)).
        - intros ->. apply before_dprec. exact (R0 4 ltac:(lia)).
      Qed.

      (** ** Part 4. The slots, and one lemma for every [NewSlotOK]

          Positions: call [c] (0..4) has its invocation slot at [2 c]
          and its response slot at [2 c + 1].  The slot at position [j]
          is [wslot v hu0 j ev]: start [wstart j], in-edges [win], post
          [wpost], guarantee [wguar j]; [v] is the value read by call 0,
          [hu0] its handle. *)

      Definition wka (v hu0 : nat) (x : WK) : Assn VE VF :=
        match x with
        | WKT => fun _ => True
        | WK1 => A1 hu0
        | WK2 => A2 v
        | WKW bx by_ => AW v bx by_
        | WKL => KLin
        end.

      Definition wstart (j : nat) : Assn VE VF := match j with 0 => WStart | _ => fun _ => True end.
      Definition win (v hu0 j d : nat) : Assn VE VF := wka v hu0 (kin j d).
      Definition wpost (v hu0 j : nat) : Assn VE VF := wka v hu0 (kpost j).

      (** The linearization point (position 2) and the last write of
          [Sq_i] (position 8) guarantee [Gsl k]; every other slot [GF]. *)
      Definition wguar (j : nat) : PRel VE VF := if Nat.eqb j 2 || Nat.eqb j 8 then GS k else GF.

      Definition wslot (v hu0 j : nat) (ev : TaggedEvent ES) : Slot VE VF :=
        mkSlot ev (wstart j) (win v hu0 j) (wpost v hu0 j) (wguar j).

      (** Every slot of [Γ] is the canonical one for its position. *)
      Definition SlotsOK (v hu0 : nat) (Γ : list (Slot VE VF)) : Prop :=
        forall j sj, nth_error Γ j = Some sj -> sj = wslot v hu0 j (sl_ev sj).

      Lemma wka_stable_r v hu0 x : Stable IS (RS k) (wka v hu0 x).
      Proof.
        destruct x; cbn [wka]; [apply Stable_true | apply a1_stable_r | apply a2_stable_r | apply aw_stable_r | apply klin_stable_r].
      Qed.

      Lemma wka_stable_f v hu0 x : Stable IS GF (wka v hu0 x).
      Proof.
        destruct x; cbn [wka]; [apply Stable_true | apply a1_stable_f | apply a2_stable_f | apply aw_stable_f | apply klin_stable_f].
      Qed.

      Lemma wguar_gs j s s' : wguar j s s' -> GS k s s'.
      Proof. unfold wguar. destruct (Nat.eqb j 2 || Nat.eqb j 8); [exact (fun H => H) | exact (fun H => proj1 H)]. Qed.

      Lemma wguar_cases j : wguar j = GF \/ ((j = 2 \/ j = 8) /\ wguar j = GS k).
      Proof.
        unfold wguar. destruct (Nat.eqb_spec j 2) as [-> | H2]; [right; split; [left; reflexivity | reflexivity] |].
        destruct (Nat.eqb_spec j 8) as [-> | H8]; [right; split; [right; reflexivity | reflexivity] | left; reflexivity].
      Qed.

      Lemma wstart_est j : Impl IS Pinit (wstart j).
      Proof.
        destruct j as [| j]; [| intros s _ _; exact Logic.I].
        intros s _ Hp. destruct (pinit_facts si tw wt h wop0 s Hp) as [Hl (evs & HΩ & Hg)].
        split; [exact Hl |]. exists evs. split; [exact HΩ | exact Hg].
      Qed.

      Lemma wstart_stable j : Stable IS (RS k) (wstart j).
      Proof. destruct j as [| j]; [exact wstart_stable_r | apply Stable_true]. Qed.

      Lemma kin_shape n d :
        (n = 1 /\ d = 0) \/ (n = 2 /\ d = 1) \/ (n = 4 /\ d = 2) \/ (n = 6 /\ d = 4) \/
        (n = 8 /\ d = 6) \/ (n = 9 /\ d = 8) ->
        (d < 2 /\ n <= 2) \/ (2 <= d /\ d < n /\ (n = 9 -> d = 8)).
      Proof. intros H. repeat destruct H as [H | H]; destruct H as [-> ->]; lia. Qed.

      (** The generic slot lemma: a slot [wslot v hu0 (length Γ) ev]
          appended to a context of canonical slots satisfies [NewSlotOK],
          given its event update from the conjunction of its start and all
          its in-edges.  [Γx] is any run context of the writer that
          extends [Γ ++ [sl]]: the order facts are read off it
          ([wbefore], [kin_edge]).  The own-event interference premises
          ([ns_if_*]) hold because every assertion is [GF]-stable, and the
          two [Gsl] slots (the linearization point and the last write of
          [Sq_i]) and the [WStart] start are separated from every
          assertion they would break by the order ([wbefore]). *)
      Lemma wnew v hu0 (Γ : list (Slot VE VF)) (ev : TaggedEvent ES) (Γx : list (Slot VE VF)) (Hx : FutureStore ES)
          (csx : list (RCall ES)) (rest : list (Slot VE VF)) :
        RunCtx k Γx Hx csx -> WCalls v csx -> Γx = (Γ ++ [wslot v hu0 (length Γ) ev]) ++ rest ->
        SlotsOK v hu0 Γ ->
        EvUpdate IS (wguar (length Γ)) k (untag ev)
          (fun s => wstart (length Γ) s /\ forall d, win v hu0 (length Γ) d s) (wpost v hu0 (length Γ)) ->
        NewSlotOK IS RS GS k Pinit Γ (wslot v hu0 (length Γ) ev).
      Proof.
        intros Hc Hw HΓx Hok Hupd.
        assert (Hlx : length Γ < length Γx) by (rewrite HΓx, !length_app; cbn; lia).
        assert (Hlen : length Γx <= 10) by (rewrite (runctx_len k _ _ _ Hc); pose proof (proj1 Hw); lia).
        assert (Hbx : forall a b, b <= length Γ -> before (evs Γx) a b -> before (evs (Γ ++ [wslot v hu0 (length Γ) ev])) a b).
        { intros a b Hb Hbf. rewrite HΓx, evs_app in Hbf.
          apply (before_app_iff (evs (Γ ++ [wslot v hu0 (length Γ) ev])) (evs rest) a b) in Hbf;
            [exact Hbf | rewrite length_evs, length_app; cbn; lia]. }
        assert (Hbo : forall a b, b < length Γ -> before (evs Γx) a b -> before (evs Γ) a b).
        { intros a b Hb Hbf. apply Hbx in Hbf; [| lia]. rewrite evs_app in Hbf.
          apply (before_app_iff (evs Γ) (evs [wslot v hu0 (length Γ) ev]) a b) in Hbf; [exact Hbf | rewrite length_evs; exact Hb]. }
        assert (Hdx : forall a b, b <= length Γ -> dprec (evs Γx) a b -> dprec (evs (Γ ++ [wslot v hu0 (length Γ) ev])) a b).
        { intros a b Hb Hd. rewrite HΓx, evs_app in Hd.
          apply (dprec_app_iff (evs (Γ ++ [wslot v hu0 (length Γ) ev])) (evs rest) a b) in Hd;
            [exact Hd | rewrite length_evs, length_app; cbn; lia]. }
        assert (Hslot : forall j sj, nth_error Γ j = Some sj ->
                          sl_start sj = wstart j /\ sl_in sj = win v hu0 j /\ sl_post sj = wpost v hu0 j /\
                          sl_guar sj = wguar j).
        { intros j sj Hj. rewrite (Hok j sj Hj). cbn. auto. }
        assert (Hjn : forall j sj, nth_error Γ j = Some sj -> j < length Γ)
          by (intros j sj Hj; apply nth_error_Some; rewrite Hj; discriminate).
        destruct (wbefore Γx Hx csx v (length Γ) Hc Hw Hlx) as (B0 & B2 & B8 & _).
        constructor; cbn [wslot sl_ev sl_start sl_in sl_post sl_guar].
        - intros s s' Hg. exact (wguar_gs _ s s' Hg).
        - intros σ p γ γ' [Hst Hin] HI Hge σ' Hs. apply (Hupd σ p γ γ'); [| exact HI | exact Hge | exact Hs].
          split; [exact Hst |]. intros d. unfold win. destruct (kin_cases (length Γ) d) as [E | Hnd];
            [rewrite E; exact Logic.I |].
          apply Hin. apply Hdx; [lia |]. exact (kin_edge Γx Hx csx v (length Γ) d Hc Hw Hlx Hnd).
        - apply wstart_est.
        - intros d sd _ Hsd s _ Hp. destruct (Hslot d sd Hsd) as (_ & _ & Hpo & _). rewrite Hpo in Hp.
          unfold win, wpost in *. destruct (kin_post (length Γ) d) as [E | E]; rewrite E; [exact Logic.I | exact Hp].
        - apply wstart_stable.
        - intros d _. apply wka_stable_r.
        - intros g sg Hg. destruct Γ as [| x Γ']; [destruct g; discriminate Hg |]. apply Stable_true.
        - intros d g sg Hd Hg Hnb. destruct (Hslot g sg Hg) as (_ & _ & _ & ->). unfold win.
          destruct (kin_cases (length Γ) d) as [E | Hnd]; [rewrite E; apply Stable_true |].
          destruct (wguar_cases g) as [-> | [Hg28 ->]]; [apply wka_stable_f |].
          exfalso. apply Hnb. pose proof (Hjn g sg Hg) as Hgn.
          destruct (kin_shape _ _ Hnd) as [(Hd2 & Hn2) | (Hd2 & Hdn & H9)]; [lia |].
          destruct Hg28 as [-> | ->].
          + apply Hbo; [exact Hdn |]. destruct (wbefore Γx Hx csx v d Hc Hw ltac:(lia)) as (_ & Hb2 & _).
            exact (proj2 (Hb2 Hd2)).
          + rewrite (H9 ltac:(lia)). apply before_refl.
        - intros y sy Hy Hnb. destruct (Hslot y sy Hy) as (-> & _). destruct y as [| y]; [| apply Stable_true].
          exfalso. apply Hnb. apply Hbx; [lia | exact B0].
        - intros y sy d Hy Hnb Hd. destruct (Hslot y sy Hy) as (_ & -> & _). unfold win.
          destruct (kin_cases y d) as [E | Hyd]; [rewrite E; apply Stable_true |].
          destruct (wguar_cases (length Γ)) as [-> | [Hn28 ->]]; [apply wka_stable_f |].
          exfalso. apply Hnb. apply Hbx; [lia |]. pose proof (Hjn y sy Hy) as Hyn.
          destruct Hyd as [[-> ->] | [[-> ->] | [[-> ->] | [[-> ->] | [[-> ->] | [-> ->]]]]]]; try lia.
          + exact (proj1 (B2 ltac:(lia))).
          + exact (proj2 (B2 ltac:(lia))).
          + exact (proj1 (B8 ltac:(lia))).
          + exact (proj2 (B8 ltac:(lia))).
      Qed.

      (** ** Part 5. The event updates ([ns_update]), one per kind of slot *)

      Lemma IE_inj t1 t2 h1 h2 o1 o2 : IE t1 h1 o1 = IE t2 h2 o2 -> t1 = t2 /\ h1 = h2 /\ o1 = o2.
      Proof. unfold IE. intros E. injection E as E1 E2 E3. auto. Qed.

      Lemma in_rm (g1 g2 : Ghost ES FS) x e : In e (g1 ++ x :: g2) -> e <> x -> In e (g1 ++ g2).
      Proof.
        intros He Hne. apply in_app_or in He as [He | [He | He]]; apply in_or_app; [left; exact He | | right; exact He].
        exfalso. exact (Hne (eq_sym He)).
      Qed.

      (** [AW], unfolded. *)
      Lemma aw_inv v bx by_ s :
        AW v bx by_ s ->
        exists A Pf P, ps_poss s = POk (A, Pf) P /\ lin_lookup k (@ls_lini FS wop0) P /\
          In (@RelaxedTraceLin.Build_Op FS k wop0 tt) Pf /\ Holder si i k P (ps_ghost s) /\
          rg s (Sq i) = v + 1 /\ (bx = true -> rg s (Sx i) = vx) /\ (by_ = true -> rg s (Sy i) = vy) /\
          A i = (vx, vy) /\ Nat.even v = true.
      Proof.
        intros ((A & Pf & P & Hp & Hl & Hr) & (A' & Pf' & P' & Hp' & Hh & Hq & Hx & Hy & Ha) & Ev).
        rewrite Hp in Hp'. injection Hp' as <- <- <-. exists A, Pf, P. auto 10.
      Qed.

      Lemma aw_intro v bx by_ s A Pf P :
        ps_poss s = POk (A, Pf) P -> lin_lookup k (@ls_lini FS wop0) P ->
        In (@RelaxedTraceLin.Build_Op FS k wop0 tt) Pf -> Holder si i k P (ps_ghost s) ->
        rg s (Sq i) = v + 1 -> (bx = true -> rg s (Sx i) = vx) -> (by_ = true -> rg s (Sy i) = vy) ->
        A i = (vx, vy) -> Nat.even v = true -> AW v bx by_ s.
      Proof.
        intros Hp Hl Hr Hh Hq Hx Hy Ha Ev. split; [exists A, Pf, P; auto |]. split; [| exact Ev].
        exists A, Pf, P. split; [exact Hp |]. split; [exact Hh |]. auto.
      Qed.

      (** After the linearization point [k] is no longer at [ls_inv]. *)
      Lemma lini_not_inv (P : LinPool FS) :
        lin_pool_well_formed P -> lin_lookup k (@ls_lini FS wop0) P -> ~ lin_lookup k (@ls_inv FS wop0) P.
      Proof.
        intros Hwf Hl Hi. pose proof (RelaxedHoareInherit.lookup_unique_gen P k _ _ Hwf Hl Hi) as E. discriminate E.
      Qed.

      Lemma lini_hasop (P : LinPool FS) : lin_lookup k (@ls_lini FS wop0) P -> HasOp si k wop0 P.
      Proof. intros Hl. exists (@ls_lini FS wop0). split; [exact Hl | reflexivity]. Qed.

      (** The [GF] step of an emission or a response that keeps the
          abstract state and does not remove a write of [Sq_i]. *)
      Lemma gf_intro (σ σ' : State VE) p (γ γ' : Ghost ES FS) :
        GS k (σ, p, γ) (σ', p, γ') -> incl γ' γ ->
        (forall e, In e γ -> se_owner e = k -> isWrSq i (gop si e) -> In e γ') ->
        fst (fst σ') (Sq i) = fst (fst σ) (Sq i) ->
        (fst (fst σ') (Sx i) = fst (fst σ) (Sx i) \/ fst (fst σ') (Sx i) = vx) ->
        (fst (fst σ') (Sy i) = fst (fst σ) (Sy i) \/ fst (fst σ') (Sy i) = vy) ->
        GF (σ, p, γ) (σ', p, γ').
      Proof. intros HG Hi Hk Hq Hx Hy. split; [exact HG |]. split; [reflexivity |]. auto. Qed.

      (** The emission keeps every other entry. *)
      Lemma keep_other (g1 g2 : Ghost ES FS) x :
        ~ isWrSq i (gop si x) ->
        forall e, In e (g1 ++ x :: g2) -> se_owner e = k -> isWrSq i (gop si e) -> In e (g1 ++ g2).
      Proof. intros Hx e He _ Hq. apply (in_rm g1 g2 x e He). intros ->. exact (Hx Hq). Qed.

      (** Of two distinct entries, an emission removes at most one. *)
      Lemma two_rm (g1 g2 : Ghost ES FS) x e1 e2 :
        e1 <> e2 -> In e1 (g1 ++ x :: g2) -> In e2 (g1 ++ x :: g2) -> In e1 (g1 ++ g2) \/ In e2 (g1 ++ g2).
      Proof.
        intros Hne H1 H2. apply in_app_or in H1 as [H1 | [H1 | H1]]; [left; apply in_or_app; left; exact H1 | | left; apply in_or_app; right; exact H1].
        right. apply in_app_or in H2 as [H2 | [H2 | H2]]; [apply in_or_app; left; exact H2 | | apply in_or_app; right; exact H2].
        exfalso. apply Hne. rewrite <- H1, <- H2. reflexivity.
      Qed.

      (** *** Call 0, [rd Sq_i]: the start facts give the holder and the
          value of the record; the write's coupling after the emission is
          its pending [wr Sq_i (v+1)]. *)
      Lemma upd0 hu0 (P : Assn VE VF) :
        (forall s, P s -> WStart s) -> EvUpdate IS GF k (IE wt hu0 (sRd (Sq i))) P (A1 hu0).
      Proof.
        intros HP σ p γ γ' Hpre HI Hge σ' Hst.
        destruct (HP _ Hpre) as ((A & Pf & P0 & Hp & Hl) & evs & (_ & v0 & h0 & h1 & h2 & h3 & h4 & Hnd & ->) & Hgh).
        cbn [ps_poss ps_ghost ps_mem fst snd] in Hp, Hgh. subst p.
        pose proof HI as (A' & Pf' & P' & Hp' & Hru & HC). cbn in Hp'. injection Hp' as <- <- <-.
        cbn [regs ps_mem ps_ghost fst snd] in Hru, HC.
        pose proof Hge as Hge0. destruct (ghost_emit_ie si k wt hu0 (sRd (Sq i)) γ γ' Hge0) as (g1 & g2 & Hγ & Hγ' & _).
        subst γ γ'.
        pose proof (ic_gnd _ _ _ _ _ _ _ HC) as Hgnd.
        assert (Hx : In (Build_ScheduledEvent k (IE wt hu0 (sRd (Sq i)))) (g1 ++ Build_ScheduledEvent k (IE wt hu0 (sRd (Sq i))) :: g2))
          by (apply in_or_app; right; left; reflexivity).
        assert (Hxn : ~ In (Build_ScheduledEvent k (IE wt hu0 (sRd (Sq i)))) (g1 ++ g2)) by exact (NoDup_remove_2 _ _ _ Hgnd).
        assert (Hin5 : forall hj o, In (IE wt hj o) [IE wt h0 (sRd (Sq i)); IE wt h1 (sWr (Sq i) (v0 + 1));
                                     IE wt h2 (sWr (Sx i) vx); IE wt h3 (sWr (Sy i) vy);
                                     IE wt h4 (sWr (Sq i) (v0 + 2))] ->
                          In (Build_ScheduledEvent k (IE wt hj o)) (g1 ++ Build_ScheduledEvent k (IE wt hu0 (sRd (Sq i))) :: g2)).
        { intros hj o Hin. apply (Hgh (Build_ScheduledEvent k (IE wt hj o)) eq_refl). exists (IE wt hj o). split; [exact Hin | reflexivity]. }
        (* the handle of the emitted read is h0 *)
        assert (Eh0 : hu0 = h0).
        { destruct (proj1 (Hgh (Build_ScheduledEvent k (IE wt hu0 (sRd (Sq i)))) eq_refl) Hx) as (ev' & Hev' & Hxe). injection Hxe as Hxe. subst ev'.
          destruct Hev' as [E | [E | [E | [E | [E | []]]]]]; apply IE_inj in E as (_ & E1 & E2);
            first [exact (eq_sym E1) | discriminate E2]. }
        subst hu0.
        (* the read is the only read of [k] *)
        assert (Hrd : forall e, In e (g1 ++ Build_ScheduledEvent k (IE wt h0 (sRd (Sq i))) :: g2) -> se_owner e = k ->
                        isRdSq i (gop si e) -> e = Build_ScheduledEvent k (IE wt h0 (sRd (Sq i)))).
        { intros e He Ho Hq. destruct (proj1 (Hgh e Ho) He) as (ev & Hev & ->). unfold isRdSq, gop in Hq.
          destruct Hev as [<- | [<- | [<- | [<- | [<- | []]]]]]; cbn in Hq; first [reflexivity | discriminate Hq]. }
        assert (Hne : forall hj o, o <> sRd (Sq i) ->
                        Build_ScheduledEvent k (IE wt hj o) <> Build_ScheduledEvent k (IE wt h0 (sRd (Sq i)))).
        { intros hj o Ho E. apply (f_equal (gop si)) in E. cbn in E. exact (Ho E). }
        assert (Hw1 : In (Build_ScheduledEvent k (IE wt h1 (sWr (Sq i) (v0 + 1)))) (g1 ++ g2)).
        { apply (in_rm g1 g2 _ _ (Hin5 h1 (sWr (Sq i) (v0 + 1)) ltac:(cbn; tauto))). apply Hne. discriminate. }
        assert (Hw4 : In (Build_ScheduledEvent k (IE wt h4 (sWr (Sq i) (v0 + 2)))) (g1 ++ g2)).
        { apply (in_rm g1 g2 _ _ (Hin5 h4 (sWr (Sq i) (v0 + 2)) ltac:(cbn; tauto))). apply Hne. discriminate. }
        assert (Hnrd : ~ Owns si k (isRdSq i) (g1 ++ g2)).
        { intros (e & He & Ho & Hq). apply Hxn. rewrite <- (Hrd e (incl_remove_mid si g1 g2 _ e He) Ho Hq). exact He. }
        (* the coupling of the write at [ls_inv]: a pending access to [Sq_i] *)
        assert (Hcoup : forall ls, lin_lookup k ls P0 -> Coup si k ls (g1 ++ g2)).
        { intros ls Hls. rewrite (RelaxedHoareInherit.lookup_unique_gen P0 k _ _ (ic_wf _ _ _ _ _ _ _ HC) Hls Hl).
          unfold Coup. cbn. intros _.
          exists (Build_ScheduledEvent k (IE wt h1 (sWr (Sq i) (v0 + 1)))). split; [exact Hw1 | split; reflexivity]. }
        destruct (isl_inv_noreg si tw k wt h0 (sRd (Sq i)) σ σ' A Pf P0 _ _ HI Hge Hst (fun l w E => ltac:(discriminate E)) Hcoup)
          as [HI' HG].
        destruct (read_inv_mine wt h0 (Sq i) σ σ' Hru Hst) as [Hregs Hmine].
        exists (POk (A, Pf) P0). split; [apply rt_refl |]. split; [| split; [exact HI' |]].
        - exists (fst (fst σ) (Sq i)). split; [exact Hmine |]. split; [| split].
          + exists A, Pf, P0. split; [reflexivity |]. split.
            * split; [exists vx, vy, (@ls_inv FS wop0); split; [exact Hl | reflexivity] |]. split; [exact Hnrd |].
              exists (Build_ScheduledEvent k (IE wt h1 (sWr (Sq i) (v0 + 1)))). split; [exact Hw1 |].
              split; [reflexivity | exists (v0 + 1); reflexivity].
            * unfold regs. cbn [ps_mem fst]. rewrite Hregs. reflexivity.
          + exists A, Pf, P0. split; [reflexivity | exact Hl].
          + exists (Build_ScheduledEvent k (IE wt h1 (sWr (Sq i) (v0 + 1)))),
              (Build_ScheduledEvent k (IE wt h4 (sWr (Sq i) (v0 + 2)))).
            split; [intros E; apply (f_equal (gop si)) in E; cbn in E; injection E as E; lia |].
            split; [exact Hw1 |]. split; [exact Hw4 |]. split; [reflexivity |]. split; [reflexivity |].
            split; [exists (v0 + 1); reflexivity | exists (v0 + 2); reflexivity].
        - apply gf_intro; [exact HG | apply incl_remove_mid | | rewrite Hregs; reflexivity | left; rewrite Hregs; reflexivity |
                           left; rewrite Hregs; reflexivity].
          apply keep_other. intros (w & Hw). discriminate Hw.
      Qed.

      (** *** Call 0, its response: the record identifies the value [v]
          read with [Sq_i] ([eihl_mine_res]). *)
      Lemma upd1 hu0 v (P : Assn VE VF) :
        (forall s, P s -> A1 hu0 s) ->
        EvUpdate IS GF k (Build_ThreadEvent wt (@ResEv ES hu0 (sRd (Sq i)) v)) P (A2 v).
      Proof.
        intros HP σ p γ γ' Hpre HI Hge σ' Hst. cbn in Hge. subst γ'.
        destruct (HP _ Hpre) as (w & Hm & Hh & Hl & H2).
        pose proof (eihl_mine_res (E := ES) δS (wt, hu0) _ (sRd (Sq i)) v σ σ' Hm Hst) as E.
        apply rd_rec_inj in E. subst w.
        destruct (isl_response si tw k wt hu0 (sRd (Sq i)) v σ σ' p γ HI Hst) as [HI' HG].
        pose proof (step_res σ σ' wt hu0 (sRd (Sq i)) v Hst) as Hregs.
        exists p. split; [apply rt_refl |]. split; [| split; [exact HI' |]].
        - split; [| split; [exact Hl | exact H2]].
          destruct Hh as (A & Pf & P0 & Hp & Hh & Hq). exists A, Pf, P0. split; [exact Hp |]. split; [exact Hh |].
          unfold regs in *. cbn [ps_mem fst] in *. rewrite Hregs. exact Hq.
        - apply gf_intro; [exact HG | intros x Hx; exact Hx | intros e He _ _; exact He | rewrite Hregs; reflexivity |
                           left; rewrite Hregs; reflexivity | left; rewrite Hregs; reflexivity].
      Qed.

      (** *** Call 1, [wr Sq_i (v+1)]: the linearization point
          ([isl_wr_lp]; readiness by [ready_write]: an older call of the
          same instance is blocked directly by its pending access to
          [Sq_i], an older call of another instance is crossed through
          [slx ⊆ si] ([Hsi])). *)
      Lemma upd2 v hu (P : Assn VE VF) :
        (forall s, P s -> A2 v s) ->
        EvUpdate IS (GS k) k (IE wt hu (sWr (Sq i) (v + 1))) P (AW v false false).
      Proof.
        intros HP σ p γ γ' Hpre HI Hge σ' Hst.
        destruct (HP _ Hpre) as ((A & Pf & P0 & Hp & Hh & Hq) & (A1' & Pf1 & P1 & Hp1 & Hl) & H2).
        cbn [ps_poss ps_ghost ps_mem fst snd] in *. subst p.
        injection Hp1 as <- <- <-.
        pose proof HI as (A' & Pf' & P' & Hp' & Hru & HC). cbn in Hp'. injection Hp' as <- <- <-.
        cbn [regs ps_mem ps_ghost fst snd] in Hru, HC, Hq.
        pose proof Hge as Hge0. destruct (ghost_emit_ie si k wt hu (sWr (Sq i) (v + 1)) γ γ' Hge0) as (g1 & g2 & Hγ & Hγ' & _).
        assert (Hown : Owns si k (isWrSq i) γ').
        { destruct H2 as (e1 & e2 & Hne & He1 & He2 & Ho1 & Ho2 & Hq1 & Hq2). cbn in He1, He2. subst γ γ'.
          destruct (two_rm g1 g2 _ e1 e2 Hne He1 He2) as [E1 | E2]; [exists e1 | exists e2]; auto. }
        destruct (isl_wr_lp si tw Hsi wt h i vx vy v hu σ σ' A Pf P0 γ γ' HI Hl Hh Hq Hge Hst Hown)
          as (P' & Hu & Hps & HI' & HG).
        pose proof (lin_invoke_update_is_update _ _ _ _ _ Hu) as Hu2.
        assert (Hev : Nat.even v = true).
        { rewrite <- Hq. exact (holder_inv_even _ _ _ _ _ _ _ HC i k vx vy Hh Hl). }
        exists (POk (Aupd A i (vx, vy), @RelaxedTraceLin.Build_Op FS k wop0 tt :: Pf) P').
        split; [exact Hps |]. split; [| split; [exact HI' | exact HG]].
        apply (aw_intro v false false _ (Aupd A i (vx, vy)) (@RelaxedTraceLin.Build_Op FS k wop0 tt :: Pf) P'); cbn [ps_poss ps_ghost ps_mem fst snd];
          [reflexivity | exact (lin_update_target _ _ _ _ _ Hu2) | left; reflexivity | | | discriminate | discriminate |
           apply aupd_same | exact Hev].
        - split; [exists vx, vy, (@ls_lini FS wop0); split; [exact (lin_update_target _ _ _ _ _ Hu2) | reflexivity] |].
          split; [| exact Hown]. subst γ γ'. intros H. apply (proj1 (proj2 Hh)). exact (owns_incl si k _ _ _ (incl_remove_mid si g1 g2 _) H).
        - unfold regs. cbn [ps_mem fst]. rewrite (step_ie_wr σ σ' wt hu (Sq i) (v + 1) Hst). apply upd_sq_same.
      Qed.

      (** *** The responses of calls 1-4: nothing changes but the
          underlay record (memory is unchanged). *)
      Lemma upd_res hu o (r : sar o) (P X : Assn VE VF) :
        (forall σ p γ σ', P (σ, p, γ) -> X (σ', p, γ)) ->
        EvUpdate IS GF k (Build_ThreadEvent wt (@ResEv ES hu o r)) P X.
      Proof.
        intros HX σ p γ γ' Hpre HI Hge σ' Hst. cbn in Hge. subst γ'.
        destruct (isl_response si tw k wt hu o r σ σ' p γ HI Hst) as [HI' HG].
        pose proof (step_res σ σ' wt hu o r Hst) as Hregs.
        exists p. split; [apply rt_refl |]. split; [exact (HX σ p γ σ' Hpre) |]. split; [exact HI' |].
        apply gf_intro; [exact HG | intros x Hx; exact Hx | intros e He _ _; exact He | rewrite Hregs; reflexivity |
                         left; rewrite Hregs; reflexivity | left; rewrite Hregs; reflexivity].
      Qed.

      (** *** Calls 2 and 3, the data writes ([isl_wr_data]; [Sq_i] is odd
          after the linearization point, and [k] holds instance [i]:
          both facts reach each data write along the edges 2→4 and 4→6 of
          [wr_wr_blocking]). *)
      Lemma upd_data v hu l w bx by_ bx' by' (P : Assn VE VF) :
        (forall s, P s -> AW v bx by_ s) ->
        (l = Sx i /\ w = vx /\ bx' = true /\ by' = by_) \/ (l = Sy i /\ w = vy /\ bx' = bx /\ by' = true) ->
        EvUpdate IS GF k (IE wt hu (sWr l w)) P (AW v bx' by').
      Proof.
        intros HP Hlw σ p γ γ' Hpre HI Hge σ' Hst.
        destruct (aw_inv v bx by_ _ (HP _ Hpre)) as (A & Pf & P0 & Hp & Hl & Hr & Hh & Hq & Hx & Hy & Ha & Ev).
        cbn [ps_poss ps_ghost ps_mem fst snd] in *. subst p.
        pose proof HI as (A' & Pf' & P' & Hp' & Hru & HC). cbn in Hp'. injection Hp' as <- <- <-.
        cbn [regs ps_mem ps_ghost fst snd] in Hru, HC.
        pose proof (ic_wf _ _ _ _ _ _ _ HC) as Hwf.
        unfold regs in Hq, Hx, Hy. cbn [ps_mem fst] in Hq, Hx, Hy.
        assert (Hodd : Nat.even (fst (fst σ) (Sq i)) = false).
        { rewrite Hq, Nat.add_1_r, Nat.even_succ, <- Nat.negb_even, Ev. reflexivity. }
        assert (Hl' : l = Sx i \/ l = Sy i) by (destruct Hlw as [(-> & _) | (-> & _)]; auto).
        assert (Hlq : l <> Sq i) by (destruct Hl' as [-> | ->]; discriminate).
        destruct (isl_wr_data si tw wt h i vx vy l w hu σ σ' A Pf P0 γ γ' HI (lini_hasop P0 Hl) (lini_not_inv P0 Hwf Hl)
                    Hh Hodd Hl' Hge Hst) as [HI' HG].
        pose proof (step_ie_wr σ σ' wt hu l w Hst) as Hregs.
        pose proof Hge as Hge0. destruct (ghost_emit_ie si k wt hu (sWr l w) γ γ' Hge0) as (g1 & g2 & Hγ & Hγ' & _). subst γ γ'.
        assert (Hnw : ~ isWrSq i (gop si (Build_ScheduledEvent k (IE wt hu (sWr l w))))).
        { intros (w' & Hw'). cbn in Hw'. injection Hw' as E _. exact (Hlq E). }
        exists (POk (A, Pf) P0). split; [apply rt_refl |]. split; [| split; [exact HI' |]].
        - apply (aw_intro v bx' by' _ A Pf P0); cbn [ps_poss ps_ghost ps_mem fst snd]; try assumption; [reflexivity | | | |].
          + apply (holder_emit si i k P0 g1 g2 _ Hh). intros [_ Hw']. exact (Hnw Hw').
          + unfold regs. cbn [ps_mem fst]. rewrite Hregs. rewrite (upd_neq_q _ _ i w Hlq). exact Hq.
          + unfold regs. cbn [ps_mem fst]. rewrite Hregs. intros Hb.
            destruct Hlw as [(-> & -> & _ & _) | (-> & -> & -> & _)]; [apply upd_eq |].
            rewrite (upd_neq_x (fst (fst σ)) (Sy i) i vy ltac:(discriminate)). exact (Hx Hb).
          + unfold regs. cbn [ps_mem fst]. rewrite Hregs. intros Hb.
            destruct Hlw as [(-> & -> & _ & ->) | (-> & -> & _ & _)]; [| apply upd_eq].
            rewrite (upd_neq_y (fst (fst σ)) (Sx i) i vx ltac:(discriminate)). exact (Hy Hb).
        - apply gf_intro; [exact HG | apply incl_remove_mid | apply keep_other; exact Hnw | | |];
            rewrite Hregs.
          + exact (upd_neq_q _ _ i w Hlq).
          + destruct Hlw as [(-> & -> & _) | (-> & _)]; [right; apply upd_eq | left; apply (upd_neq_x _ (Sy i)); discriminate].
          + destruct Hlw as [(-> & _) | (-> & -> & _)]; [left; apply (upd_neq_y _ (Sx i)); discriminate | right; apply upd_eq].
      Qed.

      (** *** Call 4, [wr Sq_i (v+2)] ([isl_wr_end]; both data writes
          precede it along the chain, edge 6→8). *)
      Lemma upd4 v hu (P : Assn VE VF) :
        (forall s, P s -> AW v true true s) -> EvUpdate IS (GS k) k (IE wt hu (sWr (Sq i) (v + 2))) P KLin.
      Proof.
        intros HP σ p γ γ' Hpre HI Hge σ' Hst.
        destruct (aw_inv v true true _ (HP _ Hpre)) as (A & Pf & P0 & Hp & Hl & Hr & Hh & Hq & Hx & Hy & Ha & Ev).
        cbn [ps_poss ps_ghost ps_mem fst snd] in *. subst p.
        pose proof HI as (A' & Pf' & P' & Hp' & Hru & HC). cbn in Hp'. injection Hp' as <- <- <-.
        cbn [regs ps_mem ps_ghost fst snd] in Hru, HC.
        pose proof (ic_wf _ _ _ _ _ _ _ HC) as Hwf.
        unfold regs in Hq, Hx, Hy. cbn [ps_mem fst] in Hq, Hx, Hy.
        destruct (isl_wr_end si tw wt h i vx vy v hu σ σ' A Pf P0 γ γ' HI (lini_hasop P0 Hl) (lini_not_inv P0 Hwf Hl)
                    Hh Hq Ev (Hx eq_refl) (Hy eq_refl) Ha Hge Hst) as [HI' HG].
        exists (POk (A, Pf) P0). split; [apply rt_refl |]. split; [| split; [exact HI' | exact HG]].
        exists A, Pf, P0. auto.
      Qed.

      (** ** Part 6. The machine invariant and the steps of [rp_run] *)

      (** After [n] calls of the writer whose call 0 returned [v]: the calls
          are the first [n] calls of [wnext], and every slot is canonical. *)
      Definition WInvAt (v n : nat) (cs : list (RCall ES)) (Γ : list (Slot VE VF)) : Prop :=
        length cs = n /\ WCalls v cs /\ exists hu0, SlotsOK v hu0 Γ.

      (** The machine invariant of [rp_run] (for the overlay handle [h]). *)
      Definition winv (st : WSt) (cs : list (RCall ES)) (Γ : list (Slot VE VF)) (H : FutureStore ES) : Prop :=
        match st with
        | W0 => cs = [] /\ Γ = []
        | W1 v => WInvAt v 1 cs Γ
        | W2 v => WInvAt v 2 cs Γ
        | W3 v => WInvAt v 3 cs Γ
        | W4 v => WInvAt v 4 cs Γ
        | WD => exists v, WInvAt v 5 cs Γ
        end.

      (** The machine state after call [n] (1..4). *)
      Definition wnxt (v n : nat) : WSt :=
        match n with 1 => W2 v | 2 => W3 v | 3 => W4 v | _ => WD end.

      Lemma winv_next v n cs Γ H : 1 <= n <= 4 -> WInvAt v (S n) cs Γ -> winv (wnxt v n) cs Γ H.
      Proof.
        intros Hn Hi. destruct n as [| [| [| [| [| n]]]]]; try lia; cbn [winv wnxt]; try exact Hi.
        exists v. exact Hi.
      Qed.

      (** The slots of call [n] (invocation and response). *)
      Definition wsi (v hu0 n : nat) (cs : list (RCall ES)) (H : FutureStore ES) (hu : nat) : Slot VE VF :=
        wslot v hu0 (2 * n) (invD_tev (E := ES) k H (dep_of (map rc_h cs) (wdix n)) hu (wop v n)).

      Definition wsr (v hu0 n hu : nat) (r : sar (wop v n)) : Slot VE VF :=
        wslot v hu0 (S (2 * n)) (res_tev (E := ES) k hu (wop v n) r).

      Definition sar_inh (o : SOp) : sar o := match o with sRd _ => 0 | _ => tt end.

      Lemma wnew_at v hu0 (Γ : list (Slot VE VF)) p (ev : TaggedEvent ES) (Γx : list (Slot VE VF)) (Hx : FutureStore ES)
          (csx : list (RCall ES)) (rest : list (Slot VE VF)) :
        p = length Γ ->
        RunCtx k Γx Hx csx -> WCalls v csx -> Γx = (Γ ++ [wslot v hu0 p ev]) ++ rest ->
        SlotsOK v hu0 Γ ->
        EvUpdate IS (wguar p) k (untag ev) (fun s => wstart p s /\ forall d, win v hu0 p d s) (wpost v hu0 p) ->
        NewSlotOK IS RS GS k Pinit Γ (wslot v hu0 p ev).
      Proof. intros ->. apply wnew. Qed.

      Lemma slotsok_snoc v hu0 (Γ : list (Slot VE VF)) p ev :
        SlotsOK v hu0 Γ -> p = length Γ -> SlotsOK v hu0 (Γ ++ [wslot v hu0 p ev]).
      Proof.
        intros Hok -> j sj Hj. destruct (nth_error_snoc_cases _ _ _ _ Hj) as [(_ & Hj') | (-> & ->)];
          [exact (Hok j sj Hj') | reflexivity].
      Qed.

      Lemma wcalls_snoc v n (cs : list (RCall ES)) (hu : nat) :
        length cs = n -> n <= 4 -> WCalls v cs -> WCalls v (cs ++ [@mkRCall ES hu (wop v n) (wdix n)]).
      Proof.
        intros Hl Hn [_ Hw]. split; [rewrite length_app; cbn; lia |].
        intros j c Hj. destruct (nth_error_snoc_cases _ _ _ _ Hj) as [(_ & Hj') | (-> & ->)]; [exact (Hw j c Hj') |].
        rewrite Hl. split; reflexivity.
      Qed.

      (** Calls 1-4 ([n]): one lemma, the event update chosen by [n]. *)
      Lemma wcall v hu0 n cs Γ H :
        1 <= n <= 4 -> RunCtx k Γ H cs -> length cs = n -> WCalls v cs -> SlotsOK v hu0 Γ ->
        RunCallOK IS RS GS k Pinit winv cs Γ H (wop v n) (wdix n) (fun _ => wnxt v n) (wsi v hu0 n cs H) (wsr v hu0 n).
      Proof.
        intros Hn Hc Hl Hw Hok. pose proof (runctx_len k Γ H cs Hc) as HlΓ.
        assert (Hctx : forall hu (r : sar (wop v n)), handle_fresh hu H ->
                  RunCtx k ((Γ ++ [wsi v hu0 n cs H hu]) ++ [wsr v hu0 n hu r]) (Build_FutureEntry hu (@Resolved ES (wop v n) r) :: H)
                    (cs ++ [@mkRCall ES hu (wop v n) (wdix n)])).
        { intros hu r Hf. apply (runctx_snoc k Γ H cs _ _ hu (wop v n) (wdix n) r _ Hc Hf); [reflexivity | reflexivity |].
          apply resolve_here. }
        assert (Hok' : forall hu, SlotsOK v hu0 (Γ ++ [wsi v hu0 n cs H hu])) by (intros hu; apply slotsok_snoc; [exact Hok | lia]).
        split; [| split; [| split; [| split]]].
        - intros hu. reflexivity.
        - intros hu Hf. unfold wsi.
          apply (wnew_at v hu0 Γ (2 * n) _ _ _ _ [wsr v hu0 n hu (sar_inh (wop v n))] ltac:(lia) (Hctx hu _ Hf)
                   (wcalls_snoc v n cs hu Hl ltac:(lia) Hw) eq_refl Hok).
          destruct n as [| [| [| [| [| n]]]]]; try lia.
          + apply (upd2 v hu). intros s Hs. exact (proj2 Hs 1).
          + apply (upd_data v hu (Sx i) vx false false true false); [intros s Hs; exact (proj2 Hs 2) |].
            left. auto.
          + apply (upd_data v hu (Sy i) vy true false true true); [intros s Hs; exact (proj2 Hs 4) |].
            right. auto.
          + apply (upd4 v hu). intros s Hs. exact (proj2 Hs 6).
        - intros hu r. reflexivity.
        - intros hu r Hf. unfold wsr.
          apply (wnew_at v hu0 (Γ ++ [wsi v hu0 n cs H hu]) (S (2 * n)) _ _ _ _ [] ltac:(rewrite length_app; cbn; lia)
                   (Hctx hu r Hf) (wcalls_snoc v n cs hu Hl ltac:(lia) Hw) ltac:(rewrite app_nil_r; reflexivity) (Hok' hu)).
          destruct n as [| [| [| [| [| n]]]]]; try lia;
            apply upd_res; [intros; exact Logic.I .. | intros σ p γ σ' Hs; exact (proj2 Hs 8)].
        - intros hu r H' _ _ _. apply winv_next; [exact Hn |].
          split; [rewrite length_app, Hl; cbn; lia |]. split; [exact (wcalls_snoc v n cs hu Hl ltac:(lia) Hw) |].
          exists hu0. apply slotsok_snoc; [exact (Hok' hu) | rewrite length_app; cbn; lia].
      Qed.

      (** Call 0, [rd Sq_i]: the value [r] it returns becomes the [v] of the
          machine state, and its handle the [hu0] of the slots. *)
      Definition wsi0 (H : FutureStore ES) (cs : list (RCall ES)) (hu : nat) : Slot VE VF :=
        wslot 0 hu 0 (invD_tev (E := ES) k H (dep_of (map rc_h cs) []) hu (sRd (Sq i))).

      Definition wsr0 (hu : nat) (r : sar (sRd (Sq i))) : Slot VE VF :=
        wslot r hu 1 (res_tev (E := ES) k hu (sRd (Sq i)) r).

      Lemma wcall0 cs Γ H :
        RunCtx k Γ H cs -> cs = [] -> Γ = [] ->
        RunCallOK IS RS GS k Pinit winv cs Γ H (sRd (Sq i)) [] (fun r => W1 r) (wsi0 H cs) wsr0.
      Proof.
        intros Hc -> ->.
        assert (Hctx : forall hu (r : sar (sRd (Sq i))), handle_fresh hu H ->
                  RunCtx k (([] ++ [wsi0 H [] hu]) ++ [wsr0 hu r]) (Build_FutureEntry hu (@Resolved ES (sRd (Sq i)) r) :: H)
                    ([] ++ [@mkRCall ES hu (sRd (Sq i)) []])).
        { intros hu r Hf. apply (runctx_snoc k [] H [] _ _ hu (sRd (Sq i)) [] r _ Hc Hf); [reflexivity | reflexivity |].
          apply resolve_here. }
        assert (Hw : forall r hu, WCalls r ([] ++ [@mkRCall ES hu (sRd (Sq i)) []]))
          by (intros r hu; apply (wcalls_snoc r 0 [] hu); [reflexivity | lia | split; [cbn; lia | intros j c Hj; destruct j; discriminate Hj]]).
        assert (Hok : forall r hu, SlotsOK r hu [wsi0 H [] hu]).
        { intros r hu j sj Hj. destruct j as [| j]; [| destruct j; discriminate Hj]. injection Hj as <-. reflexivity. }
        split; [| split; [| split; [| split]]].
        - intros hu. reflexivity.
        - intros hu Hf. unfold wsi0.
          apply (wnew_at 0 hu [] 0 _ _ _ _ [wsr0 hu 0] eq_refl (Hctx hu 0 Hf) (Hw 0 hu) eq_refl
                   (fun j sj Hj => ltac:(destruct j; discriminate Hj))).
          apply (upd0 hu). intros s Hs. exact (proj1 Hs).
        - intros hu r. reflexivity.
        - intros hu r Hf. unfold wsr0.
          apply (wnew_at r hu [wsi0 H [] hu] 1 _ _ _ _ [] eq_refl (Hctx hu r Hf) (Hw r hu) eq_refl (Hok r hu)).
          apply (upd1 hu r). intros s Hs. exact (proj2 Hs 0).
        - intros hu r H' _ _ _. cbn [winv]. split; [reflexivity |]. split; [exact (Hw r hu) |].
          exists hu. apply slotsok_snoc; [exact (Hok r hu) | reflexivity].
      Qed.

      (** The return: the response of the last write of [Sq_i] carries
          [KLin], hence [Qsl]; the footprint is the five invocations. *)
      Lemma wclose v hu0 cs Γ H :
        RunCtx k Γ H cs -> length cs = 5 -> WCalls v cs -> SlotsOK v hu0 Γ ->
        Close IS RS GS k Pinit (fun r => Qsl si k wop0 r) tt Γ H /\ Osl tw wt wop0 h (own_invs Γ).
      Proof.
        intros Hc Hl Hw Hok. pose proof (runctx_len k Γ H cs Hc) as HlΓ.
        destruct (runctx_store k Γ H cs Hc) as (_ & Hall & Hnd).
        split.
        - apply (close_done IS RS GS k Pinit (fun r => Qsl si k wop0 r) tt Γ H
                   (fun d => if Nat.eqb d 9 then KLin else fun _ => True) (fun _ => True) Hall).
          constructor.
          + intros d sd Hd s _ Hp. rewrite (Hok d sd Hd) in Hp. cbn [wslot sl_post] in Hp.
            destruct (Nat.eqb_spec d 9) as [-> | _]; [exact Hp | exact Logic.I].
          + intros s _ _. exact Logic.I.
          + intros d g sg Hd Hg Hnb. destruct (Nat.eqb_spec d 9) as [-> | _]; [| apply Stable_true].
            rewrite (Hok g sg Hg). cbn [wslot sl_guar]. destruct (wguar_cases g) as [-> | [Hg28 ->]]; [exact klin_stable_f |].
            exfalso. apply Hnb. destruct (wbefore Γ H cs v 9 Hc Hw ltac:(lia)) as (_ & B2 & _ & B9).
            destruct Hg28 as [-> | ->]; [exact (proj2 (B2 ltac:(lia))) | exact (B9 eq_refl)].
          + intros g sg _. apply Stable_true.
          + intros d. destruct (Nat.eqb d 9); [exact klin_stable_r | apply Stable_true].
          + apply Stable_true.
          + intros s _ _ Hfin.
            destruct (nth_error cs 4) as [c4 |] eqn:E4; [| apply nth_error_None in E4; lia].
            destruct (runctx_res_at k Γ H cs 4 c4 Hc E4) as (sr & r & Hsr & Hev).
            pose proof (Hfin 9 sr Hsr ltac:(unfold is_response; rewrite Hev; exact Logic.I)) as Hk. cbn in Hk.
            destruct Hk as (A & Pf & P & Hp & Hli & Hr). exists A, Pf, P. split; [exact Hp |]. right. auto.
        - rewrite (own_invs_run k Γ H cs Hc). destruct Hw as [_ Hw].
          destruct cs as [| c0 [| c1 [| c2 [| c3 [| c4 [| c5 cs]]]]]]; cbn in Hl; try lia.
          cbn [map] in Hnd |- *.
          rewrite (proj1 (Hw 0 c0 eq_refl)), (proj1 (Hw 1 c1 eq_refl)), (proj1 (Hw 2 c2 eq_refl)), (proj1 (Hw 3 c3 eq_refl)),
            (proj1 (Hw 4 c4 eq_refl)).
          split; [reflexivity |].
          exists v, (rc_h c0), (rc_h c1), (rc_h c2), (rc_h c3), (rc_h c4). split; [exact Hnd | reflexivity].
      Qed.

      (** Every machine step satisfies [RunStepOK]. *)
      Lemma wstep_ok st cs Γ H :
        RunCtx k Γ H cs -> winv st cs Γ H ->
        RunStepOK IS RS GS k Pinit winv
          (fun a Γ' H' => Close IS RS GS k Pinit (fun r => Qsl si k wop0 r) a Γ' H' /\ Osl tw wt wop0 h (own_invs Γ'))
          cs Γ H (wnext i vx vy st).
      Proof.
        intros Hc Hi. destruct st as [| v | v | v | v |]; cbn [winv] in Hi; cbn [wnext RunStepOK].
        - destruct Hi as [-> ->]. exists (wsi0 H []), wsr0. exact (wcall0 [] [] H Hc eq_refl eq_refl).
        - destruct Hi as (Hl & Hw & hu0 & Hok). exists (wsi v hu0 1 cs H), (wsr v hu0 1). exact (wcall v hu0 1 cs Γ H ltac:(lia) Hc Hl Hw Hok).
        - destruct Hi as (Hl & Hw & hu0 & Hok). exists (wsi v hu0 2 cs H), (wsr v hu0 2). exact (wcall v hu0 2 cs Γ H ltac:(lia) Hc Hl Hw Hok).
        - destruct Hi as (Hl & Hw & hu0 & Hok). exists (wsi v hu0 3 cs H), (wsr v hu0 3). exact (wcall v hu0 3 cs Γ H ltac:(lia) Hc Hl Hw Hok).
        - destruct Hi as (Hl & Hw & hu0 & Hok). exists (wsi v hu0 4 cs H), (wsr v hu0 4). exact (wcall v hu0 4 cs Γ H ltac:(lia) Hc Hl Hw Hok).
        - destruct Hi as (v & Hl & Hw & hu0 & Hok). exact (wclose v hu0 cs Γ H Hc Hl Hw Hok).
      Qed.
    End Call.

    (** ** Part 7. The derivation, and its lift to [EIhlv] *)

    (** The write of [fW i vx vy] by its writer [tw i]: a syntactic
        derivation through [sllra_write_run_provable] (hence
        [run_method_provable], [rp_run], [RProvable_coind]), over
        [VE := EIhl δS], with the frozen [Isl], [Rsl], [Gsl], [Osl] and the
        postcondition [Qsl].  Premise: [Hsi] ([slx ⊆ si]). *)
    Theorem write_provable :
      MethodProvable IS RS GS (M2w si tw) (tw i) (fW i vx vy) (fun h => Osl tw (tw i) (fW i vx vy) h)
        (fun h r => Qsl si (tw i, h) (fW i vx vy) r).
    Proof.
      apply (sllra_write_run_provable si tw i vx vy winv).
      - intros h. cbn. split; reflexivity.
      - intros h st cs Γ H Hc Hi. exact (wstep_ok h st cs Γ H Hc Hi).
    Qed.

    (** The same derivation over the history presentation
        [EIhlv δS = Log (EIhl δS)] ([RelaxedHoareLog.methodprovable_lift]
        with [J := LogOK δS]): invariant [liftIV δS δF Isl], rely and
        guarantee [liftGLk Rsl], [liftGLk Gsl], postcondition
        [liftA Qsl]; footprint unchanged.  These are the invariant, rely
        and guarantee of the [Hprov] premise of
        [RelaxedHoareLog.rlhl2_eihlv_of_provable] for [I := Isl],
        [R := Rsl], [G := Gsl] ([write_fits_eihlv]).  Premise: [Hsi]. *)
    Theorem write_provable_v :
      MethodProvable (RelaxedHoareLog.liftIV (E := ES) (F := FS) δS δF IS) (RelaxedHoareLog.liftGLk RS) (RelaxedHoareLog.liftGLk GS)
        (M2w si tw) (tw i) (fW i vx vy) (fun h => Osl tw (tw i) (fW i vx vy) h)
        (fun h r => RelaxedHoareLog.liftA (Qsl si (tw i, h) (fW i vx vy) r)).
    Proof.
      exact (RelaxedHoareLog.methodprovable_lift (RelaxedHoareLog.LogOK (E := ES) δS) (RelaxedHoareLog.logok_mono (E := ES) δS)
               IS RS GS (M2w si tw) (tw i) (fW i vx vy) _ _ write_provable).
    Qed.

    (** A write by a thread other than [tw i] ([div]), lifted.  No
        hypothesis on [si]. *)
    Theorem write_other_provable_v t :
      t <> tw i ->
      MethodProvable (RelaxedHoareLog.liftIV (E := ES) (F := FS) δS δF IS) (RelaxedHoareLog.liftGLk RS) (RelaxedHoareLog.liftGLk GS)
        (M2w si tw) t (fW i vx vy) (fun h => Osl tw t (fW i vx vy) h)
        (fun h r => RelaxedHoareLog.liftA (Qsl si (t, h) (fW i vx vy) r)).
    Proof.
      intros Hne.
      exact (RelaxedHoareLog.methodprovable_lift (RelaxedHoareLog.LogOK (E := ES) δS) (RelaxedHoareLog.logok_mono (E := ES) δS)
               IS RS GS (M2w si tw) t (fW i vx vy) _ _ (sllra_write_other_provable si tw t i vx vy Hne)).
    Qed.

    (** Every write, on every thread, in the [∃ Ω Q] shape of the [Hprov]
        premise of [RelaxedHoareLog.rlhl2_eihlv_of_provable].  Premise:
        [Hsi]. *)
    Theorem write_fits_eihlv t :
      exists Ω Q, MethodProvable (RelaxedHoareLog.liftIV (E := ES) (F := FS) δS δF IS) (RelaxedHoareLog.liftGLk RS)
                    (RelaxedHoareLog.liftGLk GS) (M2w si tw) t (fW i vx vy) Ω Q.
    Proof.
      destruct (Pos.eq_dec t (tw i)) as [-> | Hne].
      - exact (ex_intro _ _ (ex_intro _ _ write_provable_v)).
      - exact (ex_intro _ _ (ex_intro _ _ (write_other_provable_v t Hne))).
    Qed.
  End Write.

  (** The combination step for the Read port: given lifted derivations of
      the reads on every thread (the premise), the write derivations of
      this file and the side fields of [RelaxedHoareSLLRAInv] (over
      [EIhl δS]) instantiate [RelaxedHoareLog.rlhl2_eihlv_of_provable] for
      the guarded module [M2w si tw], for every [si ⊇ slx].  The premise
      is discharged by [RelaxedHoareSLLRARead.rlhl2_v_of_reads_inst]. *)
  Theorem rlhl2_v_of_reads si tw (Hsi : forall o o', slx o o' -> si o o') :
    (forall t i, exists Ω Q,
        MethodProvable (RelaxedHoareLog.liftIV (E := E_L) (F := F2 si) δS δF (Isl si tw)) (RelaxedHoareLog.liftGLk (Rsl si))
          (RelaxedHoareLog.liftGLk (Gsl si)) (M2w si tw) t (fR i) Ω Q) ->
    RLHL2Hyps (RelaxedHoareLog.liftIV (E := E_L) (F := F2 si) δS δF (Isl si tw)) (RelaxedHoareLog.liftGLk (Rsl si))
      (RelaxedHoareLog.liftGLk (Gsl si)) (M2w si tw) ((((regs0, []), []), [])) (A0, []).
  Proof.
    intros Hrd.
    apply (RelaxedHoareLog.rlhl2_eihlv_of_provable (E := E_L) (F := F2 si) δS δF A0 (Isl si tw) (Rsl si) (Gsl si)
             (M2w si tw) regs0).
    - intros t [i vx vy | i]; [exact (write_fits_eihlv si tw Hsi i vx vy t) | exact (Hrd t i)].
    - intros k k' s s' Hne HG. exact (gsl_rsl si k k' s s' Hne HG).
    - exact (invoke_rely si tw).
    - exact (return_rely si tw).
    - exact (isl_ok si tw).
    - exact (isl_init si tw).
  Qed.
End RelaxedHoareSLLRAWrite.
