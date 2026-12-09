(** * Instances of the error-aware criterion and of the error-aware RLHL

    This file instantiates the error-aware definitions
    ([RelaxedHoareErrSpec], [RelaxedGSimErr], [RelaxedGSimSetErr],
    [RelaxedHoareErr]).  The lower lock [EIe δlock bad_lock] of
    [RelaxedHoareLockErr] is the effect-at-invocation specification of
    a lock whose misuse is an [Error]: the release of a lock not held by
    the caller, and an acquire that does not carry the caller's id.  A
    release of the free lock is an [Error] of [EIe δlock bad_lock] and
    has no [Step] ([lock_rel_free]).
    Part A proves a correct client by RLHL; the error-free RLHL
    hypotheses hold for the misusing client [Mbad], and the error
    obligation rejects it.  Part B gives the copy-cat over [EIe δ bad]
    an error-aware simulation whose own errors are licensed.  Part C
    instantiates the completeness condition [RsubPE].  Part D gives
    every renaming module over [EIe δE badE] into [EIe δF badF] whose
    underlay errors are errors of the renamed overlay call, and the
    copy-cat over [EIe δ bad] in particular, an RLHL proof whose error
    obligation is discharged by the licence of the specification;
    [RelaxedErrCounter] instantiates it with a two-counter module whose
    decrement at [0] is an [Error], and with a counter module whose
    check below the bound is an [Error] that the specification licenses
    by linearizing the check before an older increment of the same
    thread.  Part E reaches an error by reordering semi-independent
    invocations.  Part F relates [RsubPE] to the error-free condition
    [RelaxedGSimSetComplete.RsubP].  Part G separates the per-call
    error clause from the state-level obligation.

    ** Part A: a correct client

    - [Mgood Go t := acquire; release] (each operation [Future] then
      [Wait]; the acquire carries the caller's id [t]), over
      [EIe δlock bad_lock], into [EI δG] (no error).
    - Invariant [Ig]: the possibility is [PossOk v pool] with a
      well-formed pool whose linearized entries are recorded in the
      pending list of [v] ([PoolOK]), and the ghost of pending underlay
      invocations satisfies [LockOK]: per thread it consists of complete
      acquire/release blocks, possibly preceded by one release, and a
      thread whose oldest pending invocation is a release holds the lock.
      Under [LockOK] no ghost invocation that no older ghost invocation
      blocks is an [Error] of [EIe δlock bad_lock] ([lock_noerr]); the
      invariant is preserved by every underlay step ([lock_emit]) and
      every overlay invocation ([lock_invoke]).
    - Rely and guarantee [Rg], [Gg]: the pool entries of the other calls
      are kept ([RelaxedHoareChecks.keeps]).  A call linearizes at its
      return by helping every pending call ([linretG]).
    - [mgood_rlhl2]: [RLHL2Hyps Ig Rg Gg Mgood (None, []) (tt, [])]; the
      hypotheses cover every number of threads and calls.
      [mgood_errobl]: [RLHLErrObl Ig].  [mgood_rlhl2e]: [RLHL2HypsE Ig Rg
      Gg Mgood (None, []) (tt, [])], by [errobl_rlhl2e].
    - [mgood_complin_err]: [RCompLinErr Mgood (EIe δlock bad_lock)
      (None, []) (EI δG) (tt, [])], by [rlhlE_complinerr].  Since
      [EI δG] has no [Error], its content is that [Mgood] never misuses
      the lock: [mgood_no_merr], [Mgood] has no error trace.
      [mgood_mbad]: against the same underlay and the same overlay
      specification, the criterion accepts [Mgood] and rejects [Mbad]
      ([mbad_rejected]; [mbad_rejected_any]: every overlay presentation
      without [Error] rejects [Mbad]).  [mgood_rel_lin]: every complete
      trace of [Mgood] over [EIe δlock bad_lock] is relaxed-linearizable
      to [seq_legal δG tt].
    - [mgood_trace]: a complete call of [Mgood] (acquire and release,
      both answered by [EIe δlock bad_lock]) is in [MTraces].
      [mgood_gsimseterr]: the error-aware set simulation of [Mgood] into
      [EI δG] ([gsimseterr_iff_complin_err_ei]).
    - [Mbad] in the logic.  [any_rlhl2]: for every underlay and every
      module into [G1], [RLHL2Hyps] holds with an invariant on the pool
      ([Iany]).  [mbad_rlhl2]: an [RLHL2Hyps] proof of [Mbad] exists;
      [mbad_complin]: [RCompLin] accepts [Mbad] and [RCompLinErr] rejects
      it; [mbad_not_errobl]: the invariant of every [RLHL2Hyps] proof of
      [Mbad] violates [RLHLErrObl]; [mbad_not_rlhl2e]: no [RLHL2HypsE]
      proof of [Mbad] exists.

    ** Part B: the copy-cat over [EIe δ bad], by simulation

    - Section [CCErr], for every [δ] and every [bad] satisfying [Hbad]:
      [bad (s, P) t o -> bad (s, P') t o] for all pending lists [P],
      [P'] (the precondition reads the state [s], the thread and the
      operation).
    - [SCCe]: the identity simulation [RelaxedHoareCompLinSpec.SCC] of
      the copy-cat over [EI δ], read over [EIe δ bad] through [cfg_ie]
      and [pconv].
    - [scce_gsimerr]: [GSimRelErr (EIe δ bad) (EIe δ bad) idF SCCe].  At
      a configuration without module error each clause of
      [RelaxedHoareCompLinSpec.cc_gsim] transfers; at a module error
      ([scce_error]) the possibility reaches [PossError] by the abstract
      invocation of the erring call ([psa_inv_error]).
    - [ccsime_eie], [rsubpe_eie], [gsimseterr_iff_complin_err_eie]:
      [CCSimE] and [RsubPE] for [EIe δ bad] from [(s0, [])], and the
      resulting equivalence between the error-aware set simulation and
      [RCompLinErr] into [EIe δ bad].
    - The lower lock: [bad_lock_pending] discharges [Hbad].
      [lock_rel_free]: from the free lock, the invocation of [LRel] is
      an [Error] of [EIe δlock bad_lock] and has no [Step].
      [cc_lock_merr]: the copy-cat [idF] over [EIe δlock bad_lock] has
      the nonempty error trace [[inv (t0, 0) LRel]]: one overlay release
      from the free lock reaches [cc1], where the underlay release is on
      the frontier and is an [Error] ([cc1_err]).
      [cc_lock_complin_err]: [RCompLinErr idF (EIe δlock bad_lock) (None,
      []) (EIe δlock bad_lock) (None, [])], by [gsim_err_complin];
      [cc_lock_licensed]: the error trace of [cc_lock_merr] is licensed
      by the specification.  [cc_lock_err_branch]: for every [S] with
      [GSimRelErr VL VL idF S] relating the initial pair, [S] relates
      [cc1] to some [PossOk] possibility [p1] with [poss_steps p1
      PossError], through the error disjunct of [gsim_err_step];
      [cc_lock_err_branch_scce]: the instance [S := SCCe δlock
      bad_lock].

    ** Part C: the completeness condition

    - [rsubpe_lock]: [RsubPE (EIe δlock bad_lock) (None, [])].
    - [gsimseterr_iff_complin_err_lock]: for every underlay [VE], every
      module [M] into [E_lock] and every [σ0], the error-aware set
      simulation from the initial pair exists iff [RCompLinErr M VE σ0
      (EIe δlock bad_lock) (None, [])].

    ** Part D: renaming modules and the copy-cat over [EIe δ bad], by
       RLHL

    - [rlhl2_transport]: an [RLHL2Hyps] proof over
      [RelaxedHoareCompLinSpec.EIhl δE] into [EI δF] is an [RLHL2Hyps]
      proof over [HL (EIe δE badE)] into [EIe δF badF] (same states and
      steps; the possibilities are renamed by [pfwd] and [pbwd]).
    - Section [RenameErr], for a renaming [π] of states and [ρ] of
      operations with [Hsi] ([~ ~ semi_independent E (ρ o1) (ρ o2) ->
      semi_independent F o1 o2]) and [Hbad] ([badE (s, P) t (ρ o) ->
      badF (π s, P') t o]: the module misuses the underlay only on a
      call that misuses the overlay).  [IrenE], [RrenE], [GrenE]: the
      assertions of [RelaxedHoareInherit.ren_rlhl2] with [lz := fun _ =>
      true], transported.  [ren_errobl_at]: under [IrenE], an unblocked
      ghost invocation [e] that is an [Error] of the underlay gives
      [poss_step_at VFe (se_owner e) p PossError]: [e] is the pending
      invocation of an [ls_inv] entry of the pool whose abstract
      invocation is enabled ([RelaxedHoareInherit.emit_ready_SI]), its
      call is an [Error] of the overlay by [Hbad], and the possibility
      takes [psa_inv_error] for the call [se_owner e].  [ren_errobl]:
      [RLHLErrObl IrenE], from [ren_errobl_at].  With [Hδ] (each
      underlay step of [ρ o] is an overlay step of [o] through [back o]
      and [π]), [Hinj] (as [RelaxedHoareInherit.ren_rlhl2]) and [HM]
      ([M o t] calls [ρ o], waits and returns [back o] of the
      response): [ren_rlhl2_hl], [ren_rlhl2e]: [RLHL2Hyps] and
      [RLHL2HypsE] for [M] over [HL (EIe δE badE)] into [EIe δF badF]
      from [((s0, []), [])] and [(π s0, [])].  [ren_complin_err]:
      [RCompLinErr M (EIe δE badE) (s0, []) (EIe δF badF) (π s0, [])].
      [ren_rsim_gsimerr]: [RSim IrenE RrenE GrenE] is a [GSimRelErr]
      relating the initial pair.
      [ren_rel_lin_err]: every complete trace of [M] that the
      specification does not license is relaxed-linearizable to
      [seq_legal δF (π s0)].
    - Section [CopyCatRLHL], for every [δ] and every [bad] satisfying
      [Hbad], with [Hsi] and [Hinj] for the identity renaming:
      [cc_rlhl2]: the renaming copy-cat [RelaxedHoareInherit.ren_rlhl2]
      with the identity renaming, transported, gives [RLHL2Hyps Icc Rcc
      Gcc idF ((s0, []), []) (s0, [])] over [HL (EIe δ bad)] into
      [EIe δ bad].  [cc_errobl]: [RLHLErrObl Icc], the instance of
      [ren_errobl].  [cc_rlhl2e]: [RLHL2HypsE], by
      [errobl_rlhl2e] and [invonlyerr_hl].  [cc_complin_err_rlhl]:
      [RCompLinErr idF (EIe δ bad) (s0, []) (EIe δ bad) (s0, [])], by
      [rlhlE_complinerr] and [complinE_hlift_under].  [cc_rsim_gsimerr]:
      [RSim Icc Rcc Gcc] is a [GSimRelErr] relating the initial pair
      ([rlhl_gsimerr]).
    - The lower lock: [cc_lock_rlhl2e], [cc_lock_complin_err_rlhl] and
      [cc_lock_licensed_rlhl] (the error trace of [cc_lock_merr] is
      licensed, by RLHL).  [cc_lock_rlhl_err_branch]: [RSim Icc Rcc Gcc]
      relates the erring configuration [cch1] over [HL VL] through the
      error disjunct of [gsim_err_step].

    ** Part E: an error reached by reordering

    - [E_2lock]: two locks [X] and [Y]; operations on different locks
      are semi-independent.  [bad2]: acquire with the caller's id;
      release a lock that the caller holds.
    - [l2_complin_err_rlhl]: [RCompLinErr] of the copy-cat over [EIe δ2
      bad2], by Part D.
    - [l2_merr] and [l2_licensed]: thread [t0] invokes [AcqX t0], then
      [RelY]; the underlay [RelY] of the newer call crosses the pending
      underlay [AcqX t0] of the older call and is an [Error] (lock [Y]
      is free); the error trace is licensed.
    - [l2_rlhl_err_branch]: [RSim Icc Rcc Gcc] of the RLHL proof relates
      the reordered error configuration over [HL V2] to a possibility
      [PossOk v pool] whose pool holds the older call [(t0, 0)] at
      [ls_inv (AcqX t0)] and the newer call [(t0, 1)] at [ls_inv RelY];
      the configuration has a module error, and the newer call takes
      [PossOk v pool] to [PossError] in one step ([poss_step_at V2 (t0,
      1)], by [ren_errobl_at]).

    ** Part F: [RsubPE] and [RsubP]

    - [rsubpe_rsubp]: over a specification without [Error], [RsubPE VF
      v0] iff [RelaxedGSimSetComplete.RsubP VF v0].
    - [keyren_rsubpe]: a specification without [Error] that is
      invariant under renaming of call keys
      ([RelaxedGSimSetComplete.KeyRen]) satisfies [RsubPE].
    - [handle_not_rsubpe]: the handle-dependent specification
      [RelaxedGSimSetComplete.HandleCounterexample.V0] has no [Error]
      and does not satisfy [RsubPE].  [handle_cc_no_gsimseterr]: the
      copy-cat over [V0] meets [RCompLinErr] and has no error-aware set
      simulation relating the initial pair.
      [handle_gsimseterr_incomplete]: the error-aware set simulation is
      not complete for [RCompLinErr] into [V0].

    ** Part G: the per-call error clause and the state-level obligation

    - [E_tk]: [GetT] returns a counter, [RelN n] increments it; the
      invocation of [RelN n] while the counter is below [n] is an
      [Error] of [EIe δtk bad_tk].  [Mtk Go t]: [GetT], then [RelN] of
      its response; the tag of the [RelN] invocation depends on the
      handle of [GetT].
    - [mtk_tr]: every method trace of [Mtk Go t] is [TkTr t].
      [mtk_rlhl2e]: [RLHL2HypsE Itk Rtk Gtk Mtk (0, []) (tt, [])], by
      [rlhl2hypsE_intro]; the invariant [TkInv] bounds the response of
      every pending [GetT] by the counter, and the error clause holds
      because the invocation of [RelN n] reaches the local frontier
      after the response [n] of [GetT].  [mtk_complin_err]: [RCompLinErr Mtk (EIe δtk bad_tk) (0,
      []) (EI δG) (tt, [])].  [mtk_rel_lin]: every complete trace of
      [Mtk] over [EIe δtk bad_tk] is relaxed-linearizable to [seq_legal
      δG tt].
    - [mtk_not_errobl]: for every [I], [R], [G] with [RLHL2Hyps I R G
      Mtk (0, []) (tt, [])], [~ RLHLErrObl I].  The module schedules the
      method trace whose [GetT] returns [1]; after the underlay [GetT]
      (which returns [0]) the ghost holds the invocation of [RelN 1]
      with no older ghost entry, and it is an [Error] at counter [0].
      [mtk_percall_not_statelevel] collects the three results.

    ** Assumptions

    [Print Assumptions]: [mgood_rlhl2e], [mbad_rejected_any],
    [mbad_rejected], [mbad_rlhl2], [lock_rel_free], [cc_lock_merr],
    [cc_lock_err_branch], [rlhl2_transport], [invonlyerr_hl_eie],
    [ren_errobl_at], [ren_errobl], [ren_rlhl2_hl], [ren_rlhl2e],
    [cc_rlhl2], [cc_errobl], [cc_rlhl2e], [l2_merr], [rsubpe_rsubp],
    [handle_not_rsubpe], [mtk_rlhl2e] and [mtk_not_errobl] are closed
    under the global context.  [mgood_complin_err], [mgood_no_merr],
    [mgood_mbad], [mbad_complin], [mbad_not_errobl],
    [mbad_not_rlhl2e], [rsubpe_eie],
    [gsimseterr_iff_complin_err_eie], [mgood_gsimseterr],
    [ren_complin_err], [ren_rsim_gsimerr], [cc_complin_err_rlhl],
    [cc_rsim_gsimerr], [cc_lock_complin_err_rlhl],
    [cc_lock_licensed_rlhl], [cc_lock_rlhl_err_branch],
    [l2_complin_err_rlhl], [l2_licensed], [l2_rlhl_err_branch],
    [keyren_rsubpe], [handle_cc_no_gsimseterr],
    [handle_gsimseterr_incomplete], [mtk_complin_err] and
    [mtk_percall_not_statelevel] use [Classical_Prop.classic].
    [mgood_rel_lin], [ren_rel_lin_err] and [mtk_rel_lin] use
    [Classical_Prop.classic] and [Eqdep.Eq_rect_eq.eq_rect_eq].

    ** Correspondence

    The error clause of [RCompLinErr] follows CompLin's ([CompLin.v],
    Def. 4.1, [ImplTracesClosed]), as in [RelaxedHoareErrSpec].  Part A
    holds for every interleaving of every number of threads running
    [Mgood].  Part B holds for every [δ] and every [bad] satisfying
    [Hbad].  Part D holds for every renaming satisfying [Hsi], [Hbad],
    [Hδ], [Hinj] and [HM] (Section [RenameErr]), and for every [δ] and
    every [bad] satisfying [Hbad], [Hsi] and [Hinj] (Section
    [CopyCatRLHL]); [Hsi] follows from the plain inheritance of
    semi-independence under [Classical_Prop.classic]
    ([RelaxedHoareInherit.ren_si_of_plain]).  The lock instances of
    Parts B and D fix the initial state [(None, [])]. *)

Require Import Stdlib.Lists.List.
Require Import Stdlib.PArith.PArith.
Require Import Stdlib.Relations.Relation_Operators.
Require Import Stdlib.Relations.Operators_Properties.
Require Import Stdlib.Logic.Classical_Prop.
Require Import Stdlib.micromega.Lia.

Require Import models.EffectSignatures.
Require Import models.RelaxedSignature.
Require Import models.LinCCAL.
Require Import models.simlin.RelaxedLTS.
Require Import models.simlin.RelaxedLang.
Require Import models.simlin.RelaxedSemantics.
Require Import models.simlin.RelaxedPossibility.
Require Import models.simlin.RelaxedModuleSemantics.
Require Import models.simlin.RelaxedTraceLin.
Require Import models.view.PrefixView.
Require Import models.simlin.RelaxedGSim.
Require Import models.simlin.RelaxedHoareBase.
Require Import models.simlin.RelaxedHoareDag.
Require Import models.simlin.RelaxedHoareSpec.
Require Import models.simlin.RelaxedHoareCompLin.
Require Import models.simlin.RelaxedHoareCompLinSpec.
Require Import models.simlin.RelaxedHoareGSim.
Require Import models.simlin.RelaxedHoareInherit.
Require Import models.simlin.RelaxedGSimSet.
Require Import models.simlin.RelaxedHoareErrSpec.
Require Import models.simlin.RelaxedGSimErr.
Require Import models.simlin.RelaxedGSimSetErr.
Require Import models.simlin.RelaxedHoareErr.
Require Import models.simlin.RelaxedGSimSetComplete.
Require Import examples.Relaxed.RelaxedHoareChecks.
Require Import examples.Relaxed.RelaxedHoareLockErr.

Import ListNotations.

Module RelaxedErrInstances.
  Import LinCCALBase.
  Import RelaxedSig.
  Import RelaxedLTSSpec.
  Import RelaxedLang.
  Import RelaxedSemantics.
  Import RelaxedPossibility.
  Import RelaxedModuleSemantics.
  Import RelaxedTraceLin.
  Import RelaxedGSim.
  Import RelaxedHoareBase.
  Import RelaxedHoareCompLin.
  Import RelaxedGSimSet.
  Import RelaxedHoareErrSpec.
  Import RelaxedGSimErr.
  Import RelaxedGSimSetErr.
  Import RelaxedHoareErr.
  Import RelaxedHoareLockErr.

  (** ** Part A: a correct lock client over the erroring lock *)

  (** acquire; release *)
  Definition Mgood : RelaxedModuleImpl E_lock G1 :=
    fun op t =>
      match op return Prog E_lock (@Sig.ar GSig op) with
      | Go =>
          Future (E := E_lock) (LAcq t) (fun f1 => Wait f1 (fun _ =>
          Future (E := E_lock) LRel (fun f2 => Wait f2 (fun _ => Ret tt))))
      end.

  (** *** The invocations of a method trace of [Mgood] *)

  Definition stage2 (p : Prog E_lock unit) : Prop :=
    match p with
    | Future o k => o = LRel /\ forall h, RelaxedHoareChecks.NoFut (k (MkFutureRef o h))
    | _ => False
    end.

  Definition stage1 (p : Prog E_lock unit) : Prop :=
    match p with
    | Wait f k => forall x, stage2 (k x)
    | _ => False
    end.

  Definition stage0 (t : tid) (p : Prog E_lock unit) : Prop :=
    match p with
    | Future o k => o = LAcq t /\ forall h, stage1 (k (MkFutureRef o h))
    | _ => False
    end.

  Lemma resp_inv_events (tr : list (TaggedEvent E_lock)) :
    Forall (fun m => RelaxedHoareDag.is_response (untag m)) tr -> inv_events (map untag tr) = [].
  Proof.
    induction 1 as [| m tr Hm _ IH]; [reflexivity |]. cbn.
    unfold RelaxedHoareDag.is_response in Hm. destruct (te_ev E_lock (untag m)); [destruct Hm | exact IH].
  Qed.

  Lemma stage2_trace t c tr c' :
    program_execution_tagged t c tr c' -> stage2 (pc_prog c) -> RelaxedHoareChecks.is_ret (pc_prog c') ->
    exists h1, inv_events (map untag tr) = [Build_ThreadEvent t (@InvEv E_lock h1 LRel)].
  Proof.
    induction 1 as [c | c1 c2 c3 tr Hstep Hexec IH | c1 c2 c3 m tr Hstep Hexec IH]; intros Hv Hr.
    - exfalso. destruct c as [p H]. cbn [pc_prog] in Hv, Hr. destruct p; cbn in Hv, Hr; tauto.
    - exfalso. remember (@TSilent E_lock) as a eqn:Ha.
      destruct Hstep as [op k h H Hfresh | op deps k h H Hfresh | op h ret k H Hres
                        | op h ret k H H' Hres | op h ret p H H' Hres | p H];
        cbn [pc_prog] in Hv; try discriminate Ha; destruct Hv.
    - remember (TEmit m) as a eqn:Ha.
      destruct Hstep as [op k h H Hfresh | op deps k h H Hfresh | op h ret k H Hres
                        | op h ret k H H' Hres | op h ret p H H' Hres | p H];
        cbn [pc_prog] in Hv; try discriminate Ha; try (destruct Hv; fail).
      + destruct Hv as [-> Hn]. injection Ha as <-. exists h. cbn. f_equal.
        apply resp_inv_events. exact (RelaxedHoareChecks.nofut_exec t _ _ _ Hexec (Hn h)).
      + injection Ha as <-. destruct (IH Hv Hr) as (h1 & Hh1). exists h1. cbn. exact Hh1.
  Qed.

  Lemma stage1_trace t c tr c' :
    program_execution_tagged t c tr c' -> stage1 (pc_prog c) -> RelaxedHoareChecks.is_ret (pc_prog c') ->
    exists h1, inv_events (map untag tr) = [Build_ThreadEvent t (@InvEv E_lock h1 LRel)].
  Proof.
    induction 1 as [c | c1 c2 c3 tr Hstep Hexec IH | c1 c2 c3 m tr Hstep Hexec IH]; intros Hv Hr.
    - exfalso. destruct c as [p H]. cbn [pc_prog] in Hv, Hr. destruct p; cbn in Hv, Hr; tauto.
    - remember (@TSilent E_lock) as a eqn:Ha.
      destruct Hstep as [op k h H Hfresh | op deps k h H Hfresh | op h ret k H Hres
                        | op h ret k H H' Hres | op h ret p H H' Hres | p H];
        cbn [pc_prog] in Hv; try discriminate Ha; try (destruct Hv; fail).
      exact (stage2_trace t _ _ _ Hexec (Hv ret) Hr).
    - remember (TEmit m) as a eqn:Ha.
      destruct Hstep as [op k h H Hfresh | op deps k h H Hfresh | op h ret k H Hres
                        | op h ret k H H' Hres | op h ret p H H' Hres | p H];
        cbn [pc_prog] in Hv; try discriminate Ha; try (destruct Hv; fail).
      + injection Ha as <-. destruct (stage2_trace t _ _ _ Hexec (Hv ret) Hr) as (h1 & Hh1).
        exists h1. cbn. exact Hh1.
      + injection Ha as <-. destruct (IH Hv Hr) as (h1 & Hh1). exists h1. cbn. exact Hh1.
  Qed.

  Lemma stage0_trace t c tr c' :
    program_execution_tagged t c tr c' -> stage0 t (pc_prog c) -> RelaxedHoareChecks.is_ret (pc_prog c') ->
    exists h0 h1, inv_events (map untag tr) =
      [Build_ThreadEvent t (@InvEv E_lock h0 (LAcq t)); Build_ThreadEvent t (@InvEv E_lock h1 LRel)].
  Proof.
    induction 1 as [c | c1 c2 c3 tr Hstep Hexec IH | c1 c2 c3 m tr Hstep Hexec IH]; intros Hv Hr.
    - exfalso. destruct c as [p H]. cbn [pc_prog] in Hv, Hr. destruct p; cbn in Hv, Hr; tauto.
    - exfalso. remember (@TSilent E_lock) as a eqn:Ha.
      destruct Hstep as [op k h H Hfresh | op deps k h H Hfresh | op h ret k H Hres
                        | op h ret k H H' Hres | op h ret p H H' Hres | p H];
        cbn [pc_prog] in Hv; try discriminate Ha; destruct Hv.
    - remember (TEmit m) as a eqn:Ha.
      destruct Hstep as [op k h H Hfresh | op deps k h H Hfresh | op h ret k H Hres
                        | op h ret k H H' Hres | op h ret p H H' Hres | p H];
        cbn [pc_prog] in Hv; try discriminate Ha; try (destruct Hv; fail).
      + destruct Hv as [-> Hn]. injection Ha as <-.
        destruct (stage1_trace t _ _ _ Hexec (Hn h) Hr) as (h1 & Hh1).
        exists h, h1. cbn. rewrite Hh1. reflexivity.
      + injection Ha as <-. destruct (IH Hv Hr) as (h0 & h1 & Hh). exists h0, h1. cbn. exact Hh.
  Qed.

  (** Every method trace of [Mgood Go t] invokes an acquire with the
      caller's id and then a release. *)
  Lemma mgood_invs t tr r :
    program_produces_tagged t (Mgood Go t) tr r ->
    exists h0 h1, inv_events (map untag tr) =
      [Build_ThreadEvent t (@InvEv E_lock h0 (LAcq t)); Build_ThreadEvent t (@InvEv E_lock h1 LRel)].
  Proof.
    intros (c' & Hexec & Hterm). apply (stage0_trace t _ tr c' Hexec).
    - cbn. split; [reflexivity |]. intros h x. split; [reflexivity |]. intros h' x'. exact Logic.I.
    - destruct Hterm. exact Logic.I.
  Qed.

  (** *** The invariant *)

  Abbreviation VL := (EIe δlock bad_lock).
  Abbreviation VG := (RelaxedHoareSpec.EI δG).
  Abbreviation SEv := (ScheduledEvent E_lock G1).

  Definition sacq (k : CallKey G1) (t : tid) (h : nat) : SEv :=
    Build_ScheduledEvent k (Build_ThreadEvent t (@InvEv E_lock h (LAcq t))).
  Definition srel (k : CallKey G1) (t : tid) (h : nat) : SEv :=
    Build_ScheduledEvent k (Build_ThreadEvent t (@InvEv E_lock h LRel)).

  (** The pending invocations of thread [t]: complete acquire/release
      blocks, oldest first. *)
  Inductive Blocks (t : tid) : list SEv -> Prop :=
  | bl_nil : Blocks t []
  | bl_cons k k' h0 h1 l : Blocks t l -> Blocks t (sacq k t h0 :: srel k' t h1 :: l).

  (** Blocks, possibly preceded by the release of a call whose acquire
      has been emitted. *)
  Definition Shape (t : tid) (l : list SEv) : Prop :=
    Blocks t l \/ exists k h l', l = srel k t h :: l' /\ Blocks t l'.

  (** Every thread has the shape above, and a thread whose oldest
      pending invocation is a release holds the lock. *)
  Definition LockOK (σ : State VL) (γ : Ghost E_lock G1) : Prop :=
    (forall t, Shape t (gthread t γ)) /\
    (forall t k h l, gthread t γ = srel k t h :: l -> fst σ = Some t).

  Definition sev_op (x : SEv) : LOp := event_op (te_ev E_lock (se_event x)).

  Lemma sacq_srel k t h k' t' h' : sacq k t h <> srel k' t' h'.
  Proof. intros H. apply (f_equal sev_op) in H. discriminate H. Qed.

  Lemma blocks_inv t l :
    Blocks t l -> Forall (fun x => te_tid E_lock (se_event x) = t /\ is_invocation (se_event x)) l.
  Proof.
    induction 1 as [| k k' h0 h1 l _ IH]; [constructor |].
    constructor; [split; [reflexivity | exact Logic.I] |].
    constructor; [split; [reflexivity | exact Logic.I] | exact IH].
  Qed.

  Lemma shape_inv t l :
    Shape t l -> Forall (fun x => te_tid E_lock (se_event x) = t /\ is_invocation (se_event x)) l.
  Proof.
    intros [Hb | (k & h & l' & -> & Hb)]; [exact (blocks_inv t l Hb) |].
    constructor; [split; [reflexivity | exact Logic.I] | exact (blocks_inv t l' Hb)].
  Qed.

  Lemma blocks_cons_inv t x l :
    Blocks t (x :: l) -> exists k k' h0 h1 l', x = sacq k t h0 /\ l = srel k' t h1 :: l' /\ Blocks t l'.
  Proof. intros Hb. inversion Hb; subst. eauto 8. Qed.

  Lemma blocks_app t l k k' h0 h1 :
    Blocks t l -> Blocks t (l ++ [sacq k t h0; srel k' t h1]).
  Proof.
    induction 1 as [| k1 k1' h2 h3 l _ IH]; cbn; [repeat constructor |].
    constructor. exact IH.
  Qed.

  Lemma filter_none {A : Type} (f : A -> bool) (l : list A) :
    (forall x, In x l -> f x = false) -> filter f l = [].
  Proof.
    induction l as [| x l IH]; intros Hf; [reflexivity |]. cbn.
    rewrite (Hf x (or_introl eq_refl)). apply IH. intros y Hy. exact (Hf y (or_intror Hy)).
  Qed.

  Lemma gthread_app t (g1 g2 : Ghost E_lock G1) : gthread t (g1 ++ g2) = gthread t g1 ++ gthread t g2.
  Proof. unfold gthread. apply filter_app. Qed.

  (** An unblocked pending invocation of [t] is the oldest one of [t]. *)
  Lemma first_of_thread t (g1 : Ghost E_lock G1) (e : SEv) g2 :
    te_tid E_lock (se_event e) = t -> is_invocation (se_event e) ->
    Shape t (gthread t (g1 ++ e :: g2)) ->
    Forall (fun x => ~ inv_blocks (se_event x) (se_event e)) g1 ->
    gthread t g1 = [].
  Proof.
    intros Ht Hie Hsh Hfr. apply filter_none. intros x Hx.
    destruct (Pos.eqb (te_tid E_lock (se_event x)) t) eqn:Hxt; [exfalso | reflexivity].
    assert (Hin : In x (gthread t (g1 ++ e :: g2))).
    { unfold gthread. apply filter_In. split; [apply in_or_app; left; exact Hx | exact Hxt]. }
    destruct (proj1 (Forall_forall _ _) (shape_inv t _ Hsh) x Hin) as [_ Hxi].
    rewrite Forall_forall in Hfr. apply (Hfr x Hx). split.
    - apply Pos.eqb_eq in Hxt. rewrite Hxt, Ht. reflexivity.
    - unfold is_invocation in Hxi, Hie.
      destruct (te_ev E_lock (se_event x)); [| destruct Hxi].
      destruct (te_ev E_lock (se_event e)); [| destruct Hie]. intros [].
  Qed.

  Lemma gthread_head t (g1 : Ghost E_lock G1) (e : SEv) g2 :
    gthread t g1 = [] -> te_tid E_lock (se_event e) = t ->
    gthread t (g1 ++ e :: g2) = e :: gthread t g2.
  Proof.
    intros Hg1 Ht. rewrite gthread_app, Hg1. unfold gthread. cbn. rewrite Ht, Pos.eqb_refl. reflexivity.
  Qed.

  Lemma gthread_skip t (g1 : Ghost E_lock G1) (e : SEv) g2 :
    gthread t g1 = [] -> gthread t (g1 ++ g2) = gthread t g2.
  Proof. intros Hg1. rewrite gthread_app, Hg1. reflexivity. Qed.

  Lemma gthread_other t' (g1 : Ghost E_lock G1) (e : SEv) g2 :
    te_tid E_lock (se_event e) <> t' -> gthread t' (g1 ++ g2) = gthread t' (g1 ++ e :: g2).
  Proof.
    intros Hne. rewrite !gthread_app. unfold gthread at 3. cbn.
    destruct (Pos.eqb (te_tid E_lock (se_event e)) t') eqn:He; [apply Pos.eqb_eq in He; contradiction | reflexivity].
  Qed.

  (** The emission of an event of the module preserves [LockOK]. *)
  Lemma lock_emit k ev σ σ' γ γ' :
    LockOK σ γ -> ghost_emit k ev γ γ' -> Step VL ev σ σ' -> LockOK σ' γ'.
  Proof.
    intros [Hsh Hown] Hge Hst. destruct ev as [t [h o | h o r]]; cbn in Hge, Hst.
    - destruct Hge as (g1 & g2 & -> & -> & Hfr).
      pose proof (first_of_thread t g1 (Build_ScheduledEvent k (Build_ThreadEvent t (@InvEv E_lock h o))) g2 eq_refl Logic.I (Hsh t) Hfr) as Hg1.
      pose proof (gthread_head t g1 (Build_ScheduledEvent k (Build_ThreadEvent t (@InvEv E_lock h o))) g2 Hg1 eq_refl)
        as Hgt.
      pose proof (gthread_skip t g1 (Build_ScheduledEvent k (Build_ThreadEvent t (@InvEv E_lock h o))) g2 Hg1)
        as Hgt'.
      assert (Hoth : forall t', t' <> t -> gthread t' (g1 ++ g2) =
                gthread t' (g1 ++ Build_ScheduledEvent k (Build_ThreadEvent t (@InvEv E_lock h o)) :: g2))
        by (intros t' Hne; apply gthread_other; cbn; intros Heq; exact (Hne (eq_sym Heq))).
      destruct Hst as (r & st' & Hd & ->). cbn [fst].
      pose proof (Hsh t) as Ht. rewrite Hgt in Ht.
      destruct Ht as [Hb | (k0 & h0 & l' & Heq & Hb)].
      + destruct (blocks_cons_inv _ _ _ Hb) as (k1 & k2 & h1 & h2 & l' & He & Hl & Hb').
        apply (f_equal sev_op) in He. cbn in He. subst o.
        cbn in Hd. destruct Hd as [Hn ->].
        split.
        * intros t'. destruct (Pos.eq_dec t' t) as [-> | Hne].
          -- rewrite Hgt', Hl. right. exists k2, h2, l'. split; [reflexivity | exact Hb'].
          -- rewrite (Hoth t' Hne). exact (Hsh t').
        * intros t' k' h' l Hg. cbn [fst]. destruct (Pos.eq_dec t' t) as [-> | Hne]; [reflexivity |].
          rewrite (Hoth t' Hne) in Hg. rewrite (Hown t' k' h' l Hg) in Hn. discriminate Hn.
      + pose proof (Hown t k0 h0 l' (eq_trans Hgt Heq)) as Hσ.
        pose proof (f_equal (@tl SEv) Heq) as Hl. cbn in Hl.
        apply (f_equal (fun l => sev_op (hd (srel k0 t h0) l))) in Heq. cbn in Heq. subst o.
        cbn in Hd. destruct Hd as [_ ->].
        split.
        * intros t'. destruct (Pos.eq_dec t' t) as [-> | Hne].
          -- rewrite Hgt', Hl. left. exact Hb.
          -- rewrite (Hoth t' Hne). exact (Hsh t').
        * intros t' k' h' l Hg. cbn [fst]. destruct (Pos.eq_dec t' t) as [-> | Hne].
          -- rewrite Hgt', Hl in Hg. rewrite Hg in Hb.
             destruct (blocks_cons_inv _ _ _ Hb) as (k1 & k2 & h1 & h2 & l'' & He' & _ & _).
             exfalso. exact (sacq_srel k1 t h1 k' t h' (eq_sym He')).
          -- rewrite (Hoth t' Hne) in Hg. rewrite (Hown t' k' h' l Hg) in Hσ.
             injection Hσ as Htt. contradiction.
    - subst γ'. destruct Hst as (P1 & P2 & _ & ->). split; [exact Hsh | exact Hown].
  Qed.

  (** Under [LockOK], no unblocked pending invocation is an error. *)
  Lemma lock_noerr σ γ g1 (e : SEv) g2 :
    LockOK σ γ -> γ = g1 ++ e :: g2 ->
    Forall (fun x => ~ inv_blocks (se_event x) (se_event e)) g1 ->
    ~ Error VL (se_event e) σ.
  Proof.
    intros [Hsh Hown] -> Hfr Herr. destruct e as [k [t [h o | h o r]]]; cbn in Herr; [| exact Herr].
    pose proof (first_of_thread t g1 (Build_ScheduledEvent k (Build_ThreadEvent t (@InvEv E_lock h o))) g2
                  eq_refl Logic.I (Hsh t) Hfr) as Hg1.
    pose proof (gthread_head t g1 (Build_ScheduledEvent k (Build_ThreadEvent t (@InvEv E_lock h o))) g2 Hg1 eq_refl)
      as Hgt.
    pose proof (Hsh t) as Ht. rewrite Hgt in Ht.
    destruct Ht as [Hb | (k0 & h0 & l' & Heq & _)].
    - destruct (blocks_cons_inv _ _ _ Hb) as (k1 & k2 & h1 & h2 & l' & He & _ & _).
      apply (f_equal sev_op) in He. cbn in He. subst o. cbn in Herr. exact (Herr eq_refl).
    - pose proof (Hown t k0 h0 l' (eq_trans Hgt Heq)) as Hσ.
      apply (f_equal (fun l => sev_op (hd (srel k0 t h0) l))) in Heq. cbn in Heq. subst o. cbn in Herr. exact (Herr Hσ).
  Qed.

  (** Appending the invocations of a new call preserves [LockOK]. *)
  Lemma lock_invoke σ γ k t h0 h1 :
    LockOK σ γ -> LockOK σ (γ ++ [sacq k t h0; srel k t h1]).
  Proof.
    intros [Hsh Hown].
    assert (Hg : forall t', gthread t' (γ ++ [sacq k t h0; srel k t h1]) =
                 gthread t' γ ++ (if Pos.eqb t t' then [sacq k t h0; srel k t h1] else [])).
    { intros t'. rewrite gthread_app. unfold gthread at 2. cbn. destruct (Pos.eqb t t'); reflexivity. }
    split.
    - intros t'. rewrite Hg. destruct (Pos.eqb t t') eqn:Htt.
      + apply Pos.eqb_eq in Htt. subst t'. destruct (Hsh t) as [Hb | (k0 & h & l' & Heq & Hb)].
        * left. apply blocks_app. exact Hb.
        * right. exists k0, h, (l' ++ [sacq k t h0; srel k t h1]). rewrite Heq.
          split; [reflexivity | apply blocks_app; exact Hb].
      + rewrite app_nil_r. exact (Hsh t').
    - intros t' k' h l Heq. rewrite Hg in Heq. destruct (Pos.eqb t t') eqn:Htt.
      + destruct (gthread t' γ) as [| x rest] eqn:Hgt.
        * cbn in Heq. apply (f_equal (fun l => sev_op (hd (srel k' t' h) l))) in Heq. discriminate Heq.
        * cbn in Heq. pose proof (f_equal (hd x) Heq) as Hx. cbn in Hx. subst x. exact (Hown t' k' h rest Hgt).
      + rewrite app_nil_r in Heq. exact (Hown t' k' h l Heq).
  Qed.

  (** *** The abstract pool over [EI δG] *)

  Lemma lookup_unique {F : RelaxedSig.t} (pool : LinPool F) k s1 s2 :
    lin_pool_well_formed pool -> lin_lookup k s1 pool -> lin_lookup k s2 pool -> s1 = s2.
  Proof.
    unfold lin_pool_well_formed, lin_lookup, lin_domain.
    induction pool as [| e pool IH]; cbn; intros Hnd H1 H2; [destruct H1 |].
    apply NoDup_cons_iff in Hnd as [Hn Hnd].
    assert (Hk : forall st, In (make_lin_entry k st) pool -> lin_key e <> k).
    { intros st Hin Hek. apply Hn. rewrite Hek. apply in_map_iff. exists (make_lin_entry k st).
      split; [apply lin_key_make_lin_entry | exact Hin]. }
    destruct H1 as [He1 | H1], H2 as [He2 | H2].
    - rewrite He1 in He2. apply (f_equal (lin_state F)) in He2. exact He2.
    - exfalso. apply (Hk s2 H2). rewrite He1. apply lin_key_make_lin_entry.
    - exfalso. apply (Hk s1 H1). rewrite He2. apply lin_key_make_lin_entry.
    - exact (IH Hnd H1 H2).
  Qed.

  Lemma lin_remove_in {F : RelaxedSig.t} k st (pool pool' : LinPool F) e :
    lin_remove k st pool pool' -> In e pool' -> In e pool.
  Proof. induction 1; cbn; intros Hin; [right; exact Hin | destruct Hin as [-> | Hin]; auto]. Qed.

  (** Every [ls_lini] entry has its abstract record in the pending list
      of [EI δG]. *)
  Definition PoolOK (v : State VG) (pool : LinPool G1) : Prop :=
    lin_pool_well_formed pool /\
    forall k, lin_lookup k (ls_lini (F := G1) Go) pool -> In (@Build_Op G1 k Go tt) (snd v).

  (** Helping over [EI δG]: every [ls_inv] entry takes its abstract
      invocation, oldest first. *)
  Lemma drainG_gen : forall (pool pre : LinPool G1) (P : list (Op G1)),
    NoDup (lin_domain (pre ++ pool)) ->
    exists P' : list (Op G1), poss_steps VG (@PossOk G1 VG (tt, P) (pre ++ pool))
                 (@PossOk G1 VG (tt, P') (pre ++ map RelaxedHoareChecks.lin_help pool)) /\
      (forall x, In x P -> In x P') /\
      (forall k, lin_lookup k (ls_inv (F := G1) Go) pool -> In (@Build_Op G1 k Go tt) P').
  Proof.
    induction pool as [| e pool IH]; intros pre P Hnd.
    - exists P. split; [apply rt_refl |]. split; [auto | intros k []].
    - destruct (IH (pre ++ [e]) P) as (P1 & Hs1 & Hsub1 & Hl1).
      { rewrite <- app_assoc. exact Hnd. }
      rewrite <- !app_assoc in Hs1. cbn [app] in Hs1.
      destruct e as [te he [o | o | o r]].
      + destruct o. exists (@Build_Op G1 (te, he) Go tt :: P1). split; [| split].
        * eapply rt_trans; [exact Hs1 |]. cbn [map RelaxedHoareChecks.lin_help lin_state lin_tid lin_handle].
          apply rt_step. exists (te, he).
          apply (psa_inv VG te he Go (tt, P1) (tt, @Build_Op G1 (te, he) Go tt :: P1)).
          -- apply RelaxedHoareChecks.lin_invoke_update_prefix.
             ++ intros e' He' Hk. unfold lin_domain in Hnd. rewrite map_app in Hnd. cbn in Hnd.
                apply NoDup_remove_2 in Hnd. apply Hnd. apply in_or_app. left.
                change (lin_key (Build_LinEntry te he (@ls_inv G1 Go))) with (te, he). rewrite <- Hk.
                apply in_map. exact He'.
             ++ apply (lin_invoke_update_here te he Go (map RelaxedHoareChecks.lin_help pool)).
                apply RelaxedHoareChecks.lin_help_ready.
          -- cbn. exists tt, tt. split; [exact Logic.I | reflexivity].
        * intros x Hx. right. exact (Hsub1 x Hx).
        * intros k [Hk | Hk].
          -- destruct k as [kt kh]. unfold make_lin_entry in Hk. cbn in Hk. injection Hk as -> ->. left. reflexivity.
          -- right. exact (Hl1 k Hk).
      + exists P1. split; [exact Hs1 |]. split; [exact Hsub1 |].
        intros k [Hk | Hk]; [apply (f_equal (lin_state G1)) in Hk; discriminate Hk | exact (Hl1 k Hk)].
      + exists P1. split; [exact Hs1 |]. split; [exact Hsub1 |].
        intros k [Hk | Hk]; [apply (f_equal (lin_state G1)) in Hk; discriminate Hk | exact (Hl1 k Hk)].
  Qed.

  Lemma drainG v pool : PoolOK v pool ->
    exists v1 : State VG, poss_steps VG (PossOk v pool) (PossOk v1 (map RelaxedHoareChecks.lin_help pool)) /\
      PoolOK v1 (map RelaxedHoareChecks.lin_help pool).
  Proof.
    destruct v as [[] P]. intros [Hwf Hli].
    destruct (drainG_gen pool [] P Hwf) as (P' & Hs & Hsub & Hl). exists (tt, P'). split; [exact Hs |]. split.
    - apply RelaxedHoareChecks.lin_help_wf. exact Hwf.
    - intros k Hk. unfold lin_lookup in Hk. apply in_map_iff in Hk as ([te he st] & Heq & Hin).
      destruct st as [o | o | o r]; cbn in Heq.
      + destruct o. destruct k as [kt kh]. unfold make_lin_entry in Heq. cbn in Heq. injection Heq as <- <-.
        apply Hl. exact Hin.
      + apply Hsub. apply Hli. unfold lin_lookup. rewrite <- Heq. exact Hin.
      + apply (f_equal (lin_state G1)) in Heq. discriminate Heq.
  Qed.

  (** Linearizing [k] at its return: help, then take [k]'s abstract
      response. *)
  Lemma linretG (k : CallKey G1) v pool :
    PoolOK v pool -> RelaxedHoareChecks.KPhase k Go pool ->
    exists (v' : State VG) (pool' : LinPool G1), poss_steps VG (PossOk v pool) (PossOk v' pool') /\
      lin_lookup k (ls_linr (F := G1) Go tt) pool' /\ PoolOK v' pool' /\
      forall k', k' <> k -> RelaxedHoareChecks.keeps k' pool pool'.
  Proof.
    intros Hok Hph.
    destruct (drainG v pool Hok) as (v1 & Hs1 & [Hwf1 Hli1]).
    assert (Hl : lin_lookup k (ls_lini (F := G1) Go) (map RelaxedHoareChecks.lin_help pool)).
    { destruct (RelaxedHoareChecks.keeps_phase k Go _ _ (RelaxedHoareChecks.keeps_help k pool) Hph) as [Hl | Hl];
        [exfalso | exact Hl].
      destruct (in_map_iff RelaxedHoareChecks.lin_help pool (make_lin_entry k (ls_inv (F := G1) Go))) as [Hm _].
      destruct (Hm Hl) as ([te he [o1 | o1 | o1 r1]] & Heq & _); discriminate Heq. }
    pose proof (Hli1 k Hl) as Hrec. apply in_split in Hrec as (P1 & P2 & HP).
    destruct (RelaxedHoareChecks.lin_update_exists k (ls_lini (F := G1) Go) (ls_linr (F := G1) Go tt) _ Hwf1 Hl) as (pool' & Hu).
    assert (Hwf' : lin_pool_well_formed pool') by exact (lin_update_well_formed _ _ _ _ _ Hu Hwf1).
    assert (Ht : lin_lookup k (ls_linr (F := G1) Go tt) pool') by exact (lin_update_target _ _ _ _ _ Hu).
    exists (fst v1, P1 ++ P2), pool'. split; [| split; [exact Ht | split]].
    - eapply rt_trans; [exact Hs1 |]. apply rt_step. exists k. destruct k as [t h].
      apply (psa_ret VG t h Go tt v1 (fst v1, P1 ++ P2) _ _ Hu). cbn. exists P1, P2. split; [exact HP | reflexivity].
    - split; [exact Hwf' |]. intros k'' Hk''. cbn [snd].
      destruct (RelaxedHoareChecks.lin_update_in _ _ _ _ _ _ Hu Hk'') as [Hin | Heq].
      + assert (Hne : k'' <> k).
        { intros ->. pose proof (lookup_unique pool' k _ _ Hwf' Hk'' Ht) as Hs. discriminate Hs. }
        pose proof (Hli1 k'' Hin) as Hr. rewrite HP in Hr.
        apply in_app_or in Hr as [Hr | [Hr | Hr]]; apply in_or_app; [left; exact Hr | | right; exact Hr].
        exfalso. apply (f_equal (@op_key G1)) in Hr. cbn in Hr. exact (Hne (eq_sym Hr)).
      + apply (f_equal (lin_state G1)) in Heq. discriminate Heq.
    - intros k' Hne. eapply RelaxedHoareChecks.keeps_trans; [apply RelaxedHoareChecks.keeps_help |].
      eapply RelaxedHoareChecks.keeps_update_other; [exact Hu | exact Hne].
  Qed.

  (** *** The RLHL proof of [Mgood] *)

  Definition poolof (p : Poss VG) : LinPool G1 :=
    match p with PossOk _ pool => pool | PossError => [] end.

  Definition Ig : Assn VL VG := fun s =>
    exists v pool, ps_poss s = PossOk v pool /\ PoolOK v pool /\ LockOK (ps_mem s) (ps_ghost s).

  Definition Rg (k : CallKey G1) : PRel VL VG := fun s s' =>
    RelaxedHoareChecks.keeps k (poolof (ps_poss s)) (poolof (ps_poss s')).

  Definition Gg (k : CallKey G1) : PRel VL VG := fun s s' =>
    forall k', k' <> k -> RelaxedHoareChecks.keeps k' (poolof (ps_poss s)) (poolof (ps_poss s')).

  Definition Ag (k : CallKey G1) (l : list (TaggedEvent E_lock)) : Assn VL VG := fun s =>
    RelaxedHoareChecks.KPhase k Go (poolof (ps_poss s)).

  Lemma poolok_invoke v pool k :
    PoolOK v pool -> lin_fresh k pool -> PoolOK v (make_lin_entry k (ls_inv (F := G1) Go) :: pool).
  Proof.
    intros [Hwf Hli] Hfr. split.
    - unfold lin_pool_well_formed, lin_domain in *. cbn. constructor; [rewrite lin_key_make_lin_entry; exact Hfr | exact Hwf].
    - intros k' [Hk | Hk]; [apply (f_equal (lin_state G1)) in Hk; discriminate Hk | exact (Hli k' Hk)].
  Qed.

  Lemma poolok_remove v pool pool' k st :
    PoolOK v pool -> lin_remove k st pool pool' -> PoolOK v pool'.
  Proof.
    intros [Hwf Hli] Hrem. split; [exact (lin_remove_well_formed _ _ _ _ Hrem Hwf) |].
    intros k' Hk. apply Hli. exact (lin_remove_in _ _ _ _ _ Hrem Hk).
  Qed.

  Lemma mgood_sem t op : MethodSem Ig Rg Gg Mgood t op.
  Proof.
    destruct op. intros h tr ret Hprod.
    destruct (mgood_invs t tr ret Hprod) as (h0 & h1 & Hinv).
    exists (Ag (t, h)). split.
    - constructor.
      + intros pre m post _ σ p γ γ' Hge HA HI σ' Hst.
        exists p. split; [apply rt_refl |]. destruct HI as (v & pool & Hp & Hpool & Hlock).
        split; [exact HA |]. split.
        * exists v, pool. split; [exact Hp |]. split; [exact Hpool |].
          exact (lock_emit _ _ _ _ _ _ Hlock Hge Hst).
        * intros k' _. apply RelaxedHoareChecks.keeps_refl.
      + intros l s s' HA HR _. exact (RelaxedHoareChecks.keeps_phase _ _ _ _ HR HA).
      + intros s HA HI _. destruct HI as (v & pool & Hp & Hpool & Hlock).
        unfold Ag in HA. rewrite Hp in HA. cbn in HA. destruct ret.
        destruct (linretG (t, h) v pool Hpool HA) as (v' & pool' & Hps & Hl & Hpool' & Hkeep).
        exists (PossOk v' pool'). split; [rewrite Hp; exact Hps |].
        split; [exists v', pool'; split; [reflexivity | exact Hl] |].
        split; [exists v', pool'; split; [reflexivity | split; [exact Hpool' | exact Hlock]] |].
        split; [apply r_step; intros k' Hk'; rewrite Hp; exact (Hkeep k' Hk') |].
        intros p2 Hret. destruct (poss_return_inv VG _ _ _ _ _ _ Hret) as (v1 & pool1 & pool2 & Heq & -> & Hrem).
        injection Heq as <- <-. exists v', pool2. split; [reflexivity |].
        split; [exact (poolok_remove _ _ _ _ _ Hpool' Hrem) | exact Hlock].
    - intros σ p γ p' HI Hpi. destruct HI as (v & pool & Hp & Hpool & Hlock). cbn in Hp. subst p.
      destruct (poss_invoke_ok_inv VG _ _ _ _ _ _ Hpi) as (Hfr & ->).
      unfold ghost_new. rewrite Hinv. cbn [map]. split.
      + exists v, (make_lin_entry (t, h) (ls_inv (F := G1) Go) :: pool). split; [reflexivity |].
        split; [exact (poolok_invoke v pool (t, h) Hpool Hfr) |].
        exact (lock_invoke σ γ (t, h) t h0 h1 Hlock).
      + left. left. reflexivity.
  Qed.

  Theorem mgood_rlhl2 : RLHL2Hyps Ig Rg Gg Mgood (None, []) (tt, []).
  Proof.
    constructor.
    - exact mgood_sem.
    - intros k k' s s' Hne HG. exact (HG k' (not_eq_sym Hne)).
    - intros k k' op tr ret s p' Hne _ HI Hpi. destruct HI as (v & pool & Hp & _ & _). rewrite Hp in Hpi.
      destruct (poss_invoke_ok_inv VG _ _ _ _ _ _ Hpi) as (Hfr & ->). unfold Rg. rewrite Hp. cbn.
      intros ls Hl. left. right. exact Hl.
    - intros k k' op r s p2 Hne HI Hret _. destruct HI as (v & pool & Hp & _ & _). rewrite Hp in Hret.
      destruct (poss_return_inv VG _ _ _ _ _ _ Hret) as (v1 & pool1 & pool2 & Heq & -> & Hrem).
      injection Heq as <- <-. unfold Rg. rewrite Hp. cbn. destruct k as [t h].
      exact (RelaxedHoareChecks.keeps_remove_other k' (t, h) _ _ _ Hrem (not_eq_sym Hne)).
    - intros s (v & pool & Hp & (Hwf & _) & _). exists v, pool. split; [exact Hp | exact Hwf].
    - exists (tt, []), []. split; [reflexivity |]. split; [split; [constructor | intros k []] |].
      split; [intros t; left; constructor | intros t k h l Hg; discriminate Hg].
  Qed.

  (** The state-level obligation holds for [Ig]: no unblocked ghost
      entry is an [Error] ([lock_noerr]). *)
  Theorem mgood_errobl : RLHLErrObl Ig.
  Proof.
    constructor. intros σ p γ g1 e g2 HI Hγ Hfr Herr. exfalso. destruct HI as (v & pool & _ & _ & Hlock).
    exact (lock_noerr σ γ g1 e g2 Hlock Hγ Hfr Herr).
  Qed.

  (** The hypotheses with the per-call error clause, from the
      state-level obligation ([errobl_rlhl2e]). *)
  Theorem mgood_rlhl2e : RLHL2HypsE Ig Rg Gg Mgood (None, []) (tt, []).
  Proof. exact (errobl_rlhl2e Ig Rg Gg Mgood (None, []) (tt, []) (invonlyerr_eie δlock bad_lock) mgood_errobl mgood_rlhl2). Qed.

  (** [Mgood] meets the error-aware criterion against the error-free
      overlay specification [EI δG], over the lower lock with its
      precondition. *)
  Theorem mgood_complin_err : RCompLinErr Mgood VL (None, []) VG (tt, []).
  Proof. exact (rlhlE_complinerr Ig Rg Gg Mgood (None, []) (tt, []) mgood_rlhl2e). Qed.

  (** *** Consequences and a complete call *)

  (** No execution of [Mgood] over [EIe δlock bad_lock] reaches a module
      error. *)
  Corollary mgood_no_merr s : ~ MErr VL Mgood (None, []) s.
  Proof.
    intros Hm. apply (licensed_noerr VG (tt, []) s (fun ev q H => H)).
    exact (proj2 (proj1 (rcomplin_err_iff Mgood VL (None, []) VG (tt, [])) mgood_complin_err) s Hm).
  Qed.

  (** Every complete overlay trace of [Mgood] over [EIe δlock bad_lock]
      is relaxed-linearizable to [seq_legal δG tt]
      ([rcomplin_of_err], [RelaxedHoareCompLinSpec.complin_ei_rel_lin]). *)
  Corollary mgood_rel_lin s :
    MTraces VL Mgood (None, []) s -> PrefixView.complete s ->
    rel_lin (@PrefixView.sel G1) s (semi_independent G1) (RelaxedHoareSpec.seq_legal δG tt).
  Proof.
    exact (RelaxedHoareCompLinSpec.complin_ei_rel_lin (F := G1) δG tt Mgood VL (None, [])
             (rcomplin_of_err Mgood VL (None, []) VG (tt, []) (fun _ _ x => x) mgood_complin_err) s).
  Qed.

  (** [RCompLinErr] rejects [Mbad] over the lower lock against every
      overlay presentation without [Error]: its error trace
      [mbad_err_trace] is not licensed ([noerr_rejects_err_trace]). *)
  Theorem mbad_rejected_any (VF : LTS G1) (v0 : State VF) :
    (forall ev q, ~ Error VF ev q) -> ~ RCompLinErr Mbad VL (None, []) VF v0.
  Proof. intros Hne HC. exact (noerr_rejects_err_trace VF v0 _ _ _ Hne (HC _ mbad_err_trace)). Qed.

  (** The instance [EI δG]. *)
  Theorem mbad_rejected : ~ RCompLinErr Mbad VL (None, []) VG (tt, []).
  Proof. apply mbad_rejected_any. intros ev q H. exact H. Qed.

  (** Over the same underlay and against the same overlay specification,
      the obligation accepts [Mgood] and rejects [Mbad]. *)
  Corollary mgood_mbad :
    RCompLinErr Mgood VL (None, []) VG (tt, []) /\ ~ RCompLinErr Mbad VL (None, []) VG (tt, []).
  Proof. split; [exact mgood_complin_err | exact mbad_rejected]. Qed.

  Lemma mgood_produces t : program_produces_tagged t (Mgood Go t) [m_ia t; m_ra t; m_ir1 t; m_rr1 t] tt.
  Proof.
    eexists. split.
    - unfold initial_program.
      eapply tagged_execution_emit; [apply (tagged_future (E := E_lock) t (LAcq t) _ 0); intros [] |].
      eapply tagged_execution_emit; [apply (tagged_wait_pending (E := E_lock) t (LAcq t) 0 tt); apply resolve_here |].
      eapply tagged_execution_emit; [apply (tagged_future (E := E_lock) t LRel _ 1); cbn; intros [H | []]; discriminate H |].
      eapply tagged_execution_emit; [apply (tagged_wait_pending (E := E_lock) t LRel 1 tt); apply resolve_here |].
      apply tagged_execution_refl.
    - constructor. repeat constructor.
  Qed.

  (** A complete call of [Mgood] over [EIe δlock bad_lock]: the acquire
      and the release are emitted, the release while [t0] holds the
      lock. *)
  Theorem mgood_trace :
    MTraces VL Mgood (None, [])
      [Build_ThreadEvent t0 (@InvEv G1 0 Go); Build_ThreadEvent t0 (@ResEv G1 0 Go tt)].
  Proof.
    exists [OverlayEvent (Build_ThreadEvent t0 (@InvEv G1 0 Go));
            UnderlayEvent (Build_ThreadEvent t0 (@InvEv E_lock 0 (LAcq t0)));
            UnderlayEvent (Build_ThreadEvent t0 (@ResEv E_lock 0 (LAcq t0) tt));
            UnderlayEvent (Build_ThreadEvent t0 (@InvEv E_lock 1 LRel));
            UnderlayEvent (Build_ThreadEvent t0 (@ResEv E_lock 1 LRel tt));
            OverlayEvent (Build_ThreadEvent t0 (@ResEv G1 0 Go tt))].
    exists (@Build_TaggedModuleConfig E_lock G1 VL (None, [])
              [@Build_CallEntry G1 t0 0 (@DeadCall G1)] [] [(t0, 0); (t0, 1)]).
    split; [| reflexivity].
    eapply tagged_module_execution_cons.
    { apply (tagged_invoke VL Mgood t0 0 Go (None, []) [] [] [] [m_ia t0; m_ra t0; m_ir1 t0; m_rr1 t0] tt).
      - intros [].
      - exact (mgood_produces t0).
      - split; cbn.
        + repeat constructor; cbn; intros Hin; repeat destruct Hin as [Hin | Hin]; try discriminate Hin; exact Hin.
        + intros key _ []. }
    eapply tagged_module_execution_cons.
    { apply (tagged_underlay VL Mgood (qe (m_ia t0)) (None, []) (Some t0, [@Build_Op E_lock (t0, 0) (LAcq t0) tt])).
      - apply tagged_select_here.
      - cbn. exists tt, (Some t0). split; [split; reflexivity | reflexivity]. }
    eapply tagged_module_execution_cons.
    { apply (tagged_underlay VL Mgood (qe (m_ra t0)) (Some t0, [@Build_Op E_lock (t0, 0) (LAcq t0) tt]) (Some t0, [])).
      - apply tagged_select_here.
      - cbn. exists [], []. split; reflexivity. }
    eapply tagged_module_execution_cons.
    { apply (tagged_underlay VL Mgood (qe (m_ir1 t0)) (Some t0, []) (None, [@Build_Op E_lock (t0, 1) LRel tt])).
      - apply tagged_select_here.
      - cbn. exists tt, None. split; [split; [exists t0; reflexivity | reflexivity] | reflexivity]. }
    eapply tagged_module_execution_cons.
    { apply (tagged_underlay VL Mgood (qe (m_rr1 t0)) (None, [@Build_Op E_lock (t0, 1) LRel tt]) (None, [])).
      - apply tagged_select_here.
      - cbn. exists [], []. split; reflexivity. }
    eapply tagged_module_execution_cons.
    { apply (tagged_return VL Mgood t0 0 Go tt (None, []) [@Build_CallEntry G1 t0 0 (@ActiveCall G1 Go tt)]
               [@Build_CallEntry G1 t0 0 (@DeadCall G1)] [] [(t0, 0); (t0, 1)]).
      - apply finish_here.
      - intros []. }
    apply tagged_module_execution_refl.
  Qed.

  (** *** [Mbad] at the level of the logic

      The error-free hypotheses [RLHL2Hyps] hold for every module into
      [G1] over every underlay, with an invariant on the pool
      ([any_rlhl2]): the overlay [EI δG] accepts every history.  So
      they hold for [Mbad] ([mbad_rlhl2]), and [RCompLin] follows
      ([mbad_complin]).  The error obligation is what rejects [Mbad]:
      no invariant of an [RLHL2Hyps] proof of [Mbad] satisfies
      [RLHLErrObl] ([mbad_not_errobl]), and no [RLHL2HypsE] proof of
      [Mbad] exists ([mbad_not_rlhl2e]). *)

  Section G1Any.
    Context {E : RelaxedSig.t} (VE : LTS E).

    Definition Iany : Assn VE VG := fun s =>
      exists v pool, ps_poss s = PossOk v pool /\ PoolOK v pool.

    Definition Rany (k : CallKey G1) : PRel VE VG := fun s s' =>
      RelaxedHoareChecks.keeps k (poolof (ps_poss s)) (poolof (ps_poss s')).

    Definition Gany (k : CallKey G1) : PRel VE VG := fun s s' =>
      forall k', k' <> k -> RelaxedHoareChecks.keeps k' (poolof (ps_poss s)) (poolof (ps_poss s')).

    Definition Aany (k : CallKey G1) (l : list (TaggedEvent E)) : Assn VE VG := fun s =>
      RelaxedHoareChecks.KPhase k Go (poolof (ps_poss s)).

    Lemma any_sem (M : RelaxedModuleImpl E G1) t op : MethodSem Iany Rany Gany M t op.
    Proof.
      destruct op. intros h tr ret _.
      exists (Aany (t, h)). split.
      - constructor.
        + intros pre m post _ σ p γ γ' _ HA HI σ' _.
          exists p. split; [apply rt_refl |]. destruct HI as (v & pool & Hp & Hpool).
          split; [exact HA |]. split; [exists v, pool; split; [exact Hp | exact Hpool] |].
          intros k' _. apply RelaxedHoareChecks.keeps_refl.
        + intros l s s' HA HR _. exact (RelaxedHoareChecks.keeps_phase _ _ _ _ HR HA).
        + intros s HA HI _. destruct HI as (v & pool & Hp & Hpool).
          unfold Aany in HA. rewrite Hp in HA. cbn in HA. destruct ret.
          destruct (linretG (t, h) v pool Hpool HA) as (v' & pool' & Hps & Hl & Hpool' & Hkeep).
          exists (PossOk v' pool'). split; [rewrite Hp; exact Hps |].
          split; [exists v', pool'; split; [reflexivity | exact Hl] |].
          split; [exists v', pool'; split; [reflexivity | exact Hpool'] |].
          split; [apply r_step; intros k' Hk'; rewrite Hp; exact (Hkeep k' Hk') |].
          intros p2 Hret. destruct (poss_return_inv VG _ _ _ _ _ _ Hret) as (v1 & pool1 & pool2 & Heq & -> & Hrem).
          injection Heq as <- <-. exists v', pool2. split; [reflexivity |].
          exact (poolok_remove _ _ _ _ _ Hpool' Hrem).
      - intros σ p γ p' HI Hpi. destruct HI as (v & pool & Hp & Hpool). cbn in Hp. subst p.
        destruct (poss_invoke_ok_inv VG _ _ _ _ _ _ Hpi) as (Hfr & ->). split.
        + exists v, (make_lin_entry (t, h) (ls_inv (F := G1) Go) :: pool). split; [reflexivity |].
          exact (poolok_invoke v pool (t, h) Hpool Hfr).
        + left. left. reflexivity.
    Qed.

    Theorem any_rlhl2 (M : RelaxedModuleImpl E G1) (σ0 : State VE) :
      RLHL2Hyps Iany Rany Gany M σ0 (tt, []).
    Proof.
      constructor.
      - exact (any_sem M).
      - intros k k' s s' Hne HG. exact (HG k' (not_eq_sym Hne)).
      - intros k k' op tr ret s p' Hne _ HI Hpi. destruct HI as (v & pool & Hp & _). rewrite Hp in Hpi.
        destruct (poss_invoke_ok_inv VG _ _ _ _ _ _ Hpi) as (Hfr & ->). unfold Rany. rewrite Hp. cbn.
        intros ls Hl. left. right. exact Hl.
      - intros k k' op r s p2 Hne HI Hret _. destruct HI as (v & pool & Hp & _). rewrite Hp in Hret.
        destruct (poss_return_inv VG _ _ _ _ _ _ Hret) as (v1 & pool1 & pool2 & Heq & -> & Hrem).
        injection Heq as <- <-. unfold Rany. rewrite Hp. cbn. destruct k as [t h].
        exact (RelaxedHoareChecks.keeps_remove_other k' (t, h) _ _ _ Hrem (not_eq_sym Hne)).
      - intros s (v & pool & Hp & (Hwf & _)). exists v, pool. split; [exact Hp | exact Hwf].
      - exists (tt, []), []. split; [reflexivity |]. split; [constructor | intros k []].
    Qed.
  End G1Any.

  (** The error-free hypotheses hold for [Mbad]. *)
  Theorem mbad_rlhl2 :
    exists (I : Assn VL VG) (R G : CallKey G1 -> PRel VL VG), RLHL2Hyps I R G Mbad (None, []) (tt, []).
  Proof. exists (Iany VL), (Rany VL), (Gany VL). exact (any_rlhl2 VL Mbad (None, [])). Qed.

  (** Copy-cat inclusion without the error clause accepts [Mbad]; the
      error-aware criterion rejects it. *)
  Theorem mbad_complin : RCompLin Mbad VL (None, []) VG (tt, []) /\ ~ RCompLinErr Mbad VL (None, []) VG (tt, []).
  Proof. split; [exact (rlhl_complin _ _ _ _ _ _ (any_rlhl2 VL Mbad (None, []))) | exact mbad_rejected]. Qed.

  (** The invariant of every [RLHL2Hyps] proof of [Mbad] violates the
      state-level obligation. *)
  Theorem mbad_not_errobl (I : Assn VL VG) (R G : CallKey G1 -> PRel VL VG) :
    RLHL2Hyps I R G Mbad (None, []) (tt, []) -> ~ RLHLErrObl I.
  Proof.
    intros HH HE. exact (mbad_rejected (rlhl_complinerr I R G Mbad _ _ (invonlyerr_eie δlock bad_lock) HH HE)).
  Qed.

  (** No [RLHL2HypsE] proof of [Mbad] exists. *)
  Theorem mbad_not_rlhl2e (I : Assn VL VG) (R G : CallKey G1 -> PRel VL VG) :
    ~ RLHL2HypsE I R G Mbad (None, []) (tt, []).
  Proof. intros HH. exact (mbad_rejected (rlhlE_complinerr I R G Mbad _ _ HH)). Qed.

  (** ** Part B: the copy-cat over [EIe δ bad] *)

  Section CCErr.
    Context {F : RelaxedSig.t} {St : Type}.
    Context (δ : St -> forall o : Sig.op (RelaxedSig.effect F), Sig.ar o -> St -> Prop).
    Context (bad : St * list (Op F) -> tid -> Sig.op (RelaxedSig.effect F) -> Prop).

    Abbreviation VI := (RelaxedHoareSpec.EI δ).
    Abbreviation VB := (EIe δ bad).

    Definition pconv (p : Poss VI) : Poss VB :=
      match p with PossOk v pool => @PossOk F VB v pool | PossError => PossError end.

    Lemma pconv_steps p p' : poss_steps VI p p' -> poss_steps VB (pconv p) (pconv p').
    Proof.
      induction 1 as [p p' (o & Hs) | p | p1 p2 p3 _ IH1 _ IH2].
      - apply rt_step. exists o.
        destruct Hs as [t h op st st' pool pool' Hlin Hlts | t h op r st st' pool pool' Hlin Hlts
                       | t h op st pool Hlin Herr | t h op r st pool Hlin Herr].
        + exact (psa_inv VB t h op st st' pool pool' Hlin Hlts).
        + exact (psa_ret VB t h op r st st' pool pool' Hlin Hlts).
        + destruct Herr.
        + destruct Herr.
      - apply rt_refl.
      - eapply rt_trans; [exact IH1 | exact IH2].
    Qed.

    Lemma pconv_invoke t h op p p' : poss_invoke VI t h op p p' -> poss_invoke VB t h op (pconv p) (pconv p').
    Proof. destruct 1 as [st pool pool' Hins]. exact (poss_invoke_ok VB t h op st pool pool' Hins). Qed.

    Lemma pconv_return t h op (r : Sig.ar op) p p' :
      poss_return VI t h op r p p' -> poss_return VB t h op r (pconv p) (pconv p').
    Proof. destruct 1 as [st pool pool' Hrem]. exact (poss_return_ok VB t h op r st pool pool' Hrem). Qed.

    (** The identity simulation of the copy-cat over [EI δ]
        ([RelaxedHoareCompLinSpec.SCC]), read over [EIe δ bad]. *)
    Definition SCCe (c : @TaggedModuleConfig F F VB) (p : Poss VB) : Prop :=
      exists p0, RelaxedHoareCompLinSpec.SCC δ (cfg_ie δ bad c) p0 /\ p = pconv p0.

    Lemma scce_init (s0 : St) : SCCe (initial_tagged_module VB (s0, [])) (@PossOk F VB (s0, []) []).
    Proof. exists (@PossOk F VI (s0, []) []). split; [exact (RelaxedHoareCompLinSpec.cc_init δ s0) | reflexivity]. Qed.

    Hypothesis Hbad : forall s P P' t o, bad (s, P) t o -> bad (s, P') t o.

    (** At a module error of the copy-cat, the possibility of [SCC] takes
        the abstract invocation error of the erring call. *)
    Lemma scce_error c p0 k op :
      RelaxedHoareCompLinSpec.SCC δ (cfg_ie δ bad c) p0 -> module_error_tagged VB k op c ->
      is_ok (pconv p0) /\ poss_steps VB (pconv p0) PossError.
    Proof.
      intros Hs Herr. destruct Herr as [cand op' ret q calls Q Q' used Hsel Hact Herr].
      destruct Hs as (Pa & G & -> & HC). cbn [cfg_ie tm_lts_state] in HC |- *.
      split; [eexists _, _; reflexivity |].
      destruct (select_frontier_tagged_split _ _ _ Hsel) as (pre & post & HQ & _ & Hcross).
      rewrite Forall_forall in Hcross.
      destruct HC as [Hndk Hndu Hused Hcalls Hact' Hcwf Hph Hq Hndq Hpc Hndpc Hord];
        cbn [tm_lts_state tm_calls tm_queue tm_used_underlay] in *.
      assert (Hcand : In cand Q) by (rewrite HQ; apply in_or_app; right; left; reflexivity).
      destruct (Hq cand Hcand) as (g & Hg & Hform).
      destruct g as [a ph]. cbn [fst] in Hform.
      destruct Hform as [-> | ->]; [| cbn in Herr; destruct Herr].
      pose proof (Hph (a, ph) Hg) as Hph_a. unfold RelaxedHoareCompLinSpec.PhaseOK in Hph_a.
      cbn [snd fst tm_queue tm_lts_state] in Hph_a.
      destruct ph as [| x0 |];
        [| destruct Hph_a as (Hni & _); exfalso; exact (Hni Hcand)
         | destruct Hph_a as (Hni & _); exfalso; exact (Hni Hcand)].
      destruct (in_split _ _ Hg) as (G1' & G2' & HG). subst G.
      assert (Hoth : forall g', In g' (G1' ++ G2') -> RelaxedHoareCompLinSpec.gkey g' <> RelaxedHoareCompLinSpec.ac_key a)
        by (intros g' Hg'; exact (RelaxedHoareCompLinSpec.split_key_ne G1' G2' (a, RelaxedHoareCompLinSpec.ph0) g' Hndk Hg')).
      destruct a as [[t h] u o r]. cbn in Herr.
      set (a := RelaxedHoareCompLinSpec.mkACall (t, h) u o r) in *.
      apply rt_step. exists (t, h). rewrite !map_app. cbn [map].
      apply (psa_inv_error VB t h o (fst q, Pa)).
      - apply (lin_invoke_update_enabled t h o _
                 (map RelaxedHoareCompLinSpec.a_lin G1' ++ make_lin_entry (t, h) (ls_lini o)
                    :: map RelaxedHoareCompLinSpec.a_lin G2')).
        apply RelaxedHoareCompLinSpec.liu_app.
        + intros y Hy. apply in_map_iff in Hy as (g' & <- & Hg'). rewrite RelaxedHoareCompLinSpec.a_lin_key.
          apply (Hoth g'). apply in_or_app. left. exact Hg'.
        + apply lin_invoke_update_here. unfold invocation_ready. rewrite Forall_forall. intros y Hy.
          apply in_map_iff in Hy as (g2 & <- & Hg2). destruct g2 as [a2 p2].
          unfold older_entry_allows_invocation.
          destruct p2 as [| x2 |]; cbn; [| right; exact Logic.I | right; exact Logic.I].
          destruct (Pos.eq_dec (fst (RelaxedHoareCompLinSpec.ac_key a2)) t) as [Ht | Ht]; [right | left; exact Ht].
          apply NNPP. intros Hn.
          assert (Hg2G : In (a2, RelaxedHoareCompLinSpec.ph0) (G1' ++ (a, RelaxedHoareCompLinSpec.ph0) :: G2'))
            by (apply in_or_app; right; right; exact Hg2).
          pose proof (Hph _ Hg2G) as Hp2. unfold RelaxedHoareCompLinSpec.PhaseOK in Hp2. cbn in Hp2.
          destruct (RelaxedHoareCompLinSpec.before_in _ _ _ Hp2) as (Hi2 & _).
          assert (Hb : before (map fst (G1' ++ (a, RelaxedHoareCompLinSpec.ph0) :: G2')) a a2).
          { rewrite RelaxedHoareCompLinSpec.map_fst_split. exists (map fst G1'), (map fst G2'). split; [reflexivity |].
            apply in_map_iff. exists (a2, RelaxedHoareCompLinSpec.ph0). split; [reflexivity | exact Hg2]. }
          pose proof (Hord _ _ Hb Hi2 Hcand) as Hb2.
          pose proof (RelaxedHoareCompLinSpec.before_nodup_pre Q pre post _ _ Hndq HQ Hb2) as Hpre.
          pose proof (Hcross _ Hpre) as Hc. unfold tagged_can_cross, must_precede in Hc. cbn in Hc.
          destruct Hc as [Hc | (_ & Hc)]; [exact (Hc Ht) | exact (Hc Hn)].
      - cbn. destruct q as [s P]. exact (Hbad s P Pa t o Herr).
    Qed.

    (** The copy-cat over [EIe δ bad] has an error-aware global
        simulation by the possibilities over [EIe δ bad]. *)
    Theorem scce_gsimerr : GSimRelErr VB VB idF SCCe.
    Proof.
      intros c p (p0 & Hs & ->).
      destruct (classic (NoModErr VB c)) as [Hne | Hme].
      - right. split; [exact Hne |].
        destruct (RelaxedHoareCompLinSpec.cc_gsim δ _ _ Hs) as ((v & pool & Hok) & Hinv & Hund & Hret).
        split; [| split; [| split]].
        + exists v, pool. rewrite Hok. reflexivity.
        + intros t h op c' Hst. destruct (Hinv t h op _ (step_ie δ bad idF _ _ _ Hst)) as (p' & Hpi & Hs').
          exists (pconv p'). split; [exact (pconv_invoke _ _ _ _ _ Hpi) |]. exists p'. split; [exact Hs' | reflexivity].
        + intros ev c' Hst. destruct (Hund ev _ (step_ie δ bad idF _ _ _ Hst)) as (p' & Hps & Hs').
          exists (pconv p'). split; [exact (pconv_steps _ _ Hps) |]. exists p'. split; [exact Hs' | reflexivity].
        + intros t h op r c' Hst. destruct (Hret t h op r _ (step_ie δ bad idF _ _ _ Hst)) as (p' & p'' & Hps & Hpr & Hs').
          exists (pconv p'), (pconv p''). split; [exact (pconv_steps _ _ Hps) |].
          split; [exact (pconv_return _ _ _ _ _ _ Hpr) |]. exists p''. split; [exact Hs' | reflexivity].
      - left. assert (Hex : exists k op, module_error_tagged VB k op c).
        { apply NNPP. intros Hn. apply Hme. intros k op Herr. apply Hn. exists k, op. exact Herr. }
        destruct Hex as (k & op & Herr). exact (scce_error c p0 k op Hs Herr).
    Qed.

    Theorem ccsime_eie (s0 : St) : CCSimE VB (s0, []).
    Proof. exists SCCe. split; [exact scce_gsimerr | exact (scce_init s0)]. Qed.

    Corollary rsubpe_eie (s0 : St) : RsubPE VB (s0, []).
    Proof. exact (ccsime_rsubpe VB (s0, []) (ccsime_eie s0)). Qed.

    Corollary gsimseterr_iff_complin_err_eie {E : RelaxedSig.t} (VE : LTS E) (M : RelaxedModuleImpl E F)
        (σ0 : State VE) (s0 : St) :
      (exists S, GSimSetRelErr VE VB M S /\
         S (initial_tagged_module VE σ0) (fun p => p = @PossOk F VB (s0, []) [])) <->
      RCompLinErr M VE σ0 VB (s0, []).
    Proof. exact (gsimseterr_iff_complin_err VE VB M σ0 (s0, []) (rsubpe_eie s0)). Qed.
  End CCErr.

  (** *** The instance: the copy-cat over the lower lock *)

  Lemma bad_lock_pending : forall s P P' t o, bad_lock (s, P) t o -> bad_lock (s, P') t o.
  Proof. intros s P P' t [t' |]; cbn; auto. Qed.

  (** The overlay invocation of a release by [t0] from the free lock. *)
  Definition cc_tr : list (TaggedEvent E_lock) := [@cc_inv_ev E_lock t0 0 LRel; @cc_res_ev E_lock t0 0 LRel tt].

  Definition cc1 : @TaggedModuleConfig E_lock E_lock VL :=
    @Build_TaggedModuleConfig E_lock E_lock VL (None, []) [@Build_CallEntry E_lock t0 0 (@ActiveCall E_lock LRel tt)]
      (@schedule_trace_tagged E_lock E_lock (t0, 0) cc_tr) (invocation_keys (map untag cc_tr)).

  Lemma cc_step1 :
    module_step_tagged VL idF (OverlayEvent (Build_ThreadEvent t0 (@InvEv E_lock 0 LRel)))
      (initial_tagged_module VL (None, [])) cc1.
  Proof.
    apply (tagged_invoke VL idF t0 0 LRel (None, []) [] [] [] cc_tr tt).
    - intros [].
    - exact (@idF_produces E_lock t0 0 LRel tt).
    - split; cbn.
      + repeat constructor; cbn; intros Hin; repeat destruct Hin as [Hin | Hin]; try discriminate Hin; exact Hin.
      + intros key _ [].
  Qed.

  (** A release of the free lock is an [Error] of [EIe δlock bad_lock]
      and has no [Step]. *)
  Lemma lock_rel_free t h P :
    Error VL (Build_ThreadEvent t (@InvEv E_lock h LRel)) (None, P) /\
    forall σ', ~ Step VL (Build_ThreadEvent t (@InvEv E_lock h LRel)) (None, P) σ'.
  Proof.
    split; [cbn; discriminate |].
    intros σ' (r & st' & ((t' & Ht) & _) & _). discriminate Ht.
  Qed.

  (** At [cc1] the underlay release is on the frontier and is an error:
      the lock is free. *)
  Lemma cc1_err : @module_error_tagged E_lock E_lock VL (t0, 0) LRel cc1.
  Proof.
    exact (tagged_error VL (@Build_TaggedScheduledEvent E_lock E_lock (t0, 0) (@cc_inv_ev E_lock t0 0 LRel)) LRel tt (None, [])
             [@Build_CallEntry E_lock t0 0 (@ActiveCall E_lock LRel tt)]
             (@schedule_trace_tagged E_lock E_lock (t0, 0) cc_tr) [@Build_TaggedScheduledEvent E_lock E_lock (t0, 0) (@cc_res_ev E_lock t0 0 LRel tt)]
             (invocation_keys (map untag cc_tr)) (tagged_select_here _ _) (or_introl eq_refl)
             ltac:(cbn; discriminate)).
  Qed.

  (** The copy-cat over [EIe δlock bad_lock] has a nonempty error trace. *)
  Theorem cc_lock_merr : MErr VL idF (None, []) [Build_ThreadEvent t0 (@InvEv E_lock 0 LRel)].
  Proof.
    exists [OverlayEvent (Build_ThreadEvent t0 (@InvEv E_lock 0 LRel))], cc1, (t0, 0), LRel.
    split; [| split; [reflexivity | exact cc1_err]].
    eapply tagged_module_execution_cons; [exact cc_step1 | apply tagged_module_execution_refl].
  Qed.

  Theorem cc_lock_gsimerr : GSimRelErr VL VL idF (SCCe δlock bad_lock).
  Proof. exact (scce_gsimerr δlock bad_lock bad_lock_pending). Qed.

  Theorem cc_lock_complin_err : RCompLinErr idF VL (None, []) VL (None, []).
  Proof. exact (gsim_err_complin VL VL idF _ (None, []) (None, []) cc_lock_gsimerr (scce_init δlock bad_lock None)). Qed.

  (** The error trace of [cc_lock_merr] is licensed by the
      specification. *)
  Corollary cc_lock_licensed : Licensed VL (None, []) [Build_ThreadEvent t0 (@InvEv E_lock 0 LRel)].
  Proof.
    exact (proj2 (proj1 (rcomplin_err_iff idF VL (None, []) VL (None, [])) cc_lock_complin_err) _ cc_lock_merr).
  Qed.

  (** *** The error branch is taken *)

  (** For every error-aware simulation [S] of the copy-cat over
      [EIe δlock bad_lock] relating the initial pair, the configuration
      [cc1], reached by one overlay invocation, is related to a
      possibility, has a module error, and is related through the error
      branch of [gsim_err_step]: the possibility reaches [PossError]. *)
  Theorem cc_lock_err_branch (S : @TaggedModuleConfig E_lock E_lock VL -> Poss VL -> Prop) :
    GSimRelErr VL VL idF S -> S (initial_tagged_module VL (None, [])) (@PossOk E_lock VL (None, []) []) ->
    exists p1, S cc1 p1 /\ ~ NoModErr VL cc1 /\ is_ok p1 /\ poss_steps VL p1 PossError.
  Proof.
    intros HS H0.
    destruct (HS _ _ H0) as [[_ Herr] | [_ (_ & Hinv & _ & _)]].
    { pose proof (poss_steps_empty VL _ _ Herr) as Heq. discriminate Heq. }
    destruct (Hinv t0 0 LRel cc1 cc_step1) as (p1 & _ & Hs1).
    assert (Hn : ~ NoModErr VL cc1) by (intros Hne; exact (Hne _ _ cc1_err)).
    exists p1. split; [exact Hs1 |]. split; [exact Hn |].
    destruct (HS _ _ Hs1) as [[Hok Herr] | [Hne _]]; [exact (conj Hok Herr) | contradiction].
  Qed.

  Corollary cc_lock_err_branch_scce :
    exists p1, SCCe δlock bad_lock cc1 p1 /\ ~ NoModErr VL cc1 /\ is_ok p1 /\ poss_steps VL p1 PossError.
  Proof. exact (cc_lock_err_branch _ cc_lock_gsimerr (scce_init δlock bad_lock None)). Qed.

  (** ** Part C: the completeness boundary for the lower lock *)

  Theorem rsubpe_lock : RsubPE VL (None, []).
  Proof. exact (rsubpe_eie δlock bad_lock bad_lock_pending None). Qed.

  Corollary gsimseterr_iff_complin_err_lock {E : RelaxedSig.t} (VE : LTS E) (M : RelaxedModuleImpl E E_lock)
      (σ0 : State VE) :
    (exists S, GSimSetRelErr VE VL M S /\
       S (initial_tagged_module VE σ0) (fun p => p = @PossOk E_lock VL (None, []) [])) <->
    RCompLinErr M VE σ0 VL (None, []).
  Proof. exact (gsimseterr_iff_complin_err_eie δlock bad_lock bad_lock_pending VE M σ0 None). Qed.

  (** [Mgood] has an error-aware set simulation into [EI δG]
      ([RelaxedGSimSetErr.ei_rsubpe]). *)
  Corollary mgood_gsimseterr :
    exists S, GSimSetRelErr VL VG Mgood S /\
      S (initial_tagged_module VL (None, [])) (fun p => p = @PossOk G1 VG (tt, []) []).
  Proof. exact (proj2 (gsimseterr_iff_complin_err_ei VL δG tt Mgood (None, [])) mgood_complin_err). Qed.


  (** ** Part D: RLHL proofs whose error obligation is discharged by a
      licence *)

  (** *** Transport of [RLHL2Hyps] to the presentations with errors

      [HL (EIe δE badE)] has the states and steps of [EIhl δE], and
      [EIe δF badF] has the states and steps of [EI δF]; they differ in
      [Error].  An [RLHL2Hyps] proof over [EIhl δE] into [EI δF] is
      read over [HL (EIe δE badE)] into [EIe δF badF] by renaming the
      possibility type ([pfwd], [pbwd]). *)

  Section Transport.
    Context {E F : RelaxedSig.t} {StE StF : Type}.
    Context (δE : StE -> forall o : Sig.op (RelaxedSig.effect E), Sig.ar o -> StE -> Prop).
    Context (badE : StE * list (Op E) -> tid -> Sig.op (RelaxedSig.effect E) -> Prop).
    Context (δF : StF -> forall o : Sig.op (RelaxedSig.effect F), Sig.ar o -> StF -> Prop).
    Context (badF : StF * list (Op F) -> tid -> Sig.op (RelaxedSig.effect F) -> Prop).

    Local Abbreviation VE0 := (RelaxedHoareCompLinSpec.EIhl δE).
    Local Abbreviation VE1 := (RelaxedHoareCompLinSpec.HL (EIe δE badE)).
    Local Abbreviation VF0 := (RelaxedHoareSpec.EI δF).
    Local Abbreviation VF1 := (EIe δF badF).

    Definition pfwd (p : Poss VF0) : Poss VF1 :=
      match p with PossOk v pool => @PossOk F VF1 v pool | PossError => PossError end.

    Definition pbwd (p : Poss VF1) : Poss VF0 :=
      match p with PossOk v pool => @PossOk F VF0 v pool | PossError => PossError end.

    Lemma pbwd_fwd p : pbwd (pfwd p) = p.
    Proof. destruct p; reflexivity. Qed.

    Lemma pfwd_bwd p : pfwd (pbwd p) = p.
    Proof. destruct p; reflexivity. Qed.

    Lemma pfwd_steps p p' : poss_steps VF0 p p' -> poss_steps VF1 (pfwd p) (pfwd p').
    Proof.
      induction 1 as [p p' (o & Hs) | p | p1 p2 p3 _ IH1 _ IH2].
      - apply rt_step. exists o.
        destruct Hs as [t h op st st' pool pool' Hlin Hlts | t h op r st st' pool pool' Hlin Hlts
                       | t h op st pool Hlin Herr | t h op r st pool Hlin Herr].
        + exact (psa_inv VF1 t h op st st' pool pool' Hlin Hlts).
        + exact (psa_ret VF1 t h op r st st' pool pool' Hlin Hlts).
        + destruct Herr.
        + destruct Herr.
      - apply rt_refl.
      - eapply rt_trans; [exact IH1 | exact IH2].
    Qed.

    Lemma pbwd_invoke t h op p p' : poss_invoke VF1 t h op p p' -> poss_invoke VF0 t h op (pbwd p) (pbwd p').
    Proof. destruct 1 as [st pool pool' Hins]. exact (poss_invoke_ok VF0 t h op st pool pool' Hins). Qed.

    Lemma pbwd_return t h op (r : Sig.ar op) p p' :
      poss_return VF1 t h op r p p' -> poss_return VF0 t h op r (pbwd p) (pbwd p').
    Proof. destruct 1 as [st pool pool' Hrem]. exact (poss_return_ok VF0 t h op r st pool pool' Hrem). Qed.

    Definition sbwd (s : PState VE1 VF1) : PState VE0 VF0 := (ps_mem s, pbwd (ps_poss s), ps_ghost s).

    Definition aA (P : Assn VE0 VF0) : Assn VE1 VF1 := fun s => P (sbwd s).

    Definition aR (r : PRel VE0 VF0) : PRel VE1 VF1 := fun s s' => r (sbwd s) (sbwd s').

    Theorem rlhl2_transport (I : Assn VE0 VF0) (R G : CallKey F -> PRel VE0 VF0) (M : RelaxedModuleImpl E F)
        (σ0 : State VE0) (v0 : State VF0) :
      RLHL2Hyps I R G M σ0 v0 ->
      @RLHL2Hyps E F VE1 VF1 (aA I) (fun k => aR (R k)) (fun k => aR (G k)) M σ0 v0.
    Proof.
      intros HH. constructor.
      - intros t op h tr ret Hp.
        destruct (h_sem _ _ _ _ _ _ HH t op h tr ret Hp) as (A & [Hemit Hstab Hret] & Hinit).
        exists (fun l => aA (A l)). split.
        + constructor.
          * intros pre m post Hfr σ p γ γ' Hge HA HI σ' Hst.
            destruct (Hemit pre m post Hfr σ (pbwd p) γ γ' Hge HA HI σ' Hst) as (p1 & Hps & HA' & HI' & HG).
            exists (pfwd p1). split; [rewrite <- (pfwd_bwd p); exact (pfwd_steps _ _ Hps) |].
            unfold aA, aR, sbwd. cbn [ps_mem ps_poss ps_ghost fst snd]. rewrite pbwd_fwd. auto.
          * intros l s s' HA HR HI. exact (Hstab l _ _ HA HR HI).
          * intros s HA HI Hno. destruct (Hret (sbwd s) HA HI Hno) as (p1 & Hps & (v & pool & -> & Hl) & HI1 & HG & Hrm).
            destruct s as [[σ p] γ]. cbn [sbwd ps_mem ps_poss ps_ghost fst snd] in *.
            exists (@PossOk F VF1 v pool). split; [rewrite <- (pfwd_bwd p); exact (pfwd_steps _ _ Hps) |].
            split; [exists v, pool; split; [reflexivity | exact Hl] |].
            split; [exact HI1 |]. split.
            -- inversion HG as [y Hy | Heq]; subst.
               ++ apply r_step. exact Hy.
               ++ destruct p as [v' pool' |]; cbn in Heq; [| discriminate Heq].
                  injection Heq as <- <-. apply r_refl.
            -- intros p2 Hr2. exact (Hrm _ (pbwd_return _ _ _ _ _ _ Hr2)).
        + intros σ p γ p' HI Hpi. exact (Hinit σ (pbwd p) γ (pbwd p') HI (pbwd_invoke _ _ _ _ _ Hpi)).
      - intros k k' s s' Hne HG. exact (h_guar_rely _ _ _ _ _ _ HH k k' _ _ Hne HG).
      - intros k k' op tr ret s p' Hne Hp HI Hpi.
        exact (h_invoke_rely _ _ _ _ _ _ HH k k' op tr ret (sbwd s) (pbwd p') Hne Hp HI (pbwd_invoke _ _ _ _ _ Hpi)).
      - intros k k' op r s p2 Hne HI Hr Hno.
        exact (h_return_rely _ _ _ _ _ _ HH k k' op r (sbwd s) (pbwd p2) Hne HI (pbwd_return _ _ _ _ _ _ Hr) Hno).
      - intros s HI. destruct (h_ok _ _ _ _ _ _ HH _ HI) as (v & pool & Hp & Hwf). exists v, pool.
        split; [| exact Hwf]. destruct s as [[σ p] γ]. cbn in Hp |- *.
        destruct p as [v' pool' |]; cbn in Hp; [injection Hp as -> ->; reflexivity | discriminate Hp].
      - exact (h_init _ _ _ _ _ _ HH).
    Qed.
  End Transport.

  (** *** Renaming modules and the copy-cat over [EIe δ bad], by RLHL

      The renaming copy-cat [RelaxedHoareInherit.ren_rlhl2] gives an
      [RLHL2Hyps] proof of a renaming module over [EIhl δE] into
      [EI δF]; [rlhl2_transport] reads it over [HL (EIe δE badE)] into
      [EIe δF badF].  Its invariant couples, per thread, the [ls_inv]
      calls of the abstract pool with the pending invocations of the
      ghost, and makes the abstract state the abstraction [π] of the
      underlay state.  Section [RenameErr] discharges the state-level
      obligation for this invariant ([ren_errobl]) when every underlay
      error of a renamed invocation is an overlay error of the renamed
      operation; Section [CopyCatRLHL] is its instance at the identity
      renaming, for the copy-cat [idF] over [EIe δ bad].

      The hypothesis [Hsi] is the one of
      [RelaxedHoareInherit.ren_rlhl2]: it follows from plain
      inheritance of semi-independence under [classic]
      ([RelaxedHoareInherit.ren_si_of_plain]) and without axioms when
      the underlay relation is decidable
      ([RelaxedHoareInherit.ren_si_of_dec]); [lock_si] and [l2_si]
      discharge it for the instances below without axioms. *)

  Lemma gkops_mem {E F : RelaxedSig.t} (lz : Sig.op (RelaxedSig.effect E) -> bool) t (g : Ghost E F) e :
    In e g -> RelaxedHoareInherit.gsel lz t e = true ->
    In (se_owner e, event_op (te_ev E (se_event e))) (RelaxedHoareInherit.gkops lz t g).
  Proof.
    intros Hin Hs. unfold RelaxedHoareInherit.gkops.
    apply (in_map (fun x : ScheduledEvent E F => (se_owner x, event_op (te_ev E (se_event x))))).
    apply filter_In. auto.
  Qed.

  Lemma inv_kops_inv {E F : RelaxedSig.t} (ρ : Sig.op (RelaxedSig.effect F) -> Sig.op (RelaxedSig.effect E))
      t (P : LinPool F) x :
    In x (RelaxedHoareInherit.inv_kops ρ t P) ->
    exists e o, In e P /\ lin_state F e = ls_inv o /\ lin_key e = fst x /\ ρ o = snd x.
  Proof.
    induction P as [| e P IH]; cbn; [intros [] |]. intros Hin. apply in_app_or in Hin as [Hin | Hin].
    - destruct (IH Hin) as (e' & o & He & Hs & Hk & Ho). exists e', o. split; [right; exact He | auto].
    - revert Hin. unfold RelaxedHoareInherit.ikop. destruct (Pos.eqb (lin_tid F e) t); [| intros []].
      destruct (lin_state F e) as [o | o | o r] eqn:Hs; [| intros [] | intros []].
      intros [<- | []]. exists e, o. split; [left; reflexivity | auto].
  Qed.

  (** *** The renaming copy-cat over [EIe δE badE] into [EIe δF badF]

      [RelaxedHoareInherit.ren_rlhl2] gives an [RLHL2Hyps] proof of a
      renaming module [M] ([HM]: every body is [Future (ρ o) (fun f =>
      Wait f (fun r => Ret (back o r)))]) over [EIhl δE] into [EI δF];
      [rlhl2_transport] reads it over [HL (EIe δE badE)] into [EIe δF
      badF].  [ren_errobl]: the state-level obligation [RLHLErrObl]
      holds for its invariant when every underlay error of a renamed
      invocation is an overlay error of the renamed operation ([Hbad]):
      an unblocked ghost invocation of [ρ o] by the call [(t, h)] is,
      by the coupling of the invariant, the pending invocation of an
      [ls_inv o] entry of the pool whose abstract invocation is enabled
      ([RelaxedHoareInherit.emit_ready_SI]), and the possibility takes
      [psa_inv_error] for the call [(t, h)] ([ren_errobl_at]).
      Hypotheses: those of
      [RelaxedHoareInherit.ren_rlhl2] ([Hδ], [Hsi], [Hinj], [HM]) with
      every underlay invocation linearizing, and [Hbad]. *)

  Section RenameErr.
    Context {E F : RelaxedSig.t} {StE StF : Type}.
    Context (δE : StE -> forall o : Sig.op (RelaxedSig.effect E), Sig.ar o -> StE -> Prop).
    Context (badE : StE * list (Op E) -> tid -> Sig.op (RelaxedSig.effect E) -> Prop).
    Context (δF : StF -> forall o : Sig.op (RelaxedSig.effect F), Sig.ar o -> StF -> Prop).
    Context (badF : StF * list (Op F) -> tid -> Sig.op (RelaxedSig.effect F) -> Prop).
    Context (π : StE -> StF).
    Context (ρ : Sig.op (RelaxedSig.effect F) -> Sig.op (RelaxedSig.effect E)).
    Hypothesis Hsi : forall o1 o2, ~ ~ semi_independent E (ρ o1) (ρ o2) -> semi_independent F o1 o2.
    (** An underlay error of [ρ o] by [t] at concrete state [s] is an
        overlay error of [o] by [t] at the abstract state [π s]. *)
    Hypothesis Hbad : forall s P P' t o, badE (s, P) t (ρ o) -> badF (π s, P') t o.

    Local Abbreviation VH := (RelaxedHoareCompLinSpec.HL (EIe δE badE)).
    Local Abbreviation VFe := (EIe δF badF).

    Definition IrenE : Assn VH VFe :=
      aA δE badE δF badF (RelaxedHoareInherit.Iren δE δF π ρ (fun _ => true)).
    Definition RrenE (k : CallKey F) : PRel VH VFe := aR δE badE δF badF (RelaxedHoareInherit.Rren δE δF k).
    Definition GrenE (k : CallKey F) : PRel VH VFe := aR δE badE δF badF (RelaxedHoareInherit.Gren δE δF k).

    Lemma invonlyerr_hl_eie : InvOnlyErr VH.
    Proof. intros ev σ H. exact (invonlyerr_eie δE badE ev (fst σ) H). Qed.

    (** The erring call's own step: under the invariant of the renaming
        copy-cat, an unblocked ghost invocation of the call [se_owner e]
        that is an [Error] of the underlay gives the abstract invocation
        error of [se_owner e] ([psa_inv_error]). *)
    Theorem ren_errobl_at σ p γ g1 (e : ScheduledEvent E F) g2 :
      IrenE (σ, p, γ) -> γ = g1 ++ e :: g2 ->
      Forall (fun x => ~ inv_blocks (se_event x) (se_event e)) g1 ->
      Error VH (se_event e) σ -> poss_step_at VFe (se_owner e) p PossError.
    Proof.
      intros HI Hγ Hfr Herr.
      destruct HI as (st & P & pool & Hp & Hc & Hwf & HJ & HJwf & _ & _ & _).
      cbn [sbwd ps_mem ps_poss ps_ghost fst snd] in Hp, Hc, HJ, HJwf.
      destruct p as [v0 pool0 |]; cbn in Hp; [injection Hp as -> -> | discriminate Hp].
      destruct e as [k [t [hu oe | hu oe r]]]; cbn in Herr; [| destruct Herr].
      assert (He : In (Build_ScheduledEvent k (Build_ThreadEvent t (@InvEv E hu oe))) γ)
        by (rewrite Hγ; apply in_or_app; right; left; reflexivity).
      pose proof (proj1 (Forall_forall _ _) HJwf _ He) as [Ht _]. cbn in Ht.
      destruct k as [kt h]. cbn in Ht. subst kt.
      assert (Hg : In ((t, h), oe) (RelaxedHoareInherit.gkops (fun _ => true) t γ)).
      { exact (gkops_mem (F := F) (fun _ => true) t γ _ He
                 ltac:(unfold RelaxedHoareInherit.gsel; cbn; rewrite Pos.eqb_refl; reflexivity)). }
      rewrite <- HJ in Hg.
      destruct (inv_kops_inv ρ t pool _ Hg) as ([et eh es] & o & Hin & Hs & Hk & Ho).
      cbn in Hs, Hk, Ho. subst es oe. injection Hk as -> ->.
      assert (Hl : lin_lookup (t, h) (ls_inv o) pool) by exact Hin.
      rewrite Hγ in HJ, HJwf. apply Forall_app in HJwf as [HJwf1 _].
      destruct (RelaxedHoareInherit.emit_ready_SI ρ (fun _ => true) Hsi t h o hu pool g1 g2
                  Hwf Hl eq_refl HJ HJwf1 Hfr) as (pool' & Hu & _ & _).
      apply (psa_inv_error VFe t h o (st, P) pool (lin_invoke_update_enabled t h o pool pool' Hu)).
      cbn. destruct σ as [[s Pc] u]. cbn in Hc, Herr. subst st. exact (Hbad s Pc P t o Herr).
    Qed.

    (** The state-level obligation for the invariant of the renaming
        copy-cat: the possibility reaches [PossError] by the abstract
        invocation error of the erring call ([ren_errobl_at]). *)
    Theorem ren_errobl : RLHLErrObl IrenE.
    Proof.
      constructor. intros σ p γ g1 e g2 HI Hγ Hfr Herr.
      apply rt_step. exists (se_owner e). exact (ren_errobl_at σ p γ g1 e g2 HI Hγ Hfr Herr).
    Qed.

    Context (back : forall o : Sig.op (RelaxedSig.effect F), Sig.ar (ρ o) -> Sig.ar o).
    Hypothesis Hδ : forall s o r s', δE s (ρ o) r s' -> δF (π s) o (back o r) (π s').
    Hypothesis Hinj : forall u o (r1 r2 : Sig.ar (ρ o)),
        @Build_Op E u (ρ o) r1 = @Build_Op E u (ρ o) r2 -> back o r1 = back o r2.
    Context (M : RelaxedModuleImpl E F).
    Hypothesis HM : forall o t, M o t = Future (ρ o) (fun f => Wait f (fun r => Ret (back o r))).

    (** [RelaxedHoareInherit.ren_rlhl2], read over [HL (EIe δE badE)]
        into [EIe δF badF]. *)
    Theorem ren_rlhl2_hl (s0 : StE) : RLHL2Hyps IrenE RrenE GrenE M ((s0, []), []) (π s0, []).
    Proof.
      apply (rlhl2_transport δE badE δF badF).
      exact (RelaxedHoareInherit.ren_rlhl2 δE δF π ρ (fun _ => true) back Hδ Hsi (fun o => eq_refl) Hinj M HM s0).
    Qed.

    Theorem ren_rlhl2e (s0 : StE) : RLHL2HypsE IrenE RrenE GrenE M ((s0, []), []) (π s0, []).
    Proof. exact (errobl_rlhl2e IrenE RrenE GrenE M _ _ invonlyerr_hl_eie ren_errobl (ren_rlhl2_hl s0)). Qed.

    (** The renaming module meets [RCompLinErr] from [EIe δE badE] into
        [EIe δF badF], by RLHL. *)
    Theorem ren_complin_err (s0 : StE) : RCompLinErr M (EIe δE badE) (s0, []) VFe (π s0, []).
    Proof.
      apply (proj2 (complinE_hlift_under M (EIe δE badE) (s0, []) VFe (π s0, []))).
      exact (rlhlE_complinerr IrenE RrenE GrenE M _ _ (ren_rlhl2e s0)).
    Qed.

    (** The relation of the RLHL proof is an error-aware global
        simulation relating the initial pair. *)
    Theorem ren_rsim_gsimerr (s0 : StE) :
      GSimRelErr VH VFe M (RelaxedHoareGSim.RSim IrenE RrenE GrenE) /\
      RelaxedHoareGSim.RSim IrenE RrenE GrenE (initial_tagged_module VH ((s0, []), [])) (@PossOk F VFe (π s0, []) []).
    Proof. exact (rlhl_gsimerr IrenE RrenE GrenE M _ _ invonlyerr_hl_eie (ren_rlhl2_hl s0) ren_errobl). Qed.

    (** Every complete overlay trace of [M] over [EIe δE badE] that the
        specification does not license is relaxed-linearizable to
        [seq_legal δF (π s0)] under the overlay's semi-independence. *)
    Corollary ren_rel_lin_err (s0 : StE) s :
      MTraces (EIe δE badE) M (s0, []) s -> PrefixView.complete s -> ~ Licensed VFe (π s0, []) s ->
      rel_lin (@PrefixView.sel F) s (semi_independent F) (RelaxedHoareSpec.seq_legal δF (π s0)).
    Proof. exact (complin_err_rel_lin δF badF (π s0) M (EIe δE badE) (s0, []) (ren_complin_err s0) s). Qed.
  End RenameErr.

  Section CopyCatRLHL.
    Context {F : RelaxedSig.t} {St : Type}.
    Context (δ : St -> forall o : Sig.op (RelaxedSig.effect F), Sig.ar o -> St -> Prop).
    Context (bad : St * list (Op F) -> tid -> Sig.op (RelaxedSig.effect F) -> Prop).
    Hypothesis Hbad : forall s P P' t o, bad (s, P) t o -> bad (s, P') t o.
    Hypothesis Hsi : forall o1 o2, ~ ~ semi_independent F o1 o2 -> semi_independent F o1 o2.
    Hypothesis Hinj : forall u o (r1 r2 : Sig.ar o), @Build_Op F u o r1 = @Build_Op F u o r2 -> r1 = r2.

    Local Abbreviation VB := (EIe δ bad).
    Local Abbreviation VH := (RelaxedHoareCompLinSpec.HL (EIe δ bad)).

    Definition Icc : Assn VH VB :=
      aA δ bad δ bad (RelaxedHoareInherit.Iren δ δ (fun s => s) (fun o => o) (fun _ => true)).
    Definition Rcc (k : CallKey F) : PRel VH VB := aR δ bad δ bad (RelaxedHoareInherit.Rren δ δ k).
    Definition Gcc (k : CallKey F) : PRel VH VB := aR δ bad δ bad (RelaxedHoareInherit.Gren δ δ k).

    Theorem cc_rlhl2 (s0 : St) : RLHL2Hyps Icc Rcc Gcc idF ((s0, []), []) (s0, []).
    Proof.
      apply (rlhl2_transport δ bad δ bad).
      exact (RelaxedHoareInherit.ren_rlhl2 δ δ (fun s => s) (fun o => o) (fun _ => true) (fun o r => r)
               (fun s o r s' H => H) Hsi (fun o => eq_refl) Hinj idF (fun o t => eq_refl) s0).
    Qed.

    (** The instance of [ren_errobl] at the identity renaming. *)
    Theorem cc_errobl : RLHLErrObl Icc.
    Proof. exact (ren_errobl δ bad δ bad (fun s => s) (fun o => o) Hsi Hbad). Qed.

    Lemma invonlyerr_hl : InvOnlyErr VH.
    Proof. intros ev σ H. exact (invonlyerr_eie δ bad ev (fst σ) H). Qed.

    Theorem cc_rlhl2e (s0 : St) : RLHL2HypsE Icc Rcc Gcc idF ((s0, []), []) (s0, []).
    Proof. exact (errobl_rlhl2e Icc Rcc Gcc idF _ _ invonlyerr_hl cc_errobl (cc_rlhl2 s0)). Qed.

    (** The copy-cat over [EIe δ bad] meets [RCompLinErr] against
        [EIe δ bad], by RLHL. *)
    Theorem cc_complin_err_rlhl (s0 : St) : RCompLinErr idF VB (s0, []) VB (s0, []).
    Proof.
      apply (proj2 (complinE_hlift_under idF VB (s0, []) VB (s0, []))).
      exact (rlhlE_complinerr Icc Rcc Gcc idF _ _ (cc_rlhl2e s0)).
    Qed.

    (** The relation of the RLHL proof is an error-aware global
        simulation. *)
    Theorem cc_rsim_gsimerr (s0 : St) :
      GSimRelErr VH VB idF (RelaxedHoareGSim.RSim Icc Rcc Gcc) /\
      RelaxedHoareGSim.RSim Icc Rcc Gcc (initial_tagged_module VH ((s0, []), [])) (@PossOk F VB (s0, []) []).
    Proof. exact (rlhl_gsimerr Icc Rcc Gcc idF _ _ invonlyerr_hl (cc_rlhl2 s0) cc_errobl). Qed.
  End CopyCatRLHL.

  (** *** The instance: the lower lock *)

  Lemma lock_si : forall o1 o2 : Sig.op (RelaxedSig.effect E_lock),
    ~ ~ semi_independent E_lock o1 o2 -> semi_independent E_lock o1 o2.
  Proof. intros o1 o2 Hnn. exfalso. apply Hnn. intros []. Qed.

  Lemma lock_inj : forall u (o : Sig.op (RelaxedSig.effect E_lock)) (r1 r2 : Sig.ar o),
    @Build_Op E_lock u o r1 = @Build_Op E_lock u o r2 -> r1 = r2.
  Proof. intros u o [] [] _. reflexivity. Qed.

  Abbreviation VLH := (RelaxedHoareCompLinSpec.HL VL).

  Theorem cc_lock_rlhl2e :
    RLHL2HypsE (Icc δlock bad_lock) (Rcc δlock bad_lock) (Gcc δlock bad_lock) idF ((None, []), []) (None, []).
  Proof. exact (cc_rlhl2e δlock bad_lock bad_lock_pending lock_si lock_inj None). Qed.

  Theorem cc_lock_complin_err_rlhl : RCompLinErr idF VL (None, []) VL (None, []).
  Proof. exact (cc_complin_err_rlhl δlock bad_lock bad_lock_pending lock_si lock_inj None). Qed.

  (** The error trace [cc_lock_merr] of the copy-cat is licensed, by
      RLHL. *)
  Corollary cc_lock_licensed_rlhl : Licensed VL (None, []) [Build_ThreadEvent t0 (@InvEv E_lock 0 LRel)].
  Proof.
    exact (proj2 (proj1 (rcomplin_err_iff idF VL (None, []) VL (None, [])) cc_lock_complin_err_rlhl) _ cc_lock_merr).
  Qed.

  (** Over the handle-linear presentation [HL VL]: one overlay release
      from the free lock reaches [cch1], where the underlay release is
      on the frontier and is an [Error]. *)
  Definition cch1 : @TaggedModuleConfig E_lock E_lock VLH :=
    @Build_TaggedModuleConfig E_lock E_lock VLH ((None, []), []) [@Build_CallEntry E_lock t0 0 (@ActiveCall E_lock LRel tt)]
      (@schedule_trace_tagged E_lock E_lock (t0, 0) cc_tr) (invocation_keys (map untag cc_tr)).

  Lemma cch_step1 :
    module_step_tagged VLH idF (OverlayEvent (Build_ThreadEvent t0 (@InvEv E_lock 0 LRel)))
      (initial_tagged_module VLH ((None, []), [])) cch1.
  Proof.
    apply (tagged_invoke VLH idF t0 0 LRel ((None, []), []) [] [] [] cc_tr tt).
    - intros [].
    - exact (@idF_produces E_lock t0 0 LRel tt).
    - split; cbn.
      + repeat constructor; cbn; intros Hin; repeat destruct Hin as [Hin | Hin]; try discriminate Hin; exact Hin.
      + intros key _ [].
  Qed.

  Lemma cch1_err : @module_error_tagged E_lock E_lock VLH (t0, 0) LRel cch1.
  Proof.
    exact (tagged_error VLH (@Build_TaggedScheduledEvent E_lock E_lock (t0, 0) (@cc_inv_ev E_lock t0 0 LRel)) LRel tt
             ((None, []), []) [@Build_CallEntry E_lock t0 0 (@ActiveCall E_lock LRel tt)]
             (@schedule_trace_tagged E_lock E_lock (t0, 0) cc_tr)
             [@Build_TaggedScheduledEvent E_lock E_lock (t0, 0) (@cc_res_ev E_lock t0 0 LRel tt)]
             (invocation_keys (map untag cc_tr)) (tagged_select_here _ _) (or_introl eq_refl)
             ltac:(cbn; discriminate)).
  Qed.

  (** Every error-aware simulation of the copy-cat over [HL VL] relating
      the initial pair relates [cch1] through the error disjunct of
      [gsim_err_step]. *)
  Theorem cch_err_branch (S : @TaggedModuleConfig E_lock E_lock VLH -> Poss VL -> Prop) :
    GSimRelErr VLH VL idF S -> S (initial_tagged_module VLH ((None, []), [])) (@PossOk E_lock VL (None, []) []) ->
    exists p1, S cch1 p1 /\ ~ NoModErr VLH cch1 /\ is_ok p1 /\ poss_steps VL p1 PossError.
  Proof.
    intros HS H0.
    destruct (HS _ _ H0) as [[_ Herr] | [_ (_ & Hinv & _ & _)]].
    { pose proof (poss_steps_empty VL _ _ Herr) as Heq. discriminate Heq. }
    destruct (Hinv t0 0 LRel cch1 cch_step1) as (p1 & _ & Hs1).
    assert (Hn : ~ NoModErr VLH cch1) by (intros Hne; exact (Hne _ _ cch1_err)).
    exists p1. split; [exact Hs1 |]. split; [exact Hn |].
    destruct (HS _ _ Hs1) as [[Hok Herr] | [Hne _]]; [exact (conj Hok Herr) | contradiction].
  Qed.

  (** The relation [RSim] of the RLHL proof of the copy-cat over the
      lock relates [cch1] through the error disjunct: its error
      obligation ([cc_errobl]) is discharged by an abstract
      [psa_inv_error]. *)
  Corollary cc_lock_rlhl_err_branch :
    exists p1, RelaxedHoareGSim.RSim (Icc δlock bad_lock) (Rcc δlock bad_lock) (Gcc δlock bad_lock) cch1 p1 /\
      ~ NoModErr VLH cch1 /\ is_ok p1 /\ poss_steps VL p1 PossError.
  Proof.
    destruct (cc_rsim_gsimerr δlock bad_lock bad_lock_pending lock_si lock_inj None) as (HS & H0).
    exact (cch_err_branch _ HS H0).
  Qed.


  (** ** Part E: an error reached by reordering semi-independent
      invocations *)

  (** Two locks [X] and [Y]; operations on different locks are
      semi-independent. *)
  Inductive L2Op : Type := AcqX (t : tid) | RelX | AcqY (t : tid) | RelY.

  Definition L2Sig : Sig.t := {| Sig.op := L2Op; Sig.ar := fun _ => unit |}.

  Definition lkX (o : L2Op) : bool := match o with AcqX _ | RelX => true | AcqY _ | RelY => false end.

  Definition E_2lock : RelaxedSig.t :=
    {| effect := L2Sig; handle := nat; semi_independent := fun o1 o2 => lkX o1 <> lkX o2;
       mode := fun _ => Local |}.

  Lemma E_2lock_wf : RelaxedSig.well_formed E_2lock.
  Proof. constructor; [intros o H; exact (H eq_refl) | intros e1 e2 _; exact Logic.I | intros e1 e2 _; exact Logic.I]. Qed.

  Definition δ2 (s : option tid * option tid) (o : Sig.op (RelaxedSig.effect E_2lock)) (_ : Sig.ar o)
      (s' : option tid * option tid) : Prop :=
    match o with
    | AcqX t => fst s = None /\ s' = (Some t, snd s)
    | RelX => (exists t, fst s = Some t) /\ s' = (None, snd s)
    | AcqY t => snd s = None /\ s' = (fst s, Some t)
    | RelY => (exists t, snd s = Some t) /\ s' = (fst s, None)
    end.

  (** Acquire with the caller's id; release a lock that the caller
      holds. *)
  Definition bad2 (σ : (option tid * option tid) * list (Op E_2lock)) (t : tid)
      (o : Sig.op (RelaxedSig.effect E_2lock)) : Prop :=
    match o with
    | AcqX t' | AcqY t' => t' <> t
    | RelX => fst (fst σ) <> Some t
    | RelY => snd (fst σ) <> Some t
    end.

  Abbreviation V2 := (EIe δ2 bad2).
  Abbreviation V2H := (RelaxedHoareCompLinSpec.HL V2).

  Lemma bad2_pending : forall s P P' t o, bad2 (s, P) t o -> bad2 (s, P') t o.
  Proof. intros s P P' t [t' | | t' |]; cbn; auto. Qed.

  Lemma l2_si : forall o1 o2 : Sig.op (RelaxedSig.effect E_2lock),
    ~ ~ semi_independent E_2lock o1 o2 -> semi_independent E_2lock o1 o2.
  Proof. intros o1 o2 Hnn Heq. apply Hnn. intros Hne. exact (Hne Heq). Qed.

  Lemma l2_inj : forall u (o : Sig.op (RelaxedSig.effect E_2lock)) (r1 r2 : Sig.ar o),
    @Build_Op E_2lock u o r1 = @Build_Op E_2lock u o r2 -> r1 = r2.
  Proof. intros u o [] [] _. reflexivity. Qed.

  (** The copy-cat over the two locks meets [RCompLinErr], by RLHL. *)
  Theorem l2_complin_err_rlhl : RCompLinErr idF V2 ((None, None), []) V2 ((None, None), []).
  Proof. exact (cc_complin_err_rlhl δ2 bad2 bad2_pending l2_si l2_inj (None, None)). Qed.

  (** The execution: thread [t0] invokes [AcqX t0] (call [(t0, 0)]), then
      [RelY] (call [(t0, 1)]).  The underlay [RelY] of the newer call
      crosses the pending underlay [AcqX] of the older call (they are
      semi-independent) and is an [Error]: lock [Y] is free. *)
  Section L2Exec.
    Context (V : LTS E_2lock) (q0 : State V).
    Hypothesis Hq0 : Error V (Build_ThreadEvent t0 (@InvEv E_2lock 1 RelY)) q0.

    Definition l2_tr0 : list (TaggedEvent E_2lock) :=
      [@cc_inv_ev E_2lock t0 0 (AcqX t0); @cc_res_ev E_2lock t0 0 (AcqX t0) tt].
    Definition l2_tr1 : list (TaggedEvent E_2lock) :=
      [@cc_inv_ev E_2lock t0 1 RelY; @cc_res_ev E_2lock t0 1 RelY tt].

    Definition l2c1 : @TaggedModuleConfig E_2lock E_2lock V :=
      @Build_TaggedModuleConfig E_2lock E_2lock V q0 [@Build_CallEntry E_2lock t0 0 (@ActiveCall E_2lock (AcqX t0) tt)]
        (@schedule_trace_tagged E_2lock E_2lock (t0, 0) l2_tr0) (invocation_keys (map untag l2_tr0)).

    Definition l2c2 : @TaggedModuleConfig E_2lock E_2lock V :=
      @Build_TaggedModuleConfig E_2lock E_2lock V q0
        [@Build_CallEntry E_2lock t0 1 (@ActiveCall E_2lock RelY tt);
         @Build_CallEntry E_2lock t0 0 (@ActiveCall E_2lock (AcqX t0) tt)]
        (@schedule_trace_tagged E_2lock E_2lock (t0, 0) l2_tr0 ++ @schedule_trace_tagged E_2lock E_2lock (t0, 1) l2_tr1)
        (invocation_keys (map untag l2_tr0) ++ invocation_keys (map untag l2_tr1)).

    Lemma l2_step1 :
      module_step_tagged V idF (OverlayEvent (Build_ThreadEvent t0 (@InvEv E_2lock 0 (AcqX t0))))
        (initial_tagged_module V q0) l2c1.
    Proof.
      apply (tagged_invoke V idF t0 0 (AcqX t0) q0 [] [] [] l2_tr0 tt).
      - intros [].
      - exact (@idF_produces E_2lock t0 0 (AcqX t0) tt).
      - split; cbn.
        + repeat constructor; cbn; intros Hin; repeat destruct Hin as [Hin | Hin]; try discriminate Hin; exact Hin.
        + intros key _ [].
    Qed.

    Lemma l2_step2 :
      module_step_tagged V idF (OverlayEvent (Build_ThreadEvent t0 (@InvEv E_2lock 1 RelY))) l2c1 l2c2.
    Proof.
      apply (tagged_invoke V idF t0 1 RelY q0 _ _ _ l2_tr1 tt).
      - cbn. intros [H | []]. discriminate H.
      - exact (@idF_produces E_2lock t0 1 RelY tt).
      - split; cbn.
        + repeat constructor; cbn; intros Hin; repeat destruct Hin as [Hin | Hin]; try discriminate Hin; exact Hin.
        + intros key [<- | []] [H | []]. discriminate H.
    Qed.

    (** At [l2c2] the underlay [RelY] of [(t0, 1)] is a frontier
        candidate: it crosses the invocation of [AcqX t0] (semi-independent)
        and the response of [(t0, 0)] (its tag is empty). *)
    Lemma l2c2_err : @module_error_tagged E_2lock E_2lock V (t0, 1) RelY l2c2.
    Proof.
      apply (tagged_error V (@Build_TaggedScheduledEvent E_2lock E_2lock (t0, 1) (@cc_inv_ev E_2lock t0 1 RelY)) RelY tt q0
               _ _ [@Build_TaggedScheduledEvent E_2lock E_2lock (t0, 0) (@cc_inv_ev E_2lock t0 0 (AcqX t0));
                    @Build_TaggedScheduledEvent E_2lock E_2lock (t0, 0) (@cc_res_ev E_2lock t0 0 (AcqX t0) tt);
                    @Build_TaggedScheduledEvent E_2lock E_2lock (t0, 1) (@cc_res_ev E_2lock t0 1 RelY tt)]).
      - cbn. apply tagged_select_next.
        { right. split; [reflexivity |]. cbn. intros H. apply H. discriminate. }
        apply tagged_select_next.
        { right. split; [reflexivity |]. cbn. intros (o & r & Hr). exact Hr. }
        apply tagged_select_here.
      - left. reflexivity.
      - exact Hq0.
    Qed.

    Lemma l2_exec :
      module_execution_tagged V idF (initial_tagged_module V q0)
        [OverlayEvent (Build_ThreadEvent t0 (@InvEv E_2lock 0 (AcqX t0)));
         OverlayEvent (Build_ThreadEvent t0 (@InvEv E_2lock 1 RelY))] l2c2.
    Proof.
      eapply tagged_module_execution_cons; [exact l2_step1 |].
      eapply tagged_module_execution_cons; [exact l2_step2 | apply tagged_module_execution_refl].
    Qed.

    (** For a relation [S] that is a global simulation and an
        error-aware global simulation relating the initial pair,
        [S] relates [l2c2] through the error disjunct. *)
    Lemma l2_err_branch (VF : LTS E_2lock) (v0 : State VF) (S : @TaggedModuleConfig E_2lock E_2lock V -> Poss VF -> Prop) :
      GSimRel V VF idF S -> GSimRelErr V VF idF S -> S (initial_tagged_module V q0) (PossOk v0 []) ->
      exists p2, S l2c2 p2 /\ ~ NoModErr V l2c2 /\ is_ok p2 /\ poss_steps VF p2 PossError.
    Proof.
      intros HG HE H0.
      destruct (HG _ _ H0) as (_ & Hinv0 & _ & _). destruct (Hinv0 _ _ _ _ l2_step1) as (p1 & _ & H1).
      destruct (HG _ _ H1) as (_ & Hinv1 & _ & _). destruct (Hinv1 _ _ _ _ l2_step2) as (p2 & _ & H2).
      assert (Hn : ~ NoModErr V l2c2) by (intros Hne; exact (Hne _ _ l2c2_err)).
      exists p2. split; [exact H2 |]. split; [exact Hn |].
      destruct (HE _ _ H2) as [[Hok Herr] | [Hne _]]; [exact (conj Hok Herr) | contradiction].
    Qed.
  End L2Exec.

  (** The copy-cat over the two locks has the error trace of the two
      invocations, and the specification licenses it (by RLHL). *)
  Lemma l2_err0 : Error V2 (Build_ThreadEvent t0 (@InvEv E_2lock 1 RelY)) ((None, None), []).
  Proof. cbn. discriminate. Qed.

  Lemma l2_err0h : Error V2H (Build_ThreadEvent t0 (@InvEv E_2lock 1 RelY)) (((None, None), []), []).
  Proof. cbn. discriminate. Qed.

  Theorem l2_merr :
    MErr V2 idF ((None, None), [])
      [Build_ThreadEvent t0 (@InvEv E_2lock 0 (AcqX t0)); Build_ThreadEvent t0 (@InvEv E_2lock 1 RelY)].
  Proof.
    exists [OverlayEvent (Build_ThreadEvent t0 (@InvEv E_2lock 0 (AcqX t0)));
            OverlayEvent (Build_ThreadEvent t0 (@InvEv E_2lock 1 RelY))], (l2c2 V2 ((None, None), [])), (t0, 1), RelY.
    split; [exact (l2_exec V2 ((None, None), [])) |].
    split; [reflexivity | exact (l2c2_err V2 ((None, None), []) l2_err0)].
  Qed.

  Corollary l2_licensed :
    Licensed V2 ((None, None), [])
      [Build_ThreadEvent t0 (@InvEv E_2lock 0 (AcqX t0)); Build_ThreadEvent t0 (@InvEv E_2lock 1 RelY)].
  Proof.
    exact (proj2 (proj1 (rcomplin_err_iff idF V2 ((None, None), []) V2 ((None, None), [])) l2_complin_err_rlhl) _ l2_merr).
  Qed.

  (** The relation [RSim] of the RLHL proof of the copy-cat over the two
      locks relates the reordered error configuration to a possibility
      [PossOk v pool] whose pool holds both calls of [t0] at [ls_inv]:
      the older call [(t0, 0)] with [AcqX t0] and the newer call
      [(t0, 1)] with [RelY].  The configuration has a module error, and
      the newer call [(t0, 1)] takes [PossOk v pool] to [PossError] in
      one step. *)
  Theorem l2_rlhl_err_branch :
    exists v pool,
      RelaxedHoareGSim.RSim (Icc δ2 bad2) (Rcc δ2 bad2) (Gcc δ2 bad2) (l2c2 V2H (((None, None), []), []))
        (@PossOk E_2lock V2 v pool) /\
      @lin_lookup E_2lock (t0, 0) (ls_inv (F := E_2lock) (AcqX t0)) pool /\
      @lin_lookup E_2lock (t0, 1) (ls_inv (F := E_2lock) RelY) pool /\
      ~ NoModErr V2H (l2c2 V2H (((None, None), []), [])) /\
      poss_step_at V2 (t0, 1) (@PossOk E_2lock V2 v pool) PossError.
  Proof.
    destruct (cc_rsim_gsimerr δ2 bad2 bad2_pending l2_si l2_inj (None, None)) as (HE & H0).
    pose proof (proj1 (RelaxedHoareGSim.rlhl_rsim _ _ _ _ _ _ (cc_rlhl2 δ2 bad2 l2_si l2_inj (None, None)))) as HG.
    destruct (l2_err_branch V2H (((None, None), []), []) l2_err0h V2 _ _ HG HE H0) as (p2 & H2 & Hn & Hok & _).
    destruct Hok as (v & pool & ->). exists v, pool.
    pose proof (RelaxedHoareGSim.rs_inv _ _ _ _ _ H2) as HI.
    pose proof HI as HI'.
    destruct HI as (st & P & pool' & Hp & _ & _ & HJ & _).
    cbn in Hp. injection Hp as _ <-.
    pose proof (HJ t0) as HJ0.
    assert (Hg : RelaxedHoareInherit.gkops (fun _ => true) t0
                   (ps_ghost (sbwd δ2 bad2 δ2 bad2
                      (RelaxedHoareGSim.proj (l2c2 V2H (((None, None), []), [])) (@PossOk E_2lock V2 v pool)))) =
                 [((t0, 0), AcqX t0); ((t0, 1), RelY)]) by reflexivity.
    rewrite Hg in HJ0.
    assert (Hlk : forall k o, In (k, o) (RelaxedHoareInherit.inv_kops (fun o => o) t0 pool) -> lin_lookup k (ls_inv o) pool).
    { intros k o Hin. destruct (inv_kops_inv (fun o => o) t0 pool _ Hin) as ([et eh es] & o' & Hin' & Hs & Hk & Ho).
      cbn in Hs, Hk, Ho. subst es o'. rewrite <- Hk. exact Hin'. }
    split; [exact H2 |]. split; [apply Hlk; rewrite HJ0; left; reflexivity |].
    split; [apply Hlk; rewrite HJ0; right; left; reflexivity |].
    split; [exact Hn |].
    refine (ren_errobl_at δ2 bad2 δ2 bad2 (fun s => s) (fun o => o) l2_si bad2_pending _ _ _
              [@Build_ScheduledEvent E_2lock E_2lock (t0, 0) (Build_ThreadEvent t0 (@InvEv E_2lock 0 (AcqX t0)))]
              (@Build_ScheduledEvent E_2lock E_2lock (t0, 1) (Build_ThreadEvent t0 (@InvEv E_2lock 1 RelY))) []
              HI' eq_refl _ l2_err0h).
    constructor; [| constructor]. intros [_ Hb]. apply Hb. cbn. discriminate.
  Qed.


  (** ** Part F: [RsubPE] and the error-free condition [RsubP] *)

  (** Over a specification without [Error], [RsubPE] is the condition
      [RelaxedGSimSetComplete.RsubP]. *)
  Theorem rsubpe_rsubp {F : RelaxedSig.t} (VF : LTS F) (v0 : State VF) :
    (forall ev q, ~ Error VF ev q) -> (RsubPE VF v0 <-> RelaxedGSimSetComplete.RsubP VF v0).
  Proof. intros Hne. exact (rsubpe_noerr VF v0 Hne). Qed.

  (** A specification without [Error] that is invariant under renaming of
      call keys ([RelaxedGSimSetComplete.KeyRen]) satisfies [RsubPE]. *)
  Corollary keyren_rsubpe {F : RelaxedSig.t} (VF : LTS F) (v0 : State VF) :
    (forall ev q, ~ Error VF ev q) -> RelaxedGSimSetComplete.KeyRen VF v0 -> RsubPE VF v0.
  Proof.
    intros Hne Hk. apply (proj2 (rsubpe_rsubp VF v0 Hne)). exact (RelaxedGSimSetComplete.keyren_rsubp VF v0 Hk).
  Qed.

  (** The handle-dependent specification
      [RelaxedGSimSetComplete.HandleCounterexample.V0] has no [Error] and
      does not satisfy [RsubPE]: the copy-cat serves the overlay call
      [(t1, 1)] with the underlay handle [0]. *)
  Theorem handle_not_rsubpe : ~ RsubPE RelaxedGSimSetComplete.HandleCounterexample.V0 tt.
  Proof.
    intros H.
    pose proof (proj1 (rsubpe_rsubp RelaxedGSimSetComplete.HandleCounterexample.V0 tt (fun _ _ x => x)) H) as Hp.
    exact (RelaxedGSimSetComplete.HandleCounterexample.s_not_ptrace
             (Hp _ RelaxedGSimSetComplete.HandleCounterexample.s_rtrace)).
  Qed.

  (** The copy-cat over [HandleCounterexample.V0] meets [RCompLinErr]
      against [V0], and no error-aware set simulation relates its
      initial configuration to [{PossOk tt []}]. *)
  Corollary handle_cc_no_gsimseterr :
    RCompLinErr idF RelaxedGSimSetComplete.HandleCounterexample.V0 tt
      RelaxedGSimSetComplete.HandleCounterexample.V0 tt /\
    ~ exists S, GSimSetRelErr RelaxedGSimSetComplete.HandleCounterexample.V0
                  RelaxedGSimSetComplete.HandleCounterexample.V0 idF S /\
                S (initial_tagged_module RelaxedGSimSetComplete.HandleCounterexample.V0 tt)
                  (fun p => p = @PossOk _ RelaxedGSimSetComplete.HandleCounterexample.V0 tt []).
  Proof.
    split; [exact (rcomplin_err_refl RelaxedGSimSetComplete.HandleCounterexample.V0 tt) |].
    intros Hex. apply handle_not_rsubpe.
    apply (proj2 (rsubpe_iff_rlinpe RelaxedGSimSetComplete.HandleCounterexample.V0 tt)).
    exact (proj1 (gsimseterr_iff_rlinpe RelaxedGSimSetComplete.HandleCounterexample.V0
                    RelaxedGSimSetComplete.HandleCounterexample.V0 idF tt tt) Hex).
  Qed.

  (** Over [HandleCounterexample.V0] the error-aware set simulation is
      not complete for [RCompLinErr] ([gsimseterr_complete_iff_rsubpe]
      and [handle_not_rsubpe]). *)
  Corollary handle_gsimseterr_incomplete :
    ~ (forall (E : RelaxedSig.t) (VE : LTS E)
          (M : RelaxedModuleImpl E RelaxedGSimSetComplete.HandleCounterexample.F) (σ0 : State VE),
         RCompLinErr M VE σ0 RelaxedGSimSetComplete.HandleCounterexample.V0 tt ->
         exists S, GSimSetRelErr VE RelaxedGSimSetComplete.HandleCounterexample.V0 M S /\
           S (initial_tagged_module VE σ0)
             (fun p => p = @PossOk _ RelaxedGSimSetComplete.HandleCounterexample.V0 tt [])).
  Proof.
    intros H. apply handle_not_rsubpe.
    exact (proj2 (gsimseterr_complete_iff_rsubpe RelaxedGSimSetComplete.HandleCounterexample.V0 tt) H).
  Qed.


  (** ** Part G: an error excluded by a response dependency

      [GetT] returns the counter of [E_tk]; [RelN n] increments it.  The
      invocation of [RelN n] by any thread while the counter is below [n]
      is an [Error] of [EIe δtk bad_tk].  [Mtk] takes a ticket with
      [GetT] and announces it with [RelN]: the argument of [RelN] is the
      response of [GetT], and the tag of the [RelN] invocation depends on
      the handle of [GetT]. *)

  Inductive TkOp : Type := GetT | RelN (n : nat).

  Definition tk_ar (o : TkOp) : Type := match o with GetT => nat | RelN _ => unit end.

  Definition TkSig : Sig.t := {| Sig.op := TkOp; Sig.ar := tk_ar |}.

  Definition E_tk : RelaxedSig.t :=
    {| effect := TkSig; handle := nat; semi_independent := fun _ _ => False; mode := fun _ => Local |}.

  Definition δtk (s : nat) (o : Sig.op (RelaxedSig.effect E_tk)) : Sig.ar o -> nat -> Prop :=
    match o return tk_ar o -> nat -> Prop with
    | GetT => fun r s' => r = s /\ s' = s
    | RelN _ => fun _ s' => s' = S s
    end.

  Definition bad_tk (σ : nat * list (Op E_tk)) (t : tid) (o : Sig.op (RelaxedSig.effect E_tk)) : Prop :=
    match o with GetT => False | RelN n => fst σ < n end.

  Abbreviation VK := (EIe δtk bad_tk).

  Definition Mtk : RelaxedModuleImpl E_tk G1 :=
    fun op t =>
      match op return Prog E_tk (@Sig.ar GSig op) with
      | Go =>
          Future (E := E_tk) GetT (fun f => Wait f (fun n : nat =>
          Future (E := E_tk) (RelN n) (fun g => Wait g (fun _ => Ret tt))))
      end.

  Definition tk_ig (t : tid) (h : nat) (d : RelaxedSig.handle E_tk -> Prop) : TaggedEvent E_tk :=
    Build_TaggedEvent (Build_ThreadEvent t (@InvEv E_tk h GetT)) d.
  Definition tk_rg (t : tid) (h n : nat) (d : RelaxedSig.handle E_tk -> Prop) : TaggedEvent E_tk :=
    Build_TaggedEvent (Build_ThreadEvent t (@ResEv E_tk h GetT n)) d.
  Definition tk_ir (t : tid) (h n : nat) (d : RelaxedSig.handle E_tk -> Prop) : TaggedEvent E_tk :=
    Build_TaggedEvent (Build_ThreadEvent t (@InvEv E_tk h (RelN n))) d.
  Definition tk_rr (t : tid) (h n : nat) : TaggedEvent E_tk :=
    Build_TaggedEvent (Build_ThreadEvent t (@ResEv E_tk h (RelN n) tt)) no_deps.

  Definition RespOnly (l : list (TaggedEvent E_tk)) : Prop :=
    Forall (fun m => RelaxedHoareDag.is_response (untag m)) l.

  (** The method traces of [Mtk Go t]: the invocation of [GetT], its
      response [n], the invocation of [RelN n] whose tag depends on the
      handle of [GetT], then responses. *)
  Definition TkTr (t : tid) (l : list (TaggedEvent E_tk)) : Prop :=
    exists h0 d0 n d1 h1 d rest,
      l = tk_ig t h0 d0 :: tk_rg t h0 n d1 :: tk_ir t h1 n d :: rest /\ d h0 /\ RespOnly rest.

  (** *** The method traces of [Mtk] *)

  Definition ref_val {A : Type} (f : FutureRef E_tk A) : A -> option nat :=
    match f in FutureRef _ A0 return A0 -> option nat with
    | MkFutureRef o h =>
        match o return @Sig.ar (RelaxedSig.effect E_tk) o -> option nat with
        | GetT => fun r => Some r
        | RelN _ => fun _ => None
        end
    end.

  Definition cell_val (c : FutureCell E_tk) : option nat :=
    match c with Resolved o r => ref_val (MkFutureRef o 0) r | Pending _ => None end.

  Definition tkP2 (n : nat) (p : Prog E_tk unit) : Prop :=
    match p with
    | Future o k => o = RelN n /\ forall h, RelaxedHoareChecks.NoFut (k (MkFutureRef o h))
    | _ => False
    end.

  Definition tkP1 (h0 : nat) (p : Prog E_tk unit) : Prop :=
    match p with
    | @Wait _ _ A f k =>
        future_handle f = h0 /\ future_op f = GetT /\ forall x n, ref_val f x = Some n -> tkP2 n (k x)
    | _ => False
    end.

  Definition tkP0 (p : Prog E_tk unit) : Prop :=
    match p with
    | Future o k => o = GetT /\ forall h, tkP1 h (k (MkFutureRef o h))
    | _ => False
    end.

  Lemma resolve_pending {E : RelaxedSig.t} h op ret (H H' : FutureStore E) :
    resolve_store h op ret H H' -> In (Build_FutureEntry h (Pending op)) H.
  Proof. induction 1; [left; reflexivity | right; assumption]. Qed.

  Lemma resolve_one {E : RelaxedSig.t} h op ret h' o (H' : FutureStore E) :
    resolve_store h op ret [Build_FutureEntry h' (Pending o)] H' -> H' = [Build_FutureEntry h (Resolved op ret)].
  Proof.
    intros Hr. remember [Build_FutureEntry h' (Pending o)] as H eqn:HH.
    destruct Hr as [tail | h'' cell H0 H0' Hneq Hres].
    - injection HH; intros; subst. reflexivity.
    - injection HH; intros; subst. inversion Hres.
  Qed.

  Lemma tk2_trace t h0 n c tr c' :
    program_execution_tagged t c tr c' ->
    pc_futures c = [Build_FutureEntry h0 (@Resolved E_tk GetT n)] -> tkP2 n (pc_prog c) ->
    RelaxedHoareChecks.is_ret (pc_prog c') ->
    exists h1 d rest, tr = tk_ir t h1 n d :: rest /\ d h0 /\ RespOnly rest.
  Proof.
    induction 1 as [c | c1 c2 c3 tr Hstep Hexec IH | c1 c2 c3 m tr Hstep Hexec IH]; intros Hs Hv Hr.
    - exfalso. destruct c as [p H]. cbn in Hv, Hr. destruct p; cbn in Hv, Hr; tauto.
    - exfalso. remember (@TSilent E_tk) as a eqn:Ha.
      destruct Hstep as [op k h H Hfresh | op deps k h H Hfresh | op h ret k H Hres
                        | op h ret k H H' Hres | op h ret p H H' Hres | p H];
        cbn in Hv; try discriminate Ha; destruct Hv.
    - remember (TEmit m) as a eqn:Ha.
      destruct Hstep as [op k h H Hfresh | op deps k h H Hfresh | op h ret k H Hres
                        | op h ret k H H' Hres | op h ret p H H' Hres | p H];
        cbn in Hs, Hv; try discriminate Ha; try (destruct Hv; fail).
      + destruct Hv as [-> Hn]. injection Ha as <-. subst H.
        exists h, (resolved_in [Build_FutureEntry h0 (@Resolved E_tk GetT n)]), tr.
        split; [reflexivity |]. split.
        * exists GetT, n. left. reflexivity.
        * exact (RelaxedHoareChecks.nofut_exec t _ _ _ Hexec (Hn h)).
      + exfalso. subst H. destruct (resolve_pending _ _ _ _ _ Hres) as [He | []]. discriminate He.
  Qed.

  Lemma tk1r_trace t h0 n c tr c' :
    program_execution_tagged t c tr c' ->
    pc_futures c = [Build_FutureEntry h0 (@Resolved E_tk GetT n)] -> tkP1 h0 (pc_prog c) ->
    RelaxedHoareChecks.is_ret (pc_prog c') ->
    exists h1 d rest, tr = tk_ir t h1 n d :: rest /\ d h0 /\ RespOnly rest.
  Proof.
    induction 1 as [c | c1 c2 c3 tr Hstep Hexec IH | c1 c2 c3 m tr Hstep Hexec IH]; intros Hs Hv Hr.
    - exfalso. destruct c as [p H]. cbn in Hv, Hr. destruct p; cbn in Hv, Hr; tauto.
    - remember (@TSilent E_tk) as a eqn:Ha.
      destruct Hstep as [op k h H Hfresh | op deps k h H Hfresh | op h ret k H Hres
                        | op h ret k H H' Hres | op h ret p H H' Hres | p H];
        cbn in Hs, Hv; try discriminate Ha; try (destruct Hv; fail).
      destruct Hv as (-> & Hop & Hk). subst op H. destruct Hres as [He | []].
      apply (f_equal (fun x => cell_val (fe_cell E_tk x))) in He. cbn in He. injection He as He. subst ret.
      exact (tk2_trace t h0 n _ _ _ Hexec eq_refl (Hk n n eq_refl) Hr).
    - remember (TEmit m) as a eqn:Ha.
      destruct Hstep as [op k h H Hfresh | op deps k h H Hfresh | op h ret k H Hres
                        | op h ret k H H' Hres | op h ret p H H' Hres | p H];
        cbn in Hs, Hv; try discriminate Ha; try (destruct Hv; fail).
      all: exfalso; subst H; destruct (resolve_pending _ _ _ _ _ Hres) as [He | []]; discriminate He.
  Qed.

  Lemma tk1_trace t h0 c tr c' :
    program_execution_tagged t c tr c' ->
    pc_futures c = [Build_FutureEntry h0 (@Pending E_tk GetT)] -> tkP1 h0 (pc_prog c) ->
    RelaxedHoareChecks.is_ret (pc_prog c') ->
    exists n d1 h1 d rest, tr = tk_rg t h0 n d1 :: tk_ir t h1 n d :: rest /\ d h0 /\ RespOnly rest.
  Proof.
    induction 1 as [c | c1 c2 c3 tr Hstep Hexec IH | c1 c2 c3 m tr Hstep Hexec IH]; intros Hs Hv Hr.
    - exfalso. destruct c as [p H]. cbn in Hv, Hr. destruct p; cbn in Hv, Hr; tauto.
    - exfalso. remember (@TSilent E_tk) as a eqn:Ha.
      destruct Hstep as [op k h H Hfresh | op deps k h H Hfresh | op h ret k H Hres
                        | op h ret k H H' Hres | op h ret p H H' Hres | p H];
        cbn in Hs, Hv; try discriminate Ha; try (destruct Hv; fail).
      subst H. destruct Hres as [He | []]. discriminate He.
    - remember (TEmit m) as a eqn:Ha.
      destruct Hstep as [op k h H Hfresh | op deps k h H Hfresh | op h ret k H Hres
                        | op h ret k H H' Hres | op h ret p H H' Hres | p H];
        cbn in Hs, Hv; try discriminate Ha; try (destruct Hv; fail).
      + injection Ha as <-. destruct Hv as (-> & Hop & Hk). subst op H.
        pose proof (resolve_one _ _ _ _ _ _ Hres) as ->.
        destruct (tk2_trace t h0 ret _ _ _ Hexec eq_refl (Hk ret ret eq_refl) Hr) as (h1 & d & rest & -> & Hd & Hrest).
        exists ret, no_deps, h1, d, rest. split; [reflexivity | split; assumption].
      + injection Ha as <-. subst H.
        destruct (resolve_pending _ _ _ _ _ Hres) as [He | []].
        injection He as Hh Ho. subst h op.
        pose proof (resolve_one _ _ _ _ _ _ Hres) as ->.
        destruct (tk1r_trace t h0 ret _ _ _ Hexec eq_refl Hv Hr) as (h1 & d & rest & -> & Hd & Hrest).
        exists ret, no_deps, h1, d, rest. split; [reflexivity | split; assumption].
  Qed.

  Lemma tk0_trace t c tr c' :
    program_execution_tagged t c tr c' -> pc_futures c = [] -> tkP0 (pc_prog c) ->
    RelaxedHoareChecks.is_ret (pc_prog c') -> TkTr t tr.
  Proof.
    induction 1 as [c | c1 c2 c3 tr Hstep Hexec IH | c1 c2 c3 m tr Hstep Hexec IH]; intros Hs Hv Hr.
    - exfalso. destruct c as [p H]. cbn in Hv, Hr. destruct p; cbn in Hv, Hr; tauto.
    - exfalso. remember (@TSilent E_tk) as a eqn:Ha.
      destruct Hstep as [op k h H Hfresh | op deps k h H Hfresh | op h ret k H Hres
                        | op h ret k H H' Hres | op h ret p H H' Hres | p H];
        cbn in Hv; try discriminate Ha; destruct Hv.
    - remember (TEmit m) as a eqn:Ha.
      destruct Hstep as [op k h H Hfresh | op deps k h H Hfresh | op h ret k H Hres
                        | op h ret k H H' Hres | op h ret p H H' Hres | p H];
        cbn in Hs, Hv; try discriminate Ha; try (destruct Hv; fail).
      + injection Ha as <-. destruct Hv as [-> Hk]. subst H.
        destruct (tk1_trace t h _ _ _ Hexec eq_refl (Hk h) Hr) as (n & d1 & h1 & d & rest & -> & Hd & Hrest).
        exists h, (@resolved_in E_tk []), n, d1, h1, d, rest. split; [reflexivity | split; assumption].
      + exfalso. subst H. destruct (resolve_pending _ _ _ _ _ Hres).
  Qed.

  Lemma mtk_tr t tr r : program_produces_tagged t (Mtk Go t) tr r -> TkTr t tr.
  Proof.
    intros (c' & Hexec & Hterm). apply (tk0_trace t _ tr c' Hexec eq_refl).
    - cbn. split; [reflexivity |]. intros h. cbn. split; [reflexivity |]. split; [reflexivity |].
      intros x n Hx. cbn in Hx. injection Hx as <-. cbn. split; [reflexivity |]. intros h' y. exact Logic.I.
    - destruct Hterm. exact Logic.I.
  Qed.

  (** *** The proof of [Mtk] with the per-call error clause *)

  Definition op_val (x : Op E_tk) : option nat :=
    match op_op x as o return @Sig.ar (RelaxedSig.effect E_tk) o -> option nat with
    | GetT => fun r => Some r
    | RelN _ => fun _ => None
    end (op_ret x).

  (** Every pending [GetT] of the underlay state returns at most the
      counter. *)
  Definition TkInv (σ : nat * list (Op E_tk)) : Prop :=
    forall x n, In x (snd σ) -> op_val x = Some n -> n <= fst σ.

  Lemma tkinv_step ev (σ σ' : nat * list (Op E_tk)) :
    TkInv σ -> RelaxedHoareSpec.ei_step δtk ev σ σ' -> TkInv σ' /\ fst σ <= fst σ'.
  Proof.
    intros Hi Hst. destruct ev as [t [h o | h o r]]; unfold RelaxedHoareSpec.ei_step in Hst; cbn in Hst.
    - destruct Hst as (r & st' & Hd & ->). destruct o as [| n]; cbn in Hd.
      + destruct Hd as [-> ->]. split; [| apply le_n].
        intros x m [<- | Hx] Hm; cbn in Hm |- *.
        * injection Hm as Hm. subst m. apply le_n.
        * exact (Hi x m Hx Hm).
      + subst st'. split; [| apply le_S, le_n].
        intros x m [<- | Hx] Hm; cbn in Hm |- *.
        * discriminate Hm.
        * apply le_S. exact (Hi x m Hx Hm).
    - destruct Hst as (P1 & P2 & HP & ->). split; [| apply le_n].
      intros x m Hx Hm. cbn in Hx |- *. apply (Hi x m); [| exact Hm].
      rewrite HP. apply in_app_or in Hx as [Hx | Hx]; apply in_or_app; [left | right; right]; exact Hx.
  Qed.

  Lemma tk_rg_le t h n (σ σ' : nat * list (Op E_tk)) :
    TkInv σ -> RelaxedHoareSpec.ei_step δtk (Build_ThreadEvent t (@ResEv E_tk h GetT n)) σ σ' -> n <= fst σ'.
  Proof.
    intros Hi Hst. unfold RelaxedHoareSpec.ei_step in Hst. cbn in Hst. destruct Hst as (P1 & P2 & HP & ->).
    cbn. apply (Hi (@Build_Op E_tk (t, h) GetT n)); [| reflexivity].
    rewrite HP. apply in_or_app. right. left. reflexivity.
  Qed.

  (** The remaining trace of a call: [TkTr], or the trace after the
      invocation of [GetT], or after its response (the announced ticket
      is at most the counter), or responses. *)
  Definition TkA (t : tid) (l : list (TaggedEvent E_tk)) (s : nat) : Prop :=
    TkTr t l \/
    (exists h0 n d1 h1 d rest, l = tk_rg t h0 n d1 :: tk_ir t h1 n d :: rest /\ d h0 /\ RespOnly rest) \/
    (exists h1 n d rest, l = tk_ir t h1 n d :: rest /\ n <= s /\ RespOnly rest) \/
    RespOnly l.

  Lemma tka_mono t l s s' : TkA t l s -> s <= s' -> TkA t l s'.
  Proof.
    intros [H | [H | [(h1 & n & d & rest & Hl & Hn & Hr) | H]]] Hle.
    - left. exact H.
    - right. left. exact H.
    - right. right. left. exists h1, n, d, rest. split; [exact Hl | split; [lia | exact Hr]].
    - right. right. right. exact H.
  Qed.

  Lemma split1 {A : Type} (a : A) rest pre m post :
    a :: rest = pre ++ m :: post ->
    (pre = [] /\ m = a /\ post = rest) \/ (exists r1, pre = a :: r1 /\ rest = r1 ++ m :: post).
  Proof.
    intros H. destruct pre as [| x1 r1]; cbn in H; injection H; intros; subst.
    - left. split; [reflexivity | split; reflexivity].
    - right. exists r1. split; reflexivity.
  Qed.

  Lemma split2 {A : Type} (a b : A) rest pre m post :
    a :: b :: rest = pre ++ m :: post ->
    (pre = [] /\ m = a /\ post = b :: rest) \/ (pre = [a] /\ m = b /\ post = rest) \/
    (exists r1, pre = a :: b :: r1 /\ rest = r1 ++ m :: post).
  Proof.
    intros H. destruct pre as [| x1 [| x2 r1]]; cbn in H; injection H; intros; subst.
    - left. split; [reflexivity | split; reflexivity].
    - right. left. split; [reflexivity | split; reflexivity].
    - right. right. exists r1. split; reflexivity.
  Qed.

  Lemma split3 {A : Type} (a b c : A) rest pre m post :
    a :: b :: c :: rest = pre ++ m :: post ->
    (pre = [] /\ m = a /\ post = b :: c :: rest) \/ (pre = [a] /\ m = b /\ post = c :: rest) \/
    (pre = [a; b] /\ m = c /\ post = rest) \/ (exists r1, pre = a :: b :: c :: r1 /\ rest = r1 ++ m :: post).
  Proof.
    intros H. destruct pre as [| x1 [| x2 [| x3 r1]]]; cbn in H; injection H; intros; subst.
    - left. split; [reflexivity | split; reflexivity].
    - right. left. split; [reflexivity | split; reflexivity].
    - right. right. left. split; [reflexivity | split; reflexivity].
    - right. right. right. exists r1. split; reflexivity.
  Qed.

  Lemma resp_split pre m post :
    RespOnly (pre ++ m :: post) -> RespOnly (pre ++ post) /\ RelaxedHoareDag.is_response (untag m).
  Proof.
    intros H. apply Forall_app in H as [H1 H2]. inversion H2 as [| x l Hm Hp]; subst.
    split; [apply Forall_app; split; assumption | exact Hm].
  Qed.

  Lemma resp_noerr m (σ : nat * list (Op E_tk)) :
    RelaxedHoareDag.is_response (untag m) -> ~ Error VK (untag m) σ.
  Proof. destruct m as [[mt [mh mo | mh mo mr]] md]; cbn; tauto. Qed.

  Lemma tka_noerr t pre m post (σ : nat * list (Op E_tk)) :
    TkA t (pre ++ m :: post) (fst σ) -> local_frontier pre m -> ~ Error VK (untag m) σ.
  Proof.
    intros HA Hfr.
    destruct HA as [(h0 & d0 & n & d1 & h1 & d & rest & Hl & Hd & Hr)
                   | [(h0 & n & d1 & h1 & d & rest & Hl & Hd & Hr) | [(h1 & n & d & rest & Hl & Hn & Hr) | Hr]]].
    - destruct (split3 _ _ _ _ _ _ _ (eq_sym Hl)) as [(-> & -> & ->) | [(-> & -> & ->) | [(-> & -> & ->) | (r1 & -> & ->)]]].
      + cbn. tauto.
      + cbn. tauto.
      + exfalso. inversion Hfr as [| x l Hx _]. apply Hx. cbn. intros [].
      + apply resp_noerr. exact (proj2 (resp_split _ _ _ Hr)).
    - destruct (split2 _ _ _ _ _ _ (eq_sym Hl)) as [(-> & -> & ->) | [(-> & -> & ->) | (r1 & -> & ->)]].
      + cbn. tauto.
      + exfalso. inversion Hfr as [| x l Hx _]. apply Hx. exact Hd.
      + apply resp_noerr. exact (proj2 (resp_split _ _ _ Hr)).
    - destruct (split1 _ _ _ _ _ (eq_sym Hl)) as [(-> & -> & ->) | (r1 & -> & ->)].
      + cbn. lia.
      + apply resp_noerr. exact (proj2 (resp_split _ _ _ Hr)).
    - apply resp_noerr. exact (proj2 (resp_split _ _ _ Hr)).
  Qed.

  Lemma tka_step t pre m post (σ σ' : nat * list (Op E_tk)) :
    TkA t (pre ++ m :: post) (fst σ) -> local_frontier pre m -> TkInv σ ->
    RelaxedHoareSpec.ei_step δtk (untag m) σ σ' -> TkA t (pre ++ post) (fst σ').
  Proof.
    intros HA Hfr Hi Hst. pose proof (proj2 (tkinv_step _ _ _ Hi Hst)) as Hmono.
    destruct HA as [(h0 & d0 & n & d1 & h1 & d & rest & Hl & Hd & Hr)
                   | [(h0 & n & d1 & h1 & d & rest & Hl & Hd & Hr) | [(h1 & n & d & rest & Hl & Hn & Hr) | Hr]]].
    - destruct (split3 _ _ _ _ _ _ _ (eq_sym Hl)) as [(-> & -> & ->) | [(-> & -> & ->) | [(-> & -> & ->) | (r1 & -> & ->)]]].
      + right. left. exists h0, n, d1, h1, d, rest. split; [reflexivity | split; assumption].
      + exfalso. inversion Hfr as [| x l Hx _]. apply Hx. cbn. reflexivity.
      + exfalso. inversion Hfr as [| x l Hx _]. apply Hx. cbn. intros [].
      + left. exists h0, d0, n, d1, h1, d, (r1 ++ post).
        split; [reflexivity | split; [exact Hd | exact (proj1 (resp_split _ _ _ Hr))]].
    - destruct (split2 _ _ _ _ _ _ (eq_sym Hl)) as [(-> & -> & ->) | [(-> & -> & ->) | (r1 & -> & ->)]].
      + right. right. left. exists h1, n, d, rest.
        split; [reflexivity | split; [exact (tk_rg_le t h0 n σ σ' Hi Hst) | exact Hr]].
      + exfalso. inversion Hfr as [| x l Hx _]. apply Hx. exact Hd.
      + right. left. exists h0, n, d1, h1, d, (r1 ++ post).
        split; [reflexivity | split; [exact Hd | exact (proj1 (resp_split _ _ _ Hr))]].
    - destruct (split1 _ _ _ _ _ (eq_sym Hl)) as [(-> & -> & ->) | (r1 & -> & ->)].
      + right. right. right. exact Hr.
      + right. right. left. exists h1, n, d, (r1 ++ post).
        split; [reflexivity | split; [lia | exact (proj1 (resp_split _ _ _ Hr))]].
    - right. right. right. exact (proj1 (resp_split _ _ _ Hr)).
  Qed.

  Definition Itk : Assn VK VG := fun s =>
    exists v pool, ps_poss s = PossOk v pool /\ PoolOK v pool /\ TkInv (ps_mem s).

  Definition Rtk (k : CallKey G1) : PRel VK VG := fun s s' =>
    RelaxedHoareChecks.keeps k (poolof (ps_poss s)) (poolof (ps_poss s')) /\ fst (ps_mem s) <= fst (ps_mem s').

  Definition Gtk (k : CallKey G1) : PRel VK VG := fun s s' =>
    (forall k', k' <> k -> RelaxedHoareChecks.keeps k' (poolof (ps_poss s)) (poolof (ps_poss s'))) /\
    fst (ps_mem s) <= fst (ps_mem s').

  Definition Atk (k : CallKey G1) (l : list (TaggedEvent E_tk)) : Assn VK VG := fun s =>
    RelaxedHoareChecks.KPhase k Go (poolof (ps_poss s)) /\ TkA (fst k) l (fst (ps_mem s)).

  Lemma mtk_semE t op : MethodSemE Itk Rtk Gtk Mtk t op.
  Proof.
    destruct op. intros h tr ret Hprod.
    pose proof (mtk_tr t tr ret Hprod) as Htr.
    exists (Atk (t, h)). split.
    - constructor; [constructor |].
      + intros pre m post Hfr σ p γ γ' _ [Hph HA] HI σ' Hst.
        destruct HI as (v & pool & Hp & Hpool & Hi).
        destruct (tkinv_step _ _ _ Hi Hst) as [Hi' Hmono].
        exists p. split; [apply rt_refl |].
        split; [split; [exact Hph | exact (tka_step t pre m post σ σ' HA Hfr Hi Hst)] |].
        split; [exists v, pool; split; [exact Hp | split; [exact Hpool | exact Hi']] |].
        split; [intros k' _; apply RelaxedHoareChecks.keeps_refl | exact Hmono].
      + intros l s s' [Hph HA] [HR Hle] _.
        split; [exact (RelaxedHoareChecks.keeps_phase _ _ _ _ HR Hph) | exact (tka_mono _ _ _ _ HA Hle)].
      + intros s [Hph _] HI _. destruct HI as (v & pool & Hp & Hpool & Hi).
        rewrite Hp in Hph. cbn in Hph. destruct ret.
        destruct (linretG (t, h) v pool Hpool Hph) as (v' & pool' & Hps & Hl & Hpool' & Hkeep).
        exists (PossOk v' pool'). split; [rewrite Hp; exact Hps |].
        split; [exists v', pool'; split; [reflexivity | exact Hl] |].
        split; [exists v', pool'; split; [reflexivity | split; [exact Hpool' | exact Hi]] |].
        split; [apply r_step; split; [intros k' Hk'; rewrite Hp; exact (Hkeep k' Hk') | apply le_n] |].
        intros p2 Hret. destruct (poss_return_inv VG _ _ _ _ _ _ Hret) as (v1 & pool1 & pool2 & Heq & -> & Hrem).
        injection Heq as <- <-. exists v', pool2. split; [reflexivity |].
        split; [exact (poolok_remove _ _ _ _ _ Hpool' Hrem) | exact Hi].
      + intros pre m post Hfr σ p γ γ' _ [_ HA] _ Herr. exfalso. exact (tka_noerr t pre m post σ HA Hfr Herr).
    - intros σ p γ p' HI Hpi. destruct HI as (v & pool & Hp & Hpool & Hi). cbn in Hp. subst p.
      destruct (poss_invoke_ok_inv VG _ _ _ _ _ _ Hpi) as (Hfr & ->). split.
      + exists v, (make_lin_entry (t, h) (ls_inv (F := G1) Go) :: pool). split; [reflexivity |].
        split; [exact (poolok_invoke v pool (t, h) Hpool Hfr) | exact Hi].
      + split; [left; left; reflexivity | left; exact Htr].
  Qed.

  (** [Mtk] has an RLHL proof with the per-call error clause. *)
  Theorem mtk_rlhl2e : RLHL2HypsE Itk Rtk Gtk Mtk (0, []) (tt, []).
  Proof.
    apply rlhl2hypsE_intro.
    - exact mtk_semE.
    - intros k k' s s' Hne [HG Hle]. split; [exact (HG k' (not_eq_sym Hne)) | exact Hle].
    - intros k k' op tr ret s p' Hne _ HI Hpi. destruct HI as (v & pool & Hp & _ & _). rewrite Hp in Hpi.
      destruct (poss_invoke_ok_inv VG _ _ _ _ _ _ Hpi) as (Hfr & ->). unfold Rtk. rewrite Hp. cbn.
      split; [intros ls Hl; left; right; exact Hl | apply le_n].
    - intros k k' op r s p2 Hne HI Hret _. destruct HI as (v & pool & Hp & _ & _). rewrite Hp in Hret.
      destruct (poss_return_inv VG _ _ _ _ _ _ Hret) as (v1 & pool1 & pool2 & Heq & -> & Hrem).
      injection Heq as <- <-. unfold Rtk. rewrite Hp. cbn. destruct k as [t h].
      split; [exact (RelaxedHoareChecks.keeps_remove_other k' (t, h) _ _ _ Hrem (not_eq_sym Hne)) | apply le_n].
    - intros s (v & pool & Hp & (Hwf & _) & _). exists v, pool. split; [exact Hp | exact Hwf].
    - exists (tt, []), []. split; [reflexivity |]. split; [split; [constructor | intros k []] |]. intros x n [].
  Qed.

  Theorem mtk_complin_err : RCompLinErr Mtk VK (0, []) VG (tt, []).
  Proof. exact (rlhlE_complinerr Itk Rtk Gtk Mtk _ _ mtk_rlhl2e). Qed.

  (** Every complete overlay trace of [Mtk] over [EIe δtk bad_tk] is
      relaxed-linearizable to [seq_legal δG tt]. *)
  Corollary mtk_rel_lin s :
    MTraces VK Mtk (0, []) s -> PrefixView.complete s ->
    rel_lin (@PrefixView.sel G1) s (semi_independent G1) (RelaxedHoareSpec.seq_legal δG tt).
  Proof.
    exact (RelaxedHoareCompLinSpec.complin_ei_rel_lin (F := G1) δG tt Mtk VK (0, [])
             (rcomplin_of_err Mtk VK (0, []) VG (tt, []) (fun _ _ x => x) mtk_complin_err) s).
  Qed.

  (** *** No invariant of [Mtk] meets the state-level obligation *)

  (** The method trace of [Mtk Go t] whose [GetT] returns [n]. *)
  Definition ktr (t : tid) (n : nat) : list (TaggedEvent E_tk) :=
    [tk_ig t 0 (resolved_in (@empty_store E_tk)); tk_rg t 0 n no_deps;
     tk_ir t 1 n (resolved_in [@Build_FutureEntry E_tk 0 (@Resolved E_tk GetT n)]); tk_rr t 1 n].

  Lemma mtk_produces t n : program_produces_tagged t (Mtk Go t) (ktr t n) tt.
  Proof.
    eexists. split.
    - unfold ktr, initial_program.
      eapply tagged_execution_emit; [apply (tagged_future (E := E_tk) t GetT _ 0); intros [] |].
      eapply tagged_execution_emit; [apply (tagged_wait_pending (E := E_tk) t GetT 0 n); apply resolve_here |].
      eapply tagged_execution_emit;
        [apply (tagged_future (E := E_tk) t (RelN n) _ 1); cbn; intros [H | []]; discriminate H |].
      eapply tagged_execution_emit; [apply (tagged_wait_pending (E := E_tk) t (RelN n) 1 tt); apply resolve_here |].
      apply tagged_execution_refl.
    - constructor. repeat constructor.
  Qed.

  Definition kq (m : TaggedEvent E_tk) : TaggedScheduledEvent E_tk G1 := @Build_TaggedScheduledEvent E_tk G1 (t0, 0) m.

  Definition kir1 : TaggedEvent E_tk := tk_ir t0 1 1 (resolved_in [@Build_FutureEntry E_tk 0 (@Resolved E_tk GetT 1)]).

  (** The call [(t0, 0)] has scheduled the trace whose [GetT] returns
      [1]. *)
  Definition kc1 : @TaggedModuleConfig E_tk G1 VK :=
    @Build_TaggedModuleConfig E_tk G1 VK (0, []) [@Build_CallEntry G1 t0 0 (@ActiveCall G1 Go tt)]
      (@schedule_trace_tagged E_tk G1 (t0, 0) (ktr t0 1)) (invocation_keys (map untag (ktr t0 1))).

  (** The invocation of [GetT] has been emitted (it returns [0]); the
      invocation of [RelN 1] is the one pending invocation of the
      queue. *)
  Definition kc2 : @TaggedModuleConfig E_tk G1 VK :=
    @Build_TaggedModuleConfig E_tk G1 VK (0, [@Build_Op E_tk (t0, 0) GetT 0])
      [@Build_CallEntry G1 t0 0 (@ActiveCall G1 Go tt)]
      [kq (tk_rg t0 0 1 no_deps); kq kir1; kq (tk_rr t0 1 1)] (invocation_keys (map untag (ktr t0 1))).

  Lemma kstep1 :
    module_step_tagged VK Mtk (OverlayEvent (Build_ThreadEvent t0 (@InvEv G1 0 Go)))
      (initial_tagged_module VK (0, [])) kc1.
  Proof.
    apply (tagged_invoke VK Mtk t0 0 Go (0, []) [] [] [] (ktr t0 1) tt).
    - intros [].
    - exact (mtk_produces t0 1).
    - split; cbn.
      + repeat constructor; cbn; intros Hin; repeat destruct Hin as [Hin | Hin]; try discriminate Hin; exact Hin.
      + intros key _ [].
  Qed.

  Lemma kstep2 : module_step_tagged VK Mtk (UnderlayEvent (Build_ThreadEvent t0 (@InvEv E_tk 0 GetT))) kc1 kc2.
  Proof.
    apply (tagged_underlay VK Mtk (kq (tk_ig t0 0 (resolved_in (@empty_store E_tk)))) (0, [])
             (0, [@Build_Op E_tk (t0, 0) GetT 0])).
    - apply tagged_select_here.
    - cbn. exists 0, 0. split; [split; reflexivity | reflexivity].
  Qed.

  (** For every [RLHL2Hyps] proof of [Mtk], the invariant violates the
      state-level obligation [RLHLErrObl]: the relation [RSim] relates
      [kc2], whose ghost holds the invocation of [RelN 1] with no
      blocking ghost entry before it, and this invocation is an [Error]
      of the underlay state, while [EI δG] has no [Error]. *)
  Theorem mtk_not_errobl (I : Assn VK VG) (R G : CallKey G1 -> PRel VK VG) :
    RLHL2Hyps I R G Mtk (0, []) (tt, []) -> ~ RLHLErrObl I.
  Proof.
    intros HH [Hno].
    destruct (RelaxedHoareGSim.rlhl_rsim _ _ _ _ _ _ HH) as (HS & H0).
    destruct (HS _ _ H0) as (_ & Hinv & _ & _).
    destruct (Hinv _ _ _ _ kstep1) as (p1 & _ & H1).
    destruct (HS _ _ H1) as (_ & _ & Hund & _).
    destruct (Hund _ _ kstep2) as (p2 & _ & H2).
    destruct (HS _ _ H2) as ((v & pool & ->) & _).
    destruct H2 as [HI _ _ _].
    apply (poss_steps_error_noerr VG v pool (fun _ _ x => x)).
    refine (Hno _ _ _ [] (untag_scheduled (kq kir1)) [] HI _ (Forall_nil _) _).
    - reflexivity.
    - cbn. lia.
  Qed.

  (** [Mtk] meets [RCompLinErr] by an RLHL proof with the per-call
      error clause, and no RLHL proof of [Mtk] meets the state-level
      obligation. *)
  Corollary mtk_percall_not_statelevel :
    RLHL2HypsE Itk Rtk Gtk Mtk (0, []) (tt, []) /\ RCompLinErr Mtk VK (0, []) VG (tt, []) /\
    forall (I : Assn VK VG) (R G : CallKey G1 -> PRel VK VG), RLHL2Hyps I R G Mtk (0, []) (tt, []) -> ~ RLHLErrObl I.
  Proof. split; [exact mtk_rlhl2e | split; [exact mtk_complin_err | exact mtk_not_errobl]]. Qed.

End RelaxedErrInstances.
