(** * RelaxedHoareSLLRAInvLog: the RLHL SeqLock over per-instance LRA
      memory, over the history presentation [EIhlv δS]

    Plan: [.rocq-review/tasks/RLHL-seqlock-lra.md] §2 ("Presentation":
    the derivations run over [EIhlv δS := Log (EIhl δS)], overlay
    [EI δF]) and §4 step 4.  This file ports [RelaxedHoareSL2InvLog] to
    the program of [RelaxedHoareSLLRAProg] and the invariant of
    [RelaxedHoareSLLRAInv].  It is built on [RelaxedHoareLog] (the
    lifting kit), [RelaxedHoareSLLRAInv] ([Isl]/[Rsl]/[Gsl]/[Osl]/[Qsl],
    [Qrd]/[Qop], the Part 6-7 kits) and [RelaxedHoareSLLRAProg] (program,
    [M2w], [slx]).  No definition of those files is changed; this file
    only adds.  It states the premises (a), (b) of the assembly and the
    targets, proves the assembly, and discharges the [div] case of a
    write ([sllra_write_other_provable_v]).  [RelaxedHoareSLLRAWrite]
    discharges premise (b) ([write_provable]), and
    [RelaxedHoareSLLRARead] premise (a) ([read_provable_v]) and the main
    theorem [sllra_main].

    ** Part 1: the definitions over [EIhlv]
    Proof state [((((m, U), used), log), PossOk (A, Pf) P, γ)].
    [IslV := liftIV δS δF (Isl si tw)], [RslV := liftGLk (Rsl si)],
    [GslV := liftGLk (Gsl si)], [QslV]/[QrdV]/[QopV := liftA …]: the
    combinators of [RelaxedHoareLog.rlhl2_eihlv_of_provable].  The
    footprint [Osl tw] is reused unchanged.  [islV_base], [islV_logok],
    [islV_intro].

    ** Part 2: side fields and method premises, transferred
    [gslV_rslV], [invoke_rely_v], [return_rely_v], [isl_ok_v],
    [isl_init_v], [isl_postinvoke_v] ([mp_PI]), [qsl_ret_v], [qrd_ret_v],
    [qop_ret_v] ([mp_ret]).

    ** Part 3: entry points over [EIhlv]
    [sllra_method_provable_op_v]; [sllra_read_run_provable_v] (the read
    through [run_method_provable], postcondition [QrdV ∧ X]);
    [sllra_write_run_provable_v] (the write by [tw i], postcondition
    [QslV ∧ X]); [sllra_write_lift] (an [EIhl] write derivation, lifted
    by [methodprovable_lift]); [sllra_write_other_provable_v] (the [div]
    case, discharged).

    ** Part 4: the assembly and the targets over [EIhlv]
    - [sllra_rlhl2_v_of_provable]: [∀ t op, ∃ Ω Q, MethodProvable] over
      [EIhlv] gives [RLHL2Hyps] over [EIhlv] ([h_sem] by [method_sound]
      inside [rlhl2_eihlv_of_provable]); no hypothesis on [si].
    - The premises, with exact types (per [si], [tw]): [SLLRAReadV] (∀ t
      i, ∃ X, the read derivation over [EIhlv], footprint [Osl],
      postcondition [QrdV ∧ X]); [SLLRAWriteB] (∀ i vx vy, the write by
      [tw i] over [EIhl], postcondition [Qsl]); [SLLRAWriteV] (the same
      directly over [EIhlv], postcondition [QslV ∧ X]).
      [sllra_provable_v_of_methods(_v)], [sllra_rlhl2_v_of_methods(_v)].
    - The targets, for every [si ⊇ slx] and every [tw]:
      [sllra_prov_target_v] (derivations and [RLHL2Hyps] over [EIhlv]);
      [sllra_complin_target] ([RCompLin] over the plain [EI δS], every
      trace); [sllra_relin_target] (every complete trace of [M2w si tw]
      over [EI δS] is [rel_lin] at [si]; SL2Prog's [sl2rd_relin_target]
      has no LRA counterpart in [RelaxedHoareSLLRAProg], so it is defined
      here).  [sllra_complin_of_target_v] (via [rlhl_complin_eihlv]),
      [sllra_relin_of_target_v] (via [rlhl_eihlv_rel_lin]),
      [sllra_v_of_methods] ((a) [SLLRAReadV] and (b) [SLLRAWriteB] ⇒ the
      target), [sllra_v_of_methods_v] (with (b') [SLLRAWriteV]),
      [sllra_complin_of_methods], [sllra_relin_of_methods].

    ** Part 5: the reader-side value kit
    - [sl_logval_rd]; [KRd κ l v] (the record of key [κ] is (or was)
      [rd l ↦ v]): [krd_unique], [logvalA_stable_lk], [krd_stable(_r/_g)],
      [krd_step], [krd_inv], [krd_res], [krd_res_logged].
    - Value edges: [EdgeG i κG] ([KRd κG r0 ∧ r0 ≤ Sq_i]);
      [EdgeD i κG κd l pr] ([KRd κG r0 ∧ KRd κd ad ∧ KRdVal i r0 pr ad]);
      [PkgAt] (the logged [r0], [ax], [cy], the record
      [Op k (fR i) (vx, vy)] with [(vx, vy) = A i] of the LP, the [q] of
      [Sq_i] at the LP with [r0 ≤ q ≤ Sq_i], and
      [q = r0 → even r0 → (vx, vy) = (ax, cy)]); [PkgT] ([PkgAt] and the
      final [rd Sq_i] [κT] logged [r0'] with [q ≤ r0']).  Establishment:
      [edgeG_inv], [edgeD_inv]/[edgeX_inv]/[edgeY_inv] ([JEven]),
      [pkgT_lp]/[pkgT_lp_ex] (at the LP, which is the final [rd Sq_i]
      itself, so [r0' = q]); carried by [edgeG_step], [pkgAt_step],
      [pkgT_step].  Stability: [edgeG_stable(_r/_g)],
      [edgeD_stable(_r/_g)], [pkgAt_stable], [pkgT_stable(_r/_fix/_res)].
    - Own-slot guarantees: [GslFix k] ([Gsl k], possibility kept),
      [GslRes k] (also the ghost kept); [gslfixV_gslV], [gslresV_gslV],
      [isl_response_res], [isl_inv_noreg_fix]; [krec_stable_fix],
      [klook_stable_fix], [kseqge_stable_fix], [krdval_stable_fix],
      [kowns_stable_res], [notnoown_stable_res], [notnoown_stable_r],
      [kownsV_stable_r/_res], [notnoownV_stable_r/_res], [Stable_or_v],
      [stable_res_of_fix], [stable_g_of_fix]; [owns_emit_keep].
    - The return: [pkgT_vals], [read_value_is_lp_value], [qsl_of_krec],
      [sl_read_close] ([QslV]), [sl_read_close_rd] ([QrdV], with the B-6
      escape [¬ NoOwn k]), [sl_read_close_owns].

    ** Part 6: the read's own updates (a check that the kit fits)
    [KHas k o] ([khas_stable_r], [khas_stable_fix]); [coup_emit_nonrdsq];
    [EvUpdate]s over [EIhlv] for every own event of an iteration:
    - [rd_noreg_update] (generic, an invocation that writes no register
      and is not an [rd Sq_i], guarantee [liftGL (GslFix k)]),
      [rd_X_update], [rd_Y_update] ([EdgeD]);
    - [rd_rdsq_update] (generic [rd Sq_i], guarantee [GslV k]): the LP by
      [isl_read_lp] if [k] owns no [rd Sq_i] afterwards, else no abstract
      step and [k] owns an [rd Sq_i] afterwards;
    - [rd_G_update] (its instance at the iteration's first [rd Sq_i]:
      [EdgeG], and a record or "owns an [rd Sq_i]"),
      [rd_G_update_weak] (the same without the disjunction);
    - [rd_T_update] (its instance at the final [rd Sq_i]:
      [PkgT ∨ owns an rd Sq_i]);
    - [krec_rdsq_contra] (a linearized read emits no [rd Sq_i]);
    - [rd_res_update] (generic response, guarantee [liftGL (GslRes k)]),
      [rd_res_krd_update], [rd_res_logged_update], [rd_resT_update].

    ** Changes from [RelaxedHoareSL2InvLog]
    - No parameter [rc]; [E_S rc] is [E_L]; [IE t h o]; the read and the
      LP lemmas take [Hsi : si ⊇ slx] (SL2: [si ⊇ slRA]); the targets
      quantify over [si ⊇ slx].
    - Renamed: [sl2_*]/[sl2rd_*] → [sllra_*]; [SL2ReadV]/[SL2WriteB]/
      [SL2WriteV] → [SLLRAReadV]/[SLLRAWriteB]/[SLLRAWriteV];
      [coup_emit_nonrmb] → [coup_emit_nonrdsq] (hypothesis
      [¬ isRdSq i o] instead of [o ≠ sRmb]); [rd_rmb_update] →
      [rd_rdsq_update]; [krec_rmb_contra] → [krec_rdsq_contra].
      [rd_noreg_update] takes [¬ isRdSq i o] instead of [o ≠ sRmb].
    - The LP moved from the last [rmb] to the final [rd Sq_i].
      [rd_T_update] is now the LP instance of [rd_rdsq_update] (guarantee
      [GslV k]; pre [EdgeD x ∧ EdgeD y ∧ KHas], post [PkgT ∨ KOwns k
      (isRdSq i)]); SL2's [rd_T_update] (pre [Pkg ∨ owns], guarantee
      [GslFix]) has no counterpart.  [pkg_lp]/[pkg_lp_ex] are replaced by
      [pkgT_lp]/[pkgT_lp_ex].
    - [rd_G_update] is now the other instance of [rd_rdsq_update]: the
      first [rd Sq_i] may also be the LP (only on paths the ghost does
      not follow, as SL2's [rmb_a]), so its guarantee is [GslV k] (SL2:
      [GslFix]) and it takes [Hsi].  It plays the roles of SL2's
      [rd_G_update] and [rd_rmbA_update].
    - Dropped, because they exist only for barriers or for [RecNB]:
      [rmb_noreg]; [rd_rmbA_update], [rd_rmbB_update] (no [rmb]; their
      roles go to [rd_G_update], [rd_T_update]); [Pkg], [pkg_stable],
      [pkg_stable_r], [pkg_stable_fix], [pkg_step], [pkgT_inv] (in SL2,
      [Pkg] is the post of the LP [rmb_b], before the final read; here the
      LP is the final read and establishes [PkgT] directly); [krecnb_inv],
      [krecnbV_stable_r], [krecnbV_stable_g] ([RecNB]/[KRecNB] are gone
      in [RelaxedHoareSLLRAInv]: no recorded readiness case).
    - New: [sllra_relin_target], [rd_G_update_weak], [rdx_not_rdsq],
      [rdy_not_rdsq].

    ** For the reader derivation ([RelaxedHoareSLLRARead])
    - Slot layout.  Call [c] of a run: invocation at position [2 c],
      response at [2 c + 1].  Iteration [m] is calls [4 m .. 4 m + 3]
      (G, X, Y, T: [rd Sq_i], [rd Sx_i], [rd Sy_i], the final
      [rd Sq_i]), at positions [8 m .. 8 m + 7] (SL2: [12 m .. 12 m + 11]).
    - The own dag (proved in [RelaxedHoareSLLRARead], Part 2: [dp_inv],
      [bef_inv], [bef_pos], [res_no_out], [res_bef]).  Two reads of one
      instance never cross under [sindep]
      ([RelaxedHoareSLLRAProg.rd_rd_blocking]), so every invocation
      precedes every later invocation; each response follows only its
      own invocation, and responses precede nothing (no tag), as in
      SL2Read.  So, unlike SL2, [rd Sx_i] precedes the [rd Sy_i] of its
      iteration.
    - Guarantees: [GslV k] at G and T (each may be the LP);
      [liftGL (GslFix k)] at X and Y; [liftGL (GslRes k)] at responses.
    - Edges that carry facts: [T_{m-1} → G_m]: [KHas]; [G → X],
      [G → Y]: [EdgeG ∧ KHas]; [X → T], [Y → T]: [EdgeD ∧ KHas]; [T →]
      its response: [PkgT ∨ KOwns k (isRdSq i)], only when the response
      value validates (G3 of the SL2InvLog header).  [KHas] is stable
      under [GslFix] and [GslRes] only, and none of these edges spans a G
      or a T (G4); [PkgT ∨ KOwns] is stable under [GslRes] and [RslV k]
      (G2).  Responses log their value ([rd_res_logged_update]).
    - Updates: G [rd_G_update] (or [rd_G_update_weak]); X [rd_X_update];
      Y [rd_Y_update]; T [rd_T_update]; T's validating response
      [rd_resT_update]; other read responses [rd_res_logged_update].
      [Close]: [sl_read_close_rd] (G1, G6; the validating iteration
      occupies positions [2 |cs| - 8 .. 2 |cs| - 1]).
    - Interface differences from SL2's kit: [rd_G_update], [rd_T_update]
      take [Hsi] and have guarantee [GslV k]; [rd_T_update] takes the
      handles [hG], [hT] and the keys [κx], [κy] (as SL2's
      [rd_rmbB_update]); [rd_resT_update] and [sl_read_close_rd] are as
      in SL2, with [KOwns k (isRdSq i)] for [KOwns k isRmb].  G5
      ([RecNB]) does not arise: the program has no recorded readiness
      case.

    ** K / S / P / R
    - K (Print Assumptions, Rocq 9.2.0, 2026-11-10): 104 of the 108
      [Lemma]/[Theorem]/[Corollary] results are closed under the global
      context, among them every kit lemma, [rd_rdsq_update],
      [rd_G_update], [rd_T_update], [sllra_v_of_methods] and
      [sllra_v_of_methods_v].  [sllra_complin_of_target_v] and
      [sllra_complin_of_methods] use [Classical_Prop.classic] (inherited
      from [RelaxedHoareCompLin.rlhl_complin_ei] through
      [RelaxedHoareLog.rlhl_complin_eihlv]); [sllra_relin_of_target_v]
      and [sllra_relin_of_methods] use [classic] and
      [Eqdep.Eq_rect_eq.eq_rect_eq] (inherited through
      [RelaxedHoareLog.rlhl_eihlv_rel_lin]).  No proof here uses an axiom
      directly.
    - S: every statement holds for every [si] and [tw]; [rd_rdsq_update],
      [rd_G_update], [rd_G_update_weak], [rd_T_update] and the targets
      for every [si ⊇ slx].  The assembly theorems have the method
      derivations as hypotheses: (a) the read over [EIhlv] and (b) the
      write by [tw i]; writes by other threads and every side field are
      discharged here.  [RelaxedHoareSLLRARead.read_provable_v]
      discharges (a) and [RelaxedHoareSLLRAWrite.write_provable] (b),
      which gives the unconditional [RelaxedHoareSLLRARead.sllra_main],
      [sllra_complin] and [sllra_rel_lin] for every [si ⊇ slx].  The
      conclusions are over the plain [EI δS] (traces over [EI δS],
      [EIhl δS], [EIhlv δS] coincide, [RelaxedHoareLog.loglift_ei]).
    - P: the derivations over the logged form [EIhlv] of the technical
      report, App. app:rlhl-lra-proof (Appendix/rlhl-lra-seqlock.tex;
      the logged form is App. app:rlhl-execution-records).  The design is
      the proposal [Claude outputs/lra-seqlock-proposal-2026-11-10.md] of
      the paper repository.  The history presentation restores the
      underlay projection of the paper's proof state (as in SL2InvLog).
    - R: groundwork for reviewer W1 (the abstract claim that the RLHL
      SeqLock admits LB); the RLHL-verified form of that claim,
      [RelaxedHoareSLLRARead.sllra_lb_trace_rel_lin] and
      [RelaxedHoareSLLRARead.sllra_slx_vs_slRA], is built on this file.

    ** Scope
    - The value kit and the Part 6 updates are proved lemma by lemma
      here; [RelaxedHoareSLLRARead] composes them into the
      [MethodProvable] derivation of the read ([read_provable_v]).
    - The underlay is the sequential register file of
      [RelaxedHoareSLLRAProg] with [sindep] (scope as stated there); the
      overlay specification is effect-at-invocation [EI δF]. *)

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

Import ListNotations.

Module RelaxedHoareSLLRAInvLog.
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

  Section SLLRAV.
    Context (si : FOp -> FOp -> Prop) (tw : nat -> tid).

    Local Abbreviation ES := E_L.
    Local Abbreviation FS := (F2 si).
    Local Abbreviation VB := (EIhl (E := E_L) δS).
    Local Abbreviation V := (EIhlv (E := E_L) δS).
    Local Abbreviation VF := (RelaxedHoareSpec.EI (F := F2 si) δF).
    Local Abbreviation POk v pool := (@PossOk FS VF v pool).
    Local Abbreviation OpF := (RelaxedTraceLin.Op FS).

    (** ** Part 1. The definitions over [EIhlv δS] *)

    Definition IslV : Assn V VF := liftIV (E := ES) (F := FS) δS δF (Isl si tw).
    Definition RslV : CallKey FS -> PRel V VF := liftGLk (Rsl si).
    Definition GslV : CallKey FS -> PRel V VF := liftGLk (Gsl si).
    Definition QslV (k : CallKey FS) (op : FOp) (r : far op) : Assn V VF := liftA (Qsl si k op r).
    Definition QrdV (k : CallKey FS) (i : nat) (r : far (fR i)) : Assn V VF := liftA (Qrd si k i r).
    Definition QopV (k : CallKey FS) (op : FOp) (r : far op) : Assn V VF := liftA (Qop si k op r).

    Lemma islV_base s : IslV s -> Isl si tw (dropS s).
    Proof. intros [H _]. exact H. Qed.

    Lemma islV_logok s : IslV s -> LogOK (E := ES) δS (ps_mem s).
    Proof. intros [_ H]. exact H. Qed.

    Lemma islV_intro s : Isl si tw (dropS s) -> LogOK (E := ES) δS (ps_mem s) -> IslV s.
    Proof. intros H1 H2. split; assumption. Qed.

    (** ** Part 2. The fields of [RLHL2Hyps] other than [h_sem], and
        [mp_PI], [mp_ret], over [EIhlv δS] *)

    Theorem gslV_rslV k k' s s' : k <> k' -> GslV k s s' -> RslV k' s s'.
    Proof. exact (guar_rely_lift (Rsl si) (Gsl si) (gsl_rsl si) k k' s s'). Qed.

    Theorem invoke_rely_v k k' op tr ret s p' :
      k <> k' -> program_produces_tagged (fst k) (M2w si tw op (fst k)) tr ret -> IslV s ->
      poss_invoke VF (fst k) (snd k) op (ps_poss s) p' ->
      RslV k' s (ps_mem s, p', ps_ghost s ++ ghost_new k tr).
    Proof.
      exact (invoke_rely_lift (LogOK (E := ES) δS) (Isl si tw) (Rsl si) (M2w si tw) (invoke_rely si tw)
               k k' op tr ret s p').
    Qed.

    Theorem return_rely_v k k' op r s p2 :
      k <> k' -> IslV s -> poss_return VF (fst k) (snd k) op r (ps_poss s) p2 -> NoOwn k (ps_ghost s) ->
      RslV k' s (ps_mem s, p2, ps_ghost s).
    Proof.
      exact (return_rely_lift (LogOK (E := ES) δS) (Isl si tw) (Rsl si) (return_rely si tw) k k' op r s p2).
    Qed.

    Theorem isl_ok_v s : IslV s -> exists v pool, ps_poss s = POk v pool /\ lin_pool_well_formed pool.
    Proof. exact (ok_lift (LogOK (E := ES) δS) (Isl si tw) (isl_ok si tw) s). Qed.

    Theorem isl_init_v : IslV ((((regs0, []), []), []), POk (A0, []) [], []).
    Proof.
      exact (init_lift (LogOK (E := ES) δS) (Isl si tw) ((regs0, []), []) (A0, []) (isl_init si tw)
               (logok_init (E := ES) δS regs0)).
    Qed.

    (** [mp_PI]. *)
    Theorem isl_postinvoke_v t h op s : PostInvoke IslV (t, h) op (Osl tw t op h) s -> IslV s.
    Proof.
      intros Hs. destruct (postinvoke_lift (LogOK (E := ES) δS) (Isl si tw) (t, h) op _ s Hs) as [Hs' HJ].
      exact (islV_intro s (isl_postinvoke si tw t h op _ Hs') HJ).
    Qed.

    (** [mp_ret], for the three postconditions. *)
    Theorem qsl_ret_v t h op r s : QslV (t, h) op r s -> IslV s -> NoOwn (t, h) (ps_ghost s) -> RetCond IslV GslV (t, h) op r s.
    Proof.
      intros Hq [HI HJ] Hno. apply (retcond_lift (LogOK (E := ES) δS) (Isl si tw) (Gsl si) (t, h) op r s HJ).
      exact (qsl_ret si tw t h op r (dropS s) Hq HI Hno).
    Qed.

    Theorem qrd_ret_v t h i r s : QrdV (t, h) i r s -> IslV s -> NoOwn (t, h) (ps_ghost s) -> RetCond IslV GslV (t, h) (fR i) r s.
    Proof.
      intros Hq [HI HJ] Hno. apply (retcond_lift (LogOK (E := ES) δS) (Isl si tw) (Gsl si) (t, h) (fR i) r s HJ).
      exact (qrd_ret si tw t h i r (dropS s) Hq HI Hno).
    Qed.

    Theorem qop_ret_v t h op r s : QopV (t, h) op r s -> IslV s -> NoOwn (t, h) (ps_ghost s) -> RetCond IslV GslV (t, h) op r s.
    Proof.
      intros Hq [HI HJ] Hno. apply (retcond_lift (LogOK (E := ES) δS) (Isl si tw) (Gsl si) (t, h) op r s HJ).
      exact (qop_ret si tw t h op r (dropS s) Hq HI Hno).
    Qed.

    (** ** Part 3. Entry points for the derivations over [EIhlv δS] *)

    (** [RelaxedHoareSLLRAInv.sllra_method_provable_op] over [EIhlv], with
        an extra conjunct [X] in the postcondition. *)
    Theorem sllra_method_provable_op_v t op (X : handle FS -> far op -> Assn V VF) :
      (forall h, RProvable IslV RslV GslV (t, h) (PostInvoke IslV (t, h) op (Osl tw t op h))
         (fun a Γ H => Close IslV RslV GslV (t, h) (PostInvoke IslV (t, h) op (Osl tw t op h))
                         (fun r s => QopV (t, h) op r s /\ X h r s) a Γ H /\ Osl tw t op h (own_invs Γ))
         [] empty_store (M2w si tw op t)) ->
      MethodProvable IslV RslV GslV (M2w si tw) t op (fun h => Osl tw t op h) (fun h r s => QopV (t, h) op r s /\ X h r s).
    Proof.
      intros Ht. constructor.
      - intros h s Hs. exact (isl_postinvoke_v t h op s Hs).
      - intros h r s [Hq _] HI Hno. exact (qop_ret_v t h op r s Hq HI Hno).
      - exact Ht.
    Qed.

    (** The read through [run_method_provable] (hence [rp_run]) over
        [EIhlv]: the postcondition is the lifted [Qrd] strengthened by an
        arbitrary [X]; [mp_PI], [mp_ret] are discharged here. *)
    Theorem sllra_read_run_provable_v t i (X : handle FS -> far (fR i) -> Assn V VF)
        (Inv : handle FS -> RSt -> list (RCall ES) -> list (Slot V VF) -> FutureStore ES -> Prop) :
      (forall h, Inv h RG [] [] empty_store) ->
      (forall h st cs Γ H, RunCtx (t, h) Γ H cs -> Inv h st cs Γ H ->
         RunStepOK IslV RslV GslV (t, h) (PostInvoke IslV (t, h) (fR i) (Osl tw t (fR i) h)) (Inv h)
           (fun a Γ' H' => Close IslV RslV GslV (t, h) (PostInvoke IslV (t, h) (fR i) (Osl tw t (fR i) h))
                             (fun r s => QrdV (t, h) i r s /\ X h r s) a Γ' H' /\ Osl tw t (fR i) h (own_invs Γ'))
           cs Γ H (rnext i st)) ->
      MethodProvable IslV RslV GslV (M2w si tw) t (fR i) (fun h => Osl tw t (fR i) h)
        (fun h r s => QrdV (t, h) i r s /\ X h r s).
    Proof.
      intros Hi0 Hstep. apply (run_method_provable IslV RslV GslV (M2w si tw) t (fR i) _ _ (rnext i) RG Inv).
      - reflexivity.
      - intros h s Hs. exact (isl_postinvoke_v t h (fR i) s Hs).
      - intros h r s [Hq _] HI Hno. exact (qrd_ret_v t h i r s Hq HI Hno).
      - exact Hi0.
      - exact Hstep.
    Qed.

    (** The write by [tw i], directly over [EIhlv]. *)
    Theorem sllra_write_run_provable_v i vx vy (X : handle FS -> far (fW i vx vy) -> Assn V VF)
        (Inv : handle FS -> WSt -> list (RCall ES) -> list (Slot V VF) -> FutureStore ES -> Prop) :
      (forall h, Inv h W0 [] [] empty_store) ->
      (forall h st cs Γ H, RunCtx (tw i, h) Γ H cs -> Inv h st cs Γ H ->
         RunStepOK IslV RslV GslV (tw i, h) (PostInvoke IslV (tw i, h) (fW i vx vy) (Osl tw (tw i) (fW i vx vy) h)) (Inv h)
           (fun a Γ' H' => Close IslV RslV GslV (tw i, h) (PostInvoke IslV (tw i, h) (fW i vx vy) (Osl tw (tw i) (fW i vx vy) h))
                             (fun r s => QslV (tw i, h) (fW i vx vy) r s /\ X h r s) a Γ' H' /\
                           Osl tw (tw i) (fW i vx vy) h (own_invs Γ'))
           cs Γ H (wnext i vx vy st)) ->
      MethodProvable IslV RslV GslV (M2w si tw) (tw i) (fW i vx vy) (fun h => Osl tw (tw i) (fW i vx vy) h)
        (fun h r s => QslV (tw i, h) (fW i vx vy) r s /\ X h r s).
    Proof.
      intros Hi0 Hstep. apply (run_method_provable IslV RslV GslV (M2w si tw) (tw i) (fW i vx vy) _ _ (wnext i vx vy) W0 Inv).
      - exact (m2w_write_body si tw i vx vy).
      - intros h s Hs. exact (isl_postinvoke_v (tw i) h (fW i vx vy) s Hs).
      - intros h r s [Hq _] HI Hno. exact (qsl_ret_v (tw i) h (fW i vx vy) r s Hq HI Hno).
      - exact Hi0.
      - exact Hstep.
    Qed.

    (** An [EIhl] derivation of the write is one over [EIhlv]
        ([RelaxedHoareLog.methodprovable_lift]). *)
    Theorem sllra_write_lift i vx vy :
      MethodProvable (Isl si tw) (Rsl si) (Gsl si) (M2w si tw) (tw i) (fW i vx vy)
        (fun h => Osl tw (tw i) (fW i vx vy) h) (fun h r => Qsl si (tw i, h) (fW i vx vy) r) ->
      MethodProvable IslV RslV GslV (M2w si tw) (tw i) (fW i vx vy)
        (fun h => Osl tw (tw i) (fW i vx vy) h) (fun h r => QslV (tw i, h) (fW i vx vy) r).
    Proof.
      intros H. exact (methodprovable_lift (LogOK (E := ES) δS) (logok_mono (E := ES) δS) _ _ _ _ _ _ _ _ H).
    Qed.

    (** A write by a thread other than [tw i] ([div]), over [EIhlv]. *)
    Theorem sllra_write_other_provable_v t i vx vy :
      t <> tw i ->
      MethodProvable IslV RslV GslV (M2w si tw) t (fW i vx vy)
        (fun h => Osl tw t (fW i vx vy) h) (fun h r => QslV (t, h) (fW i vx vy) r).
    Proof.
      intros Hne. exact (methodprovable_lift (LogOK (E := ES) δS) (logok_mono (E := ES) δS) _ _ _ _ _ _ _ _
                           (sllra_write_other_provable si tw t i vx vy Hne)).
    Qed.

    (** ** Part 4. The assembly over [EIhlv δS] *)

    (** Derivations over [EIhlv] of every method give [RLHL2Hyps] over
        [EIhlv] ([h_sem] by [method_sound] inside
        [RelaxedHoareLog.rlhl2_eihlv_of_provable]).  No hypothesis on
        [si]. *)
    Theorem sllra_rlhl2_v_of_provable :
      (forall t op, exists Ω Q, MethodProvable IslV RslV GslV (M2w si tw) t op Ω Q) ->
      RLHL2Hyps (VE := V) (VF := VF) IslV RslV GslV (M2w si tw) ((((regs0, []), []), [])) (A0, []).
    Proof.
      intros Hprov.
      exact (rlhl2_eihlv_of_provable (E := ES) (F := FS) δS δF A0 (Isl si tw) (Rsl si) (Gsl si) (M2w si tw) regs0
               Hprov (gsl_rsl si) (invoke_rely si tw) (return_rely si tw) (isl_ok si tw) (isl_init si tw)).
    Qed.

    (** (a) The read, over [EIhlv], on every thread: footprint [Osl],
        postcondition the lifted [Qrd] (B-6) strengthened by any [X]. *)
    Definition SLLRAReadV : Prop :=
      forall t i, exists X : handle FS -> far (fR i) -> Assn V VF,
        MethodProvable IslV RslV GslV (M2w si tw) t (fR i) (fun h => Osl tw t (fR i) h)
          (fun h r s => QrdV (t, h) i r s /\ X h r s).

    (** (b) The write by [tw i], over [EIhl]; lifted by
        [sllra_write_lift]. *)
    Definition SLLRAWriteB : Prop :=
      forall i vx vy,
        MethodProvable (Isl si tw) (Rsl si) (Gsl si) (M2w si tw) (tw i) (fW i vx vy)
          (fun h => Osl tw (tw i) (fW i vx vy) h) (fun h r => Qsl si (tw i, h) (fW i vx vy) r).

    (** (b') The write by [tw i], directly over [EIhlv]. *)
    Definition SLLRAWriteV : Prop :=
      forall i vx vy, exists X : handle FS -> far (fW i vx vy) -> Assn V VF,
        MethodProvable IslV RslV GslV (M2w si tw) (tw i) (fW i vx vy) (fun h => Osl tw (tw i) (fW i vx vy) h)
          (fun h r s => QslV (tw i, h) (fW i vx vy) r s /\ X h r s).

    Theorem sllra_provable_v_of_methods_v :
      SLLRAReadV -> SLLRAWriteV -> forall t op, exists Ω Q, MethodProvable IslV RslV GslV (M2w si tw) t op Ω Q.
    Proof.
      intros Hrd Hwr t [i vx vy | i].
      - destruct (Pos.eq_dec t (tw i)) as [-> | Hne].
        + destruct (Hwr i vx vy) as (X & Hm). eexists _, _. exact Hm.
        + eexists _, _. exact (sllra_write_other_provable_v t i vx vy Hne).
      - destruct (Hrd t i) as (X & Hm). eexists _, _. exact Hm.
    Qed.

    Theorem sllra_provable_v_of_methods :
      SLLRAReadV -> SLLRAWriteB -> forall t op, exists Ω Q, MethodProvable IslV RslV GslV (M2w si tw) t op Ω Q.
    Proof.
      intros Hrd Hwr t [i vx vy | i].
      - destruct (Pos.eq_dec t (tw i)) as [-> | Hne].
        + eexists _, _. exact (sllra_write_lift i vx vy (Hwr i vx vy)).
        + eexists _, _. exact (sllra_write_other_provable_v t i vx vy Hne).
      - destruct (Hrd t i) as (X & Hm). eexists _, _. exact Hm.
    Qed.

    Theorem sllra_rlhl2_v_of_methods_v :
      SLLRAReadV -> SLLRAWriteV -> RLHL2Hyps (VE := V) (VF := VF) IslV RslV GslV (M2w si tw) ((((regs0, []), []), [])) (A0, []).
    Proof. intros Hrd Hwr. exact (sllra_rlhl2_v_of_provable (sllra_provable_v_of_methods_v Hrd Hwr)). Qed.

    Theorem sllra_rlhl2_v_of_methods :
      SLLRAReadV -> SLLRAWriteB -> RLHL2Hyps (VE := V) (VF := VF) IslV RslV GslV (M2w si tw) ((((regs0, []), []), [])) (A0, []).
    Proof. intros Hrd Hwr. exact (sllra_rlhl2_v_of_provable (sllra_provable_v_of_methods Hrd Hwr)). Qed.

  End SLLRAV.

  (** *** The targets over [EIhlv], and their consequences *)

  (** The derivation-carrying target over the history presentation
      [EIhlv δS].  It cannot be met by a direct [MethodSem] proof: the
      first conjunct asks for [MethodProvable] derivations. *)
  Definition sllra_prov_target_v : Prop :=
    forall si tw, (forall o o', slx o o' -> si o o') ->
      exists I R G,
        (forall t op, exists Ω Q,
           MethodProvable (VE := EIhlv (E := E_L) δS) (VF := RelaxedHoareSpec.EI (F := F2 si) δF)
             I R G (M2w si tw) t op Ω Q) /\
        RLHL2Hyps (VE := EIhlv (E := E_L) δS) (VF := RelaxedHoareSpec.EI (F := F2 si) δF)
          I R G (M2w si tw) ((((regs0, []), []), [])) (A0, []).

  (** Copy-cat inclusion over the plain [EI δS], for every overlay trace
      (complete or not). *)
  Definition sllra_complin_target : Prop :=
    forall si tw, (forall o o', slx o o' -> si o o') ->
      RelaxedHoareCompLin.RCompLin (M2w si tw) (RelaxedHoareSpec.EI (F := E_L) δS) (regs0, [])
        (RelaxedHoareSpec.EI (F := F2 si) δF) (A0, []).

  (** Every complete trace of [M2w si tw] over [EI δS] is relaxed
      linearizable at [si] (the LRA counterpart of
      [RelaxedHoareSL2Prog.sl2rd_relin_target], with [si ⊇ slx]). *)
  Definition sllra_relin_target : Prop :=
    forall si tw s, (forall o o', slx o o' -> si o o') ->
      RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := E_L) δS) (M2w si tw) (regs0, []) s ->
      PrefixView.complete s ->
      RelaxedTraceLin.rel_lin (@PrefixView.sel (F2 si)) s si (RelaxedHoareSpec.seq_legal (F := F2 si) δF A0).

  (** [RCompLin] from the target, through
      [RelaxedHoareLog.rlhl_complin_eihlv] ([classic], inherited). *)
  Theorem sllra_complin_of_target_v : sllra_prov_target_v -> sllra_complin_target.
  Proof.
    intros H si tw Hsi. destruct (H si tw Hsi) as (I & R & G & _ & HH).
    exact (rlhl_complin_eihlv (E := E_L) (F := F2 si) δS δF A0 I R G (M2w si tw) (regs0, []) HH).
  Qed.

  (** [rel_lin] of every complete trace from the target, through
      [RelaxedHoareLog.rlhl_eihlv_rel_lin] ([classic], [eq_rect_eq],
      inherited). *)
  Theorem sllra_relin_of_target_v : sllra_prov_target_v -> sllra_relin_target.
  Proof.
    intros H si tw s Hsi Htr Hc. destruct (H si tw Hsi) as (I & R & G & _ & HH).
    exact (rlhl_eihlv_rel_lin (E := E_L) (F := F2 si) δS δF A0 I R G (M2w si tw) (regs0, []) HH s Htr Hc).
  Qed.

  (** The assembly: from (a) the read derivation over [EIhlv] and (b')
      the write derivation over [EIhlv], the target. *)
  Theorem sllra_v_of_methods_v :
    (forall si tw, (forall o o', slx o o' -> si o o') -> SLLRAReadV si tw /\ SLLRAWriteV si tw) ->
    sllra_prov_target_v.
  Proof.
    intros H si tw Hsi. destruct (H si tw Hsi) as [Hrd Hwr].
    exists (IslV si tw), (RslV si), (GslV si). split.
    - exact (sllra_provable_v_of_methods_v si tw Hrd Hwr).
    - exact (sllra_rlhl2_v_of_methods_v si tw Hrd Hwr).
  Qed.

  (** The assembly: from (a) the read derivation over [EIhlv] and (b) the
      write derivation over [EIhl] (lifted by [methodprovable_lift]),
      the target. *)
  Theorem sllra_v_of_methods :
    (forall si tw, (forall o o', slx o o' -> si o o') -> SLLRAReadV si tw /\ SLLRAWriteB si tw) ->
    sllra_prov_target_v.
  Proof.
    intros H si tw Hsi. destruct (H si tw Hsi) as [Hrd Hwr].
    exists (IslV si tw), (RslV si), (GslV si). split.
    - exact (sllra_provable_v_of_methods si tw Hrd Hwr).
    - exact (sllra_rlhl2_v_of_methods si tw Hrd Hwr).
  Qed.

  Corollary sllra_complin_of_methods :
    (forall si tw, (forall o o', slx o o' -> si o o') -> SLLRAReadV si tw /\ SLLRAWriteB si tw) ->
    sllra_complin_target.
  Proof. intros H. exact (sllra_complin_of_target_v (sllra_v_of_methods H)). Qed.

  Corollary sllra_relin_of_methods :
    (forall si tw, (forall o o', slx o o' -> si o o') -> SLLRAReadV si tw /\ SLLRAWriteB si tw) ->
    sllra_relin_target.
  Proof. intros H. exact (sllra_relin_of_target_v (sllra_v_of_methods H)). Qed.

  (** ** Part 5. The reader-side value kit

      The four record values of the validating iteration and the abstract
      value at the read's linearization point meet in [bw_sum] at the
      return, linked by facts about the logged value of each underlay key
      ([KRd]), not along dag edges. *)

  (** Two logged values of one [sRd] key are equal (no [eq_rect_eq], by
      [RelaxedHoareSLLRAProg.rd_rec_inj]). *)
  Lemma sl_logval_rd (σ : State (EIhlv (E := E_L) δS)) key l (v w : nat) :
    LogOK (E := E_L) δS σ ->
    LogVal (E := E_L) δS (@RelaxedTraceLin.Build_Op E_L key (sRd l) v) σ ->
    LogVal (E := E_L) δS (@RelaxedTraceLin.Build_Op E_L key (sRd l) w) σ -> v = w.
  Proof. intros Hok Hv Hw. exact (rd_rec_inj key l v w (logval_unique (E := E_L) δS σ _ _ Hok Hv Hw eq_refl)). Qed.

  Section Kit.
    Context (si : FOp -> FOp -> Prop) (tw : nat -> tid).

    Local Abbreviation ES := E_L.
    Local Abbreviation FS := (F2 si).
    Local Abbreviation VB := (EIhl (E := E_L) δS).
    Local Abbreviation V := (EIhlv (E := E_L) δS).
    Local Abbreviation VF := (RelaxedHoareSpec.EI (F := F2 si) δF).
    Local Abbreviation POk v pool := (@PossOk FS VF v pool).
    Local Abbreviation OpF := (RelaxedTraceLin.Op FS).
    Local Abbreviation IV := (IslV si tw).
    Local Abbreviation IB := (Isl si tw).

    (** *** Registers and record values of the lifted memory *)

    Definition regsV (σ : State V) : Regs := fst (fst (fst σ)).

    Lemma regs_dropS (s : PState V VF) : regs si (dropS s) = regsV (ps_mem s).
    Proof. reflexivity. Qed.

    (** [KRd κ l v]: the underlay record of key [κ] is (or was) [rd l ↦ v]. *)
    Definition KRd (κ : CallKey ES) (l : SLoc) (v : nat) : Assn V VF :=
      fun s => LogVal (E := ES) δS (@RelaxedTraceLin.Build_Op ES κ (sRd l) v) (ps_mem s).

    Lemma krd_unique s κ l v w : IV s -> KRd κ l v s -> KRd κ l w s -> v = w.
    Proof. intros HI Hv Hw. exact (sl_logval_rd (ps_mem s) κ l v w (islV_logok si tw s HI) Hv Hw). Qed.

    (** Any [LogVal] fact is stable under every relation of a [liftGLk]
        family, whatever the invariant. *)
    Lemma logvalA_stable_lk (I' : Assn V VF) (R : CallKey FS -> PRel VB VF) k (x : RelaxedTraceLin.Op ES) :
      Stable I' (liftGLk R k) (logA (LogVal (E := ES) δS x)).
    Proof. exact (stable_logA I' (R k) _ (logval_mono (E := ES) δS x)). Qed.

    (** [KRd] is stable under every lifted relation, in particular under
        every [liftGLk] rely and guarantee. *)
    Lemma krd_stable (I' : Assn V VF) (r : PRel VB VF) κ l v : Stable I' (liftGL r) (KRd κ l v).
    Proof. exact (stable_logA I' r _ (logval_mono (E := ES) δS _)). Qed.

    Lemma krd_stable_r k κ l v : Stable IV (RslV si k) (KRd κ l v).
    Proof. exact (krd_stable IV (Rsl si k) κ l v). Qed.

    Lemma krd_stable_g k κ l v : Stable IV (GslV si k) (KRd κ l v).
    Proof. exact (krd_stable IV (Gsl si k) κ l v). Qed.

    Lemma krd_step ev (σ σ' : State V) p γ p' γ' κ l v :
      Step V ev σ σ' -> KRd κ l v (σ, p, γ) -> KRd κ l v (σ', p', γ').
    Proof. intros Hs H. exact (logval_step (E := ES) δS ev σ σ' _ Hs H). Qed.

    (** *** Underlay steps of [EIhlv δS] *)

    Lemma stepV_base ev (σ σ' : State V) : Step V ev σ σ' -> Step VB ev (fst σ) (fst σ').
    Proof. intros [H _]. exact H. Qed.

    Lemma regsV_inv_noreg t hu o (σ σ' : State V) :
      Step V (IE t hu o) σ σ' -> (forall l v, o <> sWr l v) -> regsV σ' = regsV σ.
    Proof. intros Hs Hn. exact (step_ie_regs _ _ t hu o (stepV_base _ _ _ Hs) Hn). Qed.

    Lemma regsV_res t hu o (r : sar o) (σ σ' : State V) :
      Step V (Build_ThreadEvent t (@ResEv ES hu o r)) σ σ' -> regsV σ' = regsV σ.
    Proof. intros Hs. exact (step_res _ _ t hu o r (stepV_base _ _ _ Hs)). Qed.

    Lemma rd_noreg l : forall l' v, sRd l <> sWr l' v.
    Proof. intros l' v E. discriminate E. Qed.

    (** The emission of a read logs its record, whose value is the
        register read; the registers are unchanged. *)
    Lemma krd_inv t hu l (σ σ' : State V) p γ :
      Step V (IE t hu (sRd l)) σ σ' -> regsV σ' = regsV σ /\ KRd (t, hu) l (regsV σ l) (σ', p, γ).
    Proof.
      intros Hs. destruct (logval_inv (E := ES) δS t hu (sRd l) σ σ' Hs) as (r & st' & Hd & Hst & Hl).
      destruct Hd as [Hr Hm]. subst r st'. split; [exact Hst | exact Hl].
    Qed.

    (** A response returns the logged value of its key. *)
    Lemma krd_res κ l (w v : nat) (σ σ' : State V) p γ :
      IV (σ, p, γ) -> KRd κ l w (σ, p, γ) ->
      Step V (Build_ThreadEvent (fst κ) (@ResEv ES (snd κ) (sRd l) v)) σ σ' -> w = v.
    Proof.
      destruct κ as [t hu]. intros HI Hl Hs.
      pose proof (logval_res (E := ES) δS t hu (sRd l) v _ σ σ' (islV_logok si tw _ HI) Hl eq_refl Hs) as E.
      exact (rd_rec_inj _ _ _ _ E).
    Qed.

    (** A response logs its own record: the [fin] of a response slot
        follows from its own event, with no precondition. *)
    Lemma krd_res_logged t hu l (v : nat) (σ σ' : State V) p γ :
      Step V (Build_ThreadEvent t (@ResEv ES hu (sRd l) v)) σ σ' -> KRd (t, hu) l v (σ', p, γ).
    Proof. intros Hs. exact (logval_res_logged (E := ES) δS t hu (sRd l) v σ σ' Hs). Qed.

    (** *** Value edges *)

    (** Out-edge of the iteration's first read [κG] of [Sq_i]: its logged
        value [r0] is at most the current [Sq_i]. *)
    Definition EdgeG (i : nat) (κG : CallKey ES) : Assn V VF := fun s =>
      exists r0, KRd κG (Sq i) r0 s /\ liftA (KSeqGe si i r0) s.

    (** Out-edge of a data read [κd] of [l] ([Sx_i] with [pr := fst],
        [Sy_i] with [pr := snd]): [KRdVal] about the logged values of
        [κG] and [κd]. *)
    Definition EdgeD (i : nat) (κG κd : CallKey ES) (l : SLoc) (pr : nat * nat -> nat) : Assn V VF := fun s =>
      exists r0 ad, KRd κG (Sq i) r0 s /\ KRd κd l ad s /\ liftA (KRdVal si i r0 pr ad) s.

    (** The package made at the read's linearization point: the logged
        values [r0], [ax], [cy] of [κG], [κx], [κy]; the overlay record of
        [k] with value [(vx, vy)] (the [A i] of the LP); the [Sq_i] value
        [q] seen at the LP, with [q ≤ Sq_i]; and the [KRdVal] facts
        evaluated at the LP. *)
    Definition PkgAt (k : CallKey FS) (i : nat) (κG κx κy : CallKey ES) (r0 ax cy q vx vy : nat) : Assn V VF := fun s =>
      KRd κG (Sq i) r0 s /\ KRd κx (Sx i) ax s /\ KRd κy (Sy i) cy s /\
      liftA (KRec si (@RelaxedTraceLin.Build_Op FS k (fR i) (vx, vy))) s /\
      r0 <= q /\ liftA (KSeqGe si i q) s /\
      (q = r0 -> Nat.even r0 = true -> vx = ax /\ vy = cy).

    (** The package with the final read [κT] of [Sq_i]: its logged value
        [r0'] is at least [q].  (At the LP, [κT] is the LP itself, so
        [r0' = q]: [pkgT_lp].) *)
    Definition PkgT (k : CallKey FS) (i : nat) (κG κx κy κT : CallKey ES) : Assn V VF := fun s =>
      exists r0 ax cy q vx vy r0', PkgAt k i κG κx κy r0 ax cy q vx vy s /\ KRd κT (Sq i) r0' s /\ q <= r0'.

    (** *** Own-slot guarantees that keep the abstract state

        [Gsl k] does not constrain [k]'s own pool entry, records or ghost
        entries.  A record fact of [k] ([KRec], in [PkgAt]) on a final
        edge must survive the guarantees of [k]'s own response slots
        ([bw_if]), and an ownership fact ([KOwns k (isRdSq i)], the B-6
        escape) as well: the response slots keep the possibility and the
        ghost. *)
    Definition GslFix (k : CallKey FS) : PRel VB VF := fun s s' => Gsl si k s s' /\ ps_poss s' = ps_poss s.

    Definition GslRes (k : CallKey FS) : PRel VB VF := fun s s' => GslFix k s s' /\ ps_ghost s' = ps_ghost s.

    Lemma gslfix_gsl k s s' : GslFix k s s' -> Gsl si k s s'.
    Proof. intros [H _]. exact H. Qed.

    Lemma gslres_fix k s s' : GslRes k s s' -> GslFix k s s'.
    Proof. intros [H _]. exact H. Qed.

    (** [ns_guar] for slots with these guarantees. *)
    Lemma gslfixV_gslV k s s' : liftGL (GslFix k) s s' -> GslV si k s s'.
    Proof. intros [[Hg _] Hl]. split; [exact Hg | exact Hl]. Qed.

    Lemma gslresV_gslV k s s' : liftGL (GslRes k) s s' -> GslV si k s s'.
    Proof. intros [[[Hg _] _] Hl]. split; [exact Hg | exact Hl]. Qed.

    (** The maintenance lemmas of SLLRAInv Part 7 give them. *)
    Lemma isl_response_res k t hu o (r : sar o) (σ σ' : State VB) p (γ : Ghost ES FS) :
      IB (σ, p, γ) -> Step VB (Build_ThreadEvent t (@ResEv ES hu o r)) σ σ' ->
      IB (σ', p, γ) /\ GslRes k (σ, p, γ) (σ', p, γ).
    Proof.
      intros HI Hs. destruct (isl_response si tw k t hu o r σ σ' p γ HI Hs) as [HI' Hg].
      split; [exact HI' | split; [split; [exact Hg | reflexivity] | reflexivity]].
    Qed.

    Lemma isl_inv_noreg_fix k t hu o (σ σ' : State VB) A Pf P (γ γ' : Ghost ES FS) :
      IB (σ, POk (A, Pf) P, γ) -> ghost_emit k (IE t hu o) γ γ' -> Step VB (IE t hu o) σ σ' ->
      (forall l v, o <> sWr l v) -> (forall ls, lin_lookup k ls P -> Coup si k ls γ') ->
      IB (σ', POk (A, Pf) P, γ') /\ GslFix k (σ, POk (A, Pf) P, γ) (σ', POk (A, Pf) P, γ').
    Proof.
      intros HI Hge Hs Hn Hc. destruct (isl_inv_noreg si tw k t hu o σ σ' A Pf P γ γ' HI Hge Hs Hn Hc) as [HI' Hg].
      split; [exact HI' | split; [exact Hg | reflexivity]].
    Qed.

    (** Base stability under the refined guarantees. *)
    Lemma krec_stable_fix k o : Stable IB (GslFix k) (KRec si o).
    Proof. intros s s' (A & Pf & P & Hp & Hin) [_ Hpp] _. exists A, Pf, P. rewrite Hpp. split; [exact Hp | exact Hin]. Qed.

    Lemma klook_stable_fix k k' ls : Stable IB (GslFix k) (KLook si k' ls).
    Proof. intros s s' (A & Pf & P & Hp & Hl) [_ Hpp] _. exists A, Pf, P. rewrite Hpp. split; [exact Hp | exact Hl]. Qed.

    Lemma kseqge_stable_fix k i v : Stable IB (GslFix k) (KSeqGe si i v).
    Proof. apply (Stable_mono IB _ (Gsl si k)); [exact (gslfix_gsl k) | apply kseqge_stable_g]. Qed.

    Lemma krdval_stable_fix k i v pr x : Stable IB (GslFix k) (KRdVal si i v pr x).
    Proof. apply (Stable_mono IB _ (Gsl si k)); [exact (gslfix_gsl k) | apply krdval_stable_g]. Qed.

    Lemma kowns_stable_res k k' Q : Stable IB (GslRes k) (KOwns si k' Q).
    Proof. intros s s' Hs [_ Hg] _. unfold KOwns in *. rewrite Hg. exact Hs. Qed.

    Lemma notnoown_stable_res k k' : Stable IB (GslRes k) (fun s => ~ NoOwn k' (ps_ghost s)).
    Proof. intros s s' Hs [_ Hg] _. rewrite Hg. exact Hs. Qed.

    (** Under the rely of [k], [k]'s ghost entries are kept both ways. *)
    Lemma notnoown_stable_r k : Stable IB (Rsl si k) (fun s => ~ NoOwn k (ps_ghost s)).
    Proof.
      intros s s' Hs (_ & A1 & Pf1 & P1 & A1' & Pf1' & P1' & _ & _ & _ & _ & Hgh & _) _ Hno.
      apply Hs. intros e He Ho. apply (Hno e); [apply (Hgh e Ho); exact He | exact Ho].
    Qed.

    (** *** Stability of the value edges and the package *)

    Lemma edgeG_stable (r : PRel VB VF) i κG :
      (forall v, Stable IB r (KSeqGe si i v)) -> Stable IV (liftGL r) (EdgeG i κG).
    Proof.
      intros Hr s s' (r0 & H1 & H2) Hrel HI. exists r0.
      split; [exact (krd_stable IV r κG (Sq i) r0 s s' H1 Hrel HI) |].
      exact (stable_liftL (LogOK (E := ES) δS) IB r _ (Hr r0) s s' H2 Hrel HI).
    Qed.

    Lemma edgeD_stable (r : PRel VB VF) i κG κd l pr :
      (forall v x, Stable IB r (KRdVal si i v pr x)) -> Stable IV (liftGL r) (EdgeD i κG κd l pr).
    Proof.
      intros Hr s s' (r0 & ad & H1 & H2 & H3) Hrel HI. exists r0, ad.
      split; [exact (krd_stable IV r κG (Sq i) r0 s s' H1 Hrel HI) |].
      split; [exact (krd_stable IV r κd l ad s s' H2 Hrel HI) |].
      exact (stable_liftL (LogOK (E := ES) δS) IB r _ (Hr r0 ad) s s' H3 Hrel HI).
    Qed.

    Lemma pkgAt_stable (r : PRel VB VF) k i κG κx κy r0 ax cy q vx vy :
      Stable IB r (KRec si (@RelaxedTraceLin.Build_Op FS k (fR i) (vx, vy))) -> Stable IB r (KSeqGe si i q) ->
      Stable IV (liftGL r) (PkgAt k i κG κx κy r0 ax cy q vx vy).
    Proof.
      intros Hrec Hq s s' (H1 & H2 & H3 & H4 & H5 & H6 & H7) Hrel HI.
      split; [exact (krd_stable IV r _ _ _ s s' H1 Hrel HI) |].
      split; [exact (krd_stable IV r _ _ _ s s' H2 Hrel HI) |].
      split; [exact (krd_stable IV r _ _ _ s s' H3 Hrel HI) |].
      split; [exact (stable_liftL (LogOK (E := ES) δS) IB r _ Hrec s s' H4 Hrel HI) |].
      split; [exact H5 |].
      split; [exact (stable_liftL (LogOK (E := ES) δS) IB r _ Hq s s' H6 Hrel HI) | exact H7].
    Qed.

    Lemma pkgT_stable (r : PRel VB VF) k i κG κx κy κT :
      (forall vx vy, Stable IB r (KRec si (@RelaxedTraceLin.Build_Op FS k (fR i) (vx, vy)))) ->
      (forall q, Stable IB r (KSeqGe si i q)) ->
      Stable IV (liftGL r) (PkgT k i κG κx κy κT).
    Proof.
      intros Hrec Hq s s' (r0 & ax & cy & q & vx & vy & r0' & H & HT & Hle) Hrel HI.
      exists r0, ax, cy, q, vx, vy, r0'.
      split; [exact (pkgAt_stable r k i κG κx κy r0 ax cy q vx vy (Hrec vx vy) (Hq q) s s' H Hrel HI) |].
      split; [exact (krd_stable IV r _ _ _ s s' HT Hrel HI) | exact Hle].
    Qed.

    (** Generic helpers for the final edges. *)
    Lemma Stable_or_v (I' : Assn V VF) (r : PRel V VF) (P Q : Assn V VF) :
      Stable I' r P -> Stable I' r Q -> Stable I' r (fun s => P s \/ Q s).
    Proof. intros HP HQ s s' [H | H] Hr HI; [left; exact (HP s s' H Hr HI) | right; exact (HQ s s' H Hr HI)]. Qed.

    Lemma stable_res_of_fix k' (P : Assn V VF) :
      Stable IV (liftGL (GslFix k')) P -> Stable IV (liftGL (GslRes k')) P.
    Proof.
      apply (Stable_mono IV _ (liftGL (GslFix k'))). intros s s' [Hg Hl]. split; [exact (gslres_fix k' _ _ Hg) | exact Hl].
    Qed.

    Lemma stable_g_of_fix k' (P : Assn V VF) :
      Stable IV (GslV si k') P -> Stable IV (liftGL (GslFix k')) P.
    Proof. apply (Stable_mono IV _ (GslV si k')). exact (gslfixV_gslV k'). Qed.

    (** Instances: the rely of the reader [k], and the guarantees of the
        own slots (for [EdgeG]/[EdgeD], every [GslV]). *)
    Lemma edgeG_stable_r k i κG : Stable IV (RslV si k) (EdgeG i κG).
    Proof. apply edgeG_stable. intros v. exact (kseqge_stable_r si tw k i v). Qed.

    Lemma edgeG_stable_g k i κG : Stable IV (GslV si k) (EdgeG i κG).
    Proof. apply edgeG_stable. intros v. apply kseqge_stable_g. Qed.

    Lemma edgeD_stable_r k i κG κd l pr : Stable IV (RslV si k) (EdgeD i κG κd l pr).
    Proof. apply edgeD_stable. intros v x. exact (krdval_stable_r si tw k i v pr x). Qed.

    Lemma edgeD_stable_g k i κG κd l pr : Stable IV (GslV si k) (EdgeD i κG κd l pr).
    Proof. apply edgeD_stable. intros v x. apply krdval_stable_g. Qed.

    Lemma pkgT_stable_r k i κG κx κy κT : Stable IV (RslV si k) (PkgT k i κG κx κy κT).
    Proof.
      apply pkgT_stable; [intros vx vy; exact (krec_stable si tw k (@RelaxedTraceLin.Build_Op FS k (fR i) (vx, vy)) eq_refl)
                         | intros q; exact (kseqge_stable_r si tw k i q)].
    Qed.

    Lemma pkgT_stable_fix k' k i κG κx κy κT : Stable IV (liftGL (GslFix k')) (PkgT k i κG κx κy κT).
    Proof. apply pkgT_stable; [intros vx vy; apply krec_stable_fix | intros q; apply kseqge_stable_fix]. Qed.

    Lemma pkgT_stable_res k' k i κG κx κy κT : Stable IV (liftGL (GslRes k')) (PkgT k i κG κx κy κT).
    Proof. apply stable_res_of_fix. apply pkgT_stable_fix. Qed.

    (** The B-6 escape on the final edge: [k] owns an entry. *)
    Lemma notnoownV_stable_r k : Stable IV (RslV si k) (fun s => ~ NoOwn k (ps_ghost s)).
    Proof. exact (stable_liftL (LogOK (E := ES) δS) IB (Rsl si k) _ (notnoown_stable_r k)). Qed.

    Lemma notnoownV_stable_res k' k : Stable IV (liftGL (GslRes k')) (fun s => ~ NoOwn k (ps_ghost s)).
    Proof. exact (stable_liftL (LogOK (E := ES) δS) IB (GslRes k') _ (notnoown_stable_res k' k)). Qed.

    Lemma kownsV_stable_r k Q : Stable IV (RslV si k) (liftA (KOwns si k Q)).
    Proof. exact (stable_liftL (LogOK (E := ES) δS) IB (Rsl si k) _ (kowns_stable si tw k Q)). Qed.

    Lemma kownsV_stable_res k' k Q : Stable IV (liftGL (GslRes k')) (liftA (KOwns si k Q)).
    Proof. exact (stable_liftL (LogOK (E := ES) δS) IB (GslRes k') _ (kowns_stable_res k' k Q)). Qed.

    (** An own emission of a non-[Q] invocation keeps "[k] owns a [Q]
        entry" (an [rd Sx_i] or [rd Sy_i] keeps the pending final
        [rd Sq_i]). *)
    Lemma owns_emit_keep k Q t hu o (γ γ' : Ghost ES FS) :
      Owns si k Q γ -> ghost_emit k (IE t hu o) γ γ' -> ~ Q o -> Owns si k Q γ'.
    Proof.
      intros (e & He & Ho & Hq) Hge Hn. exists e. split; [| split; [exact Ho | exact Hq]].
      apply (ghost_emit_keeps_neq k (IE t hu o) γ γ' e Hge); [| exact He].
      intros ->. apply Hn. exact Hq.
    Qed.

    (** *** Establishment at the read's own events *)

    (** [EdgeG] mentions only the memory: it survives any step that does
        not lower [Sq_i]. *)
    Lemma edgeG_step i κG ev (σ σ' : State V) p p' γ γ' :
      EdgeG i κG (σ, p, γ) -> Step V ev σ σ' -> regsV σ (Sq i) <= regsV σ' (Sq i) -> EdgeG i κG (σ', p', γ').
    Proof.
      intros (r0 & Hk & Hge) Hs Hle. exists r0. split; [exact (krd_step _ σ σ' _ _ _ _ _ _ _ Hs Hk) |].
      unfold liftA, KSeqGe in Hge |- *. rewrite regs_dropS in Hge |- *. cbn [ps_mem fst] in Hge |- *. lia.
    Qed.

    (** At [κG] (first read of [Sq_i]). *)
    Lemma edgeG_inv t hG i (σ σ' : State V) p γ :
      Step V (IE t hG (sRd (Sq i))) σ σ' -> EdgeG i (t, hG) (σ', p, γ).
    Proof.
      intros Hs. destruct (krd_inv t hG (Sq i) σ σ' p γ Hs) as [Hr Hk]. exists (regsV σ (Sq i)).
      split; [exact Hk |]. unfold liftA, KSeqGe. rewrite regs_dropS. cbn [ps_mem fst]. rewrite Hr. apply le_n.
    Qed.

    (** At a data read [κd] of [l] (the abstract state is unchanged by
        this emission): [JEven] gives the [KRdVal] fact. *)
    Lemma edgeD_inv t hG hd i l pr (σ σ' : State V) A Pf P (γ γ' : Ghost ES FS) :
      (forall m : Regs, (m (Sx i), m (Sy i)) = A i -> pr (A i) = m l) ->
      IV (σ, POk (A, Pf) P, γ) -> EdgeG i (t, hG) (σ, POk (A, Pf) P, γ) ->
      Step V (IE t hd (sRd l)) σ σ' -> EdgeD i (t, hG) (t, hd) l pr (σ', POk (A, Pf) P, γ').
    Proof.
      intros Hpl [HI _] (r0 & Hg & Hge) Hs.
      destruct (krd_inv t hd l σ σ' (POk (A, Pf) P) γ' Hs) as [Hr Hk].
      exists r0, (regsV σ l). split; [exact (krd_step _ σ σ' _ _ _ _ _ _ _ Hs Hg) |]. split; [exact Hk |].
      unfold liftA, KSeqGe in Hge. rewrite regs_dropS in Hge. cbn [ps_mem fst] in Hge.
      exists A, Pf, P. split; [reflexivity |]. rewrite regs_dropS. cbn [ps_mem fst]. rewrite Hr.
      split; [exact Hge |]. intros Hq Ev.
      destruct HI as (A1 & Pf1 & P1 & Hp & _ & HC). cbn in Hp. injection Hp as <- <- <-.
      apply Hpl. apply (ic_jeven si tw _ _ _ _ _ HC i). change (Nat.even (regsV σ (Sq i)) = true).
      rewrite Hq. exact Ev.
    Qed.

    Lemma edgeX_inv t hG hX i (σ σ' : State V) A Pf P (γ γ' : Ghost ES FS) :
      IV (σ, POk (A, Pf) P, γ) -> EdgeG i (t, hG) (σ, POk (A, Pf) P, γ) ->
      Step V (IE t hX (sRd (Sx i))) σ σ' -> EdgeD i (t, hG) (t, hX) (Sx i) fst (σ', POk (A, Pf) P, γ').
    Proof. apply edgeD_inv. intros m Hm. rewrite <- Hm. reflexivity. Qed.

    Lemma edgeY_inv t hG hY i (σ σ' : State V) A Pf P (γ γ' : Ghost ES FS) :
      IV (σ, POk (A, Pf) P, γ) -> EdgeG i (t, hG) (σ, POk (A, Pf) P, γ) ->
      Step V (IE t hY (sRd (Sy i))) σ σ' -> EdgeD i (t, hG) (t, hY) (Sy i) snd (σ', POk (A, Pf) P, γ').
    Proof. apply edgeD_inv. intros m Hm. rewrite <- Hm. reflexivity. Qed.

    (** At the linearization point, the final [rd Sq_i] [κT = (t, hT)],
        with the abstract update of [isl_read_lp]: the two [r0] of
        [EdgeD] agree ([sl_logval_rd]); the package records
        [q := Sq_i] and [(vx, vy) := A i] of the LP; and the LP itself
        logs [q] as the value of [κT]. *)
    Lemma pkgT_lp k i κG κx κy t hT (σ σ' : State V) A Pf P P' (γ γ' : Ghost ES FS) :
      IV (σ, POk (A, Pf) P, γ) ->
      EdgeD i κG κx (Sx i) fst (σ, POk (A, Pf) P, γ) -> EdgeD i κG κy (Sy i) snd (σ, POk (A, Pf) P, γ) ->
      Step V (IE t hT (sRd (Sq i))) σ σ' ->
      exists r0 ax cy,
        PkgAt k i κG κx κy r0 ax cy (regsV σ (Sq i)) (fst (A i)) (snd (A i))
          (σ', POk (A, @RelaxedTraceLin.Build_Op FS k (fR i) (A i) :: Pf) P', γ') /\
        KRd (t, hT) (Sq i) (regsV σ (Sq i)) (σ', POk (A, @RelaxedTraceLin.Build_Op FS k (fR i) (A i) :: Pf) P', γ').
    Proof.
      intros HI (r0 & ax & Hg & Hx & (A1 & Pf1 & P1 & Hp1 & Hle & Hvx)) (r0' & cy & Hg' & Hy & (A2 & Pf2 & P2 & Hp2 & _ & Hvy)) Hs.
      cbn in Hp1, Hp2. injection Hp1 as <- <- <-. injection Hp2 as <- <- <-.
      assert (E0 : r0' = r0) by exact (krd_unique _ κG (Sq i) r0' r0 HI Hg' Hg). subst r0'.
      destruct (krd_inv t hT (Sq i) σ σ' (POk (A, @RelaxedTraceLin.Build_Op FS k (fR i) (A i) :: Pf) P') γ' Hs) as [Hr Hk].
      rewrite regs_dropS in Hle, Hvx, Hvy. cbn [ps_mem fst] in Hle, Hvx, Hvy.
      exists r0, ax, cy. split; [| exact Hk].
      split; [exact (krd_step _ σ σ' _ _ _ _ _ _ _ Hs Hg) |].
      split; [exact (krd_step _ σ σ' _ _ _ _ _ _ _ Hs Hx) |].
      split; [exact (krd_step _ σ σ' _ _ _ _ _ _ _ Hs Hy) |].
      split; [exists A, (RelaxedTraceLin.Build_Op k (fR i) (A i) :: Pf), P'; split; [reflexivity |];
              left; rewrite <- surjective_pairing; reflexivity |].
      split; [exact Hle |].
      split; [unfold liftA, KSeqGe; rewrite regs_dropS; cbn [ps_mem fst]; rewrite Hr; apply le_n |].
      intros Hq Ev. split; [exact (Hvx Hq Ev) | exact (Hvy Hq Ev)].
    Qed.

    Corollary pkgT_lp_ex k i κG κx κy t hT (σ σ' : State V) A Pf P P' (γ γ' : Ghost ES FS) :
      IV (σ, POk (A, Pf) P, γ) ->
      EdgeD i κG κx (Sx i) fst (σ, POk (A, Pf) P, γ) -> EdgeD i κG κy (Sy i) snd (σ, POk (A, Pf) P, γ) ->
      Step V (IE t hT (sRd (Sq i))) σ σ' ->
      PkgT k i κG κx κy (t, hT) (σ', POk (A, @RelaxedTraceLin.Build_Op FS k (fR i) (A i) :: Pf) P', γ').
    Proof.
      intros HI Hx Hy Hs. destruct (pkgT_lp k i κG κx κy t hT σ σ' A Pf P P' γ γ' HI Hx Hy Hs) as (r0 & ax & cy & H & Hk).
      exists r0, ax, cy, (regsV σ (Sq i)), (fst (A i)), (snd (A i)), (regsV σ (Sq i)).
      split; [exact H |]. split; [exact Hk | apply le_n].
    Qed.

    (** Across any step that keeps the abstract state and does not lower
        [Sq_i] (the reader's own responses). *)
    Lemma pkgAt_step k i κG κx κy r0 ax cy q vx vy ev (σ σ' : State V) p γ γ' :
      PkgAt k i κG κx κy r0 ax cy q vx vy (σ, p, γ) -> Step V ev σ σ' -> regsV σ (Sq i) <= regsV σ' (Sq i) ->
      PkgAt k i κG κx κy r0 ax cy q vx vy (σ', p, γ').
    Proof.
      intros (H1 & H2 & H3 & H4 & H5 & H6 & H7) Hs Hle.
      split; [exact (krd_step _ σ σ' _ _ _ _ _ _ _ Hs H1) |].
      split; [exact (krd_step _ σ σ' _ _ _ _ _ _ _ Hs H2) |].
      split; [exact (krd_step _ σ σ' _ _ _ _ _ _ _ Hs H3) |].
      split; [exact H4 |]. split; [exact H5 |].
      split; [| exact H7]. unfold liftA, KSeqGe in H6 |- *. rewrite regs_dropS in H6 |- *. cbn [ps_mem fst] in H6 |- *. lia.
    Qed.

    Lemma pkgT_step k i κG κx κy κT ev (σ σ' : State V) p γ γ' :
      PkgT k i κG κx κy κT (σ, p, γ) -> Step V ev σ σ' -> regsV σ (Sq i) <= regsV σ' (Sq i) ->
      PkgT k i κG κx κy κT (σ', p, γ').
    Proof.
      intros (r0 & ax & cy & q & vx & vy & r0' & H & HT & Hle') Hs Hle. exists r0, ax, cy, q, vx, vy, r0'.
      split; [exact (pkgAt_step k i κG κx κy r0 ax cy q vx vy ev σ σ' p γ γ' H Hs Hle) |].
      split; [exact (krd_step _ σ σ' _ _ _ _ _ _ _ Hs HT) | exact Hle'].
    Qed.

    (** *** The identification at the return ([bw_sum] / [Close])

        The machine returns [(a, c)] after an iteration whose responses
        were [sv] ([κG]), [a] ([κx]), [c] ([κy]), [sv'] ([κT]), with
        [rok sv sv' = true].  The [fin]s of these four response slots give
        the [KRd] facts; the [fin] of [κT]'s response also carries
        [PkgT].  Then the logged values are the returned ones, [q = r0]
        is even, and the record [(vx, vy)] made at the LP (where it was
        [A i]) is [(a, c)]. *)
    Lemma pkgT_vals k i κG κx κy κT r0 ax cy q vx vy r0' (s : PState V VF) (sv a c sv' : nat) :
      IV s -> PkgAt k i κG κx κy r0 ax cy q vx vy s -> KRd κT (Sq i) r0' s -> q <= r0' ->
      KRd κG (Sq i) sv s -> KRd κx (Sx i) a s -> KRd κy (Sy i) c s -> KRd κT (Sq i) sv' s ->
      rok sv sv' = true -> (vx, vy) = (a, c).
    Proof.
      intros HI (H1 & H2 & H3 & _ & H5 & _ & H7) HT Hle HG HX HY HT' Hok.
      pose proof (krd_unique s κG (Sq i) r0 sv HI H1 HG) as E1.
      pose proof (krd_unique s κx (Sx i) ax a HI H2 HX) as E2.
      pose proof (krd_unique s κy (Sy i) cy c HI H3 HY) as E3.
      pose proof (krd_unique s κT (Sq i) r0' sv' HI HT HT') as E4.
      rewrite <- E1, <- E4 in Hok. rewrite <- E2, <- E3. apply rok_spec in Hok as [Ev Heq].
      assert (Hq : q = r0) by lia. destruct (H7 Hq Ev) as [-> ->]. reflexivity.
    Qed.

    (** The returned pair is the abstract value at the LP. *)
    Corollary read_value_is_lp_value k i κG κx κy κT r0 ax cy q (Alp : nat * nat) r0' (s : PState V VF) (sv a c sv' : nat) :
      IV s -> PkgAt k i κG κx κy r0 ax cy q (fst Alp) (snd Alp) s -> KRd κT (Sq i) r0' s -> q <= r0' ->
      KRd κG (Sq i) sv s -> KRd κx (Sx i) a s -> KRd κy (Sy i) c s -> KRd κT (Sq i) sv' s ->
      rok sv sv' = true -> (a, c) = Alp.
    Proof.
      intros HI H HT Hle HG HX HY HT' Hok.
      rewrite <- (pkgT_vals k i κG κx κy κT r0 ax cy q (fst Alp) (snd Alp) r0' s sv a c sv' HI H HT Hle HG HX HY HT' Hok).
      symmetry. apply surjective_pairing.
    Qed.

    (** A record of [k] in a state of the invariant: [k] is at [ls_lini]
        with it, so the read postcondition [Qsl] holds. *)
    Lemma qsl_of_krec k i (r : nat * nat) (s : PState VB VF) :
      IB s -> KRec si (@RelaxedTraceLin.Build_Op FS k (fR i) r) s -> Qsl si k (fR i) r s.
    Proof.
      intros (A & Pf & P & Hp & _ & HC) (A' & Pf' & P' & Hp' & Hin). rewrite Hp in Hp'. injection Hp' as <- <- <-.
      exists A, Pf, P. split; [exact Hp |]. right. split; [| exact Hin].
      exact (ic_rec si tw _ _ _ _ _ HC _ Hin).
    Qed.

    (** The return of the validating path: [Qsl] over [EIhlv]. *)
    Theorem sl_read_close k i κG κx κy κT (s : PState V VF) (sv a c sv' : nat) :
      IV s -> PkgT k i κG κx κy κT s ->
      KRd κG (Sq i) sv s -> KRd κx (Sx i) a s -> KRd κy (Sy i) c s -> KRd κT (Sq i) sv' s ->
      rok sv sv' = true -> QslV si k (fR i) (a, c) s.
    Proof.
      intros HI (r0 & ax & cy & q & vx & vy & r0' & H & HT & Hle) HG HX HY HT' Hok.
      pose proof (pkgT_vals k i κG κx κy κT r0 ax cy q vx vy r0' s sv a c sv' HI H HT Hle HG HX HY HT' Hok) as E.
      injection E as -> ->. destruct H as (_ & _ & _ & Hrec & _).
      exact (qsl_of_krec k i (a, c) (dropS s) (islV_base si tw s HI) Hrec).
    Qed.

    (** With the B-6 escape: on a path that validates before the ghost's
        last iteration (no LP on this path), the [fin] of [κT]'s response
        carries "[k] owns an entry" instead of [PkgT]; either way
        the read postcondition [Qrd] holds. *)
    Theorem sl_read_close_rd k i κG κx κy κT (s : PState V VF) (sv a c sv' : nat) :
      IV s -> (PkgT k i κG κx κy κT s \/ ~ NoOwn k (ps_ghost s)) ->
      KRd κG (Sq i) sv s -> KRd κx (Sx i) a s -> KRd κy (Sy i) c s -> KRd κT (Sq i) sv' s ->
      rok sv sv' = true -> QrdV si k i (a, c) s.
    Proof.
      intros HI [Hp | Hn] HG HX HY HT Hok.
      - left. exact (sl_read_close k i κG κx κy κT s sv a c sv' HI Hp HG HX HY HT Hok).
      - right. exact Hn.
    Qed.

    Corollary sl_read_close_owns k Q i (s : PState V VF) (r : nat * nat) :
      Owns si k Q (ps_ghost s) -> QrdV si k i r s.
    Proof. intros H. right. exact (owns_not_noown si k Q _ H). Qed.

    (** ** Part 6. The read's own updates over [EIhlv] (a check of the kit)

        [EvUpdate]s for every kind of event of the read [k = (t, h)] of
        instance [i], each from the maintenance lemmas of SLLRAInv Part 7
        and the kit above.  The read is known to be in the pool with its
        operation ([KHas], carried along the invocation chain). *)

    (** [k] is in the pool with operation [o] (any phase). *)
    Definition KHas (k : CallKey FS) (o : FOp) : Assn V VF := fun s =>
      exists A Pf P, ps_poss s = POk (A, Pf) P /\ HasOp si k o P.

    Lemma khas_stable_r k o : Stable IV (RslV si k) (KHas k o).
    Proof.
      intros s s' (A & Pf & P & Hp & (ls & Hl & Ho)) [(_ & A1 & Pf1 & P1 & A1' & Pf1' & P1' & Hp1 & Hp1' & Hlk & _) _] _.
      change (ps_poss (dropS s)) with (ps_poss s) in Hp1. change (ps_poss (dropS s')) with (ps_poss s') in Hp1'.
      rewrite Hp in Hp1. injection Hp1 as <- <- <-. exists A1', Pf1', P1'. split; [exact Hp1' |].
      exists ls. split; [exact (Hlk ls Hl) | exact Ho].
    Qed.

    Lemma khas_stable_fix k' k o : Stable IV (liftGL (GslFix k')) (KHas k o).
    Proof.
      intros s s' H [[_ Hpp] _] _. change (ps_poss s' = ps_poss s) in Hpp. unfold KHas. rewrite Hpp. exact H.
    Qed.

    (** The coupling of a read of [i] whose emitted invocation is not an
        [rd Sq_i] is unchanged by the emission: if it owned an [rd Sq_i]
        (it is at [ls_inv]), it owns one afterwards (the final [rd Sq_i]
        stays pending).  The counterpart of SL2InvLog's
        [coup_emit_nonrmb]. *)
    Lemma coup_emit_nonrdsq k i t hu o (σ : State VB) A Pf P (γ γ' : Ghost ES FS) :
      IB (σ, POk (A, Pf) P, γ) -> ghost_emit k (IE t hu o) γ γ' -> ~ isRdSq i o -> HasOp si k (fR i) P ->
      forall ls, lin_lookup k ls P -> Coup si k ls γ'.
    Proof.
      intros HI Hge Hn (ls0 & Hl0 & Ho0) ls Hl.
      destruct HI as (A1 & Pf1 & P1 & Hp & _ & HC). cbn in Hp. injection Hp as <- <- <-.
      pose proof (RelaxedHoareInherit.lookup_unique_gen P k _ _ (ic_wf si tw _ _ _ _ _ HC) Hl Hl0) as ->.
      pose proof (ic_coup si tw _ _ _ _ _ HC _ Hl0) as Hc. rewrite lin_key_make_lin_entry in Hc.
      unfold Coup in Hc |- *. cbn [lin_state make_lin_entry] in Hc. rewrite Ho0 in Hc |- *.
      rewrite Hc. split.
      - intros Hown. apply (owns_emit_keep k (isRdSq i) t hu o γ γ' Hown Hge). exact Hn.
      - apply owns_incl. exact (ghost_emit_incl k (IE t hu o) γ γ' Hge).
    Qed.

    (** An invocation of the read that writes no register and is not an
        [rd Sq_i] (its [rd Sx_i], [rd Sy_i]): no abstract step, the
        guarantee keeps the abstract state ([GslFix]). *)
    Theorem rd_noreg_update t (h : handle FS) i (hu : nat) o (Pd Qd : Assn V VF) :
      (forall l v, o <> sWr l v) -> ~ isRdSq i o ->
      (forall σ σ' p γ γ', Pd (σ, p, γ) -> IV (σ, p, γ) -> ghost_emit (t, h) (IE t hu o) γ γ' ->
         Step V (IE t hu o) σ σ' -> Qd (σ', p, γ')) ->
      EvUpdate IV (liftGL (GslFix (t, h))) (t, h) (IE t hu o)
        (fun s => Pd s /\ KHas (t, h) (fR i) s) (fun s => Qd s /\ KHas (t, h) (fR i) s).
    Proof.
      intros Hnw Hnr HQ σ p γ γ' [Hd Hhas] HI Hge σ' Hs.
      pose proof HI as [HIb HJ]. pose proof Hhas as (A & Pf & P & Hp & Hop). cbn [ps_poss fst snd] in Hp. subst p.
      destruct (isl_inv_noreg_fix (t, h) t hu o (fst σ) (fst σ') A Pf P γ γ' HIb Hge (stepV_base _ _ _ Hs) Hnw
                  (coup_emit_nonrdsq (t, h) i t hu o (fst σ) A Pf P γ γ' HIb Hge Hnr Hop)) as [HI' Hg].
      exists (POk (A, Pf) P). split; [apply rt_refl |].
      split; [split; [exact (HQ σ σ' _ γ γ' Hd HI Hge Hs) | exact Hhas] |].
      split; [split; [exact HI' | exact (logok_step (E := ES) δS _ σ σ' Hs HJ)] |].
      split; [exact Hg | exact (log_steps_step VB _ σ σ' Hs)].
    Qed.

    Lemma ivV_poss (σ : State V) p (γ : Ghost ES FS) : IV (σ, p, γ) -> exists A Pf P, p = POk (A, Pf) P.
    Proof. intros [(A & Pf & P & Hp & _) _]. exists A, Pf, P. exact Hp. Qed.

    Lemma rdx_not_rdsq i : ~ isRdSq i (sRd (Sx i)).
    Proof. unfold isRdSq. discriminate. Qed.

    Lemma rdy_not_rdsq i : ~ isRdSq i (sRd (Sy i)).
    Proof. unfold isRdSq. discriminate. Qed.

    (** The data reads [κx = (t, hX)], [κy = (t, hY)]. *)
    Corollary rd_X_update t (h : handle FS) i (hG hX : nat) :
      EvUpdate IV (liftGL (GslFix (t, h))) (t, h) (IE t hX (sRd (Sx i)))
        (fun s => EdgeG i (t, hG) s /\ KHas (t, h) (fR i) s)
        (fun s => EdgeD i (t, hG) (t, hX) (Sx i) fst s /\ KHas (t, h) (fR i) s).
    Proof.
      apply (rd_noreg_update t h i hX (sRd (Sx i))); [exact (rd_noreg (Sx i)) | exact (rdx_not_rdsq i) |].
      intros σ σ' p γ γ' Hg HI _ Hs. destruct (ivV_poss σ p γ HI) as (A & Pf & P & ->).
      exact (edgeX_inv t hG hX i σ σ' A Pf P γ γ' HI Hg Hs).
    Qed.

    Corollary rd_Y_update t (h : handle FS) i (hG hY : nat) :
      EvUpdate IV (liftGL (GslFix (t, h))) (t, h) (IE t hY (sRd (Sy i)))
        (fun s => EdgeG i (t, hG) s /\ KHas (t, h) (fR i) s)
        (fun s => EdgeD i (t, hG) (t, hY) (Sy i) snd s /\ KHas (t, h) (fR i) s).
    Proof.
      apply (rd_noreg_update t h i hY (sRd (Sy i))); [exact (rd_noreg (Sy i)) | exact (rdy_not_rdsq i) |].
      intros σ σ' p γ γ' Hg HI _ Hs. destruct (ivV_poss σ p γ HI) as (A & Pf & P & ->).
      exact (edgeY_inv t hG hY i σ σ' A Pf P γ γ' HI Hg Hs).
    Qed.

    (** An [rd Sq_i] of the read (the first or the final one of an
        iteration): the linearization point when the read owns no
        [rd Sq_i] afterwards ([isl_read_lp]; [Qlp] is what the derivation
        concludes from the LP transition, e.g. [PkgT] by [pkgT_lp_ex]),
        otherwise no abstract step and the read owns an [rd Sq_i]
        afterwards (the B-6 escape).  [k] is at [ls_inv] here because it owns the
        emitted [rd Sq_i] ([Coup]).  [Pc]/[Qc] is a part of the
        assertion that does not depend on the abstract state (e.g.
        [EdgeG], established by the emission itself).  The counterpart of
        SL2InvLog's [rd_rmb_update]. *)
    Theorem rd_rdsq_update (Hsi : forall o o', slx o o' -> si o o') t (h : handle FS) i (hR : nat)
        (Pd Pc Qlp Qc : Assn V VF) :
      (forall (σ σ' : State V) (A : AS) (Pf : list OpF) (P P' : LinPool FS) (γ γ' : Ghost ES FS),
         Pd (σ, POk (A, Pf) P, γ) -> IV (σ, POk (A, Pf) P, γ) ->
         Step V (IE t hR (sRd (Sq i))) σ σ' -> lin_invoke_update t h (fR i) P P' ->
         Qlp (σ', POk (A, @RelaxedTraceLin.Build_Op FS (t, h) (fR i) (A i) :: Pf) P', γ')) ->
      (forall (σ σ' : State V) p p' (γ γ' : Ghost ES FS), Pc (σ, p, γ) -> Step V (IE t hR (sRd (Sq i))) σ σ' ->
         Qc (σ', p', γ')) ->
      EvUpdate IV (GslV si (t, h)) (t, h) (IE t hR (sRd (Sq i)))
        (fun s => Pd s /\ Pc s /\ KHas (t, h) (fR i) s)
        (fun s => (Qlp s \/ liftA (KOwns si (t, h) (isRdSq i)) s) /\ Qc s /\ KHas (t, h) (fR i) s).
    Proof.
      intros HQ HPc σ p γ γ' (Hd & Hpc & Hhas) HI Hge σ' Hs.
      pose proof HI as [HIb HJ].
      destruct Hhas as (A & Pf & P & Hp & (ls & Hl & Hop)). cbn [ps_poss fst snd] in Hp. subst p.
      pose proof HIb as (A1 & Pf1 & P1 & Hp1 & _ & HC). cbn in Hp1. injection Hp1 as <- <- <-.
      assert (Hown : Owns si (t, h) (isRdSq i) γ).
      { destruct (ghost_emit_ie si (t, h) t hR (sRd (Sq i)) γ γ' Hge) as (g1 & g2 & -> & _ & _).
        exists (Build_ScheduledEvent (t, h) (IE t hR (sRd (Sq i)))).
        split; [apply in_or_app; right; left; reflexivity | split; [reflexivity | exact eq_refl]]. }
      assert (Hls : ls = @ls_inv FS (fR i)).
      { pose proof (ic_coup si tw _ _ _ _ _ HC _ Hl) as Hc. rewrite lin_key_make_lin_entry in Hc.
        unfold Coup in Hc. cbn [lin_state make_lin_entry] in Hc. rewrite Hop in Hc. apply Hc in Hown.
        destruct ls as [o | o | o r]; cbn in Hop, Hown |- *; [subst o; reflexivity | discriminate Hown | discriminate Hown]. }
      subst ls.
      destruct (owns_dec si (t, h) (isRdSq i) γ' (isRdSq_dec i)) as [Hown' | Hnown'].
      - (* not the last [rd Sq_i]: no abstract step *)
        assert (Hc' : forall ls, lin_lookup (t, h) ls P -> Coup si (t, h) ls γ').
        { intros ls Hl'. rewrite (RelaxedHoareInherit.lookup_unique_gen P (t, h) _ _ (ic_wf si tw _ _ _ _ _ HC) Hl' Hl).
          unfold Coup. cbn. split; [intros _; exact Hown' | reflexivity]. }
        destruct (isl_inv_noreg si tw (t, h) t hR (sRd (Sq i)) (fst σ) (fst σ') A Pf P γ γ' HIb Hge (stepV_base _ _ _ Hs)
                    (rd_noreg (Sq i)) Hc') as [HI' Hg].
        exists (POk (A, Pf) P). split; [apply rt_refl |].
        split; [split; [right; exact Hown' |]; split; [exact (HPc σ σ' _ _ γ γ' Hpc Hs) |];
                exists A, Pf, P; split; [reflexivity | exists (@ls_inv FS (fR i)); split; [exact Hl | reflexivity]] |].
        split; [split; [exact HI' | exact (logok_step (E := ES) δS _ σ σ' Hs HJ)] |].
        split; [exact Hg | exact (log_steps_step VB _ σ σ' Hs)].
      - (* the linearization point *)
        destruct (isl_read_lp si tw Hsi t h i hR (fst σ) (fst σ') A Pf P γ γ' HIb Hl Hge (stepV_base _ _ _ Hs) Hnown')
          as (P' & Hu & Hps & HI' & Hg).
        exists (POk (A, @RelaxedTraceLin.Build_Op FS (t, h) (fR i) (A i) :: Pf) P'). split; [exact Hps |].
        split.
        + split; [left; exact (HQ σ σ' A Pf P P' γ γ' Hd HI Hs Hu) |]. split; [exact (HPc σ σ' _ _ γ γ' Hpc Hs) |].
          exists A, (@RelaxedTraceLin.Build_Op FS (t, h) (fR i) (A i) :: Pf), P'. split; [reflexivity |].
          apply (proj1 (hasop_update si (t, h) _ _ P P' (t, h) (fR i) (ic_wf si tw _ _ _ _ _ HC)
                          (lin_invoke_update_is_update _ _ _ _ _ Hu) eq_refl)).
          exists (@ls_inv FS (fR i)). split; [exact Hl | reflexivity].
        + split; [split; [exact HI' | exact (logok_step (E := ES) δS _ σ σ' Hs HJ)] |].
          split; [exact Hg | exact (log_steps_step VB _ σ σ' Hs)].
    Qed.

    (** The first [rd Sq_i] [κG = (t, hG)] of an iteration: its out-edge
        [EdgeG]; an LP there (possible only if the ghost footprint
        disagrees with the machine path) records some value.  It plays
        the roles of SL2InvLog's [rd_G_update] and [rd_rmbA_update]. *)
    Corollary rd_G_update (Hsi : forall o o', slx o o' -> si o o') t (h : handle FS) i (hG : nat) :
      EvUpdate IV (GslV si (t, h)) (t, h) (IE t hG (sRd (Sq i)))
        (fun s => True /\ True /\ KHas (t, h) (fR i) s)
        (fun s => ((exists r, liftA (KRec si (@RelaxedTraceLin.Build_Op FS (t, h) (fR i) r)) s) \/
                   liftA (KOwns si (t, h) (isRdSq i)) s) /\ EdgeG i (t, hG) s /\ KHas (t, h) (fR i) s).
    Proof.
      apply (rd_rdsq_update Hsi t h i hG).
      - intros σ σ' A Pf P P' γ γ' _ _ _ _.
        exists (A i), A, (@RelaxedTraceLin.Build_Op FS (t, h) (fR i) (A i) :: Pf), P'. split; [reflexivity | left; reflexivity].
      - intros σ σ' p p' γ γ' _ Hs. exact (edgeG_inv t hG i σ σ' p' γ' Hs).
    Qed.

    (** [rd_G_update] with the disjunction dropped (what the iteration's
        later slots use). *)
    Corollary rd_G_update_weak (Hsi : forall o o', slx o o' -> si o o') t (h : handle FS) i (hG : nat) :
      EvUpdate IV (GslV si (t, h)) (t, h) (IE t hG (sRd (Sq i)))
        (fun s => True /\ KHas (t, h) (fR i) s)
        (fun s => EdgeG i (t, hG) s /\ KHas (t, h) (fR i) s).
    Proof.
      eapply evupdate_conseq; [exact (rd_G_update Hsi t h i hG) | |].
      - intros s [_ Hk]. split; [exact Logic.I | split; [exact Logic.I | exact Hk]].
      - intros s (_ & HG & Hk). split; [exact HG | exact Hk].
    Qed.

    (** A linearized read emits no [rd Sq_i]: its record puts it at
        [ls_lini] ([ic_rec]), where [Coup] excludes owning an [rd Sq_i].
        So after the LP every later [rd Sq_i] slot of the read has a
        vacuous update.  The counterpart of SL2InvLog's
        [krec_rmb_contra]. *)
    Lemma krec_rdsq_contra k i r (σ : State V) p (γ γ' : Ghost ES FS) t hR :
      IV (σ, p, γ) -> liftA (KRec si (@RelaxedTraceLin.Build_Op FS k (fR i) r)) (σ, p, γ) ->
      ghost_emit k (IE t hR (sRd (Sq i))) γ γ' -> False.
    Proof.
      intros [HIb _] (A & Pf & P & Hp & Hin) Hge.
      destruct HIb as (A1 & Pf1 & P1 & Hp1 & _ & HC). change (ps_poss (dropS (σ, p, γ))) with p in Hp, Hp1.
      rewrite Hp in Hp1. injection Hp1 as <- <- <-.
      pose proof (ic_rec si tw _ _ _ _ _ HC _ Hin) as Hl. cbn [RelaxedTraceLin.op_key RelaxedTraceLin.op_op] in Hl.
      pose proof (ic_coup si tw _ _ _ _ _ HC _ Hl) as Hc. rewrite lin_key_make_lin_entry in Hc.
      unfold Coup in Hc. cbn in Hc.
      destruct (ghost_emit_ie si k t hR (sRd (Sq i)) γ γ' Hge) as (g1 & g2 & Hγ & _ & _).
      enough (Hown : Owns si k (isRdSq i) γ) by (apply (proj2 Hc) in Hown; discriminate Hown).
      rewrite Hγ.
      exists (Build_ScheduledEvent k (IE t hR (sRd (Sq i)))).
      split; [apply in_or_app; right; left; reflexivity | split; [reflexivity | exact eq_refl]].
    Qed.

    (** The final [rd Sq_i] [κT = (t, hT)]: the linearization point when
        the read owns no [rd Sq_i] afterwards ([PkgT], by [pkgT_lp_ex]),
        else the read owns one afterwards (G1 of the SL2InvLog header). *)
    Corollary rd_T_update (Hsi : forall o o', slx o o' -> si o o') t (h : handle FS) i (hG hT : nat) κx κy :
      EvUpdate IV (GslV si (t, h)) (t, h) (IE t hT (sRd (Sq i)))
        (fun s => (EdgeD i (t, hG) κx (Sx i) fst s /\ EdgeD i (t, hG) κy (Sy i) snd s) /\ True /\ KHas (t, h) (fR i) s)
        (fun s => (PkgT (t, h) i (t, hG) κx κy (t, hT) s \/ liftA (KOwns si (t, h) (isRdSq i)) s) /\ True /\
                  KHas (t, h) (fR i) s).
    Proof.
      apply (rd_rdsq_update Hsi t h i hT); [| intros; exact Logic.I]. intros σ σ' A Pf P P' γ γ' [Hx Hy] HI Hs _.
      exact (pkgT_lp_ex (t, h) i (t, hG) κx κy t hT σ σ' A Pf P P' γ γ' HI Hx Hy Hs).
    Qed.

    (** A response of the read: no abstract step, the guarantee keeps
        the abstract state and the ghost ([GslRes]). *)
    Theorem rd_res_update k t hu o (r : sar o) (Pd Qd : Assn V VF) :
      (forall σ σ' p γ, Pd (σ, p, γ) -> IV (σ, p, γ) ->
         Step V (Build_ThreadEvent t (@ResEv ES hu o r)) σ σ' -> Qd (σ', p, γ)) ->
      EvUpdate IV (liftGL (GslRes k)) k (Build_ThreadEvent t (@ResEv ES hu o r)) Pd Qd.
    Proof.
      intros HQ σ p γ γ' Hd HI Hge σ' Hs. cbn in Hge. subst γ'.
      pose proof HI as [HIb HJ].
      destruct (isl_response_res k t hu o r (fst σ) (fst σ') p γ HIb (stepV_base _ _ _ Hs)) as [HI' Hg].
      exists p. split; [apply rt_refl |]. split; [exact (HQ σ σ' p γ Hd HI Hs) |].
      split; [split; [exact HI' | exact (logok_step (E := ES) δS _ σ σ' Hs HJ)] |].
      split; [exact Hg | exact (log_steps_step VB _ σ σ' Hs)].
    Qed.

    (** The response of a read of [l] on [κ = (t, hu)] with value [v]:
        the in-edge's logged value is [v] (a wrong prophecy makes the step
        impossible), and the post logs it. *)
    Corollary rd_res_krd_update k t hu l (v : nat) (Pd : Assn V VF) w :
      (forall s, Pd s -> KRd (t, hu) l w s) ->
      EvUpdate IV (liftGL (GslRes k)) k (Build_ThreadEvent t (@ResEv ES hu (sRd l) v))
        Pd (fun s => w = v /\ KRd (t, hu) l v s).
    Proof.
      intros Hw. apply rd_res_update. intros σ σ' p γ Hd HI Hs. split.
      - exact (krd_res (t, hu) l w v σ σ' p γ HI (Hw _ Hd) Hs).
      - exact (krd_res_logged t hu l v σ σ' p γ Hs).
    Qed.

    (** A response of a read of [l]: whatever the in-edge, the post logs
        the response value; [Pd] is carried if it survives the memory
        step. *)
    Corollary rd_res_logged_update k t hu l (v : nat) (Pd : Assn V VF) :
      (forall σ σ' p γ, Pd (σ, p, γ) -> Step V (Build_ThreadEvent t (@ResEv ES hu (sRd l) v)) σ σ' -> Pd (σ', p, γ)) ->
      EvUpdate IV (liftGL (GslRes k)) k (Build_ThreadEvent t (@ResEv ES hu (sRd l) v))
        Pd (fun s => Pd s /\ KRd (t, hu) l v s).
    Proof.
      intros Hc. apply rd_res_update. intros σ σ' p γ Hd _ Hs.
      split; [exact (Hc σ σ' p γ Hd Hs) | exact (krd_res_logged t hu l v σ σ' p γ Hs)].
    Qed.

    (** The response of the final [rd Sq_i] ([κT = (t, hu)]): the final
        edge [PkgT ∨ owns an rd Sq_i] is carried, and [κT]'s value is
        logged. *)
    Corollary rd_resT_update k i κG κx κy t hu (v : nat) :
      EvUpdate IV (liftGL (GslRes k)) k (Build_ThreadEvent t (@ResEv ES hu (sRd (Sq i)) v))
        (fun s => PkgT k i κG κx κy (t, hu) s \/ liftA (KOwns si k (isRdSq i)) s)
        (fun s => (PkgT k i κG κx κy (t, hu) s \/ liftA (KOwns si k (isRdSq i)) s) /\ KRd (t, hu) (Sq i) v s).
    Proof.
      apply rd_res_logged_update. intros σ σ' p γ [Hp | Ho] Hs; [left | right; exact Ho].
      apply (pkgT_step k i κG κx κy (t, hu) _ σ σ' p γ γ Hp Hs). rewrite (regsV_res t hu (sRd (Sq i)) v σ σ' Hs). apply le_n.
    Qed.
  End Kit.

End RelaxedHoareSLLRAInvLog.
