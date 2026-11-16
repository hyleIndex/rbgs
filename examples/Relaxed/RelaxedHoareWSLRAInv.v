(** * RelaxedHoareWSLRAInv: invariant, rely, guarantee, side fields and
      stability kit for the RLHL proof of the write-snapshot (WS) client
      over the LRA SeqLock specification

    The program, [VF_WS] and the module [Mws] are those of
    [RelaxedHoareWSLRAProg]; nothing there is changed.  This file
    proves the [div] case of a non-participant, every side field, and the
    assembly from the premise [WSMethods] to the targets;
    [RelaxedHoareWSLRAProof.ws_methods] discharges [WSMethods] with the
    participant derivations.

    ** Presentation
    Underlay [VE := EIhlv (E := F2 slx) δF] (state
    [((((A, U), used), log)]), overlay [VF := VF_WS si] (state: the
    published values [pub]); a proof state is
    [(σ, PossOk pub P, γ)].  The invariant is defined directly over
    [EIhlv]: [LogOK] is a conjunct of [Ivs], and the read values are
    history facts ([KRd], i.e. [RelaxedHoareLog.LogVal]), stable under
    every step.  So the derivations of [RelaxedHoareWSLRAProof] run over
    [EIhlv] with no lift.
    The side fields are proved directly and assembled by
    [RelaxedHoareGSim.rlhl2_of_provable] (any [VF]);
    [RelaxedHoareLog.rlhl2_eihlv_of_provable] and [rlhl_complin_eihlv]
    fix [VF := EI δF] and are not used.

    ** The statements (Part 1)
    - [Ivs si s]: [LogOK (ps_mem s) ∧ ∃ pub P, ps_poss s = PossOk pub P ∧
      IwsC (Amem (ps_mem s)) pub P (ps_ghost s)] ([Amem σ]: the pair
      state [A] of the memory).  The record [IwsC A pub P γ]:
      - bookkeeping: [iw_wf], [iw_age] ([GAge]), [iw_gwf], [iw_gnd]
        ([NoDup γ]), [iw_shape] ([GShape], P1: a ghost write of the call
        [k] with argument [v] is [fW (winst k) 1 v], [winst k :=
        Pos.to_nat (fst k)]; every other entry is a read), [iw_wruniq] (a
        call owns at most one write entry);
      - [iw_coup]: a call is at [ls_inv] iff it owns a pending write;
      - [iw_word] ([WOrd]): once a younger call of a thread has emitted its
        write, an older call of that thread owns no pending access to the
        thread's instance;
      - [iw_val]: [∀ j, fst (A j) ≠ 0 → In (snd (A j)) pub] ([ValOK]);
      - [iw_prot] (own-instance protection): if [k] is past [ls_inv] and
        owns a pending access to [winst k] ([Prot k P γ]), then
        [A (winst k) = (1, v)], [v] its argument.
    - [Rws si k] (rely, frame style): the memory moves by [EIhlv] steps
      ([log_steps]); [k]'s pool entry and ghost entries are kept; [pub]
      only grows; if [Prot k], [A (winst k)] is unchanged.
    - [Gws si k] (guarantee): the dual frame (other calls' pool entries
      and ghost entries kept, [pub] grows, instances protected by other
      calls unchanged).  [GwsFix k]: [Gws k] and the possibility kept;
      [GwsRes k]: also the ghost kept.
    - [Ows n t (ws v) h evs] (footprint): [participant n t] and [WsShape]:
      [evs = IEw t h0 (fW (Pos.to_nat t) 1 v) :: flat_map (rd_scan t 1)
      hss], [hss ≠ []], each scan of length [n] (instances [1 .. n]),
      [NoDup (h0 :: concat hss)].  [False] for a non-participant.
    - [Qws si k v S] (postcondition): [k] at [ls_linr (ws v) S], or at
      [ls_lini (ws v)] with [In v S ∧ incl S pub] (the response step of
      [VF_WS] is enabled; [qws_ret] takes it).  [QwsO]: [Qws ∨ ¬ NoOwn k]
      ([qwso_ret]), for paths that return before the footprint is used
      up; the derivation of [RelaxedHoareWSLRAProof] reaches [Qws]
      directly (see the last section).

    Abstract steps: the invocation of [ws v] ([psa_inv], [v] published)
    at the emission of the call's [fW i 1 v] ([ivs_write]); the response
    ([psa_ret] with [S]) inside [RetCond] at the return ([ivs_abs_res],
    [qws_ret]).

    ** Readiness (Part 4)
    [ready_inst], for every [si]: at any own invocation of the caller's
    instance, every older [ls_inv] call of the thread owns a pending write
    of the same instance ([iw_coup], P1), which blocks it directly
    ([RelaxedHoareRun.emit_ready_block_older]); no overlay relation is
    used.  [no_other_prot]: at the emission of [k]'s write of [i], no
    other call protects [i] (an older one blocks it; a younger one
    contradicts [WOrd]).

    ** Contents
    - Part 0: [fval]/[rd_val_inj]; [ValOK], [scan_step_incl],
      [fold_scan_incl], [scan_set_incl], [scan_set_in], [fold_scan_in];
      [Mws_nonpart].
    - Parts 2-3: ownership and pool lemmas; [EIhlv] steps ([stepv_rd],
      [stepv_wr], [stepv_res], [rd_res_val]); footprint lemmas.
    - Part 4: [coup_lookup], [wr_entry_shape], [wr_entry_inst],
      [wr_entry_twn] (P1 in the [twn] form), [inv_owns_wr], [ready_inst],
      [no_other_prot].
    - Part 5: [IwsC] under a read emission ([iwsc_emit_nowr]), the write
      with the abstract invocation ([iwsc_write]), the abstract response
      ([iwsc_abs_res]), a return ([iwsc_return]), an overlay invocation
      ([iwsc_invoke]).
    - Part 6: [ivs_write] (readiness, [psa_inv], post [Ivs], [Gws k]
      step), [ivs_read] ([GwsFix k] step, the logged record is
      [A j], [ValOK (A j) pub]), [ivs_own_read_val] (the own-read fact
      [A (winst k) = (1, v)]), [ivs_response] ([GwsRes k]), [ivs_abs_res]
      ([Gws k]), [ivs_return].
    - Part 7: side fields [gws_rws], [ws_invoke_rely], [ws_return_rely],
      [ivs_ok], [ivs_init] (from [ws_σ0 = ((((A0, []), []), []))] and
      [vws_init = []]); [ivs_postinvoke] ([mp_PI]), [qws_ret], [qwso_ret]
      ([mp_ret]).
    - Part 8 (kit): [KLook], [KRd], [KVal], [KIncl], [KOwns],
      [KNotOwns]; [pinit_facts]; stability [klook_stable_r/_g/_fix/_res],
      [krd_stable(_r/_g/_fix/_res)] (any [MemLog] relation),
      [kval_stable(...)], [kincl_stable(...)] (any [PubGrow] relation),
      [kowns_stable_r/_res], [knotowns_stable_r/_res],
      [notnoown_stable_r/_res], [kpure_stable]; [qws_intro], [kincl_scan],
      [kincl_nil].
    - Part 9 (updates, [EvUpdate Ivs]): [upd_write] (guarantee [Gws k]),
      [upd_read], [upd_read_own] ([GwsFix k]), [upd_res], [upd_res_keep],
      [upd_rd_res], [upd_rd_res_val] ([GwsRes k]).
    - Part 10: [rprovable_div], [ws_method_provable], [ws_run_provable],
      [ws_nonpart_provable], [ws_rlhl2_of_provable], [WSMethods],
      [ws_provable_of_methods], [ws_rlhl2_of_methods].
    - Part 11: [ws_prov_target], [ws_complin_target],
      [ws_complin_of_target], [ws_v_of_methods],
      [ws_complin_of_methods].

    ** For the derivation ([RelaxedHoareWSLRAProof])
    - Slot layout (as [RelaxedHoareRun.RunCtx]): call [c] has its
      invocation at position [2 c] and its response at [2 c + 1].  Call 0
      is [fW i 1 v] ([i = Pos.to_nat t]); call [1 + m * n + (j - 1)] is the
      read of instance [j] in scan [m].
    - Guarantees: position 0 [Gws k] ([upd_write]); read invocations
      [GwsFix k] ([upd_read], [upd_read_own] when [j = i]); every response
      [GwsRes k] ([upd_res_keep] at position 1, [upd_rd_res_val] at reads).
    - Own dag (from [dprec_run]; no tags): an invocation follows every
      earlier invocation of the same instance (only); a response follows
      only its own invocation.  So the write (0) precedes exactly the
      reads of [i]; reads of [j ≠ i] are not after it, and their slots
      need no fact from it ([upd_read] has no precondition).
    - Facts: start of 0: [KLook k (ls_inv (ws v))] ([pinit_facts]); edge
      0 → every read of [i], and 0 → 1: [KLook k (ls_lini (ws v))]; edge
      read → its response: [∃ r, KRd κ j r ∧ KVal r ∧ φ r]
      ([φ r := r = (1, v)] at reads of [i]).  Final assertions of the
      responses: position 1 [KLook k (ls_lini (ws v))]; a read response
      with value [p]: [KRd κ j p ∧ KVal p ∧ φ p].  [KLook] is kept by
      [GwsFix]/[GwsRes] and [Rws k]; [KRd], [KVal] and pure facts by every
      relation used here, including the write's [Gws k].
    - [Close]: from the last scan's response values [ps] ([S = scan_set
      ps]), [scan_set_incl]/[kincl_scan] give [KIncl S], [scan_set_in]
      gives [In v S] (the own read is [(1, v)]); [qws_intro] gives [Qws].

    ** K / S / P / R
    - K: every [Lemma]/[Theorem]/[Corollary] of this file (139 results)
      is closed under the global context ([Print Assumptions], Rocq 9.2.0,
      2026-11-10), except [ws_complin_of_target] and
      [ws_complin_of_methods], which use [Classical_Prop.classic],
      inherited from [RelaxedHoareCompLin.rlhl_complin].  No proof here
      uses an axiom directly.
    - S: every statement holds for every [si] and [n] (readiness needs no
      overlay relation).  [ws_complin_of_methods] and [ws_v_of_methods]
      take [WSMethods] (the participant derivations) as premise, which
      [RelaxedHoareWSLRAProof.ws_methods] discharges for every [si] and
      [n].  The underlay is the LRA SeqLock's exported interface [EI δF]
      over [F2 slx] from [(A0, [])].  The composition with
      the SeqLock module, under the absorption inclusion for [EI δF] (the
      first inclusion in the proof of Thm. [thm:ei-absorb] of the TR), is
      [RelaxedHoareWSLRAComp.ws_over_sllra_of_absorb].
    - P: Fig. [fig:overview-composition] of the paper (WS client),
      §[sec:vlhl-writesnapshot] (weak WS); §[app:rlhl-lra-ws] of the
      TR; the proof pattern is the mechanized RLHL of [RelaxedHoare]
      with the ghost frontier.
    - R: the invariant, rely and guarantee of the RLHL-verified
      write-snapshot client, for every [si] and every number [n] of
      threads.

    ** Design notes
    - The coupling says "owns a pending write"; by [GShape] the only
      write a call can own is its [fW (winst k) 1 v].  P1 is a clause on
      ghost entries ([GShape]), established from the footprint [Ows] at
      [mp_PI] ([iwsc_invoke]); [wsnext_shape] is its machine form, for
      the [Ows (own_invs Γ)] of [RelaxedHoareWSLRAProof].
    - The abstract response is not a separate update: RLHL has no
      abstract-only slot, so it is taken in [RetCond] ([qws_ret]), as
      [RelaxedHoareSLLRAInv.qsl_ret] does.
    - No "records" clause in [Rws]/[Gws]: [VF_WS] has no records.
    - The frozen clause of [Rws]/[Gws] protects the own instance; the
      kit takes the own-read fact from [iw_prot] at the emission
      ([ivs_own_read_val]).
    - P1 takes the machine-level form
      [RelaxedHoareWSLRAComp.ws_write_guard] with the SeqLock guard;
      inside the proof, P1 is the ghost clause [GShape] ([wr_entry_twn]).

    ** The derivation over the scan loop
    - The derivation over the unbounded scan loop is
      [RelaxedHoareWSLRAProof.ws_run_provable] (machine invariant [winv]).
      Its [rnew] discharges [NewSlotOK] for every slot with this file's
      kit, used unchanged.
    - The derivation reaches [Qws] directly, so it needs no escape
      ([QwsO], [qwso_ret]). *)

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
Require Import models.simlin.RelaxedHoareGSim.
Require Import models.simlin.RelaxedHoareCompLin.
Require Import models.simlin.RelaxedHoareCompLinSpec.
Require Import models.simlin.RelaxedHoareInherit.
Require Import models.simlin.RelaxedHoareRun.
Require Import models.simlin.RelaxedHoareReady.
Require Import models.simlin.RelaxedHoareLog.
Require Import examples.Relaxed.RelaxedHoareSL2Prog.
Require Import examples.Relaxed.RelaxedHoareSLLRAProg.
Require Import examples.Relaxed.RelaxedHoareWSLRAProg.

Import ListNotations.

Module RelaxedHoareWSLRAInv.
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
  Import RelaxedHoareLog.
  Import RelaxedHoareSLLRAProg.RelaxedHoareSLLRAProg.
  Import RelaxedHoareWSLRAProg.RelaxedHoareWSLRAProg.

  (** ** Part 0. Facts that do not depend on the section parameters *)

  (** The value of an underlay record of [F2 slx]: the pair of a read,
      [(0, 0)] for a write. *)
  Definition fval (x : RelaxedTraceLin.Op (F2 slx)) : nat * nat :=
    match RelaxedTraceLin.op_op x as o return far o -> nat * nat with
    | fR _ => fun r => r
    | fW _ _ _ => fun _ => (0, 0)
    end (RelaxedTraceLin.op_ret x).

  Lemma rd_val_inj (κ : CallKey (F2 slx)) j (r1 r2 : nat * nat) :
    @RelaxedTraceLin.Build_Op (F2 slx) κ (fR j) r1 = @RelaxedTraceLin.Build_Op (F2 slx) κ (fR j) r2 -> r1 = r2.
  Proof. intros H. exact (f_equal fval H). Qed.

  Lemma aupd_same (A : AS) i p : Aupd A i p i = p.
  Proof. unfold RelaxedHoareSL2Prog.Aupd. rewrite Nat.eqb_refl. reflexivity. Qed.

  Lemma aupd_other (A : AS) i j p : i <> j -> Aupd A i p j = A j.
  Proof. intros H. unfold RelaxedHoareSL2Prog.Aupd. apply Nat.eqb_neq in H. rewrite H. reflexivity. Qed.

  (** A non-participant's call is [div]. *)
  Lemma Mws_nonpart usi si n t v : ~ participant n t -> Mws usi si n (ws v) t = div.
  Proof.
    unfold participant. intros Hp. unfold Mws. cbv beta iota.
    apply Nat.nle_gt, Nat.leb_gt in Hp. rewrite Hp. reflexivity.
  Qed.

  (** *** Collected sets and the published values *)

  (** A read result is consistent with the published values [pub]: a
      non-zero flag carries a published value. *)
  Definition ValOK (p : nat * nat) (pub : list nat) : Prop := fst p <> 0 -> In (snd p) pub.

  Lemma valok_mono p (pub pub' : list nat) : incl pub pub' -> ValOK p pub -> ValOK p pub'.
  Proof. intros Hi Hv Hf. exact (Hi _ (Hv Hf)). Qed.

  Lemma scan_step_incl acc p (pub : list nat) : incl acc pub -> ValOK p pub -> incl (scan_step acc p) pub.
  Proof.
    intros Ha Hv x Hx. apply in_scan_step in Hx as [[Hf <-] | Hx]; [exact (Hv Hf) | exact (Ha x Hx)].
  Qed.

  Lemma fold_scan_incl ps acc (pub : list nat) :
    incl acc pub -> Forall (fun p => ValOK p pub) ps -> incl (fold_left scan_step ps acc) pub.
  Proof.
    revert acc. induction ps as [| p ps IH]; intros acc Ha Hf; cbn; [exact Ha |].
    apply Forall_cons_iff in Hf as [Hp Hf]. apply IH; [exact (scan_step_incl acc p pub Ha Hp) | exact Hf].
  Qed.

  (** Every value of a scan is published, if every read result is
      consistent. *)
  Lemma scan_set_incl ps (pub : list nat) : Forall (fun p => ValOK p pub) ps -> incl (scan_set ps) pub.
  Proof. intros Hf. apply fold_scan_incl; [intros x [] | exact Hf]. Qed.

  (** A scan that read [(1, v)] collects [v]. *)
  Lemma scan_set_in v ps : In (1, v) ps -> In v (scan_set ps).
  Proof.
    intros Hin. unfold scan_set. apply in_fold_scan. right. exists (1, v). split; [exact Hin |].
    split; [discriminate | reflexivity].
  Qed.

  Lemma fold_scan_in v ps acc : In (1, v) ps -> In v (fold_left scan_step ps acc).
  Proof.
    intros Hin. apply in_fold_scan. right. exists (1, v). split; [exact Hin |]. split; [discriminate | reflexivity].
  Qed.

  Section WS.
    Context (si : WSOp -> WSOp -> Prop) (n : nat).

    Local Abbreviation ES := (F2 slx).
    Local Abbreviation FS := (F_WS si).
    Local Abbreviation VB := (EIhl (E := F2 slx) δF).
    Local Abbreviation VE := (EIhlv (E := F2 slx) δF).
    Local Abbreviation VF := (VF_WS si).
    Local Abbreviation POk v pool := (@PossOk FS VF v pool).

    (** ** Part 1. The definitions *)

    (** *** Underlay events and the memory *)

    Definition IEw (t : tid) (h : nat) (o : FOp) : ThreadEvent ES := Build_ThreadEvent t (@InvEv ES h o).

    Definition REw (t : tid) (h : nat) (o : FOp) (r : far o) : ThreadEvent ES :=
      Build_ThreadEvent t (@ResEv ES h o r).

    (** The abstract pair state of the [EIhlv δF] memory
        [((((A, U), used), log)]. *)
    Definition Amem (σ : State VE) : AS := fst (fst (fst σ)).

    (** *** Ghost and pool vocabulary *)

    Definition gop (e : ScheduledEvent ES FS) : FOp := event_op (te_ev ES (se_event e)).

    (** [k] owns a pending invocation whose operation satisfies [Q]. *)
    Definition Owns (k : CallKey FS) (Q : FOp -> Prop) (γ : Ghost ES FS) : Prop :=
      exists e, In e γ /\ se_owner e = k /\ Q (gop e).

    Definition isWr (o : FOp) : Prop := exists i vx vy, o = fW i vx vy.

    Definition atInst (i : nat) (o : FOp) : Prop := finst o = i.

    (** The instance of a call: the one of its thread. *)
    Definition winst (k : CallKey FS) : nat := Pos.to_nat (fst k).

    Definition lsop (ls : LinState FS) : WSOp :=
      match ls with ls_inv o | ls_lini o | ls_linr o _ => o end.

    Definition is_inv (ls : LinState FS) : bool :=
      match ls with ls_inv _ => true | _ => false end.

    Definition HasOp (k : CallKey FS) (o : WSOp) (P : LinPool FS) : Prop :=
      exists ls, lin_lookup k ls P /\ lsop ls = o.

    (** [k] protects its instance: it is past its abstract invocation (its
        write is emitted) and owns a pending access to its
        instance. *)
    Definition Prot (k : CallKey FS) (P : LinPool FS) (γ : Ghost ES FS) : Prop :=
      (exists ls, lin_lookup k ls P /\ is_inv ls = false) /\ Owns k (atInst (winst k)) γ.

    (** Writes of one thread start in age order: once a younger call has
        emitted its write, an older call of the same thread owns no
        pending access to their (common) instance. *)
    Definition WOrd (P : LinPool FS) (γ : Ghost ES FS) : Prop :=
      forall k1 k2, key_older (lin_domain P) k1 k2 -> fst k1 = fst k2 ->
        ~ Owns k2 isWr γ -> ~ Owns k1 (atInst (winst k1)) γ.

    (** The footprint shape of every ghost entry (P1): a write is
        [fW i 1 v] on the owner's instance [i] with the owner's argument
        [v]; anything else is a read. *)
    Definition GShape (P : LinPool FS) (γ : Ghost ES FS) : Prop :=
      forall e v, In e γ -> HasOp (se_owner e) (ws v) P ->
        gop e = fW (winst (se_owner e)) 1 v \/ exists j, gop e = fR j.

    (** A call owns at most one write entry. *)
    Definition WrUniq (γ : Ghost ES FS) : Prop :=
      forall e1 e2, In e1 γ -> In e2 γ -> se_owner e1 = se_owner e2 -> isWr (gop e1) -> isWr (gop e2) -> e1 = e2.

    (** *** The invariant *)

    (** The clauses of the invariant on the abstract pairs [A], the
        published values [pub], the pool [P] and the ghost [γ]:
        bookkeeping ([iw_wf] .. [iw_wruniq]), coupling ([iw_coup]), start
        order ([iw_word]), values ([iw_val]) and own-instance protection
        ([iw_prot]). *)
    Record IwsC (A : AS) (pub : list nat) (P : LinPool FS) (γ : Ghost ES FS) : Prop := {
      iw_wf : lin_pool_well_formed P;
      iw_age : GAge P γ;
      iw_gwf : Forall RelaxedHoareInherit.gwf γ;
      iw_gnd : NoDup γ;
      iw_shape : GShape P γ;
      iw_wruniq : WrUniq γ;
      iw_coup : forall e, In e P -> (is_inv (lin_state FS e) = true <-> Owns (lin_key e) isWr γ);
      iw_word : WOrd P γ;
      iw_val : forall j, ValOK (A j) pub;
      iw_prot : forall k v, Prot k P γ -> HasOp k (ws v) P -> A (winst k) = (1, v)
    }.

    (** The invariant over [EIhlv δF]: the history is consistent
        ([LogOK]) and [IwsC] holds of the memory's abstract pairs, the
        published values and the pool. *)
    Definition Ivs : Assn VE VF := fun s =>
      LogOK (E := ES) δF (ps_mem s) /\
      exists pub P, ps_poss s = POk pub P /\ IwsC (Amem (ps_mem s)) pub P (ps_ghost s).

    (** *** Rely and guarantee *)

    (** The rely of [k] (frame style): the memory moves by [EIhlv] steps;
        [k]'s pool entry and ghost entries are kept; the published values
        only grow; the instance [k] protects is frozen. *)
    Definition Rws (k : CallKey FS) : PRel VE VF := fun s s' =>
      log_steps VB (ps_mem s) (ps_mem s') /\
      exists pub P pub' P', ps_poss s = POk pub P /\ ps_poss s' = POk pub' P' /\
        (forall ls, lin_lookup k ls P -> lin_lookup k ls P') /\
        (forall e, se_owner e = k -> (In e (ps_ghost s) <-> In e (ps_ghost s'))) /\
        incl pub pub' /\
        (Prot k P (ps_ghost s) -> Amem (ps_mem s') (winst k) = Amem (ps_mem s) (winst k)).

    (** The guarantee of [k]: the dual frame, for every other call. *)
    Definition Gws (k : CallKey FS) : PRel VE VF := fun s s' =>
      log_steps VB (ps_mem s) (ps_mem s') /\
      exists pub P pub' P', ps_poss s = POk pub P /\ ps_poss s' = POk pub' P' /\
        (forall k' ls, k' <> k -> lin_lookup k' ls P -> lin_lookup k' ls P') /\
        (forall e, se_owner e <> k -> (In e (ps_ghost s) <-> In e (ps_ghost s'))) /\
        incl pub pub' /\
        (forall k', k' <> k -> Prot k' P (ps_ghost s) -> Amem (ps_mem s') (winst k') = Amem (ps_mem s) (winst k')).

    (** Own-slot guarantees: the possibility is kept (reads), and also the
        ghost (responses). *)
    Definition GwsFix (k : CallKey FS) : PRel VE VF := fun s s' => Gws k s s' /\ ps_poss s' = ps_poss s.

    Definition GwsRes (k : CallKey FS) : PRel VE VF := fun s s' => GwsFix k s s' /\ ps_ghost s' = ps_ghost s.

    (** *** Footprint and postcondition *)

    (** The reads of one scan from instance [j], on the handles [hs]. *)
    Fixpoint rd_scan (t : tid) (j : nat) (hs : list nat) : list (ThreadEvent ES) :=
      match hs with
      | [] => []
      | h :: hs' => IEw t h (fR j) :: rd_scan t (S j) hs'
      end.

    (** The invocations of [ws v] by thread [t]: the write [fW i 1 v] on
        [i = Pos.to_nat t], then one or more scans of [n] reads (instances
        [1 .. n]); distinct handles. *)
    Definition WsShape (t : tid) (v : nat) (evs : list (ThreadEvent ES)) : Prop :=
      exists h0 hss, hss <> [] /\ Forall (fun hs => length hs = n) hss /\ NoDup (h0 :: concat hss) /\
        evs = IEw t h0 (fW (Pos.to_nat t) 1 v) :: flat_map (rd_scan t 1) hss.

    (** The footprint [Ω]: [False] for a non-participant (its body [div]
        never runs). *)
    Definition Ows (t : tid) (op : WSOp) (h : nat) (evs : list (ThreadEvent ES)) : Prop :=
      participant n t /\ WsShape t (ws_arg op) evs.

    (** The postcondition of [ws v] with result [S]: [k] has returned
        abstractly with [S], or it is past its abstract invocation and
        [VF_WS]'s response step with [S] is enabled ([In v S], [S]
        published); [qws_ret] takes that step. *)
    Definition Qws (k : CallKey FS) (v : nat) (S : list nat) : Assn VE VF := fun s =>
      exists pub P, ps_poss s = POk pub P /\
        (lin_lookup k (@ls_linr FS (ws v) S) P \/ (lin_lookup k (@ls_lini FS (ws v)) P /\ In v S /\ incl S pub)).

    (** ** Part 2. Ownership, the pool, the age order *)

    Lemma callkey_eq_dec (k1 k2 : CallKey FS) : {k1 = k2} + {k1 <> k2}.
    Proof.
      destruct k1 as [t1 h1], k2 as [t2 h2].
      destruct (Pos.eq_dec t1 t2) as [-> | Ht]; [| right; congruence].
      destruct (Nat.eq_dec h1 h2) as [-> | Hh]; [left; reflexivity | right; congruence].
    Qed.

    Lemma winst_inj (k1 k2 : CallKey FS) : winst k1 = winst k2 -> fst k1 = fst k2.
    Proof. unfold winst. apply Pos2Nat.inj. Qed.

    Lemma owns_incl k Q (γ γ' : Ghost ES FS) : incl γ' γ -> Owns k Q γ' -> Owns k Q γ.
    Proof. intros Hi (e & He & Ho & Hq). exists e. split; [exact (Hi e He) | auto]. Qed.

    Lemma owns_frame k Q (γ γ' : Ghost ES FS) :
      (forall e, se_owner e = k -> (In e γ <-> In e γ')) -> (Owns k Q γ <-> Owns k Q γ').
    Proof.
      intros Hf. split; intros (e & He & Ho & Hq); exists e; (split; [apply (Hf e Ho); exact He | auto]).
    Qed.

    Lemma owns_app_other k k0 Q (γ γn : Ghost ES FS) :
      (forall e, In e γn -> se_owner e = k0) -> k <> k0 -> (Owns k Q (γ ++ γn) <-> Owns k Q γ).
    Proof.
      intros Hn Hne. split.
      - intros (e & He & Ho & Hq). apply in_app_or in He as [He | He]; [exists e; auto |].
        exfalso. apply Hne. rewrite <- Ho. exact (Hn e He).
      - intros (e & He & Ho & Hq). exists e. split; [apply in_or_app; left; exact He | auto].
    Qed.

    Lemma owns_emit k Q (g1 g2 : Ghost ES FS) x :
      Owns k Q (g1 ++ x :: g2) -> Owns k Q (g1 ++ g2) \/ (se_owner x = k /\ Q (gop x)).
    Proof.
      intros (e & He & Ho & Hq). apply in_app_or in He as [He | [<- | He]].
      - left. exists e. split; [apply in_or_app; left; exact He | auto].
      - right. auto.
      - left. exists e. split; [apply in_or_app; right; exact He | auto].
    Qed.

    Lemma incl_remove_mid (g1 g2 : Ghost ES FS) x : incl (g1 ++ g2) (g1 ++ x :: g2).
    Proof. intros y Hy. apply in_app_or in Hy as [Hy | Hy]; apply in_or_app; [left | right; right]; exact Hy. Qed.

    Lemma owns_emit_other k Q (g1 g2 : Ghost ES FS) x :
      se_owner x <> k -> (Owns k Q (g1 ++ x :: g2) <-> Owns k Q (g1 ++ g2)).
    Proof.
      intros Hne. split.
      - intros H. destruct (owns_emit k Q g1 g2 x H) as [H' | [Ho _]]; [exact H' | contradiction].
      - apply owns_incl. apply incl_remove_mid.
    Qed.

    (** The emission of an entry that is not a [Q] keeps [Owns k Q]. *)
    Lemma owns_emit_notq k Q (g1 g2 : Ghost ES FS) x :
      ~ Q (gop x) -> (Owns k Q (g1 ++ x :: g2) <-> Owns k Q (g1 ++ g2)).
    Proof.
      intros Hn. split.
      - intros H. destruct (owns_emit k Q g1 g2 x H) as [H' | [_ Hq]]; [exact H' | contradiction].
      - apply owns_incl. apply incl_remove_mid.
    Qed.

    Lemma emit_frame k (g1 g2 : Ghost ES FS) x : se_owner x = k ->
      forall e, se_owner e <> k -> (In e (g1 ++ x :: g2) <-> In e (g1 ++ g2)).
    Proof.
      intros Hx e He. split; [| apply incl_remove_mid].
      intros H. apply in_app_or in H as [H | [<- | H]]; [apply in_or_app; left; exact H | contradiction | apply in_or_app; right; exact H].
    Qed.

    Lemma gwf_emit (g1 g2 : Ghost ES FS) x :
      Forall RelaxedHoareInherit.gwf (g1 ++ x :: g2) -> Forall RelaxedHoareInherit.gwf (g1 ++ g2).
    Proof. intros H. apply Forall_app in H as [H1 H2]. apply Forall_app. split; [exact H1 | exact (Forall_inv_tail H2)]. Qed.

    Lemma owns_dec k Q (γ : Ghost ES FS) : (forall o, {Q o} + {~ Q o}) -> {Owns k Q γ} + {~ Owns k Q γ}.
    Proof.
      intros Hq. induction γ as [| e γ IH].
      - right. intros (e & [] & _).
      - destruct IH as [IH | IH].
        + left. apply (owns_incl k Q (e :: γ) γ); [intros x Hx; right; exact Hx | exact IH].
        + destruct (callkey_eq_dec (se_owner e) k) as [Ho | Ho]; [destruct (Hq (gop e)) as [Hqe | Hqe] |].
          * left. exists e. split; [left; reflexivity | auto].
          * right. intros (e' & [<- | He'] & Ho' & Hq'); [contradiction | apply IH; exists e'; auto].
          * right. intros (e' & [<- | He'] & Ho' & Hq'); [contradiction | apply IH; exists e'; auto].
    Qed.

    Lemma isWr_dec o : {isWr o} + {~ isWr o}.
    Proof.
      destruct o as [i vx vy | i]; [left; exists i, vx, vy; reflexivity |].
      right. intros (i' & vx & vy & E). discriminate E.
    Qed.

    Lemma atInst_dec i o : {atInst i o} + {~ atInst i o}.
    Proof. unfold atInst. apply Nat.eq_dec. Qed.

    Lemma rd_not_wr j : ~ isWr (fR j).
    Proof. intros (i & vx & vy & E). discriminate E. Qed.

    (** [key_older] is total on the domain of a well-formed pool. *)
    Lemma key_older_total (ks : list (CallKey FS)) k1 k2 :
      In k1 ks -> In k2 ks -> k1 <> k2 -> key_older ks k1 k2 \/ key_older ks k2 k1.
    Proof.
      unfold key_older. induction ks as [| k ks IH]; intros H1 H2 Hne; [destruct H1 |].
      destruct H1 as [<- | H1], H2 as [<- | H2].
      - contradiction.
      - right. apply subseq_keep. apply subseq_single. exact H2.
      - left. apply subseq_keep. apply subseq_single. exact H1.
      - destruct (IH H1 H2 Hne) as [H | H]; [left | right]; apply subseq_skip; exact H.
    Qed.

    Lemma lookup_in_dom k ls (P : LinPool FS) : lin_lookup k ls P -> In k (lin_domain P).
    Proof. intros H. unfold lin_domain. rewrite <- (lin_key_make_lin_entry k ls). apply in_map. exact H. Qed.

    Lemma hasop_in_dom k o (P : LinPool FS) : HasOp k o P -> In k (lin_domain P).
    Proof. intros (ls & H & _). exact (lookup_in_dom k ls P H). Qed.

    Lemma entry_eta (e : LinEntry FS) : e = make_lin_entry (lin_key e) (lin_state FS e).
    Proof. destruct e. reflexivity. Qed.

    Lemma entry_lookup (e : LinEntry FS) (P : LinPool FS) : In e P -> lin_lookup (lin_key e) (lin_state FS e) P.
    Proof. intros H. unfold lin_lookup. rewrite <- entry_eta. exact H. Qed.

    (** Every call of the pool has some [ws v]. *)
    Lemma dom_hasop k (P : LinPool FS) : In k (lin_domain P) -> exists v, HasOp k (ws v) P.
    Proof.
      intros Hk. unfold lin_domain in Hk. apply in_map_iff in Hk as (e & <- & He).
      destruct (lsop (lin_state FS e)) as [v] eqn:Ev. exists v, (lin_state FS e).
      split; [exact (entry_lookup e P He) | exact Ev].
    Qed.

    Lemma hasop_unique k o1 o2 (P : LinPool FS) : lin_pool_well_formed P -> HasOp k o1 P -> HasOp k o2 P -> o1 = o2.
    Proof.
      intros Hwf (ls1 & H1 & <-) (ls2 & H2 & <-).
      rewrite (RelaxedHoareInherit.lookup_unique_gen P k ls1 ls2 Hwf H1 H2). reflexivity.
    Qed.

    Lemma make_entry_inj k1 k2 ls1 ls2 :
      @make_lin_entry FS k1 ls1 = make_lin_entry k2 ls2 -> k1 = k2 /\ ls1 = ls2.
    Proof.
      intros H. pose proof (f_equal lin_key H) as Hk. rewrite !lin_key_make_lin_entry in Hk.
      split; [exact Hk |]. exact (f_equal (lin_state FS) H).
    Qed.

    Lemma lin_update_incl k b a (P P' : LinPool FS) e :
      lin_update k b a P P' -> In e P' -> In e P \/ e = make_lin_entry k a.
    Proof.
      induction 1 as [tail | e0 P0 P0' Hne Hu IH]; intros He.
      - destruct He as [<- | He]; [right; reflexivity | left; right; exact He].
      - destruct He as [<- | He]; [left; left; reflexivity |].
        destruct (IH He) as [H | H]; [left; right; exact H | right; exact H].
    Qed.

    Lemma lin_update_lookup_back k b a (P P' : LinPool FS) k' ls :
      lin_update k b a P P' -> k' <> k -> lin_lookup k' ls P' -> lin_lookup k' ls P.
    Proof.
      intros Hu Hne Hl. destruct (lin_update_incl k b a P P' _ Hu Hl) as [H | H]; [exact H |].
      exfalso. apply Hne. exact (proj1 (make_entry_inj _ _ _ _ H)).
    Qed.

    Lemma lin_remove_incl k st (P P' : LinPool FS) : lin_remove k st P P' -> incl P' P.
    Proof.
      induction 1 as [tail | e0 P0 P0' Hne Hr IH]; intros x Hx; [right; exact Hx |].
      destruct Hx as [<- | Hx]; [left; reflexivity | right; exact (IH x Hx)].
    Qed.

    (** Phase changes that keep the operation keep [HasOp]. *)
    Lemma hasop_update k b a (P P' : LinPool FS) k' o :
      lin_pool_well_formed P -> lin_update k b a P P' -> lsop a = lsop b ->
      (HasOp k' o P <-> HasOp k' o P').
    Proof.
      intros Hwf Hu Hab. assert (Hwf' : lin_pool_well_formed P').
      { exact (lin_update_well_formed _ _ _ _ _ Hu Hwf). }
      split.
      - intros (ls & Hl & Ho). destruct (callkey_eq_dec k' k) as [-> | Hne].
        + rewrite (RelaxedHoareInherit.lookup_unique_gen P k ls b Hwf Hl (lin_update_source _ _ _ _ _ Hu)) in Ho.
          exists a. split; [exact (lin_update_target _ _ _ _ _ Hu) | rewrite Hab; exact Ho].
        + exists ls. split; [exact (lin_update_other_lookup _ _ _ _ _ _ _ Hu Hne Hl) | exact Ho].
      - intros (ls & Hl & Ho). destruct (callkey_eq_dec k' k) as [-> | Hne].
        + rewrite (RelaxedHoareInherit.lookup_unique_gen P' k ls a Hwf' Hl (lin_update_target _ _ _ _ _ Hu)) in Ho.
          exists b. split; [exact (lin_update_source _ _ _ _ _ Hu) | rewrite <- Hab; exact Ho].
        + exists ls. split; [exact (lin_update_lookup_back k b a P P' k' ls Hu Hne Hl) | exact Ho].
    Qed.

    Lemma hasop_cons_other k k' ls o (P : LinPool FS) :
      k' <> k -> HasOp k' o (make_lin_entry k ls :: P) -> HasOp k' o P.
    Proof.
      intros Hne (ls' & [Hl | Hl] & Ho); [| exists ls'; auto].
      exfalso. apply Hne. symmetry. exact (proj1 (make_entry_inj _ _ _ _ Hl)).
    Qed.

    Lemma hasop_cons x k o (P : LinPool FS) : HasOp k o P -> HasOp k o (x :: P).
    Proof. intros (ls & Hl & Ho). exists ls. split; [right; exact Hl | exact Ho]. Qed.

    (** An underlay invocation of the call's own thread that accesses an
        instance blocks every later invocation of that instance (no
        [slx] crossing). *)
    Lemma blocks_inst (e : ScheduledEvent ES FS) t hu o :
      RelaxedHoareInherit.gwf e -> fst (se_owner e) = t -> finst (gop e) = finst o -> inv_blocks (se_event e) (IEw t hu o).
    Proof.
      destruct e as [k1 [t1 [h1 o1 | h1 o1 r1]]]; unfold RelaxedHoareInherit.gwf, gop, inv_blocks, is_invocation, IEw; cbn;
        intros [H1 I1] Ht Hf; [| contradiction].
      split; [congruence |]. intros Hs. exact (Hs Hf).
    Qed.

    Lemma ghost_emit_ie k t hu o (γ γ' : Ghost ES FS) :
      ghost_emit k (IEw t hu o) γ γ' ->
      exists g1 g2, γ = g1 ++ Build_ScheduledEvent k (IEw t hu o) :: g2 /\ γ' = g1 ++ g2 /\
        Forall (fun e => ~ inv_blocks (se_event e) (IEw t hu o)) g1.
    Proof. intros H. exact H. Qed.

    (** ** Part 3. Steps of [EIhlv δF] *)

    Lemma stepv_inv (σ σ' : State VE) t hu o :
      Step VE (IEw t hu o) σ σ' ->
      exists r, δF (Amem σ) o r (Amem σ') /\
        LogVal (E := ES) δF (@RelaxedTraceLin.Build_Op ES (t, hu) o r) σ'.
    Proof.
      intros Hs. destruct (logval_inv (E := ES) δF t hu o σ σ' Hs) as (r & st' & Hd & Hst & Hl).
      exists r. unfold Amem. rewrite Hst. split; [exact Hd | exact Hl].
    Qed.

    (** A read keeps the pairs and logs the read pair as its record. *)
    Lemma stepv_rd (σ σ' : State VE) t hu j :
      Step VE (IEw t hu (fR j)) σ σ' ->
      Amem σ' = Amem σ /\ LogVal (E := ES) δF (@RelaxedTraceLin.Build_Op ES (t, hu) (fR j) (Amem σ j)) σ'.
    Proof.
      intros Hs. destruct (stepv_inv σ σ' t hu (fR j) Hs) as (r & [Hr HA] & Hl). subst r.
      split; [exact HA | exact Hl].
    Qed.

    Lemma stepv_wr (σ σ' : State VE) t hu i vx vy :
      Step VE (IEw t hu (fW i vx vy)) σ σ' -> Amem σ' = Aupd (Amem σ) i (vx, vy).
    Proof. intros Hs. destruct (stepv_inv σ σ' t hu (fW i vx vy) Hs) as (r & Hd & _). exact Hd. Qed.

    Lemma stepv_res (σ σ' : State VE) t hu o (r : far o) :
      Step VE (Build_ThreadEvent t (@ResEv ES hu o r)) σ σ' -> Amem σ' = Amem σ.
    Proof.
      destruct σ as [[[A U] u] l], σ' as [[[A' U'] u'] l']. unfold Amem. cbn.
      intros [((P1 & P2 & _ & Heq) & _) _]. injection Heq as -> _. reflexivity.
    Qed.

    Lemma stepv_logsteps ev (σ σ' : State VE) : Step VE ev σ σ' -> log_steps VB σ σ'.
    Proof. intros Hs. exact (log_steps_step VB ev σ σ' Hs). Qed.

    (** A response of a read returns the logged value of its key. *)
    Lemma rd_res_val (σ σ' : State VE) (κ : CallKey ES) j (r p : nat * nat) :
      LogOK (E := ES) δF σ -> LogVal (E := ES) δF (@RelaxedTraceLin.Build_Op ES κ (fR j) r) σ ->
      Step VE (Build_ThreadEvent (fst κ) (@ResEv ES (snd κ) (fR j) p)) σ σ' -> r = p.
    Proof.
      destruct κ as [t hu]. intros Hok Hl Hs.
      pose proof (logval_res (E := ES) δF t hu (fR j) p _ σ σ' Hok Hl eq_refl Hs) as E.
      exact (rd_val_inj _ _ _ _ E).
    Qed.

    (** *** The footprint *)

    Definition evh (ev : ThreadEvent ES) : nat := event_handle (te_ev ES ev).

    Lemma rd_scan_rd t j hs ev : In ev (rd_scan t j hs) -> exists hu j', ev = IEw t hu (fR j').
    Proof.
      revert j. induction hs as [| hu hs IH]; intros j; cbn; [intros [] |].
      intros [<- | Hin]; [exists hu, j; reflexivity | exact (IH (S j) Hin)].
    Qed.

    Lemma scans_rd t hss ev : In ev (flat_map (rd_scan t 1) hss) -> exists hu j, ev = IEw t hu (fR j).
    Proof. intros Hin. apply in_flat_map in Hin as (hs & _ & Hin). exact (rd_scan_rd t 1 hs ev Hin). Qed.

    Lemma rd_scan_handles t j hs : map evh (rd_scan t j hs) = hs.
    Proof. revert j. induction hs as [| hu hs IH]; intros j; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

    Lemma scans_handles t hss : map evh (flat_map (rd_scan t 1) hss) = concat hss.
    Proof.
      induction hss as [| hs hss IH]; cbn; [reflexivity |]. rewrite map_app, IH, rd_scan_handles. reflexivity.
    Qed.

    (** The footprint has distinct invocations (distinct handles). *)
    Lemma wsshape_nodup t v evs : WsShape t v evs -> NoDup evs.
    Proof.
      intros (h0 & hss & _ & _ & Hnd & ->). apply (NoDup_map_inv evh).
      cbn [map]. rewrite scans_handles. exact Hnd.
    Qed.

    (** Every invocation of the footprint is its write or a read. *)
    Lemma wsshape_ops t v evs : WsShape t v evs ->
      forall ev, In ev evs -> (exists h0, ev = IEw t h0 (fW (Pos.to_nat t) 1 v)) \/ (exists hu j, ev = IEw t hu (fR j)).
    Proof.
      intros (h0 & hss & _ & _ & _ & ->) ev [<- | Hin]; [left; exists h0; reflexivity |].
      right. exact (scans_rd t hss ev Hin).
    Qed.

    Lemma wsshape_has_wr t v evs : WsShape t v evs -> exists h0, In (IEw t h0 (fW (Pos.to_nat t) 1 v)) evs.
    Proof. intros (h0 & hss & _ & _ & _ & ->). exists h0. left. reflexivity. Qed.

    (** The footprint has one write. *)
    Lemma wsshape_wr_unique t v evs : WsShape t v evs ->
      forall ev1 ev2, In ev1 evs -> In ev2 evs ->
        isWr (event_op (te_ev ES ev1)) -> isWr (event_op (te_ev ES ev2)) -> ev1 = ev2.
    Proof.
      intros (h0 & hss & _ & _ & _ & ->) ev1 ev2 H1 H2 Hw1 Hw2.
      assert (Hrd : forall ev, In ev (flat_map (rd_scan t 1) hss) -> ~ isWr (event_op (te_ev ES ev))).
      { intros ev Hin. destruct (scans_rd t hss ev Hin) as (hu & j & ->). exact (rd_not_wr j). }
      destruct H1 as [<- | H1]; [| contradiction (Hrd ev1 H1 Hw1)].
      destruct H2 as [<- | H2]; [reflexivity | contradiction (Hrd ev2 H2 Hw2)].
    Qed.

    (** ** Part 4. Consequences of the invariant; readiness *)

    Section Consequences.
      Context (A : AS) (pub : list nat) (P : LinPool FS) (γ : Ghost ES FS).
      Context (HI : IwsC A pub P γ).

      (** The coupling, read on a lookup. *)
      Lemma coup_lookup k ls : lin_lookup k ls P -> (is_inv ls = true <-> Owns k isWr γ).
      Proof.
        intros Hl. pose proof (iw_coup _ _ _ _ HI _ Hl) as Hc.
        rewrite lin_key_make_lin_entry in Hc. cbn [lin_state make_lin_entry] in Hc. exact Hc.
      Qed.

      (** A write entry is [fW (winst k) 1 v] of its owner [k] with the
          owner's argument [v] (P1). *)
      Lemma wr_entry_shape e : In e γ -> isWr (gop e) ->
        exists v, HasOp (se_owner e) (ws v) P /\ gop e = fW (winst (se_owner e)) 1 v.
      Proof.
        intros He Hw. destruct (dom_hasop (se_owner e) P (proj1 (iw_age _ _ _ _ HI) e He)) as (v & Hv).
        exists v. split; [exact Hv |].
        destruct (iw_shape _ _ _ _ HI e v He Hv) as [Hg | (j & Hg)]; [exact Hg |].
        exfalso. rewrite Hg in Hw. exact (rd_not_wr j Hw).
      Qed.

      Lemma wr_entry_inst e i vx vy : In e γ -> gop e = fW i vx vy -> i = winst (se_owner e).
      Proof.
        intros He Hg. assert (Hw : isWr (gop e)) by (exists i, vx, vy; exact Hg).
        destruct (wr_entry_shape e He Hw) as (v & _ & Hg').
        rewrite Hg in Hg'. injection Hg' as E _ _. exact E.
      Qed.

      (** P1 in the writer-map form: a pending write [fW i vx vy] is on the
          thread [twn i], with flag [1]. *)
      Lemma wr_entry_twn e i vx vy : In e γ -> gop e = fW i vx vy -> fst (se_owner e) = twn i /\ vx = 1.
      Proof.
        intros He Hg. assert (Hw : isWr (gop e)) by (exists i, vx, vy; exact Hg).
        destruct (wr_entry_shape e He Hw) as (v & _ & Hg'). rewrite Hg in Hg'. injection Hg' as -> -> _.
        split; [unfold winst; symmetry; apply twn_inst | reflexivity].
      Qed.

      (** An [ls_inv] call owns a pending write, on its instance. *)
      Lemma inv_owns_wr k o : lin_lookup k (ls_inv o) P -> Owns k (atInst (winst k)) γ /\ Owns k isWr γ.
      Proof.
        intros Hl. assert (Hw : Owns k isWr γ) by (apply (coup_lookup k _ Hl); reflexivity).
        split; [| exact Hw]. destruct Hw as (e & He & Ho & Hq).
        exists e. split; [exact He |]. split; [exact Ho |].
        destruct Hq as (i & vx & vy & Hg). unfold atInst. rewrite Hg. change (i = winst k). rewrite <- Ho.
        exact (wr_entry_inst e i vx vy He Hg).
      Qed.

      (** Readiness at any own invocation of the caller's instance (in
          particular its write): every older [ls_inv] call of the thread
          owns a pending write of the same instance ([iw_coup], P1), which
          blocks the emitted invocation directly
          ([RelaxedHoareRun.emit_ready_block_older]).  No overlay relation
          is used. *)
      Theorem ready_inst t h op hu o (γ' : Ghost ES FS) :
        lin_lookup (t, h) (@ls_inv FS op) P -> ghost_emit (t, h) (IEw t hu o) γ γ' -> finst o = Pos.to_nat t ->
        exists P', lin_invoke_update t h op P P' /\ lin_pool_well_formed P'.
      Proof.
        intros Hl Hge Ho. destruct (ghost_emit_ie _ _ _ _ _ _ Hge) as (g1 & g2 & Hγ & _ & Hnb).
        apply (emit_ready_block_older P γ g1 g2 t h op (IEw t hu o) (iw_wf _ _ _ _ HI) Hl (iw_age _ _ _ _ HI));
          [| exact Hγ | exact Hnb].
        intros k1 o1 Ht _ Hl1. destruct (inv_owns_wr k1 o1 Hl1) as [(e & He & Hoe & Hq) _].
        exists e. split; [exact He |]. split; [exact Hoe |].
        pose proof (iw_gwf _ _ _ _ HI) as Hgwf. rewrite Forall_forall in Hgwf.
        apply blocks_inst; [exact (Hgwf e He) | rewrite Hoe; exact Ht |].
        unfold atInst in Hq. rewrite Hq, Ho. unfold winst. rewrite Ht. reflexivity.
      Qed.

      (** At the emission of a write of [k] on instance [i], no other call
          protects [i]: an older one would block the write (its pending
          access to [i] lies in [g1], [GAge]); a younger one has emitted its
          own write while [k]'s write was pending ([WOrd]). *)
      Theorem no_other_prot (g1 g2 : Ghost ES FS) k t hu i vx vy k' :
        γ = g1 ++ Build_ScheduledEvent k (IEw t hu (fW i vx vy)) :: g2 ->
        Forall (fun e => ~ inv_blocks (se_event e) (IEw t hu (fW i vx vy))) g1 ->
        k' <> k -> Prot k' P γ -> winst k' = i -> False.
      Proof.
        intros Hγ Hnb Hne [(ls & Hl & Hinv) Hown] Hi.
        assert (Hx : In (Build_ScheduledEvent k (IEw t hu (fW i vx vy))) γ)
          by (rewrite Hγ; apply in_or_app; right; left; reflexivity).
        pose proof (iw_gwf _ _ _ _ HI) as Hgwf. rewrite Forall_forall in Hgwf.
        assert (Htk : fst k = t) by (destruct (Hgwf _ Hx) as [E _]; exact (eq_sym E)).
        assert (Hik : i = winst k) by exact (wr_entry_inst _ i vx vy Hx eq_refl).
        assert (Hft : fst k' = fst k) by (apply winst_inj; rewrite Hi; exact Hik).
        assert (Hk' : In k' (lin_domain P)) by exact (lookup_in_dom _ _ _ Hl).
        assert (Hk : In k (lin_domain P)) by exact (proj1 (iw_age _ _ _ _ HI) _ Hx).
        destruct (key_older_total (lin_domain P) k' k Hk' Hk Hne) as [Ho | Ho].
        - destruct Hown as (e & He & Hoe & Hq).
          assert (He1 : In e g1).
          { apply (gage_before P γ g1 g2 _ e (iw_age _ _ _ _ HI) Hγ He). rewrite Hoe. exact Ho. }
          rewrite Forall_forall in Hnb. apply (Hnb e He1). apply blocks_inst.
          + exact (Hgwf e He).
          + rewrite Hoe, Hft. exact Htk.
          + unfold atInst in Hq. rewrite Hq, Hi. reflexivity.
        - assert (Hnw : ~ Owns k' isWr γ).
          { intros Hw. apply (coup_lookup k' ls Hl) in Hw. rewrite Hinv in Hw. discriminate Hw. }
          apply (iw_word _ _ _ _ HI k k' Ho (eq_sym Hft) Hnw).
          exists (Build_ScheduledEvent k (IEw t hu (fW i vx vy))). split; [exact Hx |]. split; [reflexivity |].
          unfold atInst. exact Hik.
      Qed.
    End Consequences.

    (** ** Part 5. Maintenance of [IwsC] *)

    Lemma nodup_app_disj {X : Type} (l1 l2 : list X) :
      NoDup l1 -> NoDup l2 -> (forall a, In a l1 -> ~ In a l2) -> NoDup (l1 ++ l2).
    Proof.
      induction l1 as [| a l1 IH]; intros H1 H2 Hd; [exact H2 |]. cbn. apply NoDup_cons_iff in H1 as [Ha H1].
      constructor.
      - intros Hin. apply in_app_or in Hin as [Hin | Hin]; [exact (Ha Hin) | exact (Hd a (or_introl eq_refl) Hin)].
      - apply IH; [exact H1 | exact H2 | intros b Hb; apply Hd; right; exact Hb].
    Qed.

    Lemma nodup_map_inj {X Y : Type} (f : X -> Y) (l : list X) :
      (forall a b, f a = f b -> a = b) -> NoDup l -> NoDup (map f l).
    Proof.
      intros Hf. induction 1 as [| a l Ha Hl IH]; cbn; constructor; [| exact IH].
      intros Hin. apply in_map_iff in Hin as (b & Hb & Hin). rewrite (Hf b a Hb) in Hin. exact (Ha Hin).
    Qed.

    (** The emission of an entry that is not a write (a read). *)
    Lemma iwsc_emit_nowr A pub P (g1 g2 : Ghost ES FS) x :
      IwsC A pub P (g1 ++ x :: g2) -> ~ isWr (gop x) -> IwsC A pub P (g1 ++ g2).
    Proof.
      intros HC Hnw. pose proof HC as [Hwf Hage Hgwf Hgnd Hsh Hwu Hcoup Hword Hval Hprot].
      pose proof (incl_remove_mid g1 g2 x) as Hincl.
      constructor.
      - exact Hwf.
      - exact (gage_remove P g1 g2 x Hage).
      - exact (gwf_emit g1 g2 x Hgwf).
      - exact (NoDup_remove_1 _ _ _ Hgnd).
      - intros e v He Hv. exact (Hsh e v (Hincl e He) Hv).
      - intros e1 e2 H1 H2. exact (Hwu e1 e2 (Hincl e1 H1) (Hincl e2 H2)).
      - intros e He. rewrite (Hcoup e He). exact (owns_emit_notq _ _ g1 g2 x Hnw).
      - intros k1 k2 Ho Hft Hn2 Hn1. apply (Hword k1 k2 Ho Hft).
        + rewrite (owns_emit_notq _ _ g1 g2 x Hnw). exact Hn2.
        + exact (owns_incl _ _ _ _ Hincl Hn1).
      - exact Hval.
      - intros k v [Hls Hown] Hv. apply (Hprot k v); [split; [exact Hls | exact (owns_incl _ _ _ _ Hincl Hown)] | exact Hv].
    Qed.

    (** The emission of the write [fW i 1 v] of [(t, h)], with the
        abstract invocation: the pair [i] becomes [(1, v)] and [v] is
        published. *)
    Lemma iwsc_write A pub P P' (g1 g2 : Ghost ES FS) t h hu i v :
      IwsC A pub P (g1 ++ Build_ScheduledEvent (t, h) (IEw t hu (fW i 1 v)) :: g2) ->
      Forall (fun e => ~ inv_blocks (se_event e) (IEw t hu (fW i 1 v))) g1 ->
      lin_lookup (t, h) (@ls_inv FS (ws v)) P -> lin_invoke_update t h (ws v) P P' ->
      IwsC (Aupd A i (1, v)) (v :: pub) P' (g1 ++ g2).
    Proof.
      set (x := Build_ScheduledEvent (t, h) (IEw t hu (fW i 1 v))). intros HC Hnb Hl Hu.
      pose proof HC as [Hwf Hage Hgwf Hgnd Hsh Hwu Hcoup Hword Hval Hprot].
      pose proof (incl_remove_mid g1 g2 x) as Hincl.
      assert (Hx : In x (g1 ++ x :: g2)) by (apply in_or_app; right; left; reflexivity).
      assert (Hik : i = winst (t, h)) by exact (wr_entry_inst _ _ _ _ HC x i 1 v Hx eq_refl).
      pose proof (lin_invoke_update_is_update _ _ _ _ _ Hu) as Hu2.
      pose proof (lin_update_well_formed _ _ _ _ _ Hu2 Hwf) as Hwf'.
      assert (Hop : forall k o, HasOp k o P <-> HasOp k o P') by (intros k o; exact (hasop_update _ _ _ _ _ k o Hwf Hu2 eq_refl)).
      assert (Hkeys : lin_domain P = lin_domain P') by exact (lin_update_keys _ _ _ _ _ Hu2).
      assert (Hxo : se_owner x = (t, h)) by reflexivity.
      constructor.
      - exact Hwf'.
      - exact (gage_after_lp P P' g1 g2 x t h (ws v) Hage Hu).
      - exact (gwf_emit g1 g2 x Hgwf).
      - exact (NoDup_remove_1 _ _ _ Hgnd).
      - intros e v' He Hv. exact (Hsh e v' (Hincl e He) (proj2 (Hop _ _) Hv)).
      - intros e1 e2 H1 H2. exact (Hwu e1 e2 (Hincl e1 H1) (Hincl e2 H2)).
      - intros e He. destruct (callkey_eq_dec (lin_key e) (t, h)) as [Hk | Hk].
        + pose proof (entry_lookup e P' He) as Hle. rewrite Hk in Hle.
          rewrite Hk, (RelaxedHoareInherit.lookup_unique_gen P' (t, h) _ _ Hwf' Hle (lin_update_target _ _ _ _ _ Hu2)).
          cbn [is_inv]. split; [intros E; discriminate E |].
          intros (e' & He' & Ho' & Hw'). exfalso.
          assert (Ee : e' = x) by (apply (Hwu e' x (Hincl e' He') Hx); [rewrite Ho'; reflexivity | exact Hw' | exists i, 1, v; reflexivity]).
          subst e'. exact (NoDup_remove_2 _ _ _ Hgnd He').
        + destruct (lin_update_incl _ _ _ _ _ _ Hu2 He) as [He0 | He0];
            [| exfalso; apply Hk; rewrite He0; apply lin_key_make_lin_entry].
          rewrite (Hcoup e He0). apply owns_emit_other. rewrite Hxo. intros E. apply Hk. symmetry. exact E.
      - intros k1 k2 Ho Hft Hn2 Hn1. rewrite <- Hkeys in Ho.
        destruct (callkey_eq_dec k2 (t, h)) as [-> | Hk2].
        + destruct Hn1 as (e & He & Hoe & Hq).
          assert (He1 : In e g1).
          { apply (gage_before P (g1 ++ x :: g2) g1 g2 x e Hage eq_refl (Hincl e He)). rewrite Hoe, Hxo. exact Ho. }
          rewrite Forall_forall in Hnb, Hgwf. apply (Hnb e He1). apply blocks_inst.
          * exact (Hgwf e (Hincl e He)).
          * rewrite Hoe. exact Hft.
          * unfold atInst in Hq. rewrite Hq. change (winst k1 = i). rewrite Hik. unfold winst. rewrite Hft. reflexivity.
        + apply (Hword k1 k2 Ho Hft).
          * rewrite (owns_emit_other _ _ g1 g2 x ltac:(rewrite Hxo; intros E; apply Hk2; symmetry; exact E)). exact Hn2.
          * exact (owns_incl _ _ _ _ Hincl Hn1).
      - intros j. destruct (Nat.eq_dec i j) as [<- | Hij].
        + rewrite aupd_same. intros _. left. reflexivity.
        + rewrite (aupd_other A i j _ Hij). apply (valok_mono _ pub); [intros y Hy; right; exact Hy | exact (Hval j)].
      - intros k' v' [(ls & Hl' & Hinv) Hown] Hv. destruct (callkey_eq_dec k' (t, h)) as [-> | Hk'].
        + assert (Hv0 : HasOp (t, h) (ws v) P') by (exists (@ls_lini FS (ws v)); split; [exact (lin_update_target _ _ _ _ _ Hu2) | reflexivity]).
          pose proof (hasop_unique _ _ _ P' Hwf' Hv Hv0) as E. injection E as ->.
          rewrite <- Hik, aupd_same. reflexivity.
        + assert (Hpr : Prot k' P (g1 ++ x :: g2)).
          { split; [exists ls; split; [exact (lin_update_lookup_back _ _ _ _ _ _ _ Hu2 Hk' Hl') | exact Hinv] |].
            exact (owns_incl _ _ _ _ Hincl Hown). }
          destruct (Nat.eq_dec i (winst k')) as [Heq | Hne].
          * exfalso. exact (no_other_prot _ _ _ _ HC g1 g2 (t, h) t hu i 1 v k' eq_refl Hnb Hk' Hpr (eq_sym Heq)).
          * rewrite (aupd_other A i _ _ Hne). exact (Hprot k' v' Hpr (proj2 (Hop _ _) Hv)).
    Qed.

    (** The abstract response of [k] with result [S] (no event). *)
    Lemma iwsc_abs_res A pub P P' (γ : Ghost ES FS) k v S :
      IwsC A pub P γ -> lin_update k (@ls_lini FS (ws v)) (@ls_linr FS (ws v) S) P P' -> IwsC A pub P' γ.
    Proof.
      intros HC Hu. pose proof HC as [Hwf Hage Hgwf Hgnd Hsh Hwu Hcoup Hword Hval Hprot].
      assert (Hop : forall k' o, HasOp k' o P <-> HasOp k' o P') by (intros k' o; exact (hasop_update _ _ _ _ _ k' o Hwf Hu eq_refl)).
      assert (Hkeys : lin_domain P = lin_domain P') by exact (lin_update_keys _ _ _ _ _ Hu).
      constructor.
      - exact (lin_update_well_formed _ _ _ _ _ Hu Hwf).
      - exact (gage_lin_update _ _ _ _ _ _ Hu Hage).
      - exact Hgwf.
      - exact Hgnd.
      - intros e v' He Hv. exact (Hsh e v' He (proj2 (Hop _ _) Hv)).
      - exact Hwu.
      - intros e He. destruct (lin_update_incl _ _ _ _ _ _ Hu He) as [He0 | ->]; [exact (Hcoup e He0) |].
        pose proof (Hcoup _ (lin_update_source _ _ _ _ _ Hu)) as Hc.
        rewrite lin_key_make_lin_entry in Hc |- *. cbn [lin_state make_lin_entry is_inv] in Hc |- *. exact Hc.
      - intros k1 k2 Ho. apply Hword. rewrite Hkeys. exact Ho.
      - exact Hval.
      - intros k' v' [(ls & Hl & Hinv) Hown] Hv. apply (Hprot k' v'); [| exact (proj2 (Hop _ _) Hv)].
        split; [| exact Hown]. destruct (callkey_eq_dec k' k) as [-> | Hne].
        + exists (@ls_lini FS (ws v)). split; [exact (lin_update_source _ _ _ _ _ Hu) | reflexivity].
        + exists ls. split; [exact (lin_update_lookup_back _ _ _ _ _ _ _ Hu Hne Hl) | exact Hinv].
    Qed.

    (** The return of [k], which owns no ghost entry. *)
    Lemma iwsc_return A pub P P2 (γ : Ghost ES FS) k ls :
      IwsC A pub P γ -> lin_remove k ls P P2 -> NoOwn k γ -> IwsC A pub P2 γ.
    Proof.
      intros HC Hrem Hno. pose proof HC as [Hwf Hage Hgwf Hgnd Hsh Hwu Hcoup Hword Hval Hprot].
      pose proof (lin_remove_incl _ _ _ _ Hrem) as Hincl.
      assert (Hback : forall k' o, HasOp k' o P2 -> HasOp k' o P).
      { intros k' o (ls' & Hl & Ho). exists ls'. split; [exact (Hincl _ Hl) | exact Ho]. }
      constructor.
      - exact (lin_remove_well_formed _ _ _ _ Hrem Hwf).
      - exact (gage_lin_remove _ _ _ _ _ Hrem Hno Hage).
      - exact Hgwf.
      - exact Hgnd.
      - intros e v He Hv. exact (Hsh e v He (Hback _ _ Hv)).
      - exact Hwu.
      - intros e He. exact (Hcoup e (Hincl e He)).
      - intros k1 k2 Ho. apply Hword. exact (key_older_mono _ _ _ _ (lin_remove_domain_subseq _ _ _ _ Hrem) Ho).
      - exact Hval.
      - intros k' v [(ls' & Hl & Hinv) Hown] Hv. apply (Hprot k' v); [| exact (Hback _ _ Hv)].
        split; [exists ls'; split; [exact (Hincl _ Hl) | exact Hinv] | exact Hown].
    Qed.

    (** The overlay invocation of [ws v] by [(t, h)], whose ghost entries
        are a footprint [evs]. *)
    Lemma iwsc_invoke A pub P0 (γ0 : Ghost ES FS) t h v evs :
      IwsC A pub P0 γ0 -> lin_fresh (t, h) P0 -> WsShape t v evs ->
      Forall (fun ev => te_tid ES ev = t /\ is_invocation ev) evs ->
      IwsC A pub (make_lin_entry (t, h) (@ls_inv FS (ws v)) :: P0) (γ0 ++ map (Build_ScheduledEvent (t, h)) evs).
    Proof.
      intros HC Hfr Hsh0 Htid. pose proof HC as [Hwf Hage Hgwf Hgnd Hsh Hwu Hcoup Hword Hval Hprot].
      assert (Hown : forall e, In e (map (Build_ScheduledEvent (t, h)) evs) -> se_owner e = (t, h)).
      { intros e He. apply in_map_iff in He as (ev & <- & _). reflexivity. }
      assert (Hdom : forall k', In k' (lin_domain P0) -> k' <> (t, h)) by (intros k' Hk E; subst k'; exact (Hfr Hk)).
      assert (Hold : forall e, In e γ0 -> se_owner e <> (t, h)) by (intros e He; exact (Hdom _ (proj1 Hage e He))).
      assert (Hnewop : forall o, HasOp (t, h) o (make_lin_entry (t, h) (@ls_inv FS (ws v)) :: P0) -> o = ws v).
      { intros o (ls & [Hl | Hl] & Ho).
        - destruct (make_entry_inj _ _ _ _ Hl) as [_ <-]. cbn in Ho. symmetry. exact Ho.
        - exfalso. exact (Hfr (lookup_in_dom _ _ _ Hl)). }
      destruct (wsshape_has_wr t v evs Hsh0) as (h0 & Hw0).
      assert (Hwr : Owns (t, h) isWr (γ0 ++ map (Build_ScheduledEvent (t, h)) evs)).
      { exists (Build_ScheduledEvent (t, h) (IEw t h0 (fW (Pos.to_nat t) 1 v))).
        split; [apply in_or_app; right; apply in_map; exact Hw0 |].
        split; [reflexivity | exists (Pos.to_nat t), 1, v; reflexivity]. }
      constructor.
      - eapply lin_insert_well_formed; [constructor; exact Hfr | exact Hwf].
      - exact (gage_invoke (t, h) _ P0 γ0 _ Hfr Hown Hage).
      - apply Forall_app. split; [exact Hgwf |]. apply Forall_map.
        eapply Forall_impl; [| exact Htid]. intros ev [Ht Hi]. split; [exact Ht | exact Hi].
      - apply nodup_app_disj; [exact Hgnd | |].
        + apply nodup_map_inj; [intros a b E; injection E as E; exact E | exact (wsshape_nodup t v evs Hsh0)].
        + intros e He Hn. apply (Hold e He). exact (Hown e Hn).
      - intros e v' He Hv. apply in_app_or in He as [He | He].
        + exact (Hsh e v' He (hasop_cons_other _ _ _ _ _ (Hold e He) Hv)).
        + apply in_map_iff in He as (ev & <- & Hev). cbn [se_owner] in Hv |- *.
          pose proof (Hnewop _ Hv) as E. injection E as ->.
          destruct (wsshape_ops t v evs Hsh0 ev Hev) as [(h1 & ->) | (hu & j & ->)];
            [left; reflexivity | right; exists j; reflexivity].
      - intros e1 e2 H1 H2 Ho Hw1 Hw2. apply in_app_or in H1 as [H1 | H1]; apply in_app_or in H2 as [H2 | H2].
        + exact (Hwu e1 e2 H1 H2 Ho Hw1 Hw2).
        + exfalso. apply (Hold e1 H1). rewrite Ho. exact (Hown e2 H2).
        + exfalso. apply (Hold e2 H2). rewrite <- Ho. exact (Hown e1 H1).
        + apply in_map_iff in H1 as (ev1 & <- & Hev1). apply in_map_iff in H2 as (ev2 & <- & Hev2).
          f_equal. exact (wsshape_wr_unique t v evs Hsh0 ev1 ev2 Hev1 Hev2 Hw1 Hw2).
      - intros e [<- | He].
        + rewrite lin_key_make_lin_entry. cbn [lin_state make_lin_entry is_inv].
          split; [intros _; exact Hwr | intros _; reflexivity].
        + assert (Hk : lin_key e <> (t, h)) by (apply Hdom; unfold lin_domain; apply in_map; exact He).
          rewrite (Hcoup e He). symmetry. exact (owns_app_other _ (t, h) _ γ0 _ Hown Hk).
      - intros k1 k2 Ho Hft Hn2 Hn1. cbn [lin_domain map] in Ho. rewrite lin_key_make_lin_entry in Ho.
        destruct (key_older_cons _ _ _ _ Ho) as [(-> & Hk1) | Ho'].
        + exact (Hn2 Hwr).
        + destruct (key_older_in _ _ _ Ho') as [Hk1 Hk2].
          apply (Hword k1 k2 Ho' Hft).
          * rewrite <- (owns_app_other _ (t, h) _ γ0 _ Hown (Hdom _ Hk2)). exact Hn2.
          * rewrite <- (owns_app_other _ (t, h) _ γ0 _ Hown (Hdom _ Hk1)). exact Hn1.
      - exact Hval.
      - intros k' v' [(ls & Hl & Hinv) Hown'] Hv. destruct Hl as [Hl | Hl].
        + destruct (make_entry_inj _ _ _ _ Hl) as [<- <-]. cbn in Hinv. discriminate Hinv.
        + assert (Hk' : k' <> (t, h)) by (apply Hdom; exact (lookup_in_dom _ _ _ Hl)).
          apply (Hprot k' v'); [| exact (hasop_cons_other _ _ _ _ _ Hk' Hv)].
          split; [exists ls; split; [exact Hl | exact Hinv] |].
          rewrite <- (owns_app_other _ (t, h) _ γ0 _ Hown Hk'). exact Hown'.
    Qed.

    (** ** Part 6. The invariant over [EIhlv]: events, the abstract
        response, the return *)

    Lemma ivs_poss (σ : State VE) p (γ : Ghost ES FS) : Ivs (σ, p, γ) -> exists pub P, p = POk pub P.
    Proof. intros (_ & pub & P & Hp & _). exists pub, P. exact Hp. Qed.

    (** The write of [(t, h)]: readiness ([ready_inst]), then the abstract
        invocation [psa_inv] ([v] is published). *)
    Theorem ivs_write t h hu i v (σ σ' : State VE) pub P (γ γ' : Ghost ES FS) :
      Ivs (σ, POk pub P, γ) -> lin_lookup (t, h) (@ls_inv FS (ws v)) P ->
      ghost_emit (t, h) (IEw t hu (fW i 1 v)) γ γ' -> Step VE (IEw t hu (fW i 1 v)) σ σ' ->
      exists P', lin_invoke_update t h (ws v) P P' /\
        poss_steps VF (POk pub P) (POk (v :: pub) P') /\
        Ivs (σ', POk (v :: pub) P', γ') /\
        Gws (t, h) (σ, POk pub P, γ) (σ', POk (v :: pub) P', γ').
    Proof.
      intros (Hok & pub0 & P0 & Hp & HC) Hl Hge Hst. cbn in Hp. injection Hp as <- <-.
      cbn [ps_mem ps_ghost fst snd] in HC.
      pose proof Hge as Hge0. destruct (ghost_emit_ie _ _ _ _ _ _ Hge0) as (g1 & g2 & Hγ & Hγ' & Hnb).
      assert (Hx : In (Build_ScheduledEvent (t, h) (IEw t hu (fW i 1 v))) γ)
        by (rewrite Hγ; apply in_or_app; right; left; reflexivity).
      assert (Hit : i = Pos.to_nat t) by exact (wr_entry_inst _ _ _ _ HC _ i 1 v Hx eq_refl).
      destruct (ready_inst _ _ _ _ HC t h (ws v) hu (fW i 1 v) γ' Hl Hge Hit) as (P' & Hu & _).
      pose proof (lin_invoke_update_is_update _ _ _ _ _ Hu) as Hu2.
      pose proof (stepv_wr _ _ _ _ _ _ _ Hst) as HA.
      exists P'. split; [exact Hu |]. split.
      { apply rt_step. exists (t, h). apply (psa_inv VF t h (ws v) pub (v :: pub) P P' Hu). cbn. reflexivity. }
      split.
      - split; [exact (logok_step (E := ES) δF _ σ σ' Hst Hok) |]. exists (v :: pub), P'. split; [reflexivity |].
        cbn [ps_mem ps_ghost fst snd]. rewrite HA. subst γ γ'.
        exact (iwsc_write _ _ _ _ _ _ t h hu i v HC Hnb Hl Hu).
      - split; [exact (stepv_logsteps _ σ σ' Hst) |]. exists pub, P, (v :: pub), P'.
        cbn [ps_poss ps_mem ps_ghost fst snd]. split; [reflexivity |]. split; [reflexivity |].
        split; [intros k' ls Hne Hl'; exact (lin_update_other_lookup _ _ _ _ _ _ _ Hu2 Hne Hl') |].
        split; [subst γ γ'; exact (emit_frame (t, h) g1 g2 (Build_ScheduledEvent (t, h) (IEw t hu (fW i 1 v))) eq_refl) |].
        split; [intros x Hx'; right; exact Hx' |].
        intros k' Hne Hpr. rewrite HA. destruct (Nat.eq_dec i (winst k')) as [Heq | Hne'].
        + exfalso. exact (no_other_prot _ _ _ _ HC g1 g2 (t, h) t hu i 1 v k' Hγ Hnb Hne Hpr (eq_sym Heq)).
        + exact (aupd_other _ _ _ _ Hne').
    Qed.

    (** Any read of any call [k]: no abstract step; the pairs are kept and
        the read's record, logged for ever, is the current pair of its
        instance, which is consistent with the published values. *)
    Theorem ivs_read k t hu j (σ σ' : State VE) p (γ γ' : Ghost ES FS) :
      Ivs (σ, p, γ) -> ghost_emit k (IEw t hu (fR j)) γ γ' -> Step VE (IEw t hu (fR j)) σ σ' ->
      Ivs (σ', p, γ') /\ GwsFix k (σ, p, γ) (σ', p, γ') /\ Amem σ' = Amem σ /\
      LogVal (E := ES) δF (@RelaxedTraceLin.Build_Op ES (t, hu) (fR j) (Amem σ j)) σ' /\
      exists pub P, p = POk pub P /\ ValOK (Amem σ j) pub.
    Proof.
      intros (Hok & pub & P & Hp & HC) Hge Hst. cbn in Hp. subst p. cbn [ps_mem ps_ghost fst snd] in HC.
      destruct (ghost_emit_ie _ _ _ _ _ _ Hge) as (g1 & g2 & -> & -> & _).
      destruct (stepv_rd _ _ _ _ _ Hst) as [HA Hl].
      split.
      - split; [exact (logok_step (E := ES) δF _ σ σ' Hst Hok) |]. exists pub, P. split; [reflexivity |].
        cbn [ps_mem ps_ghost fst snd]. rewrite HA. exact (iwsc_emit_nowr _ _ _ g1 g2 _ HC (rd_not_wr j)).
      - split.
        + split; [| reflexivity]. split; [exact (stepv_logsteps _ σ σ' Hst) |]. exists pub, P, pub, P.
          cbn [ps_poss ps_mem ps_ghost fst snd]. split; [reflexivity |]. split; [reflexivity |].
          split; [intros k' ls _ Hl'; exact Hl' |].
          split; [exact (emit_frame k g1 g2 (Build_ScheduledEvent k (IEw t hu (fR j))) eq_refl) |].
          split; [intros x Hx; exact Hx |]. intros k' _ _. rewrite HA. reflexivity.
        + split; [exact HA |]. split; [exact Hl |]. exists pub, P. split; [reflexivity | exact (iw_val _ _ _ _ HC j)].
    Qed.

    (** The own-read fact: at the emission of a read of its own instance,
        a call past its write sees its own pair [(1, v)] ([iw_prot]). *)
    Theorem ivs_own_read_val k ls v t hu (σ : State VE) pub P (γ γ' : Ghost ES FS) :
      Ivs (σ, POk pub P, γ) -> lin_lookup k ls P -> is_inv ls = false -> lsop ls = ws v ->
      ghost_emit k (IEw t hu (fR (winst k))) γ γ' -> Amem σ (winst k) = (1, v).
    Proof.
      intros (_ & pub0 & P0 & Hp & HC) Hl Hinv Hop Hge. cbn in Hp. injection Hp as <- <-.
      cbn [ps_mem ps_ghost fst snd] in HC.
      destruct (ghost_emit_ie _ _ _ _ _ _ Hge) as (g1 & g2 & Hγ & _ & _).
      apply (iw_prot _ _ _ _ HC k v); [split |].
      - exists ls. split; [exact Hl | exact Hinv].
      - exists (Build_ScheduledEvent k (IEw t hu (fR (winst k)))).
        split; [rewrite Hγ; apply in_or_app; right; left; reflexivity |].
        split; [reflexivity | unfold atInst; reflexivity].
      - exists ls. split; [exact Hl | exact Hop].
    Qed.

    (** Any response, of any call. *)
    Theorem ivs_response k t hu o (r : far o) (σ σ' : State VE) p (γ : Ghost ES FS) :
      Ivs (σ, p, γ) -> Step VE (Build_ThreadEvent t (@ResEv ES hu o r)) σ σ' ->
      Ivs (σ', p, γ) /\ GwsRes k (σ, p, γ) (σ', p, γ).
    Proof.
      intros (Hok & pub & P & Hp & HC) Hst. cbn in Hp. subst p. cbn [ps_mem ps_ghost fst snd] in HC.
      pose proof (stepv_res _ _ _ _ _ _ Hst) as HA.
      split.
      - split; [exact (logok_step (E := ES) δF _ σ σ' Hst Hok) |]. exists pub, P. split; [reflexivity |].
        cbn [ps_mem ps_ghost fst snd]. rewrite HA. exact HC.
      - split; [| reflexivity]. split; [| reflexivity]. split; [exact (stepv_logsteps _ σ σ' Hst) |].
        exists pub, P, pub, P. cbn [ps_poss ps_mem ps_ghost fst snd].
        split; [reflexivity |]. split; [reflexivity |]. split; [intros k' ls _ Hl; exact Hl |].
        split; [intros e _; reflexivity |]. split; [intros x Hx; exact Hx |]. intros k' _ _. rewrite HA. reflexivity.
    Qed.

    (** The abstract response of [k] with result [S] (the abstract-only
        step taken before the return, inside [RetCond]): [VF_WS]'s response
        step needs [In v S] and [S] published; the possibility moves, the
        memory and the ghost stay. *)
    Theorem ivs_abs_res k v S (σ : State VE) pub P (γ : Ghost ES FS) :
      Ivs (σ, POk pub P, γ) -> lin_lookup k (@ls_lini FS (ws v)) P -> In v S -> incl S pub ->
      exists P', lin_update k (@ls_lini FS (ws v)) (@ls_linr FS (ws v) S) P P' /\
        poss_steps VF (POk pub P) (POk pub P') /\ Ivs (σ, POk pub P', γ) /\
        Gws k (σ, POk pub P, γ) (σ, POk pub P', γ).
    Proof.
      intros (Hok & pub0 & P0 & Hp & HC) Hl Hin Hinc. cbn in Hp. injection Hp as <- <-.
      cbn [ps_mem ps_ghost fst snd] in HC.
      destruct (RelaxedHoareInherit.lin_update_exists_gen k (@ls_lini FS (ws v)) (@ls_linr FS (ws v) S) P
                  (iw_wf _ _ _ _ HC) Hl) as (P' & Hu).
      exists P'. split; [exact Hu |]. split.
      { apply rt_step. destruct k as [t h]. exists (t, h). apply (psa_ret VF t h (ws v) S pub pub P P' Hu).
        cbn. split; [exact Hin | split; [exact Hinc | reflexivity]]. }
      split.
      - split; [exact Hok |]. exists pub, P'. split; [reflexivity |]. exact (iwsc_abs_res _ _ _ _ _ k v S HC Hu).
      - split; [apply log_steps_refl |]. exists pub, P, pub, P'. cbn [ps_poss ps_mem ps_ghost fst snd].
        split; [reflexivity |]. split; [reflexivity |].
        split; [intros k' ls Hne Hl'; exact (lin_update_other_lookup _ _ _ _ _ _ _ Hu Hne Hl') |].
        split; [intros e _; reflexivity |]. split; [intros x Hx; exact Hx |]. intros k' _ _. reflexivity.
    Qed.

    Theorem ivs_return k ls (σ : State VE) pub P P2 (γ : Ghost ES FS) :
      Ivs (σ, POk pub P, γ) -> lin_remove k ls P P2 -> NoOwn k γ -> Ivs (σ, POk pub P2, γ).
    Proof.
      intros (Hok & pub0 & P0 & Hp & HC) Hrem Hno. cbn in Hp. injection Hp as <- <-.
      split; [exact Hok |]. exists pub, P2. split; [reflexivity |].
      exact (iwsc_return _ _ _ _ _ k ls HC Hrem Hno).
    Qed.

    (** ** Part 7. The fields of [RLHL2Hyps] other than [h_sem]; [mp_PI]
        and [mp_ret] *)

    (** [h_guar_rely]. *)
    Theorem gws_rws k k' s s' : k <> k' -> Gws k s s' -> Rws k' s s'.
    Proof.
      intros Hne (Hm & pub & P & pub' & P' & Hp & Hp' & Hpool & Hgh & Hpub & Hfz).
      assert (Hne' : k' <> k) by (intros E; apply Hne; symmetry; exact E).
      split; [exact Hm |]. exists pub, P, pub', P'. split; [exact Hp |]. split; [exact Hp' |].
      split; [intros ls Hl; exact (Hpool k' ls Hne' Hl) |].
      split; [intros e Ho; apply Hgh; rewrite Ho; exact Hne' |].
      split; [exact Hpub |]. intros Hpr. exact (Hfz k' Hne' Hpr).
    Qed.

    (** [h_invoke_rely]. *)
    Theorem ws_invoke_rely k k' op tr ret s p' :
      k <> k' -> program_produces_tagged (fst k) (Mws slx si n op (fst k)) tr ret -> Ivs s ->
      poss_invoke VF (fst k) (snd k) op (ps_poss s) p' ->
      Rws k' s (ps_mem s, p', ps_ghost s ++ ghost_new k tr).
    Proof.
      intros Hne _ (_ & pub & P & Hp & _) Hinv. destruct k as [t h].
      rewrite Hp in Hinv. destruct (RelaxedHoareInherit.pinv_inv_gen _ _ _ _ _ _ Hinv) as [-> _].
      split; [apply log_steps_refl |]. exists pub, P, pub, (make_lin_entry (t, h) (@ls_inv FS op) :: P).
      cbn [ps_poss ps_mem ps_ghost fst snd]. split; [exact Hp |]. split; [reflexivity |].
      split; [intros ls Hl; right; exact Hl |].
      split.
      { intros e Ho. split; [intros He; apply in_or_app; left; exact He |].
        intros He. apply in_app_or in He as [He | He]; [exact He | exfalso].
        apply Hne. rewrite <- Ho. symmetry. exact (ghost_new_owner _ _ _ He). }
      split; [intros x Hx; exact Hx |]. intros _. reflexivity.
    Qed.

    (** [h_return_rely]. *)
    Theorem ws_return_rely k k' op r s p2 :
      k <> k' -> Ivs s -> poss_return VF (fst k) (snd k) op r (ps_poss s) p2 -> NoOwn k (ps_ghost s) ->
      Rws k' s (ps_mem s, p2, ps_ghost s).
    Proof.
      intros Hne (_ & pub & P & Hp & _) Hret _. destruct k as [t h].
      rewrite Hp in Hret. destruct (RelaxedHoareInherit.pret_inv_gen _ _ _ _ _ _ _ Hret) as (P2 & -> & Hrem).
      split; [apply log_steps_refl |]. exists pub, P, pub, P2.
      cbn [ps_poss ps_mem ps_ghost fst snd]. split; [exact Hp |]. split; [reflexivity |].
      split; [intros ls Hl; apply (lin_remove_other_lookup _ _ _ _ _ _ Hrem); [intros E; apply Hne; symmetry; exact E | exact Hl] |].
      split; [intros e _; reflexivity |]. split; [intros x Hx; exact Hx |]. intros _. reflexivity.
    Qed.

    (** [h_ok]. *)
    Theorem ivs_ok s : Ivs s -> exists v pool, ps_poss s = POk v pool /\ lin_pool_well_formed pool.
    Proof. intros (_ & pub & P & Hp & HC). exists pub, P. split; [exact Hp | exact (iw_wf _ _ _ _ HC)]. Qed.

    (** The initial memory: [EI δF] at [A0] with no record, empty key list
        and empty history. *)
    Definition ws_σ0 : State VE := (((A0, []), []), []).

    (** [h_init]. *)
    Theorem ivs_init : Ivs (ws_σ0, POk vws_init [], []).
    Proof.
      split; [exact (logok_init (E := ES) δF A0) |]. exists [], []. split; [reflexivity |].
      constructor.
      - constructor.
      - apply gage_nil.
      - constructor.
      - constructor.
      - intros e v [].
      - intros e1 e2 [].
      - intros e [].
      - intros k1 k2 Ho. destruct (key_older_in _ _ _ Ho) as [[] _].
      - intros j Hf. exfalso. apply Hf. reflexivity.
      - intros k v [(ls & [] & _) _].
    Qed.

    (** [mp_PI]: the state right after the overlay invocation. *)
    Theorem ivs_postinvoke t h v s : PostInvoke Ivs (t, h) (ws v) (Ows t (ws v) h) s -> Ivs s.
    Proof.
      intros (p0 & γ0 & evs & (Hok & pub & P0 & Hp0 & HC) & Hinv & Hg & (_ & HΩ) & Htid).
      cbn [ps_poss ps_mem ps_ghost fst snd] in Hp0, HC, Hok, Hinv. subst p0.
      destruct (RelaxedHoareInherit.pinv_inv_gen _ _ _ _ _ _ Hinv) as [Hp Hfr].
      split; [exact Hok |]. exists pub, (make_lin_entry (t, h) (@ls_inv FS (ws v)) :: P0).
      split; [exact Hp |]. rewrite Hg. exact (iwsc_invoke _ _ _ _ t h v evs HC Hfr HΩ Htid).
    Qed.

    (** [mp_ret]: from [Qws] to [RetCond]; the abstract response
        ([ivs_abs_res]) is taken here if needed. *)
    Theorem qws_ret t h v S s :
      Qws (t, h) v S s -> Ivs s -> NoOwn (t, h) (ps_ghost s) -> RetCond Ivs Gws (t, h) (ws v) S s.
    Proof.
      destruct s as [[σ p] γ]. intros (pub & P & Hp & Hq) HI Hno. cbn [ps_poss ps_mem ps_ghost fst snd] in *. subst p.
      destruct Hq as [Hl | (Hl & Hin & Hinc)].
      - exists (POk pub P). split; [apply rt_refl |]. split; [exists pub, P; split; [reflexivity | exact Hl] |].
        split; [exact HI |]. split; [apply r_refl |].
        intros p2 Hret. destruct (RelaxedHoareInherit.pret_inv_gen _ _ _ _ _ _ _ Hret) as (P2 & -> & Hrem).
        exact (ivs_return (t, h) _ σ pub P P2 γ HI Hrem Hno).
      - destruct (ivs_abs_res (t, h) v S σ pub P γ HI Hl Hin Hinc) as (P' & Hu & Hps & HI' & Hg).
        exists (POk pub P'). split; [exact Hps |].
        split; [exists pub, P'; split; [reflexivity | exact (lin_update_target _ _ _ _ _ Hu)] |].
        split; [exact HI' |]. split; [apply r_step; exact Hg |].
        intros p2 Hret. destruct (RelaxedHoareInherit.pret_inv_gen _ _ _ _ _ _ _ Hret) as (P2 & -> & Hrem).
        exact (ivs_return (t, h) _ σ pub P' P2 γ HI' Hrem Hno).
    Qed.

    (** [Qws] with the escape "[k] owns a ghost entry" (refuted by
        [mp_ret]'s [NoOwn]; [RelaxedHoareReady.retcond_or_owned]), for
        derivations whose paths may return before the footprint is used
        up. *)
    Definition QwsO (k : CallKey FS) (v : nat) (S : list nat) : Assn VE VF := fun s =>
      Qws k v S s \/ ~ NoOwn k (ps_ghost s).

    Theorem qwso_ret t h v S s :
      QwsO (t, h) v S s -> Ivs s -> NoOwn (t, h) (ps_ghost s) -> RetCond Ivs Gws (t, h) (ws v) S s.
    Proof.
      exact (RelaxedHoareReady.retcond_or_owned Ivs Gws (t, h) (ws v) (fun r => Qws (t, h) v r)
               (fun r s => qws_ret t h v r s) S s).
    Qed.

    (** ** Part 8. The stability kit *)

    Definition KLook (k : CallKey FS) (ls : LinState FS) : Assn VE VF := fun s =>
      exists pub P, ps_poss s = POk pub P /\ lin_lookup k ls P.

    (** [KRd κ j r]: the underlay record of the read [κ] of instance [j]
        is (or was) [r]; it is in the history for ever. *)
    Definition KRd (κ : CallKey ES) (j : nat) (r : nat * nat) : Assn VE VF := fun s =>
      LogVal (E := ES) δF (@RelaxedTraceLin.Build_Op ES κ (fR j) r) (ps_mem s).

    (** [KVal r]: the read result [r] is consistent with the published
        values. *)
    Definition KVal (r : nat * nat) : Assn VE VF := fun s =>
      exists pub P, ps_poss s = POk pub P /\ ValOK r pub.

    (** [KIncl S]: the set [S] is published. *)
    Definition KIncl (S : list nat) : Assn VE VF := fun s =>
      exists pub P, ps_poss s = POk pub P /\ incl S pub.

    Definition KOwns (k : CallKey FS) (Q : FOp -> Prop) : Assn VE VF := fun s => Owns k Q (ps_ghost s).

    Definition KNotOwns (k : CallKey FS) (Q : FOp -> Prop) : Assn VE VF := fun s => ~ Owns k Q (ps_ghost s).

    (** What the call knows right after its invocation: it is at [ls_inv],
        and its ghost entries are exactly its footprint [evs]. *)
    Theorem pinit_facts t h v s :
      PostInvoke Ivs (t, h) (ws v) (Ows t (ws v) h) s ->
      KLook (t, h) (@ls_inv FS (ws v)) s /\
      exists evs, Ows t (ws v) h evs /\
        forall e, se_owner e = (t, h) -> (In e (ps_ghost s) <-> exists ev, In ev evs /\ e = Build_ScheduledEvent (t, h) ev).
    Proof.
      intros (p0 & γ0 & evs & (_ & pub & P0 & Hp0 & HC) & Hinv & Hg & HΩ & _).
      cbn [ps_poss ps_mem ps_ghost fst snd] in Hp0, HC, Hinv. subst p0.
      destruct (RelaxedHoareInherit.pinv_inv_gen _ _ _ _ _ _ Hinv) as [Hp Hfr].
      split; [exists pub, (make_lin_entry (t, h) (@ls_inv FS (ws v)) :: P0); split; [exact Hp | left; reflexivity] |].
      exists evs. split; [exact HΩ |]. intros e Ho. rewrite Hg. split.
      - intros He. apply in_app_or in He as [He | He].
        + exfalso. apply Hfr. rewrite <- Ho. exact (proj1 (iw_age _ _ _ _ HC) e He).
        + apply in_map_iff in He as (ev & <- & Hev). exists ev. auto.
      - intros (ev & Hev & ->). apply in_or_app. right. apply in_map. exact Hev.
    Qed.

    (** Relations whose memory part moves by [EIhlv] steps, and whose
        published values only grow. *)
    Definition MemLog (r : PRel VE VF) : Prop := forall s s', r s s' -> log_steps VB (ps_mem s) (ps_mem s').

    Definition PubGrow (r : PRel VE VF) : Prop :=
      forall s s' pub P, r s s' -> ps_poss s = POk pub P -> exists pub' P', ps_poss s' = POk pub' P' /\ incl pub pub'.

    Lemma rws_memlog k : MemLog (Rws k).
    Proof. intros s s' [H _]. exact H. Qed.

    Lemma gws_memlog k : MemLog (Gws k).
    Proof. intros s s' [H _]. exact H. Qed.

    Lemma gwsfix_memlog k : MemLog (GwsFix k).
    Proof. intros s s' [[H _] _]. exact H. Qed.

    Lemma gwsres_memlog k : MemLog (GwsRes k).
    Proof. intros s s' [[[H _] _] _]. exact H. Qed.

    Lemma rws_pubgrow k : PubGrow (Rws k).
    Proof.
      intros s s' pub P (_ & pub0 & P0 & pub' & P' & Hp & Hp' & _ & _ & Hi & _) Hq.
      rewrite Hp in Hq. injection Hq as <- <-. exists pub', P'. split; [exact Hp' | exact Hi].
    Qed.

    Lemma gws_pubgrow k : PubGrow (Gws k).
    Proof.
      intros s s' pub P (_ & pub0 & P0 & pub' & P' & Hp & Hp' & _ & _ & Hi & _) Hq.
      rewrite Hp in Hq. injection Hq as <- <-. exists pub', P'. split; [exact Hp' | exact Hi].
    Qed.

    Lemma gwsfix_pubgrow k : PubGrow (GwsFix k).
    Proof. intros s s' pub P [H _]. exact (gws_pubgrow k s s' pub P H). Qed.

    Lemma gwsres_pubgrow k : PubGrow (GwsRes k).
    Proof. intros s s' pub P [H _]. exact (gwsfix_pubgrow k s s' pub P H). Qed.

    (** [KRd] is stable under every relation with a [MemLog] memory part,
        whatever the invariant. *)
    Lemma krd_stable (I' : Assn VE VF) (r : PRel VE VF) κ j p : MemLog r -> Stable I' r (KRd κ j p).
    Proof. intros Hr s s' Hk Hs _. exact (logval_steps (E := ES) δF _ _ _ (Hr s s' Hs) Hk). Qed.

    Lemma kval_stable (I' : Assn VE VF) (r : PRel VE VF) p : PubGrow r -> Stable I' r (KVal p).
    Proof.
      intros Hr s s' (pub & P & Hp & Hv) Hs _. destruct (Hr s s' pub P Hs Hp) as (pub' & P' & Hp' & Hi).
      exists pub', P'. split; [exact Hp' | exact (valok_mono p pub pub' Hi Hv)].
    Qed.

    Lemma kincl_stable (I' : Assn VE VF) (r : PRel VE VF) S : PubGrow r -> Stable I' r (KIncl S).
    Proof.
      intros Hr s s' (pub & P & Hp & Hv) Hs _. destruct (Hr s s' pub P Hs Hp) as (pub' & P' & Hp' & Hi).
      exists pub', P'. split; [exact Hp' | exact (incl_tran Hv Hi)].
    Qed.

    Lemma kpure_stable (I' : Assn VE VF) (r : PRel VE VF) (φ : Prop) : Stable I' r (fun _ => φ).
    Proof. intros s s' H _ _. exact H. Qed.

    Section Stab.
      Context (k : CallKey FS).

      Lemma klook_stable_r ls : Stable Ivs (Rws k) (KLook k ls).
      Proof.
        intros s s' (pub & P & Hp & Hl) (_ & pub1 & P1 & pub1' & P1' & Hp1 & Hp1' & Hlk & _) _.
        rewrite Hp in Hp1. injection Hp1 as <- <-. exists pub1', P1'. split; [exact Hp1' | exact (Hlk ls Hl)].
      Qed.

      (** Under another call's guarantee. *)
      Lemma klook_stable_g k' ls : k' <> k -> Stable Ivs (Gws k') (KLook k ls).
      Proof.
        intros Hne s s' (pub & P & Hp & Hl) (_ & pub1 & P1 & pub1' & P1' & Hp1 & Hp1' & Hlk & _) _.
        rewrite Hp in Hp1. injection Hp1 as <- <-. exists pub1', P1'.
        split; [exact Hp1' | exact (Hlk k ls (fun E => Hne (eq_sym E)) Hl)].
      Qed.

      (** Under the possibility-keeping guarantees of every call (the own
          reads and responses). *)
      Lemma klook_stable_fix k' ls : Stable Ivs (GwsFix k') (KLook k ls).
      Proof. intros s s' H [_ Hpp] _. unfold KLook in *. rewrite Hpp. exact H. Qed.

      Lemma klook_stable_res k' ls : Stable Ivs (GwsRes k') (KLook k ls).
      Proof. intros s s' H [Hf _] HI. exact (klook_stable_fix k' ls s s' H Hf HI). Qed.

      Lemma krd_stable_r κ j p : Stable Ivs (Rws k) (KRd κ j p).
      Proof. apply krd_stable. apply rws_memlog. Qed.

      Lemma krd_stable_g κ j p : Stable Ivs (Gws k) (KRd κ j p).
      Proof. apply krd_stable. apply gws_memlog. Qed.

      Lemma krd_stable_fix κ j p : Stable Ivs (GwsFix k) (KRd κ j p).
      Proof. apply krd_stable. apply gwsfix_memlog. Qed.

      Lemma krd_stable_res κ j p : Stable Ivs (GwsRes k) (KRd κ j p).
      Proof. apply krd_stable. apply gwsres_memlog. Qed.

      Lemma kval_stable_r p : Stable Ivs (Rws k) (KVal p).
      Proof. apply kval_stable. apply rws_pubgrow. Qed.

      Lemma kval_stable_g p : Stable Ivs (Gws k) (KVal p).
      Proof. apply kval_stable. apply gws_pubgrow. Qed.

      Lemma kval_stable_fix p : Stable Ivs (GwsFix k) (KVal p).
      Proof. apply kval_stable. apply gwsfix_pubgrow. Qed.

      Lemma kval_stable_res p : Stable Ivs (GwsRes k) (KVal p).
      Proof. apply kval_stable. apply gwsres_pubgrow. Qed.

      Lemma kincl_stable_r S : Stable Ivs (Rws k) (KIncl S).
      Proof. apply kincl_stable. apply rws_pubgrow. Qed.

      Lemma kincl_stable_g S : Stable Ivs (Gws k) (KIncl S).
      Proof. apply kincl_stable. apply gws_pubgrow. Qed.

      Lemma kincl_stable_fix S : Stable Ivs (GwsFix k) (KIncl S).
      Proof. apply kincl_stable. apply gwsfix_pubgrow. Qed.

      Lemma kincl_stable_res S : Stable Ivs (GwsRes k) (KIncl S).
      Proof. apply kincl_stable. apply gwsres_pubgrow. Qed.

      Lemma kowns_stable_r Q : Stable Ivs (Rws k) (KOwns k Q).
      Proof.
        intros s s' Hs (_ & pub1 & P1 & pub1' & P1' & _ & _ & _ & Hgh & _) _.
        unfold KOwns in *. rewrite <- (owns_frame k Q _ _ Hgh). exact Hs.
      Qed.

      Lemma knotowns_stable_r Q : Stable Ivs (Rws k) (KNotOwns k Q).
      Proof.
        intros s s' Hs (_ & pub1 & P1 & pub1' & P1' & _ & _ & _ & Hgh & _) _.
        unfold KNotOwns in *. rewrite <- (owns_frame k Q _ _ Hgh). exact Hs.
      Qed.

      Lemma kowns_stable_res k' Q : Stable Ivs (GwsRes k') (KOwns k Q).
      Proof. intros s s' Hs [_ Hg] _. unfold KOwns in *. rewrite Hg. exact Hs. Qed.

      Lemma knotowns_stable_res k' Q : Stable Ivs (GwsRes k') (KNotOwns k Q).
      Proof. intros s s' Hs [_ Hg] _. unfold KNotOwns in *. rewrite Hg. exact Hs. Qed.

      (** The escape of [QwsO]: [k] owns an entry. *)
      Lemma notnoown_stable_r : Stable Ivs (Rws k) (fun s => ~ NoOwn k (ps_ghost s)).
      Proof.
        intros s s' Hs (_ & pub1 & P1 & pub1' & P1' & _ & _ & _ & Hgh & _) _ Hno.
        apply Hs. intros e He Ho. apply (Hno e); [apply (Hgh e Ho); exact He | exact Ho].
      Qed.

      Lemma notnoown_stable_res k' : Stable Ivs (GwsRes k') (fun s => ~ NoOwn k (ps_ghost s)).
      Proof. intros s s' Hs [_ Hg] _. rewrite Hg. exact Hs. Qed.
    End Stab.

    (** The final summary at [Close]: the write's [KLook k ls_lini], the
        own value [v] in [S], and [S] published give [Qws]. *)
    Lemma qws_intro k v S s : KLook k (@ls_lini FS (ws v)) s -> In v S -> KIncl S s -> Qws k v S s.
    Proof.
      intros (pub & P & Hp & Hl) Hin (pub' & P' & Hp' & Hinc). rewrite Hp in Hp'. injection Hp' as <- <-.
      exists pub, P. split; [exact Hp |]. right. split; [exact Hl |]. split; [exact Hin | exact Hinc].
    Qed.

    (** [KIncl] of a scan whose read results are all consistent. *)
    Lemma kincl_scan (ps : list (nat * nat)) acc s :
      KIncl acc s -> Forall (fun p => KVal p s) ps -> KIncl (fold_left scan_step ps acc) s.
    Proof.
      intros (pub & P & Hp & Ha) Hf. exists pub, P. split; [exact Hp |].
      apply fold_scan_incl; [exact Ha |]. eapply Forall_impl; [| exact Hf].
      intros p (pub' & P' & Hp' & Hv). rewrite Hp in Hp'. injection Hp' as <- <-. exact Hv.
    Qed.

    Lemma kincl_nil s : Ivs s -> KIncl [] s.
    Proof. intros (_ & pub & P & Hp & _). exists pub, P. split; [exact Hp | intros x []]. Qed.

    (** ** Part 9. Event updates over [EIhlv] for the derivation

        Each lemma is an [EvUpdate] for one kind of own event of the call
        [(t, h)], with the guarantee its slot uses: [Gws] at the write,
        [GwsFix] at a read invocation, [GwsRes] at a response.  [Pc]/[Qc]
        carry facts of the derivation across the event. *)

    (** The write [fW (Pos.to_nat t) 1 v] (call 0): readiness and the
        abstract invocation. *)
    Theorem upd_write t h hu v (Pc Qc : Assn VE VF) :
      (forall σ σ' p p' (γ γ' : Ghost ES FS), Pc (σ, p, γ) ->
         Step VE (IEw t hu (fW (Pos.to_nat t) 1 v)) σ σ' -> Qc (σ', p', γ')) ->
      EvUpdate Ivs (Gws (t, h)) (t, h) (IEw t hu (fW (Pos.to_nat t) 1 v))
        (fun s => KLook (t, h) (@ls_inv FS (ws v)) s /\ Pc s)
        (fun s => KLook (t, h) (@ls_lini FS (ws v)) s /\ KVal (1, v) s /\ Qc s).
    Proof.
      intros HQ σ p γ γ' [(pub & P & Hp & Hl) Hc] HI Hge σ' Hst. cbn in Hp. subst p.
      destruct (ivs_write t h hu (Pos.to_nat t) v σ σ' pub P γ γ' HI Hl Hge Hst) as (P' & Hu & Hps & HI' & Hg).
      exists (POk (v :: pub) P'). split; [exact Hps |].
      split; [| split; [exact HI' | exact Hg]].
      split; [exists (v :: pub), P'; split; [reflexivity | exact (lin_update_target _ _ _ _ _ (lin_invoke_update_is_update _ _ _ _ _ Hu))] |].
      split; [exists (v :: pub), P'; split; [reflexivity | intros _; left; reflexivity] |].
      exact (HQ σ σ' _ _ γ γ' Hc Hst).
    Qed.

    (** A read invocation [fR j] of the call (any instance): the record is
        logged ([KRd]) and consistent ([KVal]). *)
    Theorem upd_read t h hu j (Pc Qc : Assn VE VF) :
      (forall σ σ' p (γ γ' : Ghost ES FS), Pc (σ, p, γ) -> ghost_emit (t, h) (IEw t hu (fR j)) γ γ' ->
         Step VE (IEw t hu (fR j)) σ σ' -> Qc (σ', p, γ')) ->
      EvUpdate Ivs (GwsFix (t, h)) (t, h) (IEw t hu (fR j)) Pc
        (fun s => Qc s /\ exists r, KRd (t, hu) j r s /\ KVal r s).
    Proof.
      intros HQ σ p γ γ' Hc HI Hge σ' Hst.
      destruct (ivs_read (t, h) t hu j σ σ' p γ γ' HI Hge Hst) as (HI' & Hg & _ & Hl & pub & P & Hp & Hv).
      exists p. split; [apply rt_refl |]. split; [| split; [exact HI' | exact Hg]].
      split; [exact (HQ σ σ' p γ γ' Hc Hge Hst) |].
      exists (Amem σ j). split; [exact Hl | exists pub, P; split; [exact Hp | exact Hv]].
    Qed.

    (** The read of the call's own instance, after its write: the record
        is [(1, v)] ([ivs_own_read_val]). *)
    Theorem upd_read_own t h hu v (Pc Qc : Assn VE VF) :
      (forall σ σ' p (γ γ' : Ghost ES FS), Pc (σ, p, γ) -> ghost_emit (t, h) (IEw t hu (fR (Pos.to_nat t))) γ γ' ->
         Step VE (IEw t hu (fR (Pos.to_nat t))) σ σ' -> Qc (σ', p, γ')) ->
      EvUpdate Ivs (GwsFix (t, h)) (t, h) (IEw t hu (fR (Pos.to_nat t)))
        (fun s => KLook (t, h) (@ls_lini FS (ws v)) s /\ Pc s)
        (fun s => KLook (t, h) (@ls_lini FS (ws v)) s /\ Qc s /\
                  KRd (t, hu) (Pos.to_nat t) (1, v) s /\ KVal (1, v) s).
    Proof.
      intros HQ σ p γ γ' [(pub & P & Hp & Hl) Hc] HI Hge σ' Hst. cbn in Hp. subst p.
      pose proof (ivs_own_read_val (t, h) _ v t hu σ pub P γ γ' HI Hl eq_refl eq_refl Hge) as HA.
      change (winst (t, h)) with (Pos.to_nat t) in HA.
      destruct (ivs_read (t, h) t hu (Pos.to_nat t) σ σ' (POk pub P) γ γ' HI Hge Hst) as (HI' & Hg & _ & Hlv & pub' & P' & Hp' & Hv).
      injection Hp' as <- <-. rewrite HA in Hlv, Hv.
      exists (POk pub P). split; [apply rt_refl |]. split; [| split; [exact HI' | exact Hg]].
      split; [exists pub, P; split; [reflexivity | exact Hl] |].
      split; [exact (HQ σ σ' _ γ γ' Hc Hge Hst) |].
      split; [exact Hlv | exists pub, P; split; [reflexivity | exact Hv]].
    Qed.

    (** Any response of the call: no abstract step, the possibility and
        the ghost are kept. *)
    Theorem upd_res k t hu o (r : far o) (Pc Qc : Assn VE VF) :
      (forall σ σ' p (γ : Ghost ES FS), Pc (σ, p, γ) -> Ivs (σ, p, γ) ->
         Step VE (Build_ThreadEvent t (@ResEv ES hu o r)) σ σ' -> Qc (σ', p, γ)) ->
      EvUpdate Ivs (GwsRes k) k (Build_ThreadEvent t (@ResEv ES hu o r)) Pc Qc.
    Proof.
      intros HQ σ p γ γ' Hc HI Hge σ' Hst. cbn in Hge. subst γ'.
      destruct (ivs_response k t hu o r σ σ' p γ HI Hst) as [HI' Hg].
      exists p. split; [apply rt_refl |]. split; [exact (HQ σ σ' p γ Hc HI Hst) |]. split; [exact HI' | exact Hg].
    Qed.

    (** A response that keeps an assertion about the possibility and the
        ghost (e.g. [KLook] after the write's response). *)
    Corollary upd_res_keep k t hu o (r : far o) (Pc : Assn VE VF) :
      (forall σ σ' p (γ : Ghost ES FS), Pc (σ, p, γ) -> Pc (σ', p, γ)) ->
      EvUpdate Ivs (GwsRes k) k (Build_ThreadEvent t (@ResEv ES hu o r)) Pc Pc.
    Proof. intros HP. apply upd_res. intros σ σ' p γ Hc _ _. exact (HP σ σ' p γ Hc). Qed.

    (** The response [p] of a read [κ = (t, hu)] of instance [j]: [p] is
        the logged record [r] of the invocation ([rd_res_val]), so any
        fact [Y r] becomes [Y p]. *)
    Theorem upd_rd_res t h hu j (p : nat * nat) (Y : nat * nat -> Assn VE VF) :
      (forall r σ σ' ps (γ : Ghost ES FS), Y r (σ, ps, γ) -> Step VE (REw t hu (fR j) p) σ σ' -> Y r (σ', ps, γ)) ->
      EvUpdate Ivs (GwsRes (t, h)) (t, h) (REw t hu (fR j) p)
        (fun s => exists r, KRd (t, hu) j r s /\ Y r s) (fun s => KRd (t, hu) j p s /\ Y p s).
    Proof.
      intros HY. apply upd_res. intros σ σ' ps γ (r & Hr & Hy) HI Hst.
      pose proof (rd_res_val σ σ' (t, hu) j r p (proj1 HI) Hr Hst) as E. subst r.
      split; [exact (logval_res_logged (E := ES) δF t hu (fR j) p σ σ' Hst) | exact (HY p σ σ' ps γ Hy Hst)].
    Qed.

    (** The instance used by the derivation: the value fact. *)
    Corollary upd_rd_res_val t h hu j (p : nat * nat) (φ : nat * nat -> Prop) :
      EvUpdate Ivs (GwsRes (t, h)) (t, h) (REw t hu (fR j) p)
        (fun s => exists r, KRd (t, hu) j r s /\ (KVal r s /\ φ r))
        (fun s => KRd (t, hu) j p s /\ (KVal p s /\ φ p)).
    Proof. apply (upd_rd_res t h hu j p (fun r s => KVal r s /\ φ r)). intros r σ σ' ps γ H _. exact H. Qed.

    (** ** Part 10. Entry points and the assembly *)

    Lemma rprovable_div {B : Type} k Pinit (K : B -> list (Slot VE VF) -> FutureStore ES -> Prop) Γ H :
      RProvable Ivs Rws Gws k Pinit K Γ H (@div ES B).
    Proof.
      apply (RProvable_coind Ivs Rws Gws k Pinit K (fun _ _ p => p = div)); [| reflexivity].
      intros Γ' H' p ->. rewrite div_unfold. cbn. exact div_unfold.
    Qed.

    (** A derivation of the body (for every overlay handle) gives
        [MethodProvable] with the footprint [Ows] and the postcondition
        [Qws ∧ X]; [mp_PI], [mp_ret] are [ivs_postinvoke], [qws_ret]. *)
    Theorem ws_method_provable t v (X : handle FS -> list nat -> Assn VE VF) :
      (forall h, RProvable Ivs Rws Gws (t, h) (PostInvoke Ivs (t, h) (ws v) (Ows t (ws v) h))
         (fun a Γ H => Close Ivs Rws Gws (t, h) (PostInvoke Ivs (t, h) (ws v) (Ows t (ws v) h))
                         (fun r s => Qws (t, h) v r s /\ X h r s) a Γ H /\ Ows t (ws v) h (own_invs Γ))
         [] empty_store (Mws slx si n (ws v) t)) ->
      MethodProvable Ivs Rws Gws (Mws slx si n) t (ws v) (fun h => Ows t (ws v) h)
        (fun h r s => Qws (t, h) v r s /\ X h r s).
    Proof.
      intros Ht. constructor.
      - intros h s Hs. exact (ivs_postinvoke t h v s Hs).
      - intros h r s [Hq _] HI Hno. exact (qws_ret t h v r s Hq HI Hno).
      - exact Ht.
    Qed.

    (** The participant's method through [run_method_provable] (hence
        [rp_run]): a machine invariant [Inv] over [wsnext n (Pos.to_nat t)
        v] whose steps satisfy [RunStepOK]. *)
    Theorem ws_run_provable t v (X : handle FS -> list nat -> Assn VE VF)
        (Inv : handle FS -> WsSt -> list (RCall ES) -> list (Slot VE VF) -> FutureStore ES -> Prop) :
      participant n t ->
      (forall h, Inv h WsWr [] [] empty_store) ->
      (forall h st cs Γ H, RunCtx (t, h) Γ H cs -> Inv h st cs Γ H ->
         RunStepOK Ivs Rws Gws (t, h) (PostInvoke Ivs (t, h) (ws v) (Ows t (ws v) h)) (Inv h)
           (fun a Γ' H' => Close Ivs Rws Gws (t, h) (PostInvoke Ivs (t, h) (ws v) (Ows t (ws v) h))
                             (fun r s => Qws (t, h) v r s /\ X h r s) a Γ' H' /\ Ows t (ws v) h (own_invs Γ'))
           cs Γ H (wsnext n (Pos.to_nat t) v st)) ->
      MethodProvable Ivs Rws Gws (Mws slx si n) t (ws v) (fun h => Ows t (ws v) h)
        (fun h r s => Qws (t, h) v r s /\ X h r s).
    Proof.
      intros Hp Hi0 Hstep.
      apply (run_method_provable Ivs Rws Gws (Mws slx si n) t (ws v) _ _ (wsnext n (Pos.to_nat t) v) WsWr Inv).
      - exact (Mws_part slx si n t v Hp).
      - intros h s Hs. exact (ivs_postinvoke t h v s Hs).
      - intros h r s [Hq _] HI Hno. exact (qws_ret t h v r s Hq HI Hno).
      - exact Hi0.
      - exact Hstep.
    Qed.

    (** A non-participant's call ([div]) is provable outright. *)
    Theorem ws_nonpart_provable t v (X : handle FS -> list nat -> Assn VE VF) :
      ~ participant n t ->
      MethodProvable Ivs Rws Gws (Mws slx si n) t (ws v) (fun h => Ows t (ws v) h)
        (fun h r s => Qws (t, h) v r s /\ X h r s).
    Proof.
      intros Hp. apply ws_method_provable. intros h. rewrite (Mws_nonpart slx si n t v Hp). apply rprovable_div.
    Qed.

    (** Derivations of every method give [RLHL2Hyps] ([h_sem] by
        [RelaxedHoareSound.method_sound] inside
        [RelaxedHoareGSim.rlhl2_of_provable]); no hypothesis on [si]. *)
    Theorem ws_rlhl2_of_provable :
      (forall t op, exists Ω Q, MethodProvable Ivs Rws Gws (Mws slx si n) t op Ω Q) ->
      RLHL2Hyps Ivs Rws Gws (Mws slx si n) ws_σ0 vws_init.
    Proof.
      intros Hprov.
      exact (RelaxedHoareGSim.rlhl2_of_provable Ivs Rws Gws (Mws slx si n) ws_σ0 vws_init Hprov
               gws_rws ws_invoke_rely ws_return_rely ivs_ok ivs_init).
    Qed.

    (** The premise of the assembly ([RelaxedHoareWSLRAProof.ws_methods]
        discharges it): a derivation
        of [ws v] on every participant thread, footprint [Ows],
        postcondition [Qws] strengthened by any [X]. *)
    Definition WSMethods : Prop :=
      forall t v, participant n t -> exists X : handle FS -> list nat -> Assn VE VF,
        MethodProvable Ivs Rws Gws (Mws slx si n) t (ws v) (fun h => Ows t (ws v) h)
          (fun h r s => Qws (t, h) v r s /\ X h r s).

    Theorem ws_provable_of_methods :
      WSMethods -> forall t op, exists Ω Q, MethodProvable Ivs Rws Gws (Mws slx si n) t op Ω Q.
    Proof.
      intros Hm t [v]. destruct (participant_dec n t) as [Hp | Hp].
      - destruct (Hm t v Hp) as (X & H). eexists _, _. exact H.
      - eexists _, _. exact (ws_nonpart_provable t v (fun _ _ _ => True) Hp).
    Qed.

    Theorem ws_rlhl2_of_methods : WSMethods -> RLHL2Hyps Ivs Rws Gws (Mws slx si n) ws_σ0 vws_init.
    Proof. intros Hm. exact (ws_rlhl2_of_provable (ws_provable_of_methods Hm)). Qed.

  End WS.

  (** ** Part 11. The targets *)

  (** The derivation-carrying target over [EIhlv δF] and [VF_WS], for
      every overlay relation [si] and every bound [n]. *)
  Definition ws_prov_target : Prop :=
    forall si n, exists I R G,
      (forall t op, exists Ω Q,
         MethodProvable (VE := EIhlv (E := F2 slx) δF) (VF := VF_WS si) I R G (Mws slx si n) t op Ω Q) /\
      RLHL2Hyps (VE := EIhlv (E := F2 slx) δF) (VF := VF_WS si) I R G (Mws slx si n) ((((A0, []), []), [])) vws_init.

  (** Copy-cat inclusion over the plain [EI δF] from [(A0, [])], into
      [VF_WS] from [[]], for every overlay trace (complete or not). *)
  Definition ws_complin_target : Prop :=
    forall si n, RelaxedHoareCompLin.RCompLin (Mws slx si n) (RelaxedHoareSpec.EI (F := F2 slx) δF) (A0, [])
                   (VF_WS si) vws_init.

  (** [RCompLin] from the target, through
      [RelaxedHoareCompLin.rlhl_complin] (any [VF]),
      [RelaxedHoareLog.complin_log_under] and
      [RelaxedHoareCompLinSpec.complin_hlift_under]. *)
  Theorem ws_complin_of_target : ws_prov_target -> ws_complin_target.
  Proof.
    intros H si n. destruct (H si n) as (I & R & G & _ & HH).
    apply (proj2 (complin_hlift_under (Mws slx si n) (RelaxedHoareSpec.EI (F := F2 slx) δF) (A0, []) (VF_WS si) vws_init)).
    apply (proj2 (complin_log_under (Mws slx si n) (EIhl (E := F2 slx) δF) ((A0, []), []) (VF_WS si) vws_init)).
    exact (RelaxedHoareCompLin.rlhl_complin I R G (Mws slx si n) _ vws_init HH).
  Qed.

  (** The assembly: from the participant derivations
      ([RelaxedHoareWSLRAProof.ws_methods]), the target. *)
  Theorem ws_v_of_methods : (forall si n, WSMethods si n) -> ws_prov_target.
  Proof.
    intros H si n. exists (Ivs si), (Rws si), (Gws si). split.
    - exact (ws_provable_of_methods si n (H si n)).
    - exact (ws_rlhl2_of_methods si n (H si n)).
  Qed.

  Corollary ws_complin_of_methods : (forall si n, WSMethods si n) -> ws_complin_target.
  Proof. intros H. exact (ws_complin_of_target (ws_v_of_methods H)). Qed.

End RelaxedHoareWSLRAInv.
