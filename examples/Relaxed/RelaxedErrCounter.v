(** * Error-aware instances with preconditions: renaming counters
      and a reordering check

    This file instantiates the error-aware RLHL of [RelaxedHoareErr]
    and the renaming modules of [RelaxedErrInstances] (Section
    [RenameErr]).  Part A is a module other than the copy-cat that
    misuses its underlay only on a call that misuses the overlay;
    its RLHL proof discharges the error clause by the [PossError] step
    of the erring call in the specification.  Part B is an error that a
    module reaches by a semi-independent reordering of two operations
    that do not commute; the criterion rejects that module and accepts
    the module that waits in between.  Part C is a module whose error
    the overlay specification licenses by linearizing a newer call
    before an older call of the same thread: the two overlay operations
    are semi-independent and do not commute, and after a step of the
    older call from the same possibility the newer call has no step to
    [PossError].

    ** Generic facts

    - [ren_body_produces]: the body [Future (ρ o) (fun f => Wait f (fun
      x => Ret (back o x)))] produces the invocation of [ρ o] and its
      response.
    - [licensed_eie_bad]: a trace licensed by [EIe δ bad] contains an
      invocation of an operation [o] by a thread [t] with [bad σ t o]
      for some state [σ].

    ** Part A: two counters with a decrement, by renaming

    - Underlay [EMd]: a memory of two locations [CX], [CY] with [DRd l],
      [DFaa l] and [DFsub l]; operations on different locations are
      semi-independent.  [δmd]: [DFsub l] returns the value of [l] and
      decrements it from a positive value.  [bad_md]: [DFsub l] at value
      [0] is an [Error].
    - Overlay [FD]: two counters with [CInc c], [CDec c] and [CGet c];
      operations on different counters are semi-independent.  [δcd]:
      [CDec c] returns the counter and decrements it from a positive
      value.  [bad_cd]: [CDec c] at [0] is an [Error].
    - [Mdec]: [CInc c ↦ DFaa c], [CDec c ↦ DFsub c], [CGet c ↦ DRd c],
      each called, waited for, and its response returned.  [dec_δ],
      [dec_si], [dec_inj], [dec_M] and [dec_bad] discharge the
      hypotheses [Hδ], [Hsi], [Hinj], [HM] and [Hbad] of [RenameErr]
      with the identity on states, without axioms.
    - [dec_rlhl2e]: [RLHL2HypsE Idec Rdec Gdec Mdec ((s00, []), [])
      (s00, [])] over [HL (EIe δmd bad_md)] into [EIe δcd bad_cd]; the
      hypotheses cover every number of threads and calls.
      [dec_complin_err]: [RCompLinErr Mdec (EIe δmd bad_md) (s00, [])
      (EIe δcd bad_cd) (s00, [])].  [dec_rel_lin]: every complete trace
      of [Mdec] that the counter specification does not license is
      relaxed-linearizable to [seq_legal δcd s00].
    - [dec_merr]: thread [t1] invokes [CInc CX], then [CDec CY] while
      the first call is pending; the [DFsub CY] of the newer call
      crosses the pending [DFaa CX] of the older call and is an [Error]
      at [y = 0] ([dc2_err]).  [dec_licensed]: the counter
      specification licenses this error trace.  [d_err_branch]: every
      [S] that is a [GSimRel] and a [GSimRelErr] relating the initial
      pair relates the erring configuration [dc2] to an ok possibility
      that reaches [PossError].  [dec_rlhl_err_branch]: [RSim Idec Rdec
      Gdec] of the RLHL proof relates [dc2] over [HL (EIe δmd bad_md)]
      to [PossOk v pool] with [(t1, 0)] at [ls_inv (CInc CX)] and
      [(t1, 1)] at [ls_inv (CDec CY)] in [pool], and the newer call
      takes [PossOk v pool] to [PossError] in one step
      ([poss_step_at VCd (t1, 1)], by
      [RelaxedErrInstances.ren_errobl_at]).
    - [Mswap]: [CInc c ↦ DFsub c], [CDec c ↦ DFaa c].  [mswap_merr]: one
      call [CInc CX] from [s00] is a module error.  [mswap_rejected]:
      [~ RCompLinErr Mswap (EIe δmd bad_md) (s00, []) (EIe δcd bad_cd)
      (s00, [])], by [licensed_eie_bad] ([CInc] is never an [Error] of
      the counter specification).  [mdec_mswap] collects the
      acceptance of [Mdec] and the rejection of [Mswap].

    ** Part B: an error reached by a semi-independent reordering

    - Underlay [E_ck]: [KInc] increments a counter, [KChk n] succeeds
      when the counter is at least [n]; [KInc] and [KChk n] are
      semi-independent in both orders.  [bad_ck]: [KChk n] below [n] is
      an [Error].  [ck_noncommute]: from [0], [KInc] then [KChk 1] runs,
      while [δck] has no transition for [KChk 1] from [0] and [KChk 1]
      is an [Error] there.
    - [Mnowait Go t]: invoke [KInc], invoke [KChk 1], then wait for
      both.  [mnowait_err_trace]: one call from counter [0] reaches a
      module error: the invocation of [KChk 1] crosses the pending
      invocation of [KInc] (they are semi-independent) and is an [Error]
      at [0].  [mnowait_rejected_any]: [~ RCompLinErr
      Mnowait (EIe δck bad_ck) (0, []) VF v0] for every error-free
      overlay presentation [VF] and every [v0]; [mnowait_rejected]: the
      instance [EI δG].
    - [Mwait Go t]: invoke [KInc], wait for its response, then invoke
      [KChk 1] and wait.  [mwait_tr]: every method trace of [Mwait Go t]
      is [WTr t]; the tag of the invocation of [KChk 1] names the handle
      of [KInc].  [mwait_rlhl2e]: [RLHL2HypsE Ick Rck Gck Mwait (0, [])
      (tt, [])], by [rlhl2hypsE_intro]; the assertion of a call records
      that the counter is at least [1] once the underlay [KInc] of the
      call has run, the relies and guarantees keep the counter
      monotone, and the hypotheses cover every number of threads and
      calls.  [mwait_complin_err]: [RCompLinErr Mwait (EIe δck bad_ck)
      (0, []) (EI δG) (tt, [])].  Since [EI δG] has no [Error], its
      content is that [Mwait] never misuses the counter:
      [mwait_no_merr], [Mwait] has no error trace.  [mwait_rel_lin]:
      every complete trace of [Mwait] is relaxed-linearizable to
      [seq_legal δG tt].  [mwait_mnowait]: against the same underlay
      and the same overlay specification, the criterion accepts [Mwait]
      and rejects [Mnowait].

    ** Part C: a check licensed through the relaxed order

    - Overlay [FTc]: [Tick] increments a counter, [CheckGE n] succeeds
      when the counter is at least [n]; [Tick] and [CheckGE n] are
      semi-independent in both orders.  [bad_tc]: [CheckGE n] below [n]
      is an [Error].
    - [Mtc]: [Tick ↦ KInc], [CheckGE n ↦ KChk n] over [E_ck], each
      called, waited for, and its response returned.  [tc_δ], [tc_si],
      [tc_inj], [tc_M] and [tc_bad] discharge the hypotheses of
      [RenameErr] with the identity on counters, without axioms.
    - [tc_rlhl2e]: [RLHL2HypsE Itc Rtc Gtc Mtc ((0, []), []) (0, [])]
      over [HL (EIe δck bad_ck)] into [EIe δtc bad_tc]; the hypotheses
      cover every number of threads and calls.  [tc_complin_err]:
      [RCompLinErr Mtc (EIe δck bad_ck) (0, []) (EIe δtc bad_tc) (0,
      [])].  [tc_rel_lin]: every complete trace of [Mtc] that the
      specification does not license is relaxed-linearizable to
      [seq_legal δtc 0] under the semi-independence of [Tick] and
      [CheckGE n].
    - [tc_merr]: thread [t1] invokes [Tick], then [CheckGE 1] while the
      first call is pending; the [KChk 1] of the newer call crosses the
      pending [KInc] of the older call and is an [Error] at counter [0]
      ([tc2_err]).  [tc_licensed]: the specification licenses this
      error trace.
    - [tc_tick_first]: from [PossOk (0, P) pool] with [(t, 0)] at
      [ls_inv Tick] and [(t, 1)] at [ls_inv (CheckGE 1)] in a
      well-formed [pool], every step of [(t, 0)] to an ok possibility
      [PossOk v' pool'] gives [fst v' = 1], and then [(t, 1)] has no
      step to [PossError].
    - [tc_rlhl_err_branch]: [RSim Itc Rtc Gtc] of the RLHL proof relates
      the erring configuration [tc2] over [HL (EIe δck bad_ck)] to
      [PossOk (0, P) pool] with a well-formed [pool] holding [(t1, 0)]
      at [ls_inv Tick] and [(t1, 1)] at [ls_inv (CheckGE 1)]; the newer
      call [(t1, 1)] takes [PossOk (0, P) pool] to [PossError] in one
      step, and after any step of the older call [(t1, 0)] to an ok
      possibility it has none.

    ** Assumptions

    [Print Assumptions]: [ren_body_produces], [licensed_eie_bad],
    [dec_rlhl2e], [dec_merr], [mswap_merr], [mswap_rejected],
    [ck_noncommute], [mnowait_err_trace], [mnowait_rejected_any],
    [mnowait_rejected], [mwait_tr], [mwait_rlhl2e], [tc_si],
    [tc_rlhl2e], [tc_merr], [tc_tick_first] and [tc_rlhl_err_branch]
    are closed under the global context.  [dec_complin_err],
    [dec_licensed], [dec_rlhl_err_branch], [mdec_mswap],
    [mwait_complin_err], [mwait_no_merr], [mwait_mnowait],
    [tc_complin_err] and [tc_licensed] use [Classical_Prop.classic].
    [dec_rel_lin], [mwait_rel_lin] and [tc_rel_lin] use
    [Classical_Prop.classic] and [Eqdep.Eq_rect_eq.eq_rect_eq].

    ** Correspondence

    The error clause of [RCompLinErr] follows CompLin's ([CompLin.v],
    Def. 4.1, [ImplTracesClosed]), as in [RelaxedHoareErrSpec].  The
    RLHL results of Parts A, B and C hold for every interleaving of
    every number of threads; the counters start at [s00 = (0, 0)] (Part
    A) and [0] (Parts B and C). *)

Require Import Stdlib.Lists.List.
Require Import Stdlib.PArith.PArith.
Require Import Stdlib.Relations.Relation_Operators.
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
Require Import models.simlin.RelaxedGSimSet.
Require Import models.simlin.RelaxedHoareBase.
Require Import models.simlin.RelaxedHoareDag.
Require Import models.simlin.RelaxedHoareSpec.
Require Import models.simlin.RelaxedHoareCompLin.
Require Import models.simlin.RelaxedHoareCompLinSpec.
Require Import models.simlin.RelaxedHoareGSim.
Require Import models.simlin.RelaxedHoareInherit.
Require Import models.simlin.RelaxedHoareErrSpec.
Require Import models.simlin.RelaxedGSimErr.
Require Import models.simlin.RelaxedHoareErr.
Require Import examples.Relaxed.RelaxedHoareChecks.
Require Import examples.Relaxed.RelaxedHoareCounterXY.
Require Import examples.Relaxed.RelaxedHoareLockErr.
Require Import examples.Relaxed.RelaxedErrInstances.

Import ListNotations.

Module RelaxedErrCounter.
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
  Import RelaxedHoareErr.
  Import RelaxedHoareCounterXY.
  Import RelaxedHoareLockErr.
  Import RelaxedErrInstances.

  (** ** Generic facts *)

  (** A renaming body [Future (ρ o) (fun f => Wait f (fun x => Ret (back
      o x)))] produces the invocation of [ρ o] with handle [hu] and its
      response [r]. *)
  Lemma ren_body_produces {E F : RelaxedSig.t} (ρ : Sig.op (RelaxedSig.effect F) -> Sig.op (RelaxedSig.effect E))
      (back : forall o : Sig.op (RelaxedSig.effect F), Sig.ar (ρ o) -> Sig.ar o) t o hu (r : Sig.ar (ρ o)) :
    program_produces_tagged t (@Future E (Sig.ar o) (ρ o) (fun f => Wait f (fun x => Ret (back o x))))
      [@cc_inv_ev E t hu (ρ o); @cc_res_ev E t hu (ρ o) r] (back o r).
  Proof.
    exists (Build_ProgramConfig (Ret (back o r)) [@Build_FutureEntry E hu (@Resolved E (ρ o) r)]). split.
    - eapply tagged_execution_emit.
      { apply (@tagged_future E (Sig.ar o) t (ρ o) (fun f => Wait f (fun x => Ret (back o x))) hu (@empty_store E)).
        intros []. }
      eapply tagged_execution_emit.
      { apply (@tagged_wait_pending E (Sig.ar o) t (ρ o) hu r (fun x => Ret (back o x))). apply resolve_here. }
      apply tagged_execution_refl.
    - constructor. constructor; [exact Logic.I | constructor].
  Qed.

  (** A licence by [EIe δ bad] needs an invocation of the licensed trace
      whose operation is an error of its thread at some state: the
      erring underlay invocation of the copy-cat belongs to a call
      invoked in the trace, with the same operation
      ([RelaxedHoareErrSpec.cc_pending]). *)
  Lemma licensed_eie_bad {F : RelaxedSig.t} {St : Type}
      (δ : St -> forall o : Sig.op (RelaxedSig.effect F), Sig.ar o -> St -> Prop)
      (bad : St * list (Op F) -> tid -> Sig.op (RelaxedSig.effect F) -> Prop) (v : St * list (Op F)) s :
    Licensed (EIe δ bad) v s ->
    exists σ t h o, In (Build_ThreadEvent t (@InvEv F h o)) s /\ bad σ t o.
  Proof.
    intros Hl. destruct (licensed_prefix (EIe δ bad) v s Hl) as (s1 & s2 & -> & evs & c & k & op & Hex & Hov & Herr).
    pose proof (cc_pending (EIe δ bad) v evs c Hex) as Hp. clear Hex.
    revert Hp. destruct Herr as [cand op' ret q pool queue queue' used Hsel Hact Herr]. intros Hp.
    pose proof (select_frontier_tagged_member _ _ _ Hsel) as Hin.
    destruct (Hp cand Hin) as (Ht & Hi).
    destruct (te_ev F (untag (ts_event cand))) as [h' o | h' o r] eqn:Hev.
    - unfold Error in Herr. cbn in Herr. unfold eie_error in Herr. rewrite Hev in Herr.
      destruct (Hi h' o eq_refl) as (Hin' & _).
      exists q, (fst (ts_owner cand)), (snd (ts_owner cand)), o. split.
      + apply in_or_app. left. rewrite <- Hov. exact Hin'.
      + rewrite <- Ht. exact Herr.
    - exfalso. unfold Error in Herr. cbn in Herr. unfold eie_error in Herr. rewrite Hev in Herr. exact Herr.
  Qed.

  (** ** Part A: Counter_xy with a decrement, by renaming *)

  (** *** Underlay: a two-location memory with read, fetch-and-add and
      fetch-and-subtract *)

  Inductive DMOp : Type :=
  | DRd (l : CLoc)
  | DFaa (l : CLoc)
  | DFsub (l : CLoc).

  Definition dm_ar (_ : DMOp) : Type := nat.

  Canonical Structure DMEff : Sig.t := {| Sig.op := DMOp; Sig.ar := dm_ar |}.

  Definition dmloc (o : DMOp) : CLoc := match o with DRd l | DFaa l | DFsub l => l end.

  (** Semi-independence by location, every pair. *)
  Definition EMd : RelaxedSig.t :=
    {|
      RelaxedSig.effect := DMEff;
      RelaxedSig.handle := nat;
      RelaxedSig.semi_independent := fun o1 o2 => dmloc o1 <> dmloc o2;
      RelaxedSig.mode := fun _ => Local;
    |}.

  Lemma EMd_wf : RelaxedSig.well_formed EMd.
  Proof. constructor; [intros o H; apply H; reflexivity | intros; exact Logic.I | intros; exact Logic.I]. Qed.

  (** The sequential cell: [DRd l] and [DFaa l] as in
      [RelaxedHoareCounterXY.δmem]; [DFsub l] returns the value of [l]
      and decrements it, from a positive value. *)
  Definition δmd : MSt -> forall o : Sig.op (RelaxedSig.effect EMd), Sig.ar o -> MSt -> Prop :=
    fun s o =>
      match o as o0 return Sig.ar o0 -> MSt -> Prop with
      | DRd l => fun r s' => r = get s l /\ s' = s
      | DFaa l => fun r s' => r = get s l /\ s' = put s l (S (get s l))
      | DFsub l => fun r s' => 0 < get s l /\ r = get s l /\ s' = put s l (pred (get s l))
      end.

  (** The precondition: [DFsub l] at value [0] is an [Error]. *)
  Definition bad_md (σ : MSt * list (Op EMd)) (t : tid) (o : Sig.op (RelaxedSig.effect EMd)) : Prop :=
    match o with DFsub l => get (fst σ) l = 0 | _ => False end.

  (** *** Overlay: two counters with a decrement *)

  Inductive DCOp : Type :=
  | CInc (c : CLoc)
  | CDec (c : CLoc)
  | CGet (c : CLoc).

  Definition dc_ar (_ : DCOp) : Type := nat.

  Canonical Structure DCEff : Sig.t := {| Sig.op := DCOp; Sig.ar := dc_ar |}.

  Definition dcloc (o : DCOp) : CLoc := match o with CInc c | CDec c | CGet c => c end.

  (** Semi-independence by counter, every pair. *)
  Definition FD : RelaxedSig.t :=
    {|
      RelaxedSig.effect := DCEff;
      RelaxedSig.handle := nat;
      RelaxedSig.semi_independent := fun o1 o2 => dcloc o1 <> dcloc o2;
      RelaxedSig.mode := fun _ => Local;
    |}.

  Lemma FD_wf : RelaxedSig.well_formed FD.
  Proof. constructor; [intros o H; apply H; reflexivity | intros; exact Logic.I | intros; exact Logic.I]. Qed.

  (** The sequential two-counter specification: [CInc c] returns the old
      value and increments, [CDec c] returns the old value and
      decrements a positive counter, [CGet c] returns the value. *)
  Definition δcd : MSt -> forall o : Sig.op (RelaxedSig.effect FD), Sig.ar o -> MSt -> Prop :=
    fun s o =>
      match o as o0 return Sig.ar o0 -> MSt -> Prop with
      | CInc c => fun r s' => r = get s c /\ s' = put s c (S (get s c))
      | CDec c => fun r s' => 0 < get s c /\ r = get s c /\ s' = put s c (pred (get s c))
      | CGet c => fun r s' => r = get s c /\ s' = s
      end.

  (** The client's precondition: [CDec c] at counter [0] is an
      [Error]. *)
  Definition bad_cd (σ : MSt * list (Op FD)) (t : tid) (o : Sig.op (RelaxedSig.effect FD)) : Prop :=
    match o with CDec c => get (fst σ) c = 0 | _ => False end.

  (** *** The module: [CInc c ↦ call (DFaa c)], [CDec c ↦ call (DFsub
      c)], [CGet c ↦ call (DRd c)] *)

  Definition ρd (o : DCOp) : DMOp := match o with CInc c => DFaa c | CDec c => DFsub c | CGet c => DRd c end.

  Lemma ρd_inj o o' : ρd o = ρd o' -> o = o'.
  Proof. destruct o, o'; cbn; intros H; try discriminate H; injection H as ->; reflexivity. Qed.

  Definition Mdec : RelaxedModuleImpl EMd FD :=
    fun o _ => @Future EMd (Sig.ar o) (ρd o) (fun f => Wait f (fun r => Ret r)).

  Definition backd (o : Sig.op (RelaxedSig.effect FD)) (r : Sig.ar (ρd o)) : Sig.ar o := r.

  Lemma dec_δ : forall s o r s', δmd s (ρd o) r s' -> δcd s o (backd o r) s'.
  Proof. intros s [c | c | c] r s' H; exact H. Qed.

  (** Inheritance of semi-independence; constructive, both relations are
      negations. *)
  Lemma dec_si : forall o1 o2 : Sig.op (RelaxedSig.effect FD),
      ~ ~ semi_independent EMd (ρd o1) (ρd o2) -> semi_independent FD o1 o2.
  Proof.
    intros o1 o2 Hnn Heq. apply Hnn. intros Hne. apply Hne. cbn in Heq |- *.
    destruct o1, o2; exact Heq.
  Qed.

  Lemma dec_inj : forall u o (r1 r2 : Sig.ar (ρd o)),
      @Build_Op EMd u (ρd o) r1 = @Build_Op EMd u (ρd o) r2 -> backd o r1 = backd o r2.
  Proof. intros u o r1 r2 H. exact (f_equal (fun x : Op EMd => (op_ret x : nat)) H). Qed.

  Lemma dec_M : forall o t, Mdec o t = @Future EMd (Sig.ar o) (ρd o) (fun f => Wait f (fun r => Ret (backd o r))).
  Proof. reflexivity. Qed.

  (** The module misuses the memory only when the client misuses the
      counter: an [Error] of [DFsub c] is an [Error] of [CDec c] at the
      same state. *)
  Lemma dec_bad : forall s P P' t o, bad_md (s, P) t (ρd o) -> bad_cd ((fun s : MSt => s) s, P') t o.
  Proof. intros s P P' t [c | c | c] H; exact H. Qed.

  Abbreviation VMd := (EIe δmd bad_md).
  Abbreviation VMdH := (RelaxedHoareCompLinSpec.HL (EIe δmd bad_md)).
  Abbreviation VCd := (EIe δcd bad_cd).

  Definition Idec : Assn VMdH VCd := IrenE δmd bad_md δcd bad_cd (fun s => s) ρd.
  Definition Rdec (k : CallKey FD) : PRel VMdH VCd := RrenE δmd bad_md δcd bad_cd k.
  Definition Gdec (k : CallKey FD) : PRel VMdH VCd := GrenE δmd bad_md δcd bad_cd k.

  (** *** RLHL with the error clause *)

  (** [RLHL2HypsE] for the module over [HL (EIe δmd bad_md)] into
      [EIe δcd bad_cd]; the error clause is discharged by
      [RelaxedErrInstances.ren_errobl] ([psa_inv_error] of the erring
      call). *)
  Theorem dec_rlhl2e : RLHL2HypsE Idec Rdec Gdec Mdec ((s00, []), []) (s00, []).
  Proof. exact (ren_rlhl2e δmd bad_md δcd bad_cd (fun s => s) ρd dec_si dec_bad backd dec_δ dec_inj Mdec dec_M s00). Qed.

  (** The module meets [RCompLinErr] from [EIe δmd bad_md] into
      [EIe δcd bad_cd]. *)
  Theorem dec_complin_err : RCompLinErr Mdec VMd (s00, []) VCd (s00, []).
  Proof. exact (ren_complin_err δmd bad_md δcd bad_cd (fun s => s) ρd dec_si dec_bad backd dec_δ dec_inj Mdec dec_M s00). Qed.

  (** Every complete overlay trace of the module that the counter
      specification does not license is relaxed-linearizable to
      [seq_legal δcd s00] under semi-independence by counter. *)
  Corollary dec_rel_lin s :
    MTraces VMd Mdec (s00, []) s -> PrefixView.complete s -> ~ Licensed VCd (s00, []) s ->
    rel_lin (@PrefixView.sel FD) s (semi_independent FD) (RelaxedHoareSpec.seq_legal δcd s00).
  Proof.
    exact (ren_rel_lin_err δmd bad_md δcd bad_cd (fun s => s) ρd dec_si dec_bad backd dec_δ dec_inj Mdec dec_M s00 s).
  Qed.

  (** *** An error of the module, reached by a semi-independent
      reordering

      Thread [t1] invokes [CInc CX] (call [(t1, 0)]), then [CDec CY]
      (call [(t1, 1)]) while the first call is pending.  The module's
      [DFsub CY] crosses the pending [DFaa CX] of the older call (they
      are semi-independent by location) and is an [Error] at [y = 0]. *)

  Lemma dec_produces t (o : DCOp) (hu r : nat) :
    program_produces_tagged t (Mdec o t) [@cc_inv_ev EMd t hu (ρd o); @cc_res_ev EMd t hu (ρd o) r] r.
  Proof. exact (ren_body_produces (E := EMd) (F := FD) ρd backd t o hu r). Qed.

  Section DecExec.
    Context (V : LTS EMd) (q0 : State V).
    Hypothesis Hq0 : Error V (Build_ThreadEvent t1 (@InvEv EMd 1 (DFsub CY))) q0.

    Definition dtr0 : list (TaggedEvent EMd) := [@cc_inv_ev EMd t1 0 (DFaa CX); @cc_res_ev EMd t1 0 (DFaa CX) 0].
    Definition dtr1 : list (TaggedEvent EMd) := [@cc_inv_ev EMd t1 1 (DFsub CY); @cc_res_ev EMd t1 1 (DFsub CY) 0].

    Definition dc1 : @TaggedModuleConfig EMd FD V :=
      @Build_TaggedModuleConfig EMd FD V q0 [@Build_CallEntry FD t1 0 (@ActiveCall FD (CInc CX) 0)]
        (@schedule_trace_tagged EMd FD (t1, 0) dtr0) (invocation_keys (map untag dtr0)).

    Definition dc2 : @TaggedModuleConfig EMd FD V :=
      @Build_TaggedModuleConfig EMd FD V q0
        [@Build_CallEntry FD t1 1 (@ActiveCall FD (CDec CY) 0); @Build_CallEntry FD t1 0 (@ActiveCall FD (CInc CX) 0)]
        (@schedule_trace_tagged EMd FD (t1, 0) dtr0 ++ @schedule_trace_tagged EMd FD (t1, 1) dtr1)
        (invocation_keys (map untag dtr0) ++ invocation_keys (map untag dtr1)).

    Lemma dstep1 :
      module_step_tagged V Mdec (OverlayEvent (Build_ThreadEvent t1 (@InvEv FD 0 (CInc CX))))
        (initial_tagged_module V q0) dc1.
    Proof.
      apply (tagged_invoke V Mdec t1 0 (CInc CX) q0 [] [] [] dtr0 0).
      - intros [].
      - exact (dec_produces t1 (CInc CX) 0 0).
      - split; cbn.
        + repeat constructor; cbn; intros Hin; repeat destruct Hin as [Hin | Hin]; try discriminate Hin; exact Hin.
        + intros key _ [].
    Qed.

    Lemma dstep2 :
      module_step_tagged V Mdec (OverlayEvent (Build_ThreadEvent t1 (@InvEv FD 1 (CDec CY)))) dc1 dc2.
    Proof.
      apply (tagged_invoke V Mdec t1 1 (CDec CY) q0 _ _ _ dtr1 0).
      - cbn. intros [H | []]. discriminate H.
      - exact (dec_produces t1 (CDec CY) 1 0).
      - split; cbn.
        + repeat constructor; cbn; intros Hin; repeat destruct Hin as [Hin | Hin]; try discriminate Hin; exact Hin.
        + intros key [<- | []] [H | []]. discriminate H.
    Qed.

    (** At [dc2] the [DFsub CY] of [(t1, 1)] is a frontier candidate: it
        crosses the invocation of [DFaa CX] (semi-independent) and the
        response of [(t1, 0)] (its tag is [resolved_in] of the empty
        future store). *)
    Lemma dc2_err : @module_error_tagged EMd FD V (t1, 1) (CDec CY) dc2.
    Proof.
      apply (tagged_error V (@Build_TaggedScheduledEvent EMd FD (t1, 1) (@cc_inv_ev EMd t1 1 (DFsub CY))) (CDec CY) 0 q0
               _ _ [@Build_TaggedScheduledEvent EMd FD (t1, 0) (@cc_inv_ev EMd t1 0 (DFaa CX));
                    @Build_TaggedScheduledEvent EMd FD (t1, 0) (@cc_res_ev EMd t1 0 (DFaa CX) 0);
                    @Build_TaggedScheduledEvent EMd FD (t1, 1) (@cc_res_ev EMd t1 1 (DFsub CY) 0)]).
      - cbn. apply tagged_select_next.
        { right. split; [reflexivity |]. cbn. intros H. apply H. discriminate. }
        apply tagged_select_next.
        { right. split; [reflexivity |]. cbn. intros (o & r & Hr). exact Hr. }
        apply tagged_select_here.
      - left. reflexivity.
      - exact Hq0.
    Qed.

    Lemma dexec :
      module_execution_tagged V Mdec (initial_tagged_module V q0)
        [OverlayEvent (Build_ThreadEvent t1 (@InvEv FD 0 (CInc CX)));
         OverlayEvent (Build_ThreadEvent t1 (@InvEv FD 1 (CDec CY)))] dc2.
    Proof.
      eapply tagged_module_execution_cons; [exact dstep1 |].
      eapply tagged_module_execution_cons; [exact dstep2 | apply tagged_module_execution_refl].
    Qed.

    (** A relation [S] that is a global simulation and an error-aware
        global simulation relating the initial pair relates [dc2]
        through the error disjunct. *)
    Lemma d_err_branch (VF : LTS FD) (v0 : State VF) (S : @TaggedModuleConfig EMd FD V -> Poss VF -> Prop) :
      GSimRel V VF Mdec S -> GSimRelErr V VF Mdec S -> S (initial_tagged_module V q0) (PossOk v0 []) ->
      exists p2, S dc2 p2 /\ ~ NoModErr V dc2 /\ is_ok p2 /\ poss_steps VF p2 PossError.
    Proof.
      intros HG HE H0.
      destruct (HG _ _ H0) as (_ & Hinv0 & _ & _). destruct (Hinv0 _ _ _ _ dstep1) as (p1 & _ & H1).
      destruct (HG _ _ H1) as (_ & Hinv1 & _ & _). destruct (Hinv1 _ _ _ _ dstep2) as (p2 & _ & H2).
      assert (Hn : ~ NoModErr V dc2) by (intros Hne; exact (Hne _ _ dc2_err)).
      exists p2. split; [exact H2 |]. split; [exact Hn |].
      destruct (HE _ _ H2) as [[Hok Herr] | [Hne _]]; [exact (conj Hok Herr) | contradiction].
    Qed.
  End DecExec.

  Lemma dec_err0 : Error VMd (Build_ThreadEvent t1 (@InvEv EMd 1 (DFsub CY))) (s00, []).
  Proof. reflexivity. Qed.

  Lemma dec_err0h : Error VMdH (Build_ThreadEvent t1 (@InvEv EMd 1 (DFsub CY))) ((s00, []), []).
  Proof. reflexivity. Qed.

  (** The module has the error trace of the two invocations: the client
      decrements [y = 0]. *)
  Theorem dec_merr :
    MErr VMd Mdec (s00, [])
      [Build_ThreadEvent t1 (@InvEv FD 0 (CInc CX)); Build_ThreadEvent t1 (@InvEv FD 1 (CDec CY))].
  Proof.
    exists [OverlayEvent (Build_ThreadEvent t1 (@InvEv FD 0 (CInc CX)));
            OverlayEvent (Build_ThreadEvent t1 (@InvEv FD 1 (CDec CY)))], (dc2 VMd (s00, [])), (t1, 1), (CDec CY).
    split; [exact (dexec VMd (s00, [])) |].
    split; [reflexivity | exact (dc2_err VMd (s00, []) dec_err0)].
  Qed.

  (** The counter specification licenses it. *)
  Corollary dec_licensed :
    Licensed VCd (s00, [])
      [Build_ThreadEvent t1 (@InvEv FD 0 (CInc CX)); Build_ThreadEvent t1 (@InvEv FD 1 (CDec CY))].
  Proof.
    exact (proj2 (proj1 (rcomplin_err_iff Mdec VMd (s00, []) VCd (s00, [])) dec_complin_err) _ dec_merr).
  Qed.

  (** The relation [RSim] of the RLHL proof relates the reordered error
      configuration over [HL (EIe δmd bad_md)] to a possibility
      [PossOk v pool] whose pool holds both calls of [t1] at [ls_inv]:
      the older call [(t1, 0)] with [CInc CX] and the newer call
      [(t1, 1)] with [CDec CY].  The configuration has a module error,
      and the newer call [(t1, 1)] takes [PossOk v pool] to [PossError]
      in one step. *)
  Theorem dec_rlhl_err_branch :
    exists v pool,
      RelaxedHoareGSim.RSim Idec Rdec Gdec (dc2 VMdH ((s00, []), [])) (@PossOk FD VCd v pool) /\
      @lin_lookup FD (t1, 0) (ls_inv (F := FD) (CInc CX)) pool /\
      @lin_lookup FD (t1, 1) (ls_inv (F := FD) (CDec CY)) pool /\
      ~ NoModErr VMdH (dc2 VMdH ((s00, []), [])) /\ poss_step_at VCd (t1, 1) (@PossOk FD VCd v pool) PossError.
  Proof.
    destruct (ren_rsim_gsimerr δmd bad_md δcd bad_cd (fun s => s) ρd dec_si dec_bad backd dec_δ dec_inj Mdec dec_M s00)
      as (HE & H0).
    pose proof (proj1 (RelaxedHoareGSim.rlhl_rsim _ _ _ _ _ _
                         (ren_rlhl2_hl δmd bad_md δcd bad_cd (fun s => s) ρd dec_si backd dec_δ dec_inj Mdec dec_M s00)))
      as HG.
    destruct (d_err_branch VMdH ((s00, []), []) dec_err0h VCd _ _ HG HE H0) as (p2 & H2 & Hn & Hok & _).
    destruct Hok as (v & pool & ->). exists v, pool.
    pose proof (RelaxedHoareGSim.rs_inv _ _ _ _ _ H2) as HI.
    pose proof HI as HI'.
    destruct HI as (st & P & pool' & Hp & _ & _ & HJ & _).
    cbn in Hp. injection Hp as _ <-.
    pose proof (HJ t1) as HJ1.
    assert (Hg : RelaxedHoareInherit.gkops (fun _ => true) t1
                   (ps_ghost (sbwd δmd bad_md δcd bad_cd
                      (RelaxedHoareGSim.proj (dc2 VMdH ((s00, []), [])) (@PossOk FD VCd v pool)))) =
                 [((t1, 0), DFaa CX); ((t1, 1), DFsub CY)]) by reflexivity.
    rewrite Hg in HJ1.
    assert (Hlk : forall (k : CallKey FD) (o : Sig.op (RelaxedSig.effect FD)),
               In (k, ρd o) (RelaxedHoareInherit.inv_kops (E := EMd) (F := FD) ρd t1 pool) ->
               lin_lookup k (ls_inv o) pool).
    { intros k o Hin.
      destruct (inv_kops_inv (E := EMd) (F := FD) ρd t1 pool _ Hin) as ([et eh es] & o' & Hin' & Hs & Hk & Ho).
      cbn in Hs, Hk, Ho. apply ρd_inj in Ho. subst es o'. rewrite <- Hk. exact Hin'. }
    split; [exact H2 |]. split; [apply Hlk; rewrite HJ1; left; reflexivity |].
    split; [apply Hlk; rewrite HJ1; right; left; reflexivity |].
    split; [exact Hn |].
    refine (ren_errobl_at δmd bad_md δcd bad_cd (fun s => s) ρd dec_si dec_bad _ _ _
              [@Build_ScheduledEvent EMd FD (t1, 0) (Build_ThreadEvent t1 (@InvEv EMd 0 (DFaa CX)))]
              (@Build_ScheduledEvent EMd FD (t1, 1) (Build_ThreadEvent t1 (@InvEv EMd 1 (DFsub CY)))) []
              HI' eq_refl _ dec_err0h).
    constructor; [| constructor]. intros [_ Hb]. apply Hb. cbn. discriminate.
  Qed.

  (** *** A renaming that misuses the memory on a legal call is
      rejected *)

  (** [CInc c ↦ call (DFsub c)], [CDec c ↦ call (DFaa c)]: increment and
      decrement exchanged. *)
  Definition ρs (o : DCOp) : DMOp := match o with CInc c => DFsub c | CDec c => DFaa c | CGet c => DRd c end.

  Definition Mswap : RelaxedModuleImpl EMd FD :=
    fun o _ => @Future EMd (Sig.ar o) (ρs o) (fun f => Wait f (fun r => Ret r)).

  Definition backs (o : Sig.op (RelaxedSig.effect FD)) (r : Sig.ar (ρs o)) : Sig.ar o := r.

  Definition str0 : list (TaggedEvent EMd) := [@cc_inv_ev EMd t1 0 (DFsub CX); @cc_res_ev EMd t1 0 (DFsub CX) 0].

  (** One call [CInc CX] from [(0, 0)]: the module's [DFsub CX] is an
      [Error] of the memory. *)
  Theorem mswap_merr : MErr VMd Mswap (s00, []) [Build_ThreadEvent t1 (@InvEv FD 0 (CInc CX))].
  Proof.
    exists [OverlayEvent (Build_ThreadEvent t1 (@InvEv FD 0 (CInc CX)))],
           (@Build_TaggedModuleConfig EMd FD VMd (s00, []) [@Build_CallEntry FD t1 0 (@ActiveCall FD (CInc CX) 0)]
              (@schedule_trace_tagged EMd FD (t1, 0) str0) (invocation_keys (map untag str0))),
           (t1, 0), (CInc CX).
    split; [| split; [reflexivity |]].
    - eapply tagged_module_execution_cons; [| apply tagged_module_execution_refl].
      apply (tagged_invoke VMd Mswap t1 0 (CInc CX) (s00, []) [] [] [] str0 0).
      + intros [].
      + exact (ren_body_produces (E := EMd) (F := FD) ρs backs t1 (CInc CX) 0 0).
      + split; cbn.
        * repeat constructor; cbn; intros Hin; repeat destruct Hin as [Hin | Hin]; try discriminate Hin; exact Hin.
        * intros key _ [].
    - exact (tagged_error VMd (@Build_TaggedScheduledEvent EMd FD (t1, 0) (@cc_inv_ev EMd t1 0 (DFsub CX))) (CInc CX) 0
               (s00, []) [@Build_CallEntry FD t1 0 (@ActiveCall FD (CInc CX) 0)]
               (@schedule_trace_tagged EMd FD (t1, 0) str0)
               [@Build_TaggedScheduledEvent EMd FD (t1, 0) (@cc_res_ev EMd t1 0 (DFsub CX) 0)]
               (invocation_keys (map untag str0)) (tagged_select_here _ _) (or_introl eq_refl) eq_refl).
  Qed.

  (** [CInc] is never an [Error] of the counter specification, so the
      error trace is not licensed and [RCompLinErr] rejects [Mswap]. *)
  Theorem mswap_rejected : ~ RCompLinErr Mswap VMd (s00, []) VCd (s00, []).
  Proof.
    intros HC.
    destruct (licensed_eie_bad δcd bad_cd (s00, []) _
                (proj2 (proj1 (rcomplin_err_iff Mswap VMd (s00, []) VCd (s00, [])) HC) _ mswap_merr))
      as (σ & t & h & o & [Heq | []] & Hb).
    injection Heq as _ _ <-. exact Hb.
  Qed.

  (** Against the same memory and the same counter specification, the
      criterion accepts [Mdec] and rejects [Mswap]. *)
  Corollary mdec_mswap :
    RCompLinErr Mdec VMd (s00, []) VCd (s00, []) /\ ~ RCompLinErr Mswap VMd (s00, []) VCd (s00, []).
  Proof. split; [exact dec_complin_err | exact mswap_rejected]. Qed.

  (** ** Part B: an error reached by a semi-independent reordering *)

  (** *** The counter with a check *)

  Inductive KOp : Type := KInc | KChk (n : nat).

  Definition KSig : Sig.t := {| Sig.op := KOp; Sig.ar := fun _ => unit |}.

  (** [KInc] and [KChk n] are semi-independent, in both orders. *)
  Definition k_si (o1 o2 : KOp) : Prop :=
    match o1, o2 with
    | KInc, KChk _ | KChk _, KInc => True
    | _, _ => False
    end.

  Definition E_ck : RelaxedSig.t :=
    {| effect := KSig; handle := nat; semi_independent := k_si; mode := fun _ => Local |}.

  Lemma E_ck_wf : RelaxedSig.well_formed E_ck.
  Proof. constructor; [intros [| n] H; exact H | intros; exact Logic.I | intros; exact Logic.I]. Qed.

  (** [KInc] increments the counter; [KChk n] succeeds when the counter
      is at least [n]. *)
  Definition δck (s : nat) (o : Sig.op (RelaxedSig.effect E_ck)) (_ : Sig.ar o) (s' : nat) : Prop :=
    match o with
    | KInc => s' = S s
    | KChk n => n <= s /\ s' = s
    end.

  (** The precondition: [KChk n] below [n] is an [Error]. *)
  Definition bad_ck (σ : nat * list (Op E_ck)) (t : tid) (o : Sig.op (RelaxedSig.effect E_ck)) : Prop :=
    match o with KInc => False | KChk n => fst σ < n end.

  (** [KInc] and [KChk 1] do not commute: from [0], [KInc] then [KChk 1]
      runs, while [δck] has no transition for [KChk 1] from [0] and
      [KChk 1] is an [Error] there. *)
  Lemma ck_noncommute t P :
    δck 0 KInc tt 1 /\ δck 1 (KChk 1) tt 1 /\ (forall s', ~ δck 0 (KChk 1) tt s') /\ bad_ck (0, P) t (KChk 1).
  Proof. cbn. split; [reflexivity |]. split; [split; [apply le_n | reflexivity] |]. split; [intros s' [H _]; lia | lia]. Qed.

  Abbreviation VC := (EIe δck bad_ck).

  (** [Mwait]: increment, wait for the response, then check [1]. *)
  Definition Mwait : RelaxedModuleImpl E_ck G1 :=
    fun op t =>
      match op return Prog E_ck (@Sig.ar GSig op) with
      | Go =>
          Future (E := E_ck) KInc (fun f => Wait f (fun _ =>
          Future (E := E_ck) (KChk 1) (fun g => Wait g (fun _ => Ret tt))))
      end.

  (** [Mnowait]: increment and check [1] without waiting in between. *)
  Definition Mnowait : RelaxedModuleImpl E_ck G1 :=
    fun op t =>
      match op return Prog E_ck (@Sig.ar GSig op) with
      | Go =>
          Future (E := E_ck) KInc (fun f => Future (E := E_ck) (KChk 1) (fun g =>
          Wait f (fun _ => Wait g (fun _ => Ret tt))))
      end.

  (** *** [Mnowait] is rejected *)

  (** The method trace of [Mnowait Go t] whose [KChk 1] is invoked
      before the response of [KInc]; the tag of that invocation is
      [resolved_in] of the future store in which [KInc] is pending. *)
  Definition nw_tr (t : tid) : list (TaggedEvent E_ck) :=
    [Build_TaggedEvent (Build_ThreadEvent t (@InvEv E_ck 0 KInc)) (resolved_in (@empty_store E_ck));
     Build_TaggedEvent (Build_ThreadEvent t (@InvEv E_ck 1 (KChk 1)))
       (resolved_in [@Build_FutureEntry E_ck 0 (@Pending E_ck KInc)]);
     Build_TaggedEvent (Build_ThreadEvent t (@ResEv E_ck 0 KInc tt)) no_deps;
     Build_TaggedEvent (Build_ThreadEvent t (@ResEv E_ck 1 (KChk 1) tt)) no_deps].

  Lemma mnowait_produces t : program_produces_tagged t (Mnowait Go t) (nw_tr t) tt.
  Proof.
    eexists. split.
    - unfold nw_tr, initial_program.
      eapply tagged_execution_emit; [apply (tagged_future (E := E_ck) t KInc _ 0); intros [] |].
      eapply tagged_execution_emit;
        [apply (tagged_future (E := E_ck) t (KChk 1) _ 1); cbn; intros [H | []]; discriminate H |].
      eapply tagged_execution_emit;
        [apply (tagged_wait_pending (E := E_ck) t KInc 0 tt); apply resolve_next; [discriminate | apply resolve_here] |].
      eapply tagged_execution_emit; [apply (tagged_wait_pending (E := E_ck) t (KChk 1) 1 tt); apply resolve_here |].
      apply tagged_execution_refl.
    - constructor. repeat constructor.
  Qed.

  Definition nq (m : TaggedEvent E_ck) : TaggedScheduledEvent E_ck G1 := @Build_TaggedScheduledEvent E_ck G1 (t1, 0) m.

  (** One overlay call of [Mnowait] from counter [0] errs: the [KChk 1]
      invocation crosses the pending [KInc] invocation of the same call
      (they are semi-independent) and is an [Error] at [0]. *)
  Theorem mnowait_err_trace :
    MTracesE VC Mnowait (0, []) [TEv (Build_ThreadEvent t1 (@InvEv G1 0 Go)); @TErr G1 (t1, 0) Go].
  Proof.
    exists [OverlayEvent (Build_ThreadEvent t1 (@InvEv G1 0 Go))],
           (@Build_TaggedModuleConfig E_ck G1 VC (0, []) [@Build_CallEntry G1 t1 0 (@ActiveCall G1 Go tt)]
              (@schedule_trace_tagged E_ck G1 (t1, 0) (nw_tr t1)) (invocation_keys (map untag (nw_tr t1)))).
    split.
    - eapply tagged_module_execution_cons; [| apply tagged_module_execution_refl].
      apply (tagged_invoke VC Mnowait t1 0 Go (0, []) [] [] [] (nw_tr t1) tt).
      + intros [].
      + exact (mnowait_produces t1).
      + split; cbn.
        * repeat constructor; cbn; intros Hin; repeat destruct Hin as [Hin | Hin]; try discriminate Hin; exact Hin.
        * intros key _ [].
    - right. exists (t1, 0), Go. split; [| reflexivity].
      apply (tagged_error VC (nq (Build_TaggedEvent (Build_ThreadEvent t1 (@InvEv E_ck 1 (KChk 1)))
                                    (resolved_in [@Build_FutureEntry E_ck 0 (@Pending E_ck KInc)])))
               Go tt (0, []) [@Build_CallEntry G1 t1 0 (@ActiveCall G1 Go tt)] _
               [nq (Build_TaggedEvent (Build_ThreadEvent t1 (@InvEv E_ck 0 KInc)) (resolved_in (@empty_store E_ck)));
                nq (Build_TaggedEvent (Build_ThreadEvent t1 (@ResEv E_ck 0 KInc tt)) no_deps);
                nq (Build_TaggedEvent (Build_ThreadEvent t1 (@ResEv E_ck 1 (KChk 1) tt)) no_deps)] _).
      + cbn. apply tagged_select_next; [| apply tagged_select_here].
        right. split; [reflexivity |]. cbn. intros H. apply H. exact Logic.I.
      + left. reflexivity.
      + cbn. lia.
  Qed.

  (** Every error-free overlay presentation rejects [Mnowait]. *)
  Theorem mnowait_rejected_any (VF : LTS G1) (v0 : State VF) :
    (forall ev q, ~ Error VF ev q) -> ~ RCompLinErr Mnowait VC (0, []) VF v0.
  Proof. intros Hne HC. exact (noerr_rejects_err_trace VF v0 _ _ _ Hne (HC _ mnowait_err_trace)). Qed.

  Theorem mnowait_rejected : ~ RCompLinErr Mnowait VC (0, []) VG (tt, []).
  Proof. apply mnowait_rejected_any. intros ev q H. exact H. Qed.

  (** *** The method traces of [Mwait] *)

  Definition w_ii (t : tid) (h : nat) (d : RelaxedSig.handle E_ck -> Prop) : TaggedEvent E_ck :=
    Build_TaggedEvent (Build_ThreadEvent t (@InvEv E_ck h KInc)) d.
  Definition w_ri (t : tid) (h : nat) (r : unit) (d : RelaxedSig.handle E_ck -> Prop) : TaggedEvent E_ck :=
    Build_TaggedEvent (Build_ThreadEvent t (@ResEv E_ck h KInc r)) d.
  Definition w_ic (t : tid) (h : nat) (d : RelaxedSig.handle E_ck -> Prop) : TaggedEvent E_ck :=
    Build_TaggedEvent (Build_ThreadEvent t (@InvEv E_ck h (KChk 1))) d.

  Definition RespOnlyK (l : list (TaggedEvent E_ck)) : Prop :=
    Forall (fun m => RelaxedHoareDag.is_response (untag m)) l.

  (** The method traces of [Mwait Go t]: the invocation of [KInc], its
      response, the invocation of [KChk 1] whose tag names the handle of
      [KInc], then responses. *)
  Definition WTr (t : tid) (l : list (TaggedEvent E_ck)) : Prop :=
    exists h0 d0 r d1 h1 d rest,
      l = w_ii t h0 d0 :: w_ri t h0 r d1 :: w_ic t h1 d :: rest /\ d h0 /\ RespOnlyK rest.

  Definition wP2 (p : Prog E_ck unit) : Prop :=
    match p with
    | Future o k => o = KChk 1 /\ forall h, RelaxedHoareChecks.NoFut (k (MkFutureRef o h))
    | _ => False
    end.

  Definition wP1 (h0 : nat) (p : Prog E_ck unit) : Prop :=
    match p with
    | @Wait _ _ A f k => future_handle f = h0 /\ future_op f = KInc /\ forall x, wP2 (k x)
    | _ => False
    end.

  Definition wP0 (p : Prog E_ck unit) : Prop :=
    match p with
    | Future o k => o = KInc /\ forall h, wP1 h (k (MkFutureRef o h))
    | _ => False
    end.

  Lemma w2_trace t h0 (r : unit) c tr c' :
    program_execution_tagged t c tr c' ->
    pc_futures c = [Build_FutureEntry h0 (@Resolved E_ck KInc r)] -> wP2 (pc_prog c) ->
    RelaxedHoareChecks.is_ret (pc_prog c') ->
    exists h1 d rest, tr = w_ic t h1 d :: rest /\ d h0 /\ RespOnlyK rest.
  Proof.
    induction 1 as [c | c1 c2 c3 tr Hstep Hexec IH | c1 c2 c3 m tr Hstep Hexec IH]; intros Hs Hv Hr.
    - exfalso. destruct c as [p H]. cbn in Hv, Hr. destruct p; cbn in Hv, Hr; tauto.
    - exfalso. remember (@TSilent E_ck) as a eqn:Ha.
      destruct Hstep as [op k h H Hfresh | op deps k h H Hfresh | op h ret k H Hres
                        | op h ret k H H' Hres | op h ret p H H' Hres | p H];
        cbn in Hv; try discriminate Ha; destruct Hv.
    - remember (TEmit m) as a eqn:Ha.
      destruct Hstep as [op k h H Hfresh | op deps k h H Hfresh | op h ret k H Hres
                        | op h ret k H H' Hres | op h ret p H H' Hres | p H];
        cbn in Hs, Hv; try discriminate Ha; try (destruct Hv; fail).
      + destruct Hv as [-> Hn]. injection Ha as <-. subst H.
        exists h, (resolved_in [Build_FutureEntry h0 (@Resolved E_ck KInc r)]), tr.
        split; [reflexivity |]. split.
        * exists KInc, r. left. reflexivity.
        * exact (RelaxedHoareChecks.nofut_exec t _ _ _ Hexec (Hn h)).
      + exfalso. subst H. destruct (resolve_pending _ _ _ _ _ Hres) as [He | []]. discriminate He.
  Qed.

  Lemma w1r_trace t h0 (r : unit) c tr c' :
    program_execution_tagged t c tr c' ->
    pc_futures c = [Build_FutureEntry h0 (@Resolved E_ck KInc r)] -> wP1 h0 (pc_prog c) ->
    RelaxedHoareChecks.is_ret (pc_prog c') ->
    exists h1 d rest, tr = w_ic t h1 d :: rest /\ d h0 /\ RespOnlyK rest.
  Proof.
    induction 1 as [c | c1 c2 c3 tr Hstep Hexec IH | c1 c2 c3 m tr Hstep Hexec IH]; intros Hs Hv Hr.
    - exfalso. destruct c as [p H]. cbn in Hv, Hr. destruct p; cbn in Hv, Hr; tauto.
    - remember (@TSilent E_ck) as a eqn:Ha.
      destruct Hstep as [op k h H Hfresh | op deps k h H Hfresh | op h ret k H Hres
                        | op h ret k H H' Hres | op h ret p H H' Hres | p H];
        cbn in Hs, Hv; try discriminate Ha; try (destruct Hv; fail).
      destruct Hv as (-> & Hop & Hk). subst H.
      exact (w2_trace t h0 r _ _ _ Hexec eq_refl (Hk ret) Hr).
    - remember (TEmit m) as a eqn:Ha.
      destruct Hstep as [op k h H Hfresh | op deps k h H Hfresh | op h ret k H Hres
                        | op h ret k H H' Hres | op h ret p H H' Hres | p H];
        cbn in Hs, Hv; try discriminate Ha; try (destruct Hv; fail).
      all: exfalso; subst H; destruct (resolve_pending _ _ _ _ _ Hres) as [He | []]; discriminate He.
  Qed.

  Lemma w1_trace t h0 c tr c' :
    program_execution_tagged t c tr c' ->
    pc_futures c = [Build_FutureEntry h0 (@Pending E_ck KInc)] -> wP1 h0 (pc_prog c) ->
    RelaxedHoareChecks.is_ret (pc_prog c') ->
    exists r d1 h1 d rest, tr = w_ri t h0 r d1 :: w_ic t h1 d :: rest /\ d h0 /\ RespOnlyK rest.
  Proof.
    induction 1 as [c | c1 c2 c3 tr Hstep Hexec IH | c1 c2 c3 m tr Hstep Hexec IH]; intros Hs Hv Hr.
    - exfalso. destruct c as [p H]. cbn in Hv, Hr. destruct p; cbn in Hv, Hr; tauto.
    - exfalso. remember (@TSilent E_ck) as a eqn:Ha.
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
        destruct (w2_trace t h0 ret _ _ _ Hexec eq_refl (Hk ret) Hr) as (h1 & d & rest & -> & Hd & Hrest).
        exists ret, no_deps, h1, d, rest. split; [reflexivity | split; assumption].
      + injection Ha as <-. subst H.
        destruct (resolve_pending _ _ _ _ _ Hres) as [He | []].
        injection He as Hh Ho. subst h op.
        pose proof (resolve_one _ _ _ _ _ _ Hres) as ->.
        destruct (w1r_trace t h0 ret _ _ _ Hexec eq_refl Hv Hr) as (h1 & d & rest & -> & Hd & Hrest).
        exists ret, no_deps, h1, d, rest. split; [reflexivity | split; assumption].
  Qed.

  Lemma w0_trace t c tr c' :
    program_execution_tagged t c tr c' -> pc_futures c = [] -> wP0 (pc_prog c) ->
    RelaxedHoareChecks.is_ret (pc_prog c') -> WTr t tr.
  Proof.
    induction 1 as [c | c1 c2 c3 tr Hstep Hexec IH | c1 c2 c3 m tr Hstep Hexec IH]; intros Hs Hv Hr.
    - exfalso. destruct c as [p H]. cbn in Hv, Hr. destruct p; cbn in Hv, Hr; tauto.
    - exfalso. remember (@TSilent E_ck) as a eqn:Ha.
      destruct Hstep as [op k h H Hfresh | op deps k h H Hfresh | op h ret k H Hres
                        | op h ret k H H' Hres | op h ret p H H' Hres | p H];
        cbn in Hv; try discriminate Ha; destruct Hv.
    - remember (TEmit m) as a eqn:Ha.
      destruct Hstep as [op k h H Hfresh | op deps k h H Hfresh | op h ret k H Hres
                        | op h ret k H H' Hres | op h ret p H H' Hres | p H];
        cbn in Hs, Hv; try discriminate Ha; try (destruct Hv; fail).
      + injection Ha as <-. destruct Hv as [-> Hk]. subst H.
        destruct (w1_trace t h _ _ _ Hexec eq_refl (Hk h) Hr) as (r & d1 & h1 & d & rest & -> & Hd & Hrest).
        exists h, (@resolved_in E_ck []), r, d1, h1, d, rest. split; [reflexivity | split; assumption].
      + exfalso. subst H. destruct (resolve_pending _ _ _ _ _ Hres).
  Qed.

  Lemma mwait_tr t tr r : program_produces_tagged t (Mwait Go t) tr r -> WTr t tr.
  Proof.
    intros (c' & Hexec & Hterm). apply (w0_trace t _ tr c' Hexec eq_refl).
    - cbn. split; [reflexivity |]. intros h. cbn. split; [reflexivity |]. split; [reflexivity |].
      intros x. cbn. split; [reflexivity |]. intros h' y. exact Logic.I.
    - destruct Hterm. exact Logic.I.
  Qed.

  (** *** The RLHL proof of [Mwait] with the per-call error clause *)

  Lemma ck_step_mono ev (σ σ' : nat * list (Op E_ck)) :
    RelaxedHoareSpec.ei_step δck ev σ σ' -> fst σ <= fst σ'.
  Proof.
    destruct ev as [t [h o | h o r]]; unfold RelaxedHoareSpec.ei_step; cbn.
    - intros (r & st' & Hd & ->). destruct o as [| n]; cbn in Hd |- *; [subst st'; lia | destruct Hd as [_ ->]; lia].
    - intros (P1 & P2 & _ & ->). cbn. lia.
  Qed.

  (** The remaining trace of a call: [WTr], or the trace after the
      invocation of [KInc] (the counter is positive), or after its
      response, or responses. *)
  Definition CkA (t : tid) (l : list (TaggedEvent E_ck)) (s : nat) : Prop :=
    WTr t l \/
    (exists h0 r d1 h1 d rest, l = w_ri t h0 r d1 :: w_ic t h1 d :: rest /\ d h0 /\ RespOnlyK rest /\ 1 <= s) \/
    (exists h1 d rest, l = w_ic t h1 d :: rest /\ 1 <= s /\ RespOnlyK rest) \/
    RespOnlyK l.

  Lemma cka_mono t l s s' : CkA t l s -> s <= s' -> CkA t l s'.
  Proof.
    intros [H | [(h0 & r & d1 & h1 & d & rest & Hl & Hd & Hr & Hs) | [(h1 & d & rest & Hl & Hs & Hr) | H]]] Hle.
    - left. exact H.
    - right. left. exists h0, r, d1, h1, d, rest. split; [exact Hl | split; [exact Hd | split; [exact Hr | lia]]].
    - right. right. left. exists h1, d, rest. split; [exact Hl | split; [lia | exact Hr]].
    - right. right. right. exact H.
  Qed.

  Lemma respk_split pre m post :
    RespOnlyK (pre ++ m :: post) -> RespOnlyK (pre ++ post) /\ RelaxedHoareDag.is_response (untag m).
  Proof.
    intros H. apply Forall_app in H as [H1 H2]. inversion H2 as [| x l Hm Hp]; subst.
    split; [apply Forall_app; split; assumption | exact Hm].
  Qed.

  Lemma respk_noerr m (σ : nat * list (Op E_ck)) :
    RelaxedHoareDag.is_response (untag m) -> ~ Error VC (untag m) σ.
  Proof. destruct m as [[mt [mh mo | mh mo mr]] md]; cbn; tauto. Qed.

  (** No event on the local frontier of a remaining trace is an [Error]:
      the invocation of [KChk 1] is on the local frontier only after the
      response of [KInc], which its tag names. *)
  Lemma cka_noerr t pre m post (σ : nat * list (Op E_ck)) :
    CkA t (pre ++ m :: post) (fst σ) -> local_frontier pre m -> ~ Error VC (untag m) σ.
  Proof.
    intros HA Hfr.
    destruct HA as [(h0 & d0 & r & d1 & h1 & d & rest & Hl & Hd & Hr)
                   | [(h0 & r & d1 & h1 & d & rest & Hl & Hd & Hr & Hs) | [(h1 & d & rest & Hl & Hs & Hr) | Hr]]].
    - destruct (split3 _ _ _ _ _ _ _ (eq_sym Hl)) as [(-> & -> & ->) | [(-> & -> & ->) | [(-> & -> & ->) | (r1 & -> & ->)]]].
      + cbn. tauto.
      + cbn. tauto.
      + exfalso. inversion Hfr as [| x l Hx Hfr']. inversion Hfr' as [| y l' Hy _]. apply Hy. exact Hd.
      + apply respk_noerr. exact (proj2 (respk_split _ _ _ Hr)).
    - destruct (split2 _ _ _ _ _ _ (eq_sym Hl)) as [(-> & -> & ->) | [(-> & -> & ->) | (r1 & -> & ->)]].
      + cbn. tauto.
      + exfalso. inversion Hfr as [| x l Hx _]. apply Hx. exact Hd.
      + apply respk_noerr. exact (proj2 (respk_split _ _ _ Hr)).
    - destruct (split1 _ _ _ _ _ (eq_sym Hl)) as [(-> & -> & ->) | (r1 & -> & ->)].
      + cbn. lia.
      + apply respk_noerr. exact (proj2 (respk_split _ _ _ Hr)).
    - apply respk_noerr. exact (proj2 (respk_split _ _ _ Hr)).
  Qed.

  Lemma cka_step t pre m post (σ σ' : nat * list (Op E_ck)) :
    CkA t (pre ++ m :: post) (fst σ) -> local_frontier pre m ->
    RelaxedHoareSpec.ei_step δck (untag m) σ σ' -> CkA t (pre ++ post) (fst σ').
  Proof.
    intros HA Hfr Hst. pose proof (ck_step_mono _ _ _ Hst) as Hmono.
    destruct HA as [(h0 & d0 & r & d1 & h1 & d & rest & Hl & Hd & Hr)
                   | [(h0 & r & d1 & h1 & d & rest & Hl & Hd & Hr & Hs) | [(h1 & d & rest & Hl & Hs & Hr) | Hr]]].
    - destruct (split3 _ _ _ _ _ _ _ (eq_sym Hl)) as [(-> & -> & ->) | [(-> & -> & ->) | [(-> & -> & ->) | (r1 & -> & ->)]]].
      + right. left. exists h0, r, d1, h1, d, rest. split; [reflexivity | split; [exact Hd | split; [exact Hr |]]].
        unfold RelaxedHoareSpec.ei_step in Hst. cbn in Hst. destruct Hst as (r0 & st' & Hd' & ->). cbn in Hd' |- *. lia.
      + exfalso. inversion Hfr as [| x l Hx _]. apply Hx. cbn. reflexivity.
      + exfalso. inversion Hfr as [| x l Hx Hfr']. inversion Hfr' as [| y l' Hy _]. apply Hy. exact Hd.
      + left. exists h0, d0, r, d1, h1, d, (r1 ++ post).
        split; [reflexivity | split; [exact Hd | exact (proj1 (respk_split _ _ _ Hr))]].
    - destruct (split2 _ _ _ _ _ _ (eq_sym Hl)) as [(-> & -> & ->) | [(-> & -> & ->) | (r1 & -> & ->)]].
      + right. right. left. exists h1, d, rest. split; [reflexivity | split; [lia | exact Hr]].
      + exfalso. inversion Hfr as [| x l Hx _]. apply Hx. exact Hd.
      + right. left. exists h0, r, d1, h1, d, (r1 ++ post).
        split; [reflexivity | split; [exact Hd | split; [exact (proj1 (respk_split _ _ _ Hr)) | lia]]].
    - destruct (split1 _ _ _ _ _ (eq_sym Hl)) as [(-> & -> & ->) | (r1 & -> & ->)].
      + right. right. right. exact Hr.
      + right. right. left. exists h1, d, (r1 ++ post).
        split; [reflexivity | split; [lia | exact (proj1 (respk_split _ _ _ Hr))]].
    - right. right. right. exact (proj1 (respk_split _ _ _ Hr)).
  Qed.

  Definition Ick : Assn VC VG := fun s =>
    exists v pool, ps_poss s = PossOk v pool /\ PoolOK v pool.

  Definition Rck (k : CallKey G1) : PRel VC VG := fun s s' =>
    RelaxedHoareChecks.keeps k (poolof (ps_poss s)) (poolof (ps_poss s')) /\ fst (ps_mem s) <= fst (ps_mem s').

  Definition Gck (k : CallKey G1) : PRel VC VG := fun s s' =>
    (forall k', k' <> k -> RelaxedHoareChecks.keeps k' (poolof (ps_poss s)) (poolof (ps_poss s'))) /\
    fst (ps_mem s) <= fst (ps_mem s').

  Definition Ack (k : CallKey G1) (l : list (TaggedEvent E_ck)) : Assn VC VG := fun s =>
    RelaxedHoareChecks.KPhase k Go (poolof (ps_poss s)) /\ CkA (fst k) l (fst (ps_mem s)).

  Lemma mwait_semE t op : MethodSemE Ick Rck Gck Mwait t op.
  Proof.
    destruct op. intros h tr ret Hprod.
    pose proof (mwait_tr t tr ret Hprod) as Htr.
    exists (Ack (t, h)). split.
    - constructor; [constructor |].
      + intros pre m post Hfr σ p γ γ' _ [Hph HA] HI σ' Hst.
        exists p. split; [apply rt_refl |].
        split; [split; [exact Hph | exact (cka_step t pre m post σ σ' HA Hfr Hst)] |].
        split; [exact HI |].
        split; [intros k' _; apply RelaxedHoareChecks.keeps_refl | exact (ck_step_mono _ _ _ Hst)].
      + intros l s s' [Hph HA] [HR Hle] _.
        split; [exact (RelaxedHoareChecks.keeps_phase _ _ _ _ HR Hph) | exact (cka_mono _ _ _ _ HA Hle)].
      + intros s [Hph _] HI _. destruct HI as (v & pool & Hp & Hpool).
        rewrite Hp in Hph. cbn in Hph. destruct ret.
        destruct (linretG (t, h) v pool Hpool Hph) as (v' & pool' & Hps & Hl & Hpool' & Hkeep).
        exists (PossOk v' pool'). split; [rewrite Hp; exact Hps |].
        split; [exists v', pool'; split; [reflexivity | exact Hl] |].
        split; [exists v', pool'; split; [reflexivity | exact Hpool'] |].
        split; [apply r_step; split; [intros k' Hk'; rewrite Hp; exact (Hkeep k' Hk') | apply le_n] |].
        intros p2 Hret. destruct (poss_return_inv VG _ _ _ _ _ _ Hret) as (v1 & pool1 & pool2 & Heq & -> & Hrem).
        injection Heq as <- <-. exists v', pool2. split; [reflexivity |].
        exact (poolok_remove _ _ _ _ _ Hpool' Hrem).
      + intros pre m post Hfr σ p γ γ' _ [_ HA] _ Herr. exfalso. exact (cka_noerr t pre m post σ HA Hfr Herr).
    - intros σ p γ p' HI Hpi. destruct HI as (v & pool & Hp & Hpool). cbn in Hp. subst p.
      destruct (poss_invoke_ok_inv VG _ _ _ _ _ _ Hpi) as (Hfr & ->). split.
      + exists v, (make_lin_entry (t, h) (ls_inv (F := G1) Go) :: pool). split; [reflexivity |].
        exact (poolok_invoke v pool (t, h) Hpool Hfr).
      + split; [left; left; reflexivity | left; exact Htr].
  Qed.

  (** [Mwait] has an RLHL proof with the per-call error clause; the
      hypotheses cover every number of threads and calls. *)
  Theorem mwait_rlhl2e : RLHL2HypsE Ick Rck Gck Mwait (0, []) (tt, []).
  Proof.
    apply rlhl2hypsE_intro.
    - exact mwait_semE.
    - intros k k' s s' Hne [HG Hle]. split; [exact (HG k' (not_eq_sym Hne)) | exact Hle].
    - intros k k' op tr ret s p' Hne _ HI Hpi. destruct HI as (v & pool & Hp & _). rewrite Hp in Hpi.
      destruct (poss_invoke_ok_inv VG _ _ _ _ _ _ Hpi) as (Hfr & ->). unfold Rck. rewrite Hp. cbn.
      split; [intros ls Hl; left; right; exact Hl | apply le_n].
    - intros k k' op r s p2 Hne HI Hret _. destruct HI as (v & pool & Hp & _). rewrite Hp in Hret.
      destruct (poss_return_inv VG _ _ _ _ _ _ Hret) as (v1 & pool1 & pool2 & Heq & -> & Hrem).
      injection Heq as <- <-. unfold Rck. rewrite Hp. cbn. destruct k as [t h].
      split; [exact (RelaxedHoareChecks.keeps_remove_other k' (t, h) _ _ _ Hrem (not_eq_sym Hne)) | apply le_n].
    - intros s (v & pool & Hp & (Hwf & _)). exists v, pool. split; [exact Hp | exact Hwf].
    - exists (tt, []), []. split; [reflexivity |]. split; [constructor | intros k []].
  Qed.

  Theorem mwait_complin_err : RCompLinErr Mwait VC (0, []) VG (tt, []).
  Proof. exact (rlhlE_complinerr Ick Rck Gck Mwait _ _ mwait_rlhl2e). Qed.

  (** Every complete overlay trace of [Mwait] over [EIe δck bad_ck] is
      relaxed-linearizable. *)
  Corollary mwait_rel_lin s :
    MTraces VC Mwait (0, []) s -> PrefixView.complete s ->
    rel_lin (@PrefixView.sel G1) s (semi_independent G1) (RelaxedHoareSpec.seq_legal δG tt).
  Proof.
    exact (RelaxedHoareCompLinSpec.complin_ei_rel_lin (F := G1) δG tt Mwait VC (0, [])
             (rcomplin_of_err Mwait VC (0, []) VG (tt, []) (fun _ _ x => x) mwait_complin_err) s).
  Qed.

  (** No execution of [Mwait] over [EIe δck bad_ck] reaches a module
      error. *)
  Corollary mwait_no_merr s : ~ MErr VC Mwait (0, []) s.
  Proof.
    intros Hm. apply (licensed_noerr VG (tt, []) s (fun ev q H => H)).
    exact (proj2 (proj1 (rcomplin_err_iff Mwait VC (0, []) VG (tt, [])) mwait_complin_err) s Hm).
  Qed.

  (** Over the same counter and against the same overlay specification,
      the criterion accepts the module that waits for the increment and
      rejects the module that does not. *)
  Corollary mwait_mnowait :
    RCompLinErr Mwait VC (0, []) VG (tt, []) /\ ~ RCompLinErr Mnowait VC (0, []) VG (tt, []).
  Proof. split; [exact mwait_complin_err | exact mnowait_rejected]. Qed.

  (** ** Part C: a check licensed through the relaxed order *)

  (** *** Overlay: a counter with [Tick] and [CheckGE n] *)

  Inductive TcOp : Type := Tick | CheckGE (n : nat).

  Definition TcSig : Sig.t := {| Sig.op := TcOp; Sig.ar := fun _ => unit |}.

  (** [Tick] and [CheckGE n] are semi-independent, in both orders. *)
  Definition t_si (o1 o2 : TcOp) : Prop :=
    match o1, o2 with
    | Tick, CheckGE _ | CheckGE _, Tick => True
    | _, _ => False
    end.

  Definition FTc : RelaxedSig.t :=
    {| effect := TcSig; handle := nat; semi_independent := t_si; mode := fun _ => Local |}.

  Lemma FTc_wf : RelaxedSig.well_formed FTc.
  Proof. constructor; [intros [| n] H; exact H | intros; exact Logic.I | intros; exact Logic.I]. Qed.

  (** [Tick] increments the counter; [CheckGE n] succeeds when the
      counter is at least [n]. *)
  Definition δtc (s : nat) (o : Sig.op (RelaxedSig.effect FTc)) (_ : Sig.ar o) (s' : nat) : Prop :=
    match o with
    | Tick => s' = S s
    | CheckGE n => n <= s /\ s' = s
    end.

  (** The client's precondition: [CheckGE n] below [n] is an [Error]. *)
  Definition bad_tc (σ : nat * list (Op FTc)) (t : tid) (o : Sig.op (RelaxedSig.effect FTc)) : Prop :=
    match o with Tick => False | CheckGE n => fst σ < n end.

  (** *** The module: [Tick ↦ call KInc], [CheckGE n ↦ call (KChk n)] *)

  Definition ρtc (o : Sig.op (RelaxedSig.effect FTc)) : Sig.op (RelaxedSig.effect E_ck) :=
    match o with Tick => KInc | CheckGE n => KChk n end.

  Lemma ρtc_inj o o' : ρtc o = ρtc o' -> o = o'.
  Proof. destruct o, o'; cbn; intros H; try discriminate H; [reflexivity | injection H as ->; reflexivity]. Qed.

  Definition backtc (o : Sig.op (RelaxedSig.effect FTc)) (r : Sig.ar (ρtc o)) : Sig.ar o := r.

  Definition Mtc : RelaxedModuleImpl E_ck FTc :=
    fun o _ => @Future E_ck (Sig.ar o) (ρtc o) (fun f => Wait f (fun r => Ret (backtc o r))).

  Lemma tc_δ : forall s o r s', δck s (ρtc o) r s' -> δtc s o (backtc o r) s'.
  Proof. intros s [| n] r s' H; exact H. Qed.

  (** Inheritance of semi-independence; constructive, both relations are
      decided by the constructors. *)
  Lemma tc_si : forall o1 o2 : Sig.op (RelaxedSig.effect FTc),
      ~ ~ semi_independent E_ck (ρtc o1) (ρtc o2) -> semi_independent FTc o1 o2.
  Proof. intros [| n1] [| n2] Hnn; cbn in *; tauto. Qed.

  Lemma tc_inj : forall u (o : Sig.op (RelaxedSig.effect FTc)) (r1 r2 : Sig.ar (ρtc o)),
      @Build_Op E_ck u (ρtc o) r1 = @Build_Op E_ck u (ρtc o) r2 -> backtc o r1 = backtc o r2.
  Proof. intros u o [] [] _. reflexivity. Qed.

  Lemma tc_M : forall o t, Mtc o t = @Future E_ck (Sig.ar o) (ρtc o) (fun f => Wait f (fun r => Ret (backtc o r))).
  Proof. reflexivity. Qed.

  (** The module misuses the counter only when the client misuses the
      overlay: an [Error] of [KChk n] is an [Error] of [CheckGE n] at the
      same counter. *)
  Lemma tc_bad : forall s P P' t o, bad_ck (s, P) t (ρtc o) -> bad_tc (s, P') t o.
  Proof. intros s P P' t [| n] H; exact H. Qed.

  Abbreviation VCkH := (RelaxedHoareCompLinSpec.HL (EIe δck bad_ck)).
  Abbreviation VTc := (EIe δtc bad_tc).

  Definition Itc : Assn VCkH VTc := IrenE δck bad_ck δtc bad_tc (fun s => s) ρtc.
  Definition Rtc (k : CallKey FTc) : PRel VCkH VTc := RrenE δck bad_ck δtc bad_tc k.
  Definition Gtc (k : CallKey FTc) : PRel VCkH VTc := GrenE δck bad_ck δtc bad_tc k.

  (** *** RLHL with the error clause *)

  Theorem tc_rlhl2e : RLHL2HypsE Itc Rtc Gtc Mtc ((0, []), []) (0, []).
  Proof. exact (ren_rlhl2e δck bad_ck δtc bad_tc (fun s => s) ρtc tc_si tc_bad backtc tc_δ tc_inj Mtc tc_M 0). Qed.

  Theorem tc_complin_err : RCompLinErr Mtc VC (0, []) VTc (0, []).
  Proof. exact (ren_complin_err δck bad_ck δtc bad_tc (fun s => s) ρtc tc_si tc_bad backtc tc_δ tc_inj Mtc tc_M 0). Qed.

  (** Every complete overlay trace of [Mtc] that the specification does
      not license is relaxed-linearizable to [seq_legal δtc 0] under the
      semi-independence of [Tick] and [CheckGE n]. *)
  Corollary tc_rel_lin s :
    MTraces VC Mtc (0, []) s -> PrefixView.complete s -> ~ Licensed VTc (0, []) s ->
    rel_lin (@PrefixView.sel FTc) s (semi_independent FTc) (RelaxedHoareSpec.seq_legal δtc 0).
  Proof. exact (ren_rel_lin_err δck bad_ck δtc bad_tc (fun s => s) ρtc tc_si tc_bad backtc tc_δ tc_inj Mtc tc_M 0 s). Qed.

  (** *** The reordered check

      Thread [t1] invokes [Tick] (call [(t1, 0)]), then [CheckGE 1]
      (call [(t1, 1)]) while the first call is pending.  The module's
      [KChk 1] crosses the pending [KInc] of the older call (they are
      semi-independent) and is an [Error] at counter [0]. *)

  Lemma tc_produces t (o : Sig.op (RelaxedSig.effect FTc)) (hu : nat) :
    program_produces_tagged t (Mtc o t) [@cc_inv_ev E_ck t hu (ρtc o); @cc_res_ev E_ck t hu (ρtc o) tt] tt.
  Proof. exact (ren_body_produces (E := E_ck) (F := FTc) ρtc backtc t o hu tt). Qed.

  Section TcExec.
    Context (V : LTS E_ck) (q0 : State V).

    Definition ttr0 : list (TaggedEvent E_ck) := [@cc_inv_ev E_ck t1 0 KInc; @cc_res_ev E_ck t1 0 KInc tt].
    Definition ttr1 : list (TaggedEvent E_ck) := [@cc_inv_ev E_ck t1 1 (KChk 1); @cc_res_ev E_ck t1 1 (KChk 1) tt].

    Definition tc1 : @TaggedModuleConfig E_ck FTc V :=
      @Build_TaggedModuleConfig E_ck FTc V q0 [@Build_CallEntry FTc t1 0 (@ActiveCall FTc Tick tt)]
        (@schedule_trace_tagged E_ck FTc (t1, 0) ttr0) (invocation_keys (map untag ttr0)).

    Definition tc2 : @TaggedModuleConfig E_ck FTc V :=
      @Build_TaggedModuleConfig E_ck FTc V q0
        [@Build_CallEntry FTc t1 1 (@ActiveCall FTc (CheckGE 1) tt); @Build_CallEntry FTc t1 0 (@ActiveCall FTc Tick tt)]
        (@schedule_trace_tagged E_ck FTc (t1, 0) ttr0 ++ @schedule_trace_tagged E_ck FTc (t1, 1) ttr1)
        (invocation_keys (map untag ttr0) ++ invocation_keys (map untag ttr1)).

    Lemma tstep1 :
      module_step_tagged V Mtc (OverlayEvent (Build_ThreadEvent t1 (@InvEv FTc 0 Tick)))
        (initial_tagged_module V q0) tc1.
    Proof.
      apply (tagged_invoke V Mtc t1 0 Tick q0 [] [] [] ttr0 tt).
      - intros [].
      - exact (tc_produces t1 Tick 0).
      - split; cbn.
        + repeat constructor; cbn; intros Hin; repeat destruct Hin as [Hin | Hin]; try discriminate Hin; exact Hin.
        + intros key _ [].
    Qed.

    Lemma tstep2 :
      module_step_tagged V Mtc (OverlayEvent (Build_ThreadEvent t1 (@InvEv FTc 1 (CheckGE 1)))) tc1 tc2.
    Proof.
      apply (tagged_invoke V Mtc t1 1 (CheckGE 1) q0 _ _ _ ttr1 tt).
      - cbn. intros [H | []]. discriminate H.
      - exact (tc_produces t1 (CheckGE 1) 1).
      - split; cbn.
        + repeat constructor; cbn; intros Hin; repeat destruct Hin as [Hin | Hin]; try discriminate Hin; exact Hin.
        + intros key [<- | []] [H | []]. discriminate H.
    Qed.

    Lemma texec :
      module_execution_tagged V Mtc (initial_tagged_module V q0)
        [OverlayEvent (Build_ThreadEvent t1 (@InvEv FTc 0 Tick));
         OverlayEvent (Build_ThreadEvent t1 (@InvEv FTc 1 (CheckGE 1)))] tc2.
    Proof.
      eapply tagged_module_execution_cons; [exact tstep1 |].
      eapply tagged_module_execution_cons; [exact tstep2 | apply tagged_module_execution_refl].
    Qed.

    (** At [tc2] the [KChk 1] of [(t1, 1)] is a frontier candidate: it
        crosses the invocation of [KInc] (semi-independent) and the
        response of [(t1, 0)] (its tag is [resolved_in] of the empty
        future store). *)
    Lemma tc2_err :
      Error V (Build_ThreadEvent t1 (@InvEv E_ck 1 (KChk 1))) q0 -> @module_error_tagged E_ck FTc V (t1, 1) (CheckGE 1) tc2.
    Proof.
      intros Hq0.
      apply (tagged_error V (@Build_TaggedScheduledEvent E_ck FTc (t1, 1) (@cc_inv_ev E_ck t1 1 (KChk 1))) (CheckGE 1) tt q0
               _ _ [@Build_TaggedScheduledEvent E_ck FTc (t1, 0) (@cc_inv_ev E_ck t1 0 KInc);
                    @Build_TaggedScheduledEvent E_ck FTc (t1, 0) (@cc_res_ev E_ck t1 0 KInc tt);
                    @Build_TaggedScheduledEvent E_ck FTc (t1, 1) (@cc_res_ev E_ck t1 1 (KChk 1) tt)]).
      - cbn. apply tagged_select_next.
        { right. split; [reflexivity |]. cbn. intros H. apply H. exact Logic.I. }
        apply tagged_select_next.
        { right. split; [reflexivity |]. cbn. intros (o & r & Hr). exact Hr. }
        apply tagged_select_here.
      - left. reflexivity.
      - exact Hq0.
    Qed.

    (** Every global simulation relating the initial pair relates [tc2]
        to some possibility. *)
    Lemma t_reach (VF : LTS FTc) (v0 : State VF) (S : @TaggedModuleConfig E_ck FTc V -> Poss VF -> Prop) :
      GSimRel V VF Mtc S -> S (initial_tagged_module V q0) (PossOk v0 []) -> exists p2, S tc2 p2.
    Proof.
      intros HG H0.
      destruct (HG _ _ H0) as (_ & Hinv0 & _ & _). destruct (Hinv0 _ _ _ _ tstep1) as (p1 & _ & H1).
      destruct (HG _ _ H1) as (_ & Hinv1 & _ & _). destruct (Hinv1 _ _ _ _ tstep2) as (p2 & _ & H2).
      exists p2. exact H2.
    Qed.
  End TcExec.

  Lemma tc_err0 : Error VC (Build_ThreadEvent t1 (@InvEv E_ck 1 (KChk 1))) (0, []).
  Proof. exact (le_n 1). Qed.

  Lemma tc_err0h : Error VCkH (Build_ThreadEvent t1 (@InvEv E_ck 1 (KChk 1))) ((0, []), []).
  Proof. exact (le_n 1). Qed.

  (** The module has the error trace of the two invocations. *)
  Theorem tc_merr :
    MErr VC Mtc (0, [])
      [Build_ThreadEvent t1 (@InvEv FTc 0 Tick); Build_ThreadEvent t1 (@InvEv FTc 1 (CheckGE 1))].
  Proof.
    exists [OverlayEvent (Build_ThreadEvent t1 (@InvEv FTc 0 Tick));
            OverlayEvent (Build_ThreadEvent t1 (@InvEv FTc 1 (CheckGE 1)))], (tc2 VC (0, [])), (t1, 1), (CheckGE 1).
    split; [exact (texec VC (0, [])) |].
    split; [reflexivity | exact (tc2_err VC (0, []) tc_err0)].
  Qed.

  (** The specification [EIe δtc bad_tc] licenses it. *)
  Corollary tc_licensed :
    Licensed VTc (0, [])
      [Build_ThreadEvent t1 (@InvEv FTc 0 Tick); Build_ThreadEvent t1 (@InvEv FTc 1 (CheckGE 1))].
  Proof.
    exact (proj2 (proj1 (rcomplin_err_iff Mtc VC (0, []) VTc (0, [])) tc_complin_err) _ tc_merr).
  Qed.

  (** Linearizing [Tick] first removes the error: from counter [0], a
      step of the call [(t, 0)] at [ls_inv Tick] leads to counter [1],
      where the call [(t, 1)] at [ls_inv (CheckGE 1)] has no step to
      [PossError]. *)
  Lemma tc_tick_first t P pool v' pool' :
    lin_pool_well_formed pool ->
    @lin_lookup FTc (t, 0) (ls_inv (F := FTc) Tick) pool ->
    @lin_lookup FTc (t, 1) (ls_inv (F := FTc) (CheckGE 1)) pool ->
    poss_step_at VTc (t, 0) (@PossOk FTc VTc (0, P) pool) (PossOk v' pool') ->
    fst v' = 1 /\ ~ poss_step_at VTc (t, 1) (PossOk v' pool') PossError.
  Proof.
    intros Hwf H0 H1 Hs.
    inversion Hs as [t' h op st st' pl pl' Hlin Hlts | t' h op ret st st' pl pl' Hlin Hlts | |]; subst.
    - pose proof (lin_invocation_enabled_lookup _ _ _ _ (lin_invoke_update_enabled _ _ _ _ _ Hlin)) as Hl.
      pose proof (lookup_unique pool _ _ _ Hwf H0 Hl) as Ho. injection Ho as <-.
      unfold RelaxedHoareSpec.ei_step in Hlts. cbn in Hlts. destruct Hlts as (r & s1 & Hd & ->). cbn in Hd. subst s1.
      split; [reflexivity |].
      assert (Hwf' : lin_pool_well_formed pool') by exact (lin_invoke_update_well_formed _ _ _ _ _ Hlin Hwf).
      assert (H1' : @lin_lookup FTc (t, 1) (ls_inv (F := FTc) (CheckGE 1)) pool').
      { refine (@lin_update_other_lookup FTc (t, 0) (t, 1) _ _ _ pool pool' (lin_invoke_update_is_update _ _ _ _ _ Hlin) _ H1).
        intros He. injection He as He. discriminate He. }
      intros He. inversion He as [| | t2 h2 op2 st2 pl2 Hen Herr | t2 h2 op2 ret2 st2 pl2 Hl2 Herr]; subst.
      + pose proof (lin_invocation_enabled_lookup _ _ _ _ Hen) as Hl2.
        pose proof (lookup_unique pool' _ _ _ Hwf' H1' Hl2) as Ho. injection Ho as <-.
        cbn in Herr. lia.
      + exact Herr.
    - exfalso. pose proof (lin_update_source _ _ _ _ _ Hlin) as Hl.
      pose proof (lookup_unique pool _ _ _ Hwf H0 Hl) as Ho. discriminate Ho.
  Qed.

  (** The relation [RSim] of the RLHL proof relates the reordered error
      configuration over [HL (EIe δck bad_ck)] to a possibility
      [PossOk (0, P) pool] whose pool holds the older call [(t1, 0)] at
      [ls_inv Tick] and the newer call [(t1, 1)] at [ls_inv (CheckGE
      1)].  The configuration has a module error; the newer call takes
      [PossOk (0, P) pool] to [PossError] in one step (its [CheckGE 1]
      is linearized before the older [Tick]); and every step of the older
      call from [PossOk (0, P) pool] to an ok possibility leads to
      counter [1], where the newer call has no step to [PossError]
      ([tc_tick_first]). *)
  Theorem tc_rlhl_err_branch :
    exists P pool,
      RelaxedHoareGSim.RSim Itc Rtc Gtc (tc2 VCkH ((0, []), [])) (@PossOk FTc VTc (0, P) pool) /\
      lin_pool_well_formed pool /\
      @lin_lookup FTc (t1, 0) (ls_inv (F := FTc) Tick) pool /\
      @lin_lookup FTc (t1, 1) (ls_inv (F := FTc) (CheckGE 1)) pool /\
      ~ NoModErr VCkH (tc2 VCkH ((0, []), [])) /\
      poss_step_at VTc (t1, 1) (@PossOk FTc VTc (0, P) pool) PossError /\
      forall v' pool', poss_step_at VTc (t1, 0) (@PossOk FTc VTc (0, P) pool) (PossOk v' pool') ->
        fst v' = 1 /\ ~ poss_step_at VTc (t1, 1) (PossOk v' pool') PossError.
  Proof.
    destruct (RelaxedHoareGSim.rlhl_rsim _ _ _ _ _ _
                (ren_rlhl2_hl δck bad_ck δtc bad_tc (fun s => s) ρtc tc_si backtc tc_δ tc_inj Mtc tc_M 0))
      as (HG & H0).
    destruct (t_reach VCkH ((0, []), []) VTc _ _ HG H0) as (p2 & H2).
    pose proof (RelaxedHoareGSim.rs_inv _ _ _ _ _ H2) as HI.
    pose proof HI as HI'.
    destruct HI as (st & P & pool & Hp & Hc & Hwf & HJ & _).
    destruct p2 as [v pool2 |]; cbn in Hp; [injection Hp as -> -> | discriminate Hp].
    cbn in Hc. subst st.
    exists P, pool.
    pose proof (HJ t1) as HJ1.
    assert (Hg : RelaxedHoareInherit.gkops (fun _ => true) t1
                   (ps_ghost (sbwd δck bad_ck δtc bad_tc
                      (RelaxedHoareGSim.proj (tc2 VCkH ((0, []), [])) (@PossOk FTc VTc (0, P) pool)))) =
                 [((t1, 0), KInc); ((t1, 1), KChk 1)]) by reflexivity.
    rewrite Hg in HJ1.
    assert (Hlk : forall (k : CallKey FTc) (o : Sig.op (RelaxedSig.effect FTc)),
               In (k, ρtc o) (RelaxedHoareInherit.inv_kops (E := E_ck) (F := FTc) ρtc t1 pool) ->
               lin_lookup k (ls_inv o) pool).
    { intros k o Hin.
      destruct (inv_kops_inv (E := E_ck) (F := FTc) ρtc t1 pool _ Hin) as ([et eh es] & o' & Hin' & Hs & Hk & Ho).
      cbn in Hs, Hk, Ho. apply ρtc_inj in Ho. subst es o'. rewrite <- Hk. exact Hin'. }
    assert (Hl0 : @lin_lookup FTc (t1, 0) (ls_inv (F := FTc) Tick) pool)
      by (apply Hlk; rewrite HJ1; left; reflexivity).
    assert (Hl1 : @lin_lookup FTc (t1, 1) (ls_inv (F := FTc) (CheckGE 1)) pool)
      by (apply Hlk; rewrite HJ1; right; left; reflexivity).
    split; [exact H2 |]. split; [exact Hwf |]. split; [exact Hl0 |]. split; [exact Hl1 |].
    split; [intros Hne; exact (Hne _ _ (tc2_err VCkH ((0, []), []) tc_err0h)) |].
    split.
    - refine (ren_errobl_at δck bad_ck δtc bad_tc (fun s => s) ρtc tc_si tc_bad _ _ _
                [@Build_ScheduledEvent E_ck FTc (t1, 0) (Build_ThreadEvent t1 (@InvEv E_ck 0 KInc))]
                (@Build_ScheduledEvent E_ck FTc (t1, 1) (Build_ThreadEvent t1 (@InvEv E_ck 1 (KChk 1)))) []
                HI' eq_refl _ tc_err0h).
      constructor; [| constructor]. intros [_ Hb]. apply Hb. exact Logic.I.
    - intros v' pool' Hs. exact (tc_tick_first t1 P pool v' pool' Hwf Hl0 Hl1 Hs).
  Qed.

End RelaxedErrCounter.
