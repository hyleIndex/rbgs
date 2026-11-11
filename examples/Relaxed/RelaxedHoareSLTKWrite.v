(** * RelaxedHoareSLTKWrite: the RLHL derivation of the SeqLock writer of
      Fig. 4 (ticket lock inlined) over per-instance LRA memory with
      fetch-and-add

    Plan: [.rocq-review/tasks/RLHL-seqlock-ticket-lra.md] §2.10, §4 steps
    6a and 6b.  The machine of the writer [wnext i vx vy] of
    [RelaxedHoareSLTKProg] (faa; spin [rd owner_i] until it returns the
    ticket; acquire [wr owner_i (k+1)]; [wr x_i vx]; [wr y_i vy]; release
    read [rd owner_i]; release write [wr owner_i (v+1)]) and its method
    derivation, over the slot kit [RelaxedHoareSLTKWriteKit].  Of the
    example files it imports only [RelaxedHoareSLTKProg],
    [RelaxedHoareSLTKInv] and the kit (no InvLog).

    ** Main results
    - [write_provable si tw Hsi i vx vy]: [MethodProvable Isl Rsl Gsl
      (M2w si tw) (tw i) (fW i vx vy) (Osl (tw i) (fW i vx vy))
      (Qsl (tw i, h) (fW i vx vy))], over [VE := EIhl δS], [VF := EI δF],
      for every [si] with [Hsi : ∀ o o', slx o o' → si o o'] and every
      [tw], [i], [vx], [vy]; the statement of
      [RelaxedHoareSLLRAWrite.write_provable] over the TK objects.  A
      syntactic derivation: [RelaxedHoareSLTKInv.sltk_write_run_provable]
      (hence [run_method_provable], [rp_run], [RProvable_coind]) with the
      machine invariant [winv], every [RunStepOK] discharged ([wstep_ok]),
      for any number of spins.
    - [write_provable_v]: the same derivation over [EIhlv δS =
      Log (EIhl δS)] by [RelaxedHoareLog.methodprovable_lift] with
      [J := LogOK δS] (invariant [liftIV δS δF Isl], rely and guarantee
      [liftGLk Rsl], [liftGLk Gsl], postcondition [liftA Qsl]).
    - [write_other_provable_v] (writes on [t ≠ tw i]: [div]; no hypothesis
      on [si]) and [write_fits_eihlv] (every write, every thread, in the
      [∃ Ω Q] shape of the [Hprov] premise of
      [RelaxedHoareLog.rlhl2_eihlv_of_provable]).
    - [rlhl2_v_of_reads si tw Hsi]: given lifted read derivations on every
      thread (the premise, for the TK Read port), [write_fits_eihlv] and
      the side fields of [RelaxedHoareSLTKInv] ([gsl_rsl], [invoke_rely],
      [return_rely], [isl_ok], [isl_init]) instantiate
      [rlhl2_eihlv_of_provable]: [RLHL2Hyps] over [EIhlv δS] for
      [M2w si tw] from [((((regs0, []), []), []))].

    ** The machine
    - [wcall]: [RunCallOK] for one call made with acquire index [a], from
      the two slot updates ([SUpd]) and the machine invariant after the
      call; the invocation slot's [NewSlotOK] is checked in a run context
      completed by a dummy response ([sar_inh]), both by the kit's [wnew].
    - [winv] (plan §2.10): [W0]: no call; [WS kt n]: [n ≥ 1] calls (the
      faa and [n - 1] spins), slots canonical for [a := n]; [WA kt a] ..
      [WR kt a]: [a ≥ 2], [a] .. [a + 3] calls, slots canonical for [a],
      the last spin's response (position [2a - 1]) holds the ticket [kt];
      [WW kt a v]: also the release read's response (position [2a + 7])
      holds [v]; [WD]: [a + 5] calls.
    - [wcall0]: the faa (slots made with [a := 1]); its result becomes the
      ticket of [WS kt 1] ([wcalls_change]).
    - [wcallS]: the loop step.  Before spin [n] the [n] calls made so far
      are regrown from [a := n] to [a := S n] ([slotsok_grow],
      [wcalls_grow]); the spin's slots are made with [a := S n].  On the
      response [o]: [o = kt] goes to [WA kt (S n)], carrying
      [vat (2 (S n) - 1) = kt]; otherwise to [WS kt (S n)].
    - [wcallT_A] (the acquire, the linearization point, premise [Hsi]),
      [wcallT_X], [wcallT_Y], [wcallT_RR] (its response becomes the release
      value, [wcalls_v]), [wcallT_RW]: the five tail calls (plan [wcallT],
      one lemma per call).
    - [wrshape_calls]: the calls of a finished run are the faa, [a - 1]
      spins and the five tail calls, so their invocations are a [WrShape]
      with [τ := kt], [w := v] and the spins' handles as [hss]; [NoDup]
      from [runctx_store].
    - [wclose]: [close_done] with [fin d := if d =? 2a+9 then KLin else
      True]; the [Gsl k] slots (acquire, release write) precede the
      release write's response ((Bacq), (Bres)); the release write's
      response gives [Qsl]; the footprint is [Osl] by [wrshape_calls].
    - [wstep_ok]: every machine step satisfies [RunStepOK].

    ** Changes from [RelaxedHoareSLLRAWrite] (Parts 6-7 there)
    - The machine has a loop: [WS kt n] for any [n ≥ 1], with the regrowth
      of the slots ([wcallS]); SLLRA's [winv] had five fixed states.
    - [WInvAt]/[wnxt]/[wcall] over fixed positions are replaced by the
      generic [wcall] over [a] and one lemma per call kind.
    - [wclose] reads the release write's response at position [2a + 9]
      (SLLRA: 9) and needs [wrshape_calls] (SLLRA: a five-call match).
    - Part 7 ([write_provable] .. [rlhl2_v_of_reads]) is SLLRA's with the
      TK names ([sltk_write_run_provable], [sltk_write_other_provable]).

    ** K / S / P / R
    - K: all 18 [Lemma]/[Theorem] results of this file are closed under
      the global context ([Print Assumptions], Rocq 9.2.0, 2026-11-10),
      among them [wcall0], [wcallS], [wstep_ok], [write_provable],
      [write_provable_v], [write_other_provable_v], [write_fits_eihlv] and
      [rlhl2_v_of_reads].  No axiom, no [vm_compute]/[native_compute].
    - S: [write_provable] is a derivation for the write on its writer
      thread (P1), for every [si ⊇ slx], [tw], [i], [vx], [vy] and every
      number of spins, with the [Isl]/[Rsl]/[Gsl]/[Osl]/[Qsl] of
      [RelaxedHoareSLTKInv]; [write_provable_v] is its lift to [EIhlv δS]
      (admissibility of the existing rules, no log fact used).
      [rlhl2_v_of_reads] takes lifted read derivations on every thread as
      its hypothesis and gives [RLHL2Hyps] over [EIhlv δS] from
      [((((regs0, []), []), []))], the premise of the soundness corollaries
      [RelaxedHoareLog.rlhl_complin_eihlv] and
      [RelaxedHoareLog.rlhl_eihlv_rel_lin].  Scope (plan §3):
      - underlay: LRA of trace.tex Ex. ex:local-ra with fetch-and-add, a
        sequential, multi-copy-atomic register file with the relation
        [sindep]; it is the tensor ⊗_i LRA[{next_i, owner_i, x_i, y_i}]
        with [Local] modes, encoded as one signature;
      - overlay: [EI δF];
      - each SeqLock has one writer thread (P1, the guard of [M2w]): a
        write on another thread runs [div] ([write_other_provable_v]);
        under [Isl] an instance has at most one [Holder]
        ([RelaxedHoareSLTKInv.holder_unique]);
      - the derivation covers every number of spins (the loop state
        [WS kt n] for every [n ≥ 1]); [RelaxedHoareSLTKProg.wr_prod2]
        produces two spins at the program level;
      - the tags are the paper's dependency policy applied to the inlined
        body of decision 1, written by hand
        ([RelaxedHoareSLTKWriteKit.wdixT], the table of plan §1.4).
    - P: paper (the PLDI draft at
      [async-ccal/POPL2027/relaxed linearizability/PLDI]; line numbers of
      2026-11-10): Fig. 4 (figures/OverviewComposition.tex l.24-36), with
      the ticket lock of implex.tex §6.3 (l.228-239) inlined; the RLHL
      write takes effect at the acquire, VLHL's at the release (l.212);
      the dependency policy, Appendix/implementation-details.tex l.99-111,
      with κ per method body (l.298-303), and the tags are this policy
      applied to the inlined body; LRA, trace.tex Ex. ex:local-ra
      (l.248-255).  The paper's LRA is over the register specification of
      Ex. ex:mem-cell (l.72-83), with [rd] and [wrt]; fetch-and-add is an
      operation of RCMem (l.198-206).  This development adds fetch-and-add
      to LRA as a [δS] case, with I_RA unchanged and mode [Local].  The
      rules are the mechanized RLHL of [RelaxedHoare] in the
      run-interpreter form of [RelaxedHoareRun].
    - R: the writer half of the groundwork for reviewer W1 (the abstract
      claim that the RLHL SeqLock admits LB), for the SeqLock of Fig. 4
      itself (author decision 2026-11-10). *)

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
Require Import examples.Relaxed.RelaxedHoareSLTKProg.
Require Import examples.Relaxed.RelaxedHoareSLTKInv.
Require Import examples.Relaxed.RelaxedHoareSLTKWriteKit.

Import ListNotations.

Module RelaxedHoareSLTKWrite.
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
  Import RelaxedHoareSLTKProg.
  Import RelaxedHoareSLTKInv.
  Import RelaxedHoareSLTKWriteKit.

  Section Write.
    Context (si : FOp -> FOp -> Prop) (tw : nat -> tid).

    (** Used only at the linearization point ([supd_A0], through
        [updA]). *)
    Context (Hsi : forall o o', slx o o' -> si o o').

    Local Abbreviation ES := E_L.
    Local Abbreviation FS := (F2 si).
    Local Abbreviation VE := (EIhl (E := E_L) δS).
    Local Abbreviation VF := (RelaxedHoareSpec.EI (F := F2 si) δF).
    Local Abbreviation IS := (Isl si tw).
    Local Abbreviation RS := (Rsl si).
    Local Abbreviation GS := (Gsl si).

    Context (i vx vy : nat).
    Local Abbreviation wt := (tw i).
    Local Abbreviation wop0 := (fW i vx vy).
    Local Abbreviation wopW := (wopT i vx vy).
    Local Abbreviation WCalls := (WCallsT i vx vy).

    Section Call.
      Context (h : nat).
      Local Abbreviation k := (@pair tid (handle FS) wt h).
      Local Abbreviation Pinit := (PostInvoke IS k wop0 (Osl tw wt wop0 h)).
      Local Abbreviation wsl := (wslot si tw i vx vy h).
      Local Abbreviation SOK := (SlotsOK si tw i vx vy h).
      Local Abbreviation SUpdW := (SUpd si tw i vx vy h).

      (** ** Part 1. One call of the machine *)

      (** The invocation and response slots of a call with operation [op]
          and tag [dix], made with acquire index [a]. *)
      Definition wsi a (Γ : list (Slot VE VF)) (H : FutureStore ES) (cs : list (RCall ES)) (op : SOp) (dix : list nat)
          (hu : nat) : Slot VE VF :=
        wsl a (evs Γ) (length Γ) (invD_tev (E := ES) k H (dep_of (map rc_h cs) dix) hu op).

      Definition wsr a (Γ : list (Slot VE VF)) (H : FutureStore ES) (cs : list (RCall ES)) (op : SOp) (dix : list nat)
          (hu : nat) (r : sar op) : Slot VE VF :=
        wsl a (evs (Γ ++ [wsi a Γ H cs op dix hu])) (length (Γ ++ [wsi a Γ H cs op dix hu])) (res_tev (E := ES) k hu op r).

      Definition sar_inh (o : SOp) : sar o := match o with sRd _ => 0 | sWr _ _ => tt | sFaa _ _ => 0 end.

      (** [RunCallOK] for a call of the writer made with acquire index [a],
          from the two slot updates and the machine invariant after the
          call (which may use the canonical slots and calls reached).  The
          invocation slot's [NewSlotOK] is checked in a run context
          completed by a dummy response ([sar_inh]). *)
      Lemma wcall kt a v (Inv : WSt -> list (RCall ES) -> list (Slot VE VF) -> FutureStore ES -> Prop) cs Γ H op dix
          (kc : sar op -> WSt) :
        1 <= a -> (1 <= length Γ -> 2 <= a) -> length cs < a + 5 ->
        RunCtx k Γ H cs -> WCalls kt a v cs -> SOK a Γ ->
        op = wopW kt a v (length cs) -> dix = wdixT a (length cs) ->
        (forall hu, SUpdW a (evs Γ) (length Γ) (invD_tev (E := ES) k H (dep_of (map rc_h cs) dix) hu op)) ->
        (forall hu (r : sar op), SUpdW a (evs (Γ ++ [wsi a Γ H cs op dix hu])) (length (Γ ++ [wsi a Γ H cs op dix hu]))
                                   (res_tev (E := ES) k hu op r)) ->
        (forall hu (r : sar op) H', handle_fresh hu H -> resolve_store hu op r (add_pending hu op H) H' ->
           RunCtx k ((Γ ++ [wsi a Γ H cs op dix hu]) ++ [wsr a Γ H cs op dix hu r]) H' (cs ++ [@mkRCall ES hu op dix]) ->
           SOK a ((Γ ++ [wsi a Γ H cs op dix hu]) ++ [wsr a Γ H cs op dix hu r]) ->
           WCalls kt a v (cs ++ [@mkRCall ES hu op dix]) ->
           Inv (kc r) (cs ++ [@mkRCall ES hu op dix]) ((Γ ++ [wsi a Γ H cs op dix hu]) ++ [wsr a Γ H cs op dix hu r]) H') ->
        RunCallOK IS RS GS k Pinit Inv cs Γ H op dix kc (wsi a Γ H cs op dix) (wsr a Γ H cs op dix).
      Proof.
        intros Ha1 Ha2 Hlc Hc Hw Hok Hop Hdix Hui Hur Hinv.
        assert (Hctx : forall hu (r : sar op), handle_fresh hu H ->
                  RunCtx k ((Γ ++ [wsi a Γ H cs op dix hu]) ++ [wsr a Γ H cs op dix hu r])
                    (Build_FutureEntry hu (@Resolved ES op r) :: H) (cs ++ [@mkRCall ES hu op dix])).
        { intros hu r Hf. apply (runctx_snoc k Γ H cs _ _ hu op dix r _ Hc Hf); [reflexivity | reflexivity |].
          apply resolve_here. }
        assert (Hw' : forall hu, WCalls kt a v (cs ++ [@mkRCall ES hu op dix]))
          by (intros hu; apply wcalls_snoc; assumption).
        assert (Hok' : forall hu, SOK a (Γ ++ [wsi a Γ H cs op dix hu])) by (intros hu; apply slotsok_app; exact Hok).
        assert (Hlc' : forall hu, length (cs ++ [@mkRCall ES hu op dix]) <= a + 5) by (intros hu; rewrite length_app; cbn; lia).
        split; [| split; [| split; [| split]]].
        - intros hu. reflexivity.
        - intros hu Hf.
          exact (wnew si tw i vx vy h kt a v Γ _ _ _ _ [wsr a Γ H cs op dix hu (sar_inh op)] Ha1
                   (fun H2 => Ha2 ltac:(lia)) (Hctx hu _ Hf) (Hw' hu) (Hlc' hu) eq_refl Hok (Hui hu)).
        - intros hu r. reflexivity.
        - intros hu r Hf.
          exact (wnew si tw i vx vy h kt a v (Γ ++ [wsi a Γ H cs op dix hu]) _ _ _ _ [] Ha1
                   (fun H2 => Ha2 ltac:(rewrite length_app in H2; cbn in H2; lia)) (Hctx hu r Hf) (Hw' hu) (Hlc' hu)
                   (eq_sym (app_nil_r _)) (Hok' hu) (Hur hu r)).
        - intros hu r H' Hf Hres Hc'. apply (Hinv hu r H' Hf Hres Hc'); [apply slotsok_app; exact (Hok' hu) | exact (Hw' hu)].
      Qed.

      (** The value of the last slot. *)
      Lemma vat_snoc (Γ : list (Slot VE VF)) (s : Slot VE VF) : vat (evs (Γ ++ [s])) (length Γ) = evv (sl_ev s).
      Proof. unfold vat. rewrite evs_app, nth_error_app2 by (rewrite length_evs; lia). rewrite length_evs, Nat.sub_diag. reflexivity. Qed.

      (** ** Part 2. The machine invariant

          After the calls [cs] (the first calls of [wnext] for the ticket
          [kt], acquire index [a] and release value [v]: [WCalls]), every
          slot is canonical for [a] ([SOK]).  While spinning ([WS kt n]),
          [n] calls have been made and the slots are those of [a := n];
          the next spin regrows them to [S n] ([slotsok_grow]).  From the
          acquire on, the last spin's response (position [2a - 1]) holds
          the ticket [kt], and in [WW] the release read's response
          (position [2a + 7]) holds [v]. *)
      Definition winv (st : WSt) (cs : list (RCall ES)) (Γ : list (Slot VE VF)) (H : FutureStore ES) : Prop :=
        match st with
        | W0 => cs = [] /\ Γ = []
        | WS kt n => 1 <= n /\ length cs = n /\ (exists v, WCalls kt n v cs) /\ SOK n Γ
        | WA kt a => 2 <= a /\ length cs = a /\ (exists v, WCalls kt a v cs) /\ SOK a Γ /\ vat (evs Γ) (2 * a - 1) = kt
        | WX kt a => 2 <= a /\ length cs = a + 1 /\ (exists v, WCalls kt a v cs) /\ SOK a Γ /\ vat (evs Γ) (2 * a - 1) = kt
        | WY kt a => 2 <= a /\ length cs = a + 2 /\ (exists v, WCalls kt a v cs) /\ SOK a Γ /\ vat (evs Γ) (2 * a - 1) = kt
        | WR kt a => 2 <= a /\ length cs = a + 3 /\ (exists v, WCalls kt a v cs) /\ SOK a Γ /\ vat (evs Γ) (2 * a - 1) = kt
        | WW kt a v => 2 <= a /\ length cs = a + 4 /\ WCalls kt a v cs /\ SOK a Γ /\ vat (evs Γ) (2 * a - 1) = kt /\
                       vat (evs Γ) (2 * a + 7) = v
        | WD => exists kt a v, 2 <= a /\ length cs = a + 5 /\ WCalls kt a v cs /\ SOK a Γ
        end.

      (** ** Part 3. The faa and the spin loop *)

      (** Call 0, the faa (slots made with [a := 1]); its result [r] is the
          ticket of the machine state. *)
      Lemma wcall0 cs Γ H :
        RunCtx k Γ H cs -> cs = [] -> Γ = [] ->
        RunCallOK IS RS GS k Pinit winv cs Γ H (sFaa (Sn i) 2) [] (fun r => WS r 1)
          (wsi 1 Γ H cs (sFaa (Sn i) 2) []) (wsr 1 Γ H cs (sFaa (Sn i) 2) []).
      Proof.
        intros Hc -> ->.
        apply (wcall 0 1 0 winv [] [] H (sFaa (Sn i) 2) [] (fun r => WS r 1)); [lia | cbn; lia | cbn; lia | exact Hc | | | | | | |].
        - intros c x Hx. destruct c; discriminate Hx.
        - intros j sj Hj. destruct j; discriminate Hj.
        - reflexivity.
        - reflexivity.
        - intros hu. apply (supd_F0 si tw i vx vy h 1 _ _ hu). reflexivity.
        - intros hu r. apply (supd_resT si tw i vx vy h 1 _ 1 _ hu (sFaa (Sn i) 2) r); [reflexivity | left; reflexivity | reflexivity].
        - intros hu r H' _ _ _ Hok' Hw'. cbn [winv]. split; [lia |]. split; [reflexivity |].
          split; [exists 0; apply (wcalls_change i vx vy 0 1 0 r 0); [cbn; lia | exact Hw'] | exact Hok'].
      Qed.

      (** A spin, call [n] of state [WS kt n]: the slots of the [n] calls
          made so far are regrown from [a := n] to [a := S n]
          ([slotsok_grow], [wcalls_grow]), and the spin's slots are made
          with [a := S n].  On the response [o]: if [o = kt] the machine
          goes to the acquire [WA kt (S n)], carrying [vat (2 (S n) - 1) =
          kt]; otherwise to the next spin [WS kt (S n)]. *)
      Lemma wcallS kt n v cs Γ H :
        1 <= n -> RunCtx k Γ H cs -> length cs = n -> WCalls kt n v cs -> SOK n Γ ->
        RunCallOK IS RS GS k Pinit winv cs Γ H (sRd (So i)) []
          (fun o => if Nat.eqb o kt then WA kt (S n) else WS kt (S n))
          (wsi (S n) Γ H cs (sRd (So i)) []) (wsr (S n) Γ H cs (sRd (So i)) []).
      Proof.
        intros Hn Hc Hl Hw Hok. pose proof (runctx_len k Γ H cs Hc) as HlΓ.
        apply (wcall kt (S n) v winv cs Γ H (sRd (So i)) []); [lia | intros _; lia | lia | exact Hc | | | | | | |].
        - exact (wcalls_grow i vx vy kt n v cs ltac:(lia) Hw).
        - apply slotsok_grow; [exact Hok | lia].
        - unfold wopT. rewrite Hl, (wck_S (S n) n) by lia. reflexivity.
        - unfold wdixT. rewrite Hl, (wck_S (S n) n) by lia. reflexivity.
        - intros hu. apply (supd_S0 si tw i vx vy h (S n) _ _ _ hu); [rewrite HlΓ, Hl; dlia | rewrite HlΓ, Hl; dlia |
                                                                         rewrite HlΓ, Hl; dlia | reflexivity].
        - intros hu r. apply (supd_S1 si tw i vx vy h (S n) _ _ _ hu r);
            [rewrite length_app, HlΓ, Hl; cbn [length]; dlia | rewrite length_app, HlΓ, Hl; cbn [length]; dlia |
             rewrite length_app, HlΓ, Hl; cbn [length]; dlia | reflexivity].
        - intros hu r H' _ _ _ Hok' Hw'. cbv beta.
          assert (Hv : vat (evs ((Γ ++ [wsi (S n) Γ H cs (sRd (So i)) [] hu]) ++ [wsr (S n) Γ H cs (sRd (So i)) [] hu r]))
                         (2 * S n - 1) = r).
          { replace (2 * S n - 1) with (length (Γ ++ [wsi (S n) Γ H cs (sRd (So i)) [] hu])) by (rewrite length_app; cbn; lia).
            rewrite vat_snoc. reflexivity. }
          destruct (Nat.eqb_spec r kt) as [<- | Hne]; cbn [winv].
          + split; [lia |]. split; [rewrite length_app, Hl; cbn; lia |]. split; [exists v; exact Hw' |].
            split; [exact Hok' | exact Hv].
          + split; [lia |]. split; [rewrite length_app, Hl; cbn; lia |]. split; [exists v; exact Hw' | exact Hok'].
      Qed.

      (** ** Part 4. The five tail calls ([wcallT_*]), the update chosen by
          the call's kind *)

      (** Appending two slots keeps the values below. *)
      Lemma vat_ext2 (Γ : list (Slot VE VF)) s1 s2 p : p < length Γ -> vat (evs ((Γ ++ [s1]) ++ [s2])) p = vat (evs Γ) p.
      Proof. intros Hp. rewrite !evs_app, <- app_assoc. apply vat_app. rewrite length_evs. exact Hp. Qed.

      (** The acquire [wr owner_i (kt+1)], call [a] (the linearization
          point; [Hsi]).  Its in-edge reads the ticket at position [2a-1]. *)
      Lemma wcallT_A kt a v cs Γ H :
        2 <= a -> RunCtx k Γ H cs -> length cs = a -> WCalls kt a v cs -> SOK a Γ -> vat (evs Γ) (2 * a - 1) = kt ->
        RunCallOK IS RS GS k Pinit winv cs Γ H (sWr (So i) (kt + 1)) (seq 0 a) (fun _ => WX kt a)
          (wsi a Γ H cs (sWr (So i) (kt + 1)) (seq 0 a)) (wsr a Γ H cs (sWr (So i) (kt + 1)) (seq 0 a)).
      Proof.
        intros Ha Hc Hl Hw Hok Hk. pose proof (runctx_len k Γ H cs Hc) as HlΓ.
        apply (wcall kt a v winv cs Γ H (sWr (So i) (kt + 1)) (seq 0 a));
          [lia | intros _; lia | lia | exact Hc | exact Hw | exact Hok | | | | |].
        - unfold wopT. rewrite Hl, (wck_A a) by lia. reflexivity.
        - unfold wdixT. rewrite Hl, (wck_A a) by lia. reflexivity.
        - intros hu. apply (supd_A0 si tw Hsi i vx vy h a _ _ _ hu kt);
            [rewrite HlΓ, Hl; dlia | rewrite HlΓ, Hl; dlia | lia | reflexivity |].
          rewrite gvat_lt by lia. rewrite HlΓ, Hl. exact Hk.
        - intros hu r. apply (supd_resT si tw i vx vy h a _ _ _ hu (sWr (So i) (kt + 1)) r);
            [rewrite length_app, HlΓ, Hl; cbn [length]; dlia | | reflexivity].
          right; left. rewrite length_app, HlΓ, Hl; cbn [length]. replace ((2 * a + 1) / 2) with a by dlia.
          apply wck_A. lia.
        - intros hu r H' _ _ _ Hok' Hw'. cbn [winv]. split; [lia |]. split; [rewrite length_app, Hl; cbn [length]; lia |].
          split; [exists v; exact Hw' |]. split; [exact Hok' |]. rewrite vat_ext2 by lia. exact Hk.
      Qed.

      (** [wr x_i vx], call [a + 1]. *)
      Lemma wcallT_X kt a v cs Γ H :
        2 <= a -> RunCtx k Γ H cs -> length cs = a + 1 -> WCalls kt a v cs -> SOK a Γ -> vat (evs Γ) (2 * a - 1) = kt ->
        RunCallOK IS RS GS k Pinit winv cs Γ H (sWr (Sx i) vx) (seq 0 a) (fun _ => WY kt a)
          (wsi a Γ H cs (sWr (Sx i) vx) (seq 0 a)) (wsr a Γ H cs (sWr (Sx i) vx) (seq 0 a)).
      Proof.
        intros Ha Hc Hl Hw Hok Hk. pose proof (runctx_len k Γ H cs Hc) as HlΓ.
        apply (wcall kt a v winv cs Γ H (sWr (Sx i) vx) (seq 0 a));
          [lia | intros _; lia | lia | exact Hc | exact Hw | exact Hok | | | | |].
        - unfold wopT. rewrite Hl, wck_X. reflexivity.
        - unfold wdixT. rewrite Hl, wck_X. reflexivity.
        - intros hu. apply (supd_X0 si tw i vx vy h a _ _ _ hu); [rewrite HlΓ, Hl; dlia | rewrite HlΓ, Hl; dlia | reflexivity].
        - intros hu r. apply (supd_resT si tw i vx vy h a _ _ _ hu (sWr (Sx i) vx) r);
            [rewrite length_app, HlΓ, Hl; cbn [length]; dlia | | reflexivity].
          right; right; left. rewrite length_app, HlΓ, Hl; cbn [length]. replace ((2 * (a + 1) + 1) / 2) with (a + 1) by dlia.
          apply wck_X.
        - intros hu r H' _ _ _ Hok' Hw'. cbn [winv]. split; [lia |]. split; [rewrite length_app, Hl; cbn [length]; lia |].
          split; [exists v; exact Hw' |]. split; [exact Hok' |]. rewrite vat_ext2 by lia. exact Hk.
      Qed.

      (** [wr y_i vy], call [a + 2]. *)
      Lemma wcallT_Y kt a v cs Γ H :
        2 <= a -> RunCtx k Γ H cs -> length cs = a + 2 -> WCalls kt a v cs -> SOK a Γ -> vat (evs Γ) (2 * a - 1) = kt ->
        RunCallOK IS RS GS k Pinit winv cs Γ H (sWr (Sy i) vy) (seq 0 a) (fun _ => WR kt a)
          (wsi a Γ H cs (sWr (Sy i) vy) (seq 0 a)) (wsr a Γ H cs (sWr (Sy i) vy) (seq 0 a)).
      Proof.
        intros Ha Hc Hl Hw Hok Hk. pose proof (runctx_len k Γ H cs Hc) as HlΓ.
        apply (wcall kt a v winv cs Γ H (sWr (Sy i) vy) (seq 0 a));
          [lia | intros _; lia | lia | exact Hc | exact Hw | exact Hok | | | | |].
        - unfold wopT. rewrite Hl, wck_Y. reflexivity.
        - unfold wdixT. rewrite Hl, wck_Y. reflexivity.
        - intros hu. apply (supd_Y0 si tw i vx vy h a _ _ _ hu); [rewrite HlΓ, Hl; dlia | rewrite HlΓ, Hl; dlia | reflexivity].
        - intros hu r. apply (supd_resT si tw i vx vy h a _ _ _ hu (sWr (Sy i) vy) r);
            [rewrite length_app, HlΓ, Hl; cbn [length]; dlia | | reflexivity].
          right; right; right. rewrite length_app, HlΓ, Hl; cbn [length]. replace ((2 * (a + 2) + 1) / 2) with (a + 2) by dlia.
          apply wck_Y.
        - intros hu r H' _ _ _ Hok' Hw'. cbn [winv]. split; [lia |]. split; [rewrite length_app, Hl; cbn [length]; lia |].
          split; [exists v; exact Hw' |]. split; [exact Hok' |]. rewrite vat_ext2 by lia. exact Hk.
      Qed.

      (** The release read [rd owner_i], call [a + 3]; its response [v']
          becomes the release value of the machine state. *)
      Lemma wcallT_RR kt a v cs Γ H :
        2 <= a -> RunCtx k Γ H cs -> length cs = a + 3 -> WCalls kt a v cs -> SOK a Γ -> vat (evs Γ) (2 * a - 1) = kt ->
        RunCallOK IS RS GS k Pinit winv cs Γ H (sRd (So i)) [] (fun v' => WW kt a v')
          (wsi a Γ H cs (sRd (So i)) []) (wsr a Γ H cs (sRd (So i)) []).
      Proof.
        intros Ha Hc Hl Hw Hok Hk. pose proof (runctx_len k Γ H cs Hc) as HlΓ.
        apply (wcall kt a v winv cs Γ H (sRd (So i)) []); [lia | intros _; lia | lia | exact Hc | exact Hw | exact Hok | | | | |].
        - unfold wopT. rewrite Hl, wck_RR. reflexivity.
        - unfold wdixT. rewrite Hl, wck_RR. reflexivity.
        - intros hu. apply (supd_RR0 si tw i vx vy h a _ _ _ hu); [rewrite HlΓ, Hl; dlia | rewrite HlΓ, Hl; dlia | reflexivity].
        - intros hu r. apply (supd_RR1 si tw i vx vy h a _ _ _ hu r);
            [rewrite length_app, HlΓ, Hl; cbn [length]; dlia | rewrite length_app, HlΓ, Hl; cbn [length]; dlia | reflexivity].
        - intros hu r H' _ _ _ Hok' Hw'. cbn [winv]. split; [lia |]. split; [rewrite length_app, Hl; cbn [length]; lia |].
          split; [apply (wcalls_v i vx vy kt a v r); [lia | rewrite length_app, Hl; cbn [length]; lia | exact Hw'] |].
          split; [exact Hok' |]. split; [rewrite vat_ext2 by lia; exact Hk |].
          replace (2 * a + 7) with (length (Γ ++ [wsi a Γ H cs (sRd (So i)) [] hu])) by (rewrite length_app; cbn [length]; lia).
          rewrite vat_snoc. reflexivity.
      Qed.

      (** The release write [wr owner_i (v+1)], call [a + 4]; its in-edge
          reads the release value at position [2a+7]. *)
      Lemma wcallT_RW kt a v cs Γ H :
        2 <= a -> RunCtx k Γ H cs -> length cs = a + 4 -> WCalls kt a v cs -> SOK a Γ -> vat (evs Γ) (2 * a + 7) = v ->
        RunCallOK IS RS GS k Pinit winv cs Γ H (sWr (So i) (v + 1)) (seq 0 a ++ [a + 3]) (fun _ => WD)
          (wsi a Γ H cs (sWr (So i) (v + 1)) (seq 0 a ++ [a + 3])) (wsr a Γ H cs (sWr (So i) (v + 1)) (seq 0 a ++ [a + 3])).
      Proof.
        intros Ha Hc Hl Hw Hok Hv. pose proof (runctx_len k Γ H cs Hc) as HlΓ.
        apply (wcall kt a v winv cs Γ H (sWr (So i) (v + 1)) (seq 0 a ++ [a + 3]));
          [lia | intros _; lia | lia | exact Hc | exact Hw | exact Hok | | | | |].
        - unfold wopT. rewrite Hl, (wck_RW a (a + 4)) by lia. reflexivity.
        - unfold wdixT. rewrite Hl, (wck_RW a (a + 4)) by lia. reflexivity.
        - intros hu. apply (supd_RW0 si tw i vx vy h a _ _ _ hu v); [rewrite HlΓ, Hl; dlia | rewrite HlΓ, Hl; dlia | reflexivity |].
          rewrite gvat_lt by lia. rewrite HlΓ, Hl. replace (2 * (a + 4) - 1) with (2 * a + 7) by lia. exact Hv.
        - intros hu r. apply (supd_RW1 si tw i vx vy h a _ _ _ hu (sWr (So i) (v + 1)) r);
            [rewrite length_app, HlΓ, Hl; cbn [length]; dlia | rewrite length_app, HlΓ, Hl; cbn [length]; dlia | reflexivity].
        - intros hu r H' _ _ _ Hok' Hw'. cbn [winv]. exists kt, a, v. split; [lia |].
          split; [rewrite length_app, Hl; cbn [length]; lia |]. split; [exact Hw' | exact Hok'].
      Qed.

      (** ** Part 5. The return *)

      (** The footprint of a finished run: [cs] is the faa, [a - 1] spins
          and the five tail calls, with [τ := kt], [w := v] and the spins'
          handles as [hss]. *)
      Lemma wrshape_calls kt a v (cs : list (RCall ES)) :
        2 <= a -> length cs = a + 5 -> WCalls kt a v cs -> NoDup (map rc_h cs) ->
        WrShape wt i vx vy (map (fun c => Build_ThreadEvent wt (@InvEv ES (rc_h c) (rc_op c))) cs).
      Proof.
        intros Ha Hl Hw Hnd.
        destruct cs as [| c0 rest]; [cbn in Hl; lia |].
        assert (Hsplit : exists sp tl, rest = sp ++ tl /\ length sp = a - 1 /\ length tl = 5).
        { exists (firstn (a - 1) rest), (skipn (a - 1) rest). split; [symmetry; apply firstn_skipn |].
          cbn in Hl. rewrite length_firstn, length_skipn. lia. }
        destruct Hsplit as (sp & tl & -> & Hsp & Htl).
        destruct tl as [| cA [| cX [| cY [| cR [| cW [| c7 tl]]]]]]; cbn in Htl; try lia.
        assert (E0 : rc_op c0 = sFaa (Sn i) 2) by (rewrite (proj1 (Hw 0 c0 eq_refl)); reflexivity).
        assert (Ht : forall m x, nth_error [cA; cX; cY; cR; cW] m = Some x -> rc_op x = wopW kt a v (a + m)).
        { intros m x Hx. pose proof (nth_error_lt _ _ _ Hx) as Hm. cbn [length] in Hm.
          assert (Hn : nth_error (c0 :: sp ++ [cA; cX; cY; cR; cW]) (a + m) = Some x).
          { replace (a + m) with (S (length sp + m)) by lia. cbn [nth_error].
            rewrite nth_error_app2 by lia. replace (length sp + m - length sp) with m by lia. exact Hx. }
          exact (proj1 (Hw (a + m) x Hn)). }
        assert (EA : rc_op cA = sWr (So i) (kt + 1)).
        { rewrite (Ht 0 cA eq_refl). unfold wopT. rewrite Nat.add_0_r, (wck_A a) by lia. reflexivity. }
        assert (EX : rc_op cX = sWr (Sx i) vx) by (rewrite (Ht 1 cX eq_refl); unfold wopT; rewrite wck_X; reflexivity).
        assert (EY : rc_op cY = sWr (Sy i) vy) by (rewrite (Ht 2 cY eq_refl); unfold wopT; rewrite wck_Y; reflexivity).
        assert (ER : rc_op cR = sRd (So i)) by (rewrite (Ht 3 cR eq_refl); unfold wopT; rewrite wck_RR; reflexivity).
        assert (EW : rc_op cW = sWr (So i) (v + 1)).
        { rewrite (Ht 4 cW eq_refl). unfold wopT. rewrite (wck_RW a (a + 4)) by lia. reflexivity. }
        assert (Hs : forall x, In x sp -> rc_op x = sRd (So i)).
        { intros x Hx. apply In_nth_error in Hx as (j & Hj). pose proof (nth_error_lt _ _ _ Hj) as Hjl.
          rewrite (proj1 (Hw (S j) x ltac:(cbn [nth_error]; rewrite nth_error_app1 by lia; exact Hj))).
          unfold wopT. rewrite (wck_S a (S j)) by lia. reflexivity. }
        exists kt, v, (rc_h c0), (map rc_h sp), (rc_h cA), (rc_h cX), (rc_h cY), (rc_h cR), (rc_h cW).
        split; [destruct sp as [| x sp]; [cbn in Hsp; lia | intros E; discriminate E] |].
        split; [cbn [map] in Hnd; rewrite map_app in Hnd; cbn [map] in Hnd; exact Hnd |].
        cbn [map]. rewrite map_app. cbn [map]. rewrite E0, EA, EX, EY, ER, EW. unfold IE. f_equal. f_equal.
        rewrite map_map. apply map_ext_in. intros x Hx. rewrite (Hs x Hx). reflexivity.
      Qed.

      (** The return: the response of the release write carries [KLin],
          hence [Qsl]; the footprint is the run's invocations. *)
      Lemma wclose kt a v cs Γ H :
        RunCtx k Γ H cs -> 2 <= a -> length cs = a + 5 -> WCalls kt a v cs -> SOK a Γ ->
        Close IS RS GS k Pinit (fun r => Qsl si k wop0 r) tt Γ H /\ Osl tw wt wop0 h (own_invs Γ).
      Proof.
        intros Hc Ha Hl Hw Hok. pose proof (runctx_len k Γ H cs Hc) as HlΓ.
        destruct (runctx_store k Γ H cs Hc) as (_ & Hall & Hnd).
        split.
        - apply (close_done IS RS GS k Pinit (fun r => Qsl si k wop0 r) tt Γ H
                   (fun d => if Nat.eqb d (2 * a + 9) then KLin si tw i vx vy h else fun _ => True) (fun _ => True) Hall).
          constructor.
          + intros d sd Hd s _ Hp. rewrite (Hok d sd Hd) in Hp. cbn [wslot sl_post] in Hp.
            destruct (Nat.eqb_spec d (2 * a + 9)) as [-> | _]; [| exact Logic.I].
            replace ((2 * a + 9) / 2) with (a + 4) in Hp by dlia. replace ((2 * a + 9) mod 2) with 1 in Hp by dlia.
            rewrite (wck_RW a (a + 4)) in Hp by lia. exact Hp.
          + intros s _ _. exact Logic.I.
          + intros d g sg Hd Hg Hnb. destruct (Nat.eqb_spec d (2 * a + 9)) as [-> | _]; [| apply Stable_true].
            rewrite (Hok g sg Hg). cbn [wslot sl_guar].
            destruct (wguar_cases si tw i vx vy h (wck a (g / 2)) (g mod 2)) as [-> | ((Hgs & Er) & ->)];
              [exact (klin_stable_f si tw i vx vy h) |].
            exfalso. apply Hnb. pose proof (nth_error_lt _ _ _ Hg) as Hgl.
            destruct Hgs as [Ec | Ec]; pose proof (wck_inv a (g / 2) _ Ec) as Ic; cbv beta iota in Ic.
            * assert (Eg : g = 2 * a) by dlia. subst g.
              eapply wbefore_acq; [exact Hc | exact Hw | lia | lia | lia].
            * assert (Eg : g = 2 * (a + 4)) by dlia. subst g. replace (2 * a + 9) with (S (2 * (a + 4))) by lia.
              eapply wbefore_res; [exact Hc | lia].
          + intros g sg _. apply Stable_true.
          + intros d. destruct (Nat.eqb d (2 * a + 9)); [exact (klin_stable_r si tw i vx vy h) | apply Stable_true].
          + apply Stable_true.
          + intros s _ _ Hfin.
            destruct (nth_error cs (a + 4)) as [c4 |] eqn:E4; [| apply nth_error_None in E4; lia].
            destruct (runctx_res_at k Γ H cs (a + 4) c4 Hc E4) as (sr & r & Hsr & Hev).
            pose proof (Hfin (S (2 * (a + 4))) sr Hsr ltac:(unfold is_response; rewrite Hev; exact Logic.I)) as Hk.
            replace (S (2 * (a + 4))) with (2 * a + 9) in Hk by lia. rewrite Nat.eqb_refl in Hk.
            destruct Hk as (A & Pf & P & Hp & Hli & Hr). exists A, Pf, P. split; [exact Hp |]. right. auto.
        - rewrite (own_invs_run k Γ H cs Hc). split; [reflexivity |]. exact (wrshape_calls kt a v cs Ha Hl Hw Hnd).
      Qed.

      (** ** Part 6. Every machine step satisfies [RunStepOK] *)
      Lemma wstep_ok st cs Γ H :
        RunCtx k Γ H cs -> winv st cs Γ H ->
        RunStepOK IS RS GS k Pinit winv
          (fun r Γ' H' => Close IS RS GS k Pinit (fun r => Qsl si k wop0 r) r Γ' H' /\ Osl tw wt wop0 h (own_invs Γ'))
          cs Γ H (wnext i vx vy st).
      Proof.
        intros Hc Hi. destruct st as [| kt n | kt a | kt a | kt a | kt a | kt a v |]; cbn [winv] in Hi; cbn [wnext RunStepOK].
        - destruct Hi as [-> ->]. eexists _, _. exact (wcall0 [] [] H Hc eq_refl eq_refl).
        - destruct Hi as (Hn & Hl & (v & Hw) & Hok). eexists _, _. exact (wcallS kt n v cs Γ H Hn Hc Hl Hw Hok).
        - destruct Hi as (Ha & Hl & (v & Hw) & Hok & Hk). eexists _, _. exact (wcallT_A kt a v cs Γ H Ha Hc Hl Hw Hok Hk).
        - destruct Hi as (Ha & Hl & (v & Hw) & Hok & Hk). eexists _, _. exact (wcallT_X kt a v cs Γ H Ha Hc Hl Hw Hok Hk).
        - destruct Hi as (Ha & Hl & (v & Hw) & Hok & Hk). eexists _, _. exact (wcallT_Y kt a v cs Γ H Ha Hc Hl Hw Hok Hk).
        - destruct Hi as (Ha & Hl & (v & Hw) & Hok & Hk). eexists _, _. exact (wcallT_RR kt a v cs Γ H Ha Hc Hl Hw Hok Hk).
        - destruct Hi as (Ha & Hl & Hw & Hok & _ & Hv). eexists _, _. exact (wcallT_RW kt a v cs Γ H Ha Hc Hl Hw Hok Hv).
        - destruct Hi as (kt & a & v & Ha & Hl & Hw & Hok). exact (wclose kt a v cs Γ H Hc Ha Hl Hw Hok).
      Qed.
    End Call.

    (** ** Part 7. The derivation, and its lift to [EIhlv] *)

    (** The write of [fW i vx vy] by its writer [tw i]: a syntactic
        derivation through [sltk_write_run_provable] (hence
        [run_method_provable], [rp_run], [RProvable_coind]), over
        [VE := EIhl δS], with the frozen [Isl], [Rsl], [Gsl], [Osl] and the
        postcondition [Qsl] of [RelaxedHoareSLTKInv], for any number of
        spins.  Premise: [Hsi] ([slx ⊆ si]). *)
    Theorem write_provable :
      MethodProvable IS RS GS (M2w si tw) (tw i) (fW i vx vy) (fun h => Osl tw (tw i) (fW i vx vy) h)
        (fun h r => Qsl si (tw i, h) (fW i vx vy) r).
    Proof.
      apply (sltk_write_run_provable si tw i vx vy winv).
      - intros h. cbn. split; reflexivity.
      - intros h st cs Γ H Hc Hi. exact (wstep_ok h st cs Γ H Hc Hi).
    Qed.

    (** The same derivation over [EIhlv δS = Log (EIhl δS)]
        ([RelaxedHoareLog.methodprovable_lift] with [J := LogOK δS]). *)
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
               IS RS GS (M2w si tw) t (fW i vx vy) _ _ (sltk_write_other_provable si tw t i vx vy Hne)).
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
      this file and the side fields of [RelaxedHoareSLTKInv] (over
      [EIhl δS]) instantiate [RelaxedHoareLog.rlhl2_eihlv_of_provable] for
      the guarded module [M2w si tw], for every [si ⊇ slx]. *)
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
End RelaxedHoareSLTKWrite.
