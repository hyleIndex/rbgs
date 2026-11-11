(** * RelaxedHoareSLTKWriteKit: the slot kit of the RLHL derivation of the
      SeqLock writer of Fig. 4 (ticket lock inlined) over per-instance LRA
      memory with fetch-and-add

    Plan: [.rocq-review/tasks/RLHL-seqlock-ticket-lra.md] §2.10 (and
    §2.2-§2.8 for what it uses), §4 step 5.  The writer derivation is
    split into this kit (calls, dag, assertions, slots, updates) and
    [RelaxedHoareSLTKWrite] (the machine and the method derivation).  Of
    the example files the kit imports [RelaxedHoareSLTKProg] and
    [RelaxedHoareSLTKInv], and [RelaxedHoareSLTKWrite] imports these and
    the kit (no InvLog), like [RelaxedHoareSLLRAWrite]; so the writer is
    built before the TK InvLog (plan §4).

    The writer [wnext i vx vy] of [RelaxedHoareSLTKProg], with call
    indices ([a] = index of the acquire = 1 + number of spins, [a ≥ 2]
    in every run; [wnext_tags] gives the ops and tags):
    - 0: [faa next_i 2], untagged;
    - 1 .. a-1: the spins [rd owner_i], untagged;
    - a: the acquire [wr owner_i (k+1)], tag [seq 0 a];
    - a+1, a+2: [wr x_i vx], [wr y_i vy], tag [seq 0 a];
    - a+3: the release read [rd owner_i], untagged;
    - a+4: the release write [wr owner_i (v+1)], tag [seq 0 a ++ [a+3]].
    Call [c] has its invocation slot at position [2c] and its response
    slot at [2c+1].  The linearization point is the emission of the
    acquire ([isl_wr_lp]).

    ** Contents
    - Part 1 (pure): the call kinds [WC] and [wck a c] ([CF] faa, [CS]
      spin, [CA] acquire, [CX], [CY] data writes, [CRR] release read,
      [CRW] release write), [wck_inv] and the forward lemmas, [wck_grow]
      (below the acquire the kind does not depend on [a]); the slot kinds
      [WK]; the fact-carrying in-edges [FE], the in-edge kinds [win_k] and
      the post kinds [wpost_k], which are the table of plan §2.10;
      [win_fe], [fe_props].
    - Part 2: [wopT], [wdixT], [WCallsT] (the calls of a run are the first
      calls of [wnext]), [wcalls_snoc], [wcalls_change], [wcalls_grow],
      [wcalls_v]; [wnsi]: every pair of invocations of a write is ordered
      by [sindep] except a data write and the younger release read
      ([wr_xy_rr_cross]); its proof uses [faa_not_sindep_l],
      [sindep_same_loc], [wr_wr_blocking] and [rd_wr_blocking].
    - Part 3: the assertions [WStart] (the start), [WP] (kind [WKP]: holder
      from the faa on, at [ls_inv], two pending writes of [owner_i]),
      [WS1 hs] ([WKS1]: a spin's record holds [owner_i]), [WS2 o] ([WKS2]:
      [owner_i = o]), [AW v bx by] ([WKW], SLLRA's, with [owner_i]),
      [WR1 hr], [WR2 u] (the release read), [KLin] ([WKL]), with [KGh] and
      [KTwo]; the frame guarantee [GF] ([owner_i] unchanged, [x_i]/[y_i]
      unchanged or set to [vx]/[vy], pending writes of [owner_i] kept;
      [next_i] free, so the faa slot uses it).  Every kind is stable under
      [Rsl k] and under [GF] ([wka_stable_r], [wka_stable_f]); [WStart]
      under [Rsl k] only.
    - Part 4: the slots [wslot a L j ev] (start [wstart j]; in-edges
      [win (wck a (j/2)) (j mod 2) L j ev]; post [wpost ...]; guarantee
      [wguar ...]: [Gsl k] at the acquire and at the release write, [GF]
      elsewhere) and [SlotsOK a Γ].  No functional extensionality: [a]
      occurs only in the closed subterm [wck a (j/2)], so [wslot_mono] is
      a rewrite; [slotsok_grow] is the regrowth of the slots from [n] to
      [S n] in the spin loop; [wslot_app], [slotsok_app] (a slot reads the
      events below its position only, through [gvat]).
    - Part 5: the dag of a run ([wdp_inv] (F2), [wdp_dix] (F3), [wdp_res],
      [hat_pair]); [kin_edge] (every fact-carrying in-edge is a [dprec]
      edge); the order facts (B0) [wbefore0], (Bacq) [wbefore_acq], (Bpre)
      [wbefore_pre], (Brw) [wbefore_rw], (Bres) [wbefore_res].
    - Part 6: [est_in] (on every fact-carrying edge the post of the source
      implies the in-edge; every [WKW] parameter reads the same absolute
      position [2a-1], the last spin's response) and [wnew] (one lemma for
      every [NewSlotOK]).
    - Part 7: the event updates [updF] (the faa, [isl_faa]), [updS] and
      [updSr] (a spin: [isl_inv_noreg], [read_inv_mine],
      [eihl_mine_res]), [updA] (the acquire: [isl_wr_lp], readiness by
      [ready_write], premise [Hsi]; [holder_inv_even]), [upd_data]
      ([isl_wr_data]), [updRR] and [updRRr] (the release read:
      [isl_inv_noreg], [coup_lin_write]), [updRW] (the release write:
      [isl_wr_rel] with [w := u]; [AW v true true] gives [owner_i = v+1]
      with [v] even, [WR2 u] gives [owner_i = u], so [u = v+1] is odd),
      [upd_res].
    - Part 8: the updates in slot form ([SUpd], [supd_eq]): [supd_F0],
      [supd_S0], [supd_S1], [supd_A0], [supd_X0], [supd_Y0], [supd_RR0],
      [supd_RR1], [supd_RW0], [supd_RW1], [supd_resT].

    ** The order facts and the tags they use
    - (Bpre) every slot below the acquire precedes it: invocations by
      (F2) ([faa_not_sindep_l]; same location for the spins), responses by
      the acquire's tag [seq 0 a] (F3).  Every spin entry of the tag is
      used: it orders that spin's response, whose in-edge [WKS1] contains
      [KHeld (q = w)], before the acquire, which moves [owner_i].  The
      faa entry orders position 1 (the faa's response), whose in-edge is
      [True].
    - (Brw) every slot below the release write except the floating
      responses [2a+1], [2a+3], [2a+5] precedes it: through (Bpre) and the
      acquire; (F2) from [wr x], [wr y] (wr-wr) and the release read (same
      location); (F3) from the release read's response (tag entry
      [a+3]).
    - [kin_edge] uses the acquire's entry [a-1] (the last spin's response,
      which carries the ticket) and the release write's entry [a+3].

    ** The own-interference premises of [wnew]
    Every assertion kind is [GF]-stable, so the premises against [GF]
    slots hold without the order; they are genuine for an own slot that
    is not before the edge's source (for example a spin's response
    against the next spin's edge, the responses of the acquire and of the
    data writes, and the release read, which may pass the data writes).
    The premises against the two [Gsl k] slots and against the start are
    refuted by the order: past the acquire every fact-carrying edge
    starts at or after it (Bacq); into
    the release write's response the source is the release write itself;
    at the acquire every older slot precedes it (Bpre); at the release
    write the older slots not before it are [2a+1], [2a+3], [2a+5], whose
    in-edges are [True] (Brw); the faa precedes every slot (B0).  [wnew]
    has no [NoLoop] premise: every value an in-edge reads is at a fixed
    position, [2a-1] (the last spin's response) or [2a+7] (the release
    read's response).

    ** Changes from [RelaxedHoareSLLRAWrite] (Parts 2-5 there)
    - Slots are indexed by call kind ([wck a (j/2)], [j mod 2]) over a
      symbolic acquire index [a] (SLLRA: positions 0-9 by [match]); the
      in-edges and posts are [win_k]/[wpost_k] (SLLRA: [kin]/[kpost]).
    - New kinds and updates: the faa ([updF]), the spins ([updS],
      [updSr]), the release read ([updRR], [updRRr]).  SLLRA's [upd0]
      (the opening [rd Sq_i]) has no counterpart; its [upd1] is [updSr],
      [upd2] is [updA], [upd4] is [updRW] (on [isl_wr_rel]).
    - [KTwo] after the faa: the two pending writes of [owner_i] are the
      acquire and the release write, distinct by their handles [hA ≠ hW]
      (NoDup of [WrShape]); the prophesied ticket and release value may
      give the same operation (SLLRA derived distinctness from
      [v+1 ≠ v+2]).
    - [GF] is over [owner_i] and leaves [next_i] free.

    ** K / S / P / R
    - K: all 91 [Lemma]/[Theorem] results of this file are closed under
      the global context ([Print Assumptions], Rocq 9.2.0, 2026-11-10),
      among them [wslot_mono], [slotsok_grow], [slotsok_app], [wnsi],
      [kin_edge], [wbefore0], [wbefore_acq], [wbefore_pre], [wbefore_rw],
      [wbefore_res], [wnew], [updF], [updS], [updSr], [updA], [upd_data],
      [updRR], [updRRr], [updRW] and [upd_res].  No axiom (no functional
      extensionality), no [vm_compute]/[native_compute].  The kit is used
      by [RelaxedHoareSLTKWrite].
    - S: every statement is for every [si], [tw], [i], [vx], [vy] and call
      handle [h]; [updA] and the [supd_A0] wrapper for every [si ⊇ slx]
      ([Hsi]).  Over [EIhl δS] with the [Isl]/[Rsl]/[Gsl] of
      [RelaxedHoareSLTKInv].  Scope (plan §3):
      - underlay: LRA of trace.tex Ex. ex:local-ra with fetch-and-add, a
        sequential, multi-copy-atomic register file with the relation
        [sindep]; it is the tensor ⊗_i LRA[{next_i, owner_i, x_i, y_i}]
        with [Local] modes, encoded as one signature;
      - overlay: [EI δF];
      - each SeqLock has one writer thread (P1, the guard of [M2w]); under
        [Isl] an instance has at most one [Holder], a write that has
        emitted its faa and has a write of [owner_i] pending
        ([RelaxedHoareSLTKInv.holder_unique]);
      - the slots, the dag facts and the updates cover every number of
        spins ([a] symbolic); [RelaxedHoareSLTKProg.wr_prod2] produces two
        spins at the program level;
      - the tags are the paper's dependency policy applied to the inlined
        body of decision 1, written by hand: [wdixT] (the table of plan
        §1.4).
    - P: paper (the PLDI draft at
      [async-ccal/POPL2027/relaxed linearizability/PLDI]; line numbers of
      2026-11-10): Fig. 4 (figures/OverviewComposition.tex l.24-36), with
      the ticket lock of implex.tex §6.3 (l.228-239) inlined; the
      dependency policy, Appendix/implementation-details.tex l.99-111
      (writes control-ordered, reads not), with κ per method body
      (l.298-303), and the tags are this policy applied to the inlined
      body; LRA, trace.tex Ex. ex:local-ra (l.248-255).  The paper's LRA
      is over the register specification of Ex. ex:mem-cell (l.72-83),
      with [rd] and [wrt]; fetch-and-add is an operation of RCMem
      (l.198-206).  This development adds fetch-and-add to LRA as a [δS]
      case, with I_RA unchanged and mode [Local].  The proof pattern is
      RLHL's rely/guarantee with the ghost frontier, in the run-interpreter
      form of [RelaxedHoareRun].
    - R: the writer kit of the groundwork for reviewer W1 (the abstract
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

Import ListNotations.

Module RelaxedHoareSLTKWriteKit.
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

  (** ** Part 1. Call kinds, slot kinds and fact-carrying edges (pure)

      Call [c] of a write whose acquire is call [a] (so [a - 1 ≥ 1]
      spins) has kind [wck a c]: [CF] (the faa, call 0), [CS] (a spin,
      calls [1 .. a-1]), [CA] (the acquire), [CX], [CY] (the data
      writes), [CRR] (the release read), [CRW] (the release write).  The
      parameter [a] enters a slot only through [wck a (j / 2)]. *)

  Inductive WC : Type := CF | CS | CA | CX | CY | CRR | CRW.

  Definition wck (a c : nat) : WC :=
    if c =? 0 then CF else if c <? a then CS else
    match c - a with 0 => CA | 1 => CX | 2 => CY | 3 => CRR | _ => CRW end.

  Lemma wck_inv a c x :
    wck a c = x ->
    match x with
    | CF => c = 0 | CS => 1 <= c /\ c < a | CA => 1 <= c /\ c = a | CX => c = a + 1
    | CY => c = a + 2 | CRR => c = a + 3 | CRW => a + 4 <= c
    end.
  Proof.
    unfold wck. intros <-. destruct (Nat.eqb_spec c 0) as [-> | H0]; [cbn; reflexivity |].
    destruct (Nat.ltb_spec c a) as [Hl | Hl]; [cbn; lia |].
    destruct (c - a) as [| [| [| [| m]]]] eqn:E; cbn; lia.
  Qed.

  Lemma wck_F a : wck a 0 = CF.
  Proof. reflexivity. Qed.

  Lemma wck_S a c : 1 <= c -> c < a -> wck a c = CS.
  Proof.
    intros H1 H2. unfold wck. rewrite (proj2 (Nat.eqb_neq c 0)) by lia. rewrite (proj2 (Nat.ltb_lt c a)) by lia.
    reflexivity.
  Qed.

  Lemma wck_ge a c :
    1 <= c -> a <= c -> wck a c = match c - a with 0 => CA | 1 => CX | 2 => CY | 3 => CRR | _ => CRW end.
  Proof.
    intros H1 H2. unfold wck. rewrite (proj2 (Nat.eqb_neq c 0)) by lia. rewrite (proj2 (Nat.ltb_ge c a)) by lia.
    reflexivity.
  Qed.

  Lemma wck_A a : 1 <= a -> wck a a = CA.
  Proof. intros H. rewrite wck_ge by lia. rewrite Nat.sub_diag. reflexivity. Qed.

  Lemma wck_X a : wck a (a + 1) = CX.
  Proof. rewrite wck_ge by lia. replace (a + 1 - a) with 1 by lia. reflexivity. Qed.

  Lemma wck_Y a : wck a (a + 2) = CY.
  Proof. rewrite wck_ge by lia. replace (a + 2 - a) with 2 by lia. reflexivity. Qed.

  Lemma wck_RR a : wck a (a + 3) = CRR.
  Proof. rewrite wck_ge by lia. replace (a + 3 - a) with 3 by lia. reflexivity. Qed.

  Lemma wck_RW a c : a + 4 <= c -> wck a c = CRW.
  Proof.
    intros H. rewrite wck_ge by lia. replace (c - a) with (S (S (S (S (c - a - 4))))) by lia. reflexivity.
  Qed.

  (** Below the acquire, the kind does not depend on [a]: the regrowth
      of the slots in the spin loop. *)
  Lemma wck_grow a c : c < a -> wck a c = wck (S a) c.
  Proof.
    intros H. destruct (Nat.eq_dec c 0) as [-> | H0]; [reflexivity |]. rewrite !wck_S by lia. reflexivity.
  Qed.

  (** The kinds of slot assertions (interpreted by [wka] in Part 3). *)
  Inductive WK : Type :=
  | WKT                              (* True *)
  | WKP                              (* after the faa: holder, at ls_inv, two pending wr owner *)
  | WKS1 (hs : nat)                  (* after a spin's emission: its record is owner *)
  | WKS2 (o : nat)                   (* after a spin's response o: owner = o *)
  | WKW (v : nat) (bx by_ : bool)    (* after the acquire wr owner (v+1) *)
  | WKR1 (hr : nat)                  (* after the release read's emission *)
  | WKR2 (u : nat)                   (* after its response u: owner = u *)
  | WKL.                             (* linearized *)

  Lemma wk_triv (x : WK) : x = WKT \/ x <> WKT.
  Proof. destruct x; [left; reflexivity | right; discriminate ..]. Qed.

  (** The in-edges that carry a fact, for a slot of kind [c] and parity
      [r] at position [j] (plan §2.10). *)
  Definition FE (c : WC) (r j d : nat) : Prop :=
    match c, r with
    | CS, 0 => d = j - 2
    | CS, _ => d = j - 1
    | CA, 0 => d = j - 1
    | CX, 0 => d = j - 2
    | CY, 0 => d = j - 2
    | CRR, 0 => d = j - 6
    | CRR, _ => d = j - 1
    | CRW, 0 => d = j - 4 \/ d = j - 1
    | CRW, _ => d = j - 1
    | _, _ => False
    end.

  (** The in-edge kind from position [d] into the slot at position [j]
      with event [ev], appended after the events [L].  [L] is read only
      below [j] ([gvat]); every [WKW] edge reads position [2a - 1], the
      last spin's response. *)
  Definition win_k (c : WC) (r : nat) (L : list (TaggedEvent E_L)) (j : nat) (ev : TaggedEvent E_L) (d : nat) : WK :=
    match c, r with
    | CS, 0 => if d =? j - 2 then WKP else WKT
    | CS, _ => if d =? j - 1 then WKS1 (evh ev) else WKT
    | CA, 0 => if d =? j - 1 then WKS2 (gvat L j (j - 1)) else WKT
    | CX, 0 => if d =? j - 2 then WKW (gvat L j (j - 3)) false false else WKT
    | CY, 0 => if d =? j - 2 then WKW (gvat L j (j - 5)) true false else WKT
    | CRR, 0 => if d =? j - 6 then WKW (gvat L j (j - 7)) false false else WKT
    | CRR, _ => if d =? j - 1 then WKR1 (evh ev) else WKT
    | CRW, 0 => if d =? j - 4 then WKW (gvat L j (j - 9)) true true else if d =? j - 1 then WKR2 (gvat L j (j - 1)) else WKT
    | CRW, _ => if d =? j - 1 then WKL else WKT
    | _, _ => WKT
    end.

  (** The postcondition kind of the slot. *)
  Definition wpost_k (c : WC) (r : nat) (L : list (TaggedEvent E_L)) (j : nat) (ev : TaggedEvent E_L) : WK :=
    match c, r with
    | CF, 0 => WKP
    | CS, 0 => WKS1 (evh ev)
    | CS, _ => WKS2 (evv ev)
    | CA, 0 => WKW (gvat L j (j - 1)) false false
    | CX, 0 => WKW (gvat L j (j - 3)) true false
    | CY, 0 => WKW (gvat L j (j - 5)) true true
    | CRR, 0 => WKR1 (evh ev)
    | CRR, _ => WKR2 (evv ev)
    | CRW, _ => WKL
    | _, _ => WKT
    end.

  Lemma win_fe c r L j ev d : win_k c r L j ev d <> WKT -> FE c r j d.
  Proof.
    unfold win_k, FE. intros Hne.
    destruct c; destruct r as [| r]; try (exfalso; apply Hne; reflexivity);
      repeat match type of Hne with
             | context [?x =? ?y] => destruct (Nat.eqb_spec x y); cbn in Hne
             end;
      first [exfalso; apply Hne; reflexivity | auto].
  Qed.

  (** Order facts on the fact-carrying edges: the source precedes the
      target; past the acquire every source is at or after the acquire;
      into a response, the source is its invocation. *)
  Lemma fe_props a n d :
    1 <= a -> FE (wck a (n / 2)) (n mod 2) n d ->
    d < n /\ (2 * a < n -> 2 * a <= d) /\ (n mod 2 = 1 -> d = n - 1).
  Proof.
    intros Ha. revert d.
    destruct (wck a (n / 2)) eqn:Ek; pose proof (wck_inv a (n / 2) _ Ek) as Ic; cbv beta iota in Ic;
      destruct (n mod 2) as [| [| r]] eqn:Er; cbn [FE]; intros d Hfe; try contradiction; try (exfalso; dlia); dlia.
  Qed.

  Section Write.
    Context (si : FOp -> FOp -> Prop) (tw : nat -> tid).

    (** The overlay relation contains every cross-instance pair; used only
        at the linearization point ([updA], through [isl_wr_lp]). *)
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

    (** ** Part 2. The calls of the writer and their order *)

    (** The operation and the tag indices of call [c] of the writer with
        ticket [kt], acquire index [a] and release-read value [v]
        ([wnext], [wnext_tags]). *)
    Definition wopT (kt a v c : nat) : SOp :=
      match wck a c with
      | CF => sFaa (Sn i) 2
      | CS | CRR => sRd (So i)
      | CA => sWr (So i) (kt + 1)
      | CX => sWr (Sx i) vx
      | CY => sWr (Sy i) vy
      | CRW => sWr (So i) (v + 1)
      end.

    Definition wdixT (a c : nat) : list nat :=
      match wck a c with CA | CX | CY => seq 0 a | CRW => seq 0 a ++ [a + 3] | _ => [] end.

    (** The calls [cs] of a run of the writer are its first calls. *)
    Definition WCallsT (kt a v : nat) (cs : list (RCall ES)) : Prop :=
      forall c x, nth_error cs c = Some x -> rc_op x = wopT kt a v c /\ rc_dix x = wdixT a c.

    Lemma wcalls_snoc kt a v (cs : list (RCall ES)) hu op dix :
      WCallsT kt a v cs -> op = wopT kt a v (length cs) -> dix = wdixT a (length cs) ->
      WCallsT kt a v (cs ++ [@mkRCall ES hu op dix]).
    Proof.
      intros Hw Ho Hd c x Hc. destruct (nth_error_snoc_cases _ _ _ _ Hc) as [(_ & Hc') | (-> & ->)]; [exact (Hw c x Hc') |].
      split; [exact Ho | exact Hd].
    Qed.

    (** Before the acquire, the calls depend neither on the ticket nor on
        the release value, and they stay calls of a later acquire index. *)
    Lemma wcalls_change kt a v kt' v' (cs : list (RCall ES)) :
      length cs <= a -> WCallsT kt a v cs -> WCallsT kt' a v' cs.
    Proof.
      intros Hl Hw c x Hc. destruct (Hw c x Hc) as [Ho Hd]. split; [| exact Hd]. rewrite Ho. unfold wopT.
      pose proof (nth_error_lt _ _ _ Hc) as Hc'.
      destruct (Nat.eq_dec c 0) as [-> | H0]; [reflexivity |]. rewrite (wck_S a c) by lia. reflexivity.
    Qed.

    Lemma wcalls_grow kt a v (cs : list (RCall ES)) :
      length cs <= a -> WCallsT kt a v cs -> WCallsT kt (S a) v cs.
    Proof.
      intros Hl Hw c x Hc. destruct (Hw c x Hc) as [Ho Hd]. pose proof (nth_error_lt _ _ _ Hc) as Hc'.
      rewrite Ho, Hd. unfold wopT, wdixT. rewrite <- (wck_grow a c) by lia.
      destruct (Nat.eq_dec c 0) as [-> | H0]; [split; reflexivity |]. rewrite (wck_S a c) by lia. split; reflexivity.
    Qed.

    (** The release value matters only for the release write. *)
    Lemma wcalls_v kt a v v' (cs : list (RCall ES)) :
      1 <= a -> length cs <= a + 4 -> WCallsT kt a v cs -> WCallsT kt a v' cs.
    Proof.
      intros Ha Hl Hw c x Hc. destruct (Hw c x Hc) as [Ho Hd]. split; [| exact Hd]. rewrite Ho. unfold wopT.
      pose proof (nth_error_lt _ _ _ Hc) as Hc'.
      destruct (wck a c) eqn:E; try reflexivity. pose proof (wck_inv a c _ E) as I. cbv beta iota in I. lia.
    Qed.

    (** Every pair of invocations of a write is ordered by the underlay
        relation, except a data write and the younger release read
        ([wr_xy_rr_cross]). *)
    Lemma wnsi kt a v c' c :
      c' < c -> ~ ((wck a c' = CX \/ wck a c' = CY) /\ wck a c = CRR) ->
      ~ sindep (wopT kt a v c') (wopT kt a v c).
    Proof.
      intros Hlt. unfold wopT.
      destruct (wck a c') eqn:E1; destruct (wck a c) eqn:E2; intros Hx;
        pose proof (wck_inv a c' _ E1) as I1; pose proof (wck_inv a c _ E2) as I2; cbv beta iota in I1, I2;
        first [ exfalso; lia
              | exfalso; apply Hx; split; [first [left; reflexivity | right; reflexivity] | reflexivity]
              | apply faa_not_sindep_l; reflexivity
              | apply sindep_same_loc; reflexivity
              | apply wr_wr_blocking; reflexivity
              | apply rd_wr_blocking; reflexivity ].
    Qed.

    Section Call.
      Context (h : nat).
      Local Abbreviation k := (@pair tid (handle FS) wt h).
      Local Abbreviation Pinit := (PostInvoke IS k wop0 (Osl tw wt wop0 h)).

      (** ** Part 3. The slot assertions and their stability *)

      (** [k]'s ghost entries are exactly the invocations [L]. *)
      Definition KGh (L : list (ThreadEvent ES)) : Assn VE VF := fun s =>
        forall e : ScheduledEvent ES FS, se_owner e = k -> (In e (ps_ghost s) <-> exists ev, In ev L /\ e = Build_ScheduledEvent k ev).

      (** The start of the first call: [k] is at [ls_inv], and its ghost
          entries are its footprint. *)
      Definition WStart : Assn VE VF := fun s =>
        KLook si k (@ls_inv FS wop0) s /\ exists evs, Osl tw wt wop0 h evs /\ KGh evs s.

      (** [k] owns two distinct pending writes of [owner_i]. *)
      Definition KTwo : Assn VE VF := fun s =>
        exists e1 e2 : ScheduledEvent ES FS, e1 <> e2 /\ In e1 (ps_ghost s) /\ In e2 (ps_ghost s) /\ se_owner e1 = k /\ se_owner e2 = k /\
          isWrSo i (gop si e1) /\ isWrSo i (gop si e2).

      (** [k] has linearized (at [ls_lini]) and its record is in the
          abstract history. *)
      Definition KLin : Assn VE VF := fun s =>
        exists A Pf P, ps_poss s = POk (A, Pf) P /\ lin_lookup k (@ls_lini FS wop0) P /\
          In (@RelaxedTraceLin.Build_Op FS k wop0 tt) Pf.

      (** After the faa ([WKP]): [k] holds instance [i], is at [ls_inv] and
          owns two pending writes of [owner_i]. *)
      Definition WP : Assn VE VF := fun s =>
        KHeld si i k (fun _ _ _ _ => True) s /\ KLook si k (@ls_inv FS wop0) s /\ KTwo s.

      (** After a spin's emission ([WKS1 hs]): its record holds [owner_i]. *)
      Definition WS1 (hs : nat) : Assn VE VF := fun s =>
        exists w, KMine si (wt, hs) (@RelaxedTraceLin.Build_Op ES (wt, hs) (sRd (So i)) w) s /\
          KHeld si i k (fun q _ _ _ => q = w) s /\ KLook si k (@ls_inv FS wop0) s /\ KTwo s.

      (** After a spin's response [o] ([WKS2 o]). *)
      Definition WS2 (o : nat) : Assn VE VF := fun s =>
        KHeld si i k (fun q _ _ _ => q = o) s /\ KLook si k (@ls_inv FS wop0) s /\ KTwo s.

      (** After the acquire [wr owner_i (v+1)] ([WKW v bx by]): linearized,
          holder, [owner_i = v+1], the abstract pair is [(vx, vy)], [v] is
          even, and (if [bx], [by]) the data registers hold [vx], [vy]. *)
      Definition AW (v : nat) (bx by_ : bool) : Assn VE VF := fun s =>
        KLin s /\
        KHeld si i k (fun q x y a => q = v + 1 /\ (bx = true -> x = vx) /\ (by_ = true -> y = vy) /\ a = (vx, vy)) s /\
        Nat.even v = true.

      (** After the release read's emission ([WKR1 hr]) and response
          ([WKR2 u]). *)
      Definition WR1 (hr : nat) : Assn VE VF := fun s =>
        exists w, KMine si (wt, hr) (@RelaxedTraceLin.Build_Op ES (wt, hr) (sRd (So i)) w) s /\
          KHeld si i k (fun q _ _ _ => q = w) s.

      Definition WR2 (u : nat) : Assn VE VF := KHeld si i k (fun q _ _ _ => q = u).

      (** The guarantee of every slot except the acquire and the release
          write: the abstract state is unchanged, ghost entries are only
          removed and the pending writes of [owner_i] are kept, [owner_i] is
          unchanged and [x_i], [y_i] change only to [vx], [vy].  [next_i]
          is free, so the faa slot uses it too. *)
      Definition GF : PRel VE VF := fun s s' =>
        GS k s s' /\ ps_poss s' = ps_poss s /\ incl (ps_ghost s') (ps_ghost s) /\
        (forall e : ScheduledEvent ES FS, In e (ps_ghost s) -> se_owner e = k -> isWrSo i (gop si e) -> In e (ps_ghost s')) /\
        rg s' (So i) = rg s (So i) /\
        (rg s' (Sx i) = rg s (Sx i) \/ rg s' (Sx i) = vx) /\
        (rg s' (Sy i) = rg s (Sy i) \/ rg s' (Sy i) = vy).

      Lemma klin_stable_r : Stable IS (RS k) KLin.
      Proof.
        intros s s' (A & Pf & P & Hp & Hl & Hr) (_ & A1' & Pf1 & P1 & A1'' & Pf1' & P1' & Hp1 & Hp1' & Hlk & Hrec & _) _.
        rewrite Hp in Hp1. injection Hp1 as E1 E2 E3. subst A1' Pf1 P1. exists A1'', Pf1', P1'.
        split; [exact Hp1' |].
        split; [exact (Hlk _ Hl) | exact (Hrec _ (eq_refl : RelaxedTraceLin.op_key (@RelaxedTraceLin.Build_Op FS k wop0 tt) = k) Hr)].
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

      (** [KHeld] under [GF], for a [φ] that survives the data registers
          moving to [vx], [vy]. *)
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

      Lemma kheld_q_stable_f (φ : nat -> Prop) : Stable IS GF (KHeld si i k (fun q _ _ _ => φ q)).
      Proof. apply kheld_stable_f. intros q x y a x' y' Hq _ _. exact Hq. Qed.

      Lemma kmine_stable_f key x0 : Stable IS GF (KMine si key x0).
      Proof. intros s s' Hs [Hg _] HI. exact (kmine_stable_g si tw k key x0 s s' Hs Hg HI). Qed.

      Lemma klook_stable_f ls : Stable IS GF (KLook si k ls).
      Proof. intros s s' (A & Pf & P & Hp & Hl) (_ & Hp' & _) _. exists A, Pf, P. rewrite Hp', Hp. auto. Qed.

      Lemma kheld_weaken (φ φ' : nat -> nat -> nat -> nat * nat -> Prop) s :
        (forall q x y a, φ q x y a -> φ' q x y a) -> KHeld si i k φ s -> KHeld si i k φ' s.
      Proof. intros Hφ (A & Pf & P & Hp & Hh & Hf). exists A, Pf, P. split; [exact Hp |]. split; [exact Hh | exact (Hφ _ _ _ _ Hf)]. Qed.

      Lemma wp_stable_r : Stable IS (RS k) WP.
      Proof.
        intros s s' (Hh & Hl & H2) Hr HI.
        split; [exact (kheld_stable si tw k i _ s s' Hh Hr HI) |].
        split; [exact (klook_stable si tw k _ s s' Hl Hr HI) | exact (ktwo_stable_r s s' H2 Hr HI)].
      Qed.

      Lemma wp_stable_f : Stable IS GF WP.
      Proof.
        intros s s' (Hh & Hl & H2) Hr HI.
        split; [exact (kheld_q_stable_f (fun _ => True) s s' Hh Hr HI) |].
        split; [exact (klook_stable_f _ s s' Hl Hr HI) | exact (ktwo_stable_f s s' H2 Hr HI)].
      Qed.

      Lemma ws1_stable_r hs : Stable IS (RS k) (WS1 hs).
      Proof.
        intros s s' (w & Hm & Hh & Hl & H2) Hr HI. exists w.
        split; [exact (kmine_stable_r si tw k _ _ s s' Hm Hr HI) |].
        split; [exact (kheld_stable si tw k i _ s s' Hh Hr HI) |].
        split; [exact (klook_stable si tw k _ s s' Hl Hr HI) | exact (ktwo_stable_r s s' H2 Hr HI)].
      Qed.

      Lemma ws1_stable_f hs : Stable IS GF (WS1 hs).
      Proof.
        intros s s' (w & Hm & Hh & Hl & H2) Hr HI. exists w.
        split; [exact (kmine_stable_f _ _ s s' Hm Hr HI) |].
        split; [exact (kheld_q_stable_f (fun q => q = w) s s' Hh Hr HI) |].
        split; [exact (klook_stable_f _ s s' Hl Hr HI) | exact (ktwo_stable_f s s' H2 Hr HI)].
      Qed.

      Lemma ws2_stable_r o : Stable IS (RS k) (WS2 o).
      Proof.
        intros s s' (Hh & Hl & H2) Hr HI.
        split; [exact (kheld_stable si tw k i _ s s' Hh Hr HI) |].
        split; [exact (klook_stable si tw k _ s s' Hl Hr HI) | exact (ktwo_stable_r s s' H2 Hr HI)].
      Qed.

      Lemma ws2_stable_f o : Stable IS GF (WS2 o).
      Proof.
        intros s s' (Hh & Hl & H2) Hr HI.
        split; [exact (kheld_q_stable_f (fun q => q = o) s s' Hh Hr HI) |].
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

      Lemma wr1_stable_r hr : Stable IS (RS k) (WR1 hr).
      Proof.
        intros s s' (w & Hm & Hh) Hr HI. exists w.
        split; [exact (kmine_stable_r si tw k _ _ s s' Hm Hr HI) | exact (kheld_stable si tw k i _ s s' Hh Hr HI)].
      Qed.

      Lemma wr1_stable_f hr : Stable IS GF (WR1 hr).
      Proof.
        intros s s' (w & Hm & Hh) Hr HI. exists w.
        split; [exact (kmine_stable_f _ _ s s' Hm Hr HI) | exact (kheld_q_stable_f (fun q => q = w) s s' Hh Hr HI)].
      Qed.

      (** The slot assertion of each kind. *)
      Definition wka (x : WK) : Assn VE VF :=
        match x with
        | WKT => fun _ => True
        | WKP => WP
        | WKS1 hs => WS1 hs
        | WKS2 o => WS2 o
        | WKW v bx by_ => AW v bx by_
        | WKR1 hr => WR1 hr
        | WKR2 u => WR2 u
        | WKL => KLin
        end.

      Lemma wka_stable_r x : Stable IS (RS k) (wka x).
      Proof.
        destruct x; cbn [wka];
          [ apply Stable_true | apply wp_stable_r | apply ws1_stable_r | apply ws2_stable_r | apply aw_stable_r
          | apply wr1_stable_r | apply (kheld_stable si tw k i) | apply klin_stable_r ].
      Qed.

      Lemma wka_stable_f x : Stable IS GF (wka x).
      Proof.
        destruct x; cbn [wka];
          [ apply Stable_true | apply wp_stable_f | apply ws1_stable_f | apply ws2_stable_f | apply aw_stable_f
          | apply wr1_stable_f | apply (kheld_q_stable_f (fun q => q = u)) | apply klin_stable_f ].
      Qed.

      (** ** Part 4. The slots *)

      (** The start of the first call ([WStart]); [True] elsewhere. *)
      Definition wstart (j : nat) : Assn VE VF := match j with 0 => WStart | S _ => fun _ => True end.

      Definition win (c : WC) (r : nat) (L : list (TaggedEvent ES)) (j : nat) (ev : TaggedEvent ES) (d : nat) : Assn VE VF :=
        wka (win_k c r L j ev d).

      Definition wpost (c : WC) (r : nat) (L : list (TaggedEvent ES)) (j : nat) (ev : TaggedEvent ES) : Assn VE VF :=
        wka (wpost_k c r L j ev).

      (** The acquire and the release write guarantee [Gsl k]; every other
          slot [GF]. *)
      Definition wguar (c : WC) (r : nat) : PRel VE VF :=
        match c, r with
        | CA, 0 => GS k
        | CRW, 0 => GS k
        | _, _ => GF
        end.

      (** The slot at position [j] (call [j / 2], parity [j mod 2]) with
          event [ev], appended after the events [L].  The acquire index [a]
          occurs only in the closed subterm [wck a (j / 2)]. *)
      Definition wslot (a : nat) (L : list (TaggedEvent ES)) (j : nat) (ev : TaggedEvent ES) : Slot VE VF :=
        mkSlot ev (wstart j) (win (wck a (j / 2)) (j mod 2) L j ev) (wpost (wck a (j / 2)) (j mod 2) L j ev)
          (wguar (wck a (j / 2)) (j mod 2)).

      (** Every slot of [Γ] is the canonical one for its position. *)
      Definition SlotsOK (a : nat) (Γ : list (Slot VE VF)) : Prop :=
        forall j sj, nth_error Γ j = Some sj -> sj = wslot a (evs Γ) j (sl_ev sj).

      (** No functional extensionality: [a] is rewritten in the closed
          subterm [wck a (j / 2)]. *)
      Lemma wslot_mono a a' L j ev : wck a (j / 2) = wck a' (j / 2) -> wslot a L j ev = wslot a' L j ev.
      Proof. intros E. unfold wslot. rewrite E. reflexivity. Qed.

      (** The regrowth of the slots in the spin loop: every call below [n]
          has the same kind for [n] and [S n]. *)
      Lemma slotsok_grow n (Γ : list (Slot VE VF)) : SlotsOK n Γ -> length Γ <= 2 * n -> SlotsOK (S n) Γ.
      Proof.
        intros Hok Hl j sj Hj. rewrite (Hok j sj Hj). apply wslot_mono. apply wck_grow.
        assert (Hjl : j < length Γ) by (apply nth_error_Some; rewrite Hj; discriminate). dlia.
      Qed.

      (** A slot reads its events only below its position. *)
      Lemma wslot_app a L L' j ev : j <= length L -> wslot a (L ++ L') j ev = wslot a L j ev.
      Proof. intros Hj. unfold wslot, win, wpost, win_k, wpost_k. rewrite !gvat_app by exact Hj. reflexivity. Qed.

      Lemma slotsok_app a (Γ : list (Slot VE VF)) ev : SlotsOK a Γ -> SlotsOK a (Γ ++ [wslot a (evs Γ) (length Γ) ev]).
      Proof.
        intros Hok j sj Hj. rewrite evs_app.
        destruct (nth_error_snoc_cases _ _ _ _ Hj) as [(Hlt & Hj') | (-> & ->)].
        - rewrite wslot_app by (rewrite length_evs; lia). exact (Hok j sj Hj').
        - rewrite wslot_app by (rewrite length_evs; lia). reflexivity.
      Qed.

      Lemma wguar_gs c r s s' : wguar c r s s' -> GS k s s'.
      Proof. destruct c; destruct r as [| r]; cbn [wguar]; first [exact (fun H => H) | exact (fun H => proj1 H)]. Qed.

      Lemma wguar_cases c r : wguar c r = GF \/ (((c = CA \/ c = CRW) /\ r = 0) /\ wguar c r = GS k).
      Proof.
        destruct c; destruct r as [| r]; cbn [wguar];
          first [ left; reflexivity
                | right; split; [split; [first [left; reflexivity | right; reflexivity] | reflexivity] | reflexivity] ].
      Qed.

      Lemma wstart_est j : Impl IS Pinit (wstart j).
      Proof.
        destruct j as [| j]; [| intros s _ _; exact Logic.I].
        intros s _ Hp. destruct (pinit_facts si tw wt h wop0 s Hp) as [Hl (evs & HΩ & Hg)].
        split; [exact Hl |]. exists evs. split; [exact HΩ | exact Hg].
      Qed.

      Lemma wstart_stable j : Stable IS (RS k) (wstart j).
      Proof. destruct j as [| j]; [exact wstart_stable_r | apply Stable_true]. Qed.

      (** ** Part 5. The dependency dag of the writer *)

      (** An (F2) edge between the invocations of calls [c' < c]. *)
      Lemma wdp_inv (Γ : list (Slot VE VF)) (H : FutureStore ES) (cs : list (RCall ES)) kt a v c' c :
        RunCtx k Γ H cs -> WCallsT kt a v cs -> c < length cs -> c' < c -> ~ sindep (wopT kt a v c') (wopT kt a v c) ->
        dprec (evs Γ) (2 * c') (2 * c).
      Proof.
        intros Hc Hw Hj Ha Hn.
        destruct (nth_error cs c) as [x |] eqn:Ej; [| apply nth_error_None in Ej; lia].
        destruct (nth_error cs c') as [x' |] eqn:Ea; [| apply nth_error_None in Ea; lia].
        apply (proj2 (dprec_run k Γ H cs (2 * c') (2 * c) Hc)).
        exists c, x. split; [exact Ej |]. left. split; [reflexivity |].
        exists c', x'. split; [exact Ea |]. split; [exact Ha |]. left. split; [reflexivity |].
        rewrite (proj1 (Hw c' x' Ea)), (proj1 (Hw c x Ej)). exact Hn.
      Qed.

      (** An (F3) edge: the response of call [c'] into the invocation of a
          call [c] whose tag names [c']. *)
      Lemma wdp_dix (Γ : list (Slot VE VF)) (H : FutureStore ES) (cs : list (RCall ES)) kt a v c' c :
        RunCtx k Γ H cs -> WCallsT kt a v cs -> c < length cs -> c' < c -> In c' (wdixT a c) ->
        dprec (evs Γ) (S (2 * c')) (2 * c).
      Proof.
        intros Hc Hw Hj Ha Hn.
        destruct (nth_error cs c) as [x |] eqn:Ej; [| apply nth_error_None in Ej; lia].
        destruct (nth_error cs c') as [x' |] eqn:Ea; [| apply nth_error_None in Ea; lia].
        apply (proj2 (dprec_run k Γ H cs (S (2 * c')) (2 * c) Hc)).
        exists c, x. split; [exact Ej |]. left. split; [reflexivity |].
        exists c', x'. split; [exact Ea |]. split; [exact Ha |]. right. split; [reflexivity |].
        rewrite (proj2 (Hw c x Ej)). exact Hn.
      Qed.

      (** The edge from an invocation to its own response. *)
      Lemma wdp_res (Γ : list (Slot VE VF)) (H : FutureStore ES) (cs : list (RCall ES)) c :
        RunCtx k Γ H cs -> c < length cs -> dprec (evs Γ) (2 * c) (S (2 * c)).
      Proof.
        intros Hc Hj. destruct (nth_error cs c) as [x |] eqn:Ej; [| apply nth_error_None in Ej; lia].
        apply (proj2 (dprec_run k Γ H cs (2 * c) (S (2 * c)) Hc)).
        exists c, x. split; [exact Ej |]. right. split; reflexivity.
      Qed.

      (** The invocation and the response of one call have the same handle. *)
      Lemma hat_pair (Γ : list (Slot VE VF)) (H : FutureStore ES) (cs : list (RCall ES)) c :
        RunCtx k Γ H cs -> c < length cs -> hat (evs Γ) (2 * c) = hat (evs Γ) (S (2 * c)).
      Proof.
        intros Hc Hj. destruct (nth_error cs c) as [x |] eqn:Ej; [| apply nth_error_None in Ej; lia].
        destruct (runctx_inv_at k Γ H cs c x Hc Ej) as (s1 & H1 & E1 & _).
        destruct (runctx_res_at k Γ H cs c x Hc Ej) as (s2 & r & H2 & E2).
        rewrite (hat_evs Γ _ _ H1), (hat_evs Γ _ _ H2). unfold evh. rewrite E1, E2. reflexivity.
      Qed.

      (** Every fact-carrying in-edge is an edge of the run's dag:
          spin←previous call (F2: faa→rd, rd→rd); responses←own invocation;
          acquire←last spin response (F3, [a-1 ∈ seq 0 a]); data writes←
          previous write (F2, wr-wr); release read←acquire (F2, same
          location); release write←[wr y] (F2, wr-wr) and ←release read's
          response (F3, [a+3]). *)
      Lemma kin_edge (Γ : list (Slot VE VF)) (H : FutureStore ES) (cs : list (RCall ES)) kt a v n d :
        RunCtx k Γ H cs -> WCallsT kt a v cs -> length cs <= a + 5 -> n < length Γ -> 1 <= a ->
        FE (wck a (n / 2)) (n mod 2) n d -> dprec (evs Γ) d n.
      Proof.
        intros Hc Hw Hlc Hn Ha. pose proof (runctx_len k Γ H cs Hc) as Hl. revert d.
        destruct (wck a (n / 2)) eqn:Ek; pose proof (wck_inv a (n / 2) _ Ek) as Ic; cbv beta iota in Ic;
          destruct (n mod 2) as [| [| r]] eqn:Er; cbn [FE]; intros d Hfe; try contradiction; try (exfalso; dlia).
        - (* spin <- previous call *)
          replace n with (2 * (n / 2)) by dlia. replace d with (2 * (n / 2 - 1)) by dlia.
          apply (wdp_inv Γ H cs kt a v); [exact Hc | exact Hw | dlia | lia |].
          apply wnsi; [lia |]. rewrite Ek. intros [_ E]. discriminate E.
        - (* spin response *)
          replace n with (S (2 * (n / 2))) by dlia. replace d with (2 * (n / 2)) by dlia.
          apply (wdp_res Γ H cs); [exact Hc | dlia].
        - (* acquire <- last spin response *)
          replace n with (2 * a) by dlia. replace d with (S (2 * (a - 1))) by dlia.
          apply (wdp_dix Γ H cs kt a v); [exact Hc | exact Hw | dlia | lia |].
          unfold wdixT. rewrite (wck_A a Ha). apply in_seq. lia.
        - (* wr x <- acquire *)
          replace n with (2 * (a + 1)) by dlia. replace d with (2 * a) by dlia.
          apply (wdp_inv Γ H cs kt a v); [exact Hc | exact Hw | dlia | lia |].
          apply wnsi; [lia |]. rewrite wck_X. intros [_ E]. discriminate E.
        - (* wr y <- wr x *)
          replace n with (2 * (a + 2)) by dlia. replace d with (2 * (a + 1)) by dlia.
          apply (wdp_inv Γ H cs kt a v); [exact Hc | exact Hw | dlia | lia |].
          apply wnsi; [lia |]. rewrite wck_Y. intros [_ E]. discriminate E.
        - (* release read <- acquire *)
          replace n with (2 * (a + 3)) by dlia. replace d with (2 * a) by dlia.
          apply (wdp_inv Γ H cs kt a v); [exact Hc | exact Hw | dlia | lia |].
          apply wnsi; [lia |]. rewrite (wck_A a Ha). intros [[E | E] _]; discriminate E.
        - (* release read response *)
          replace n with (S (2 * (n / 2))) by dlia. replace d with (2 * (n / 2)) by dlia.
          apply (wdp_res Γ H cs); [exact Hc | dlia].
        - (* release write <- wr y, <- release read response *)
          assert (Ec : n / 2 = a + 4) by dlia.
          destruct Hfe as [Hd | Hd].
          + replace n with (2 * (a + 4)) by dlia. replace d with (2 * (a + 2)) by dlia.
            apply (wdp_inv Γ H cs kt a v); [exact Hc | exact Hw | dlia | lia |].
            apply wnsi; [lia |]. rewrite (wck_RW a (a + 4)) by lia. intros [_ E]. discriminate E.
          + replace n with (2 * (a + 4)) by dlia. replace d with (S (2 * (a + 3))) by dlia.
            apply (wdp_dix Γ H cs kt a v); [exact Hc | exact Hw | dlia | lia |].
            unfold wdixT. rewrite (wck_RW a (a + 4)) by lia. apply in_or_app. right. left. reflexivity.
        - (* release write response *)
          replace n with (S (2 * (n / 2))) by dlia. replace d with (2 * (n / 2)) by dlia.
          apply (wdp_res Γ H cs); [exact Hc | dlia].
      Qed.

      (** The order facts the derivation uses (plan §2.10). *)

      (** (B0) The faa precedes every slot. *)
      Lemma wbefore0 (Γ : list (Slot VE VF)) (H : FutureStore ES) (cs : list (RCall ES)) kt a v b :
        RunCtx k Γ H cs -> WCallsT kt a v cs -> b < length Γ -> before (evs Γ) 0 b.
      Proof.
        intros Hc Hw Hb. pose proof (runctx_len k Γ H cs Hc) as Hl.
        assert (Hinv : forall c, c < length cs -> before (evs Γ) 0 (2 * c)).
        { intros c Hcl. destruct c as [| c]; [apply before_refl |].
          apply before_dprec. apply (wdp_inv Γ H cs kt a v 0 (S c) Hc Hw Hcl ltac:(lia)).
          apply wnsi; [lia |]. rewrite wck_F. intros [[E | E] _]; discriminate E. }
        assert (Hb2 : b = 2 * (b / 2) \/ b = S (2 * (b / 2))) by dlia.
        destruct Hb2 as [E | E]; rewrite E.
        - apply Hinv. dlia.
        - apply (before_step _ _ (2 * (b / 2))); [apply Hinv; dlia | apply (wdp_res Γ H cs); [exact Hc | dlia]].
      Qed.

      (** (Bacq) The acquire precedes every later slot. *)
      Lemma wbefore_acq (Γ : list (Slot VE VF)) (H : FutureStore ES) (cs : list (RCall ES)) kt a v b :
        RunCtx k Γ H cs -> WCallsT kt a v cs -> 1 <= a -> 2 * a <= b -> b < length Γ -> before (evs Γ) (2 * a) b.
      Proof.
        intros Hc Hw Ha Hab Hb. pose proof (runctx_len k Γ H cs Hc) as Hl.
        assert (Hinv : forall c, a <= c -> c < length cs -> before (evs Γ) (2 * a) (2 * c)).
        { intros c Hac Hcl. destruct (Nat.eq_dec c a) as [-> | Hne]; [apply before_refl |].
          apply before_dprec. apply (wdp_inv Γ H cs kt a v a c Hc Hw Hcl ltac:(lia)).
          apply wnsi; [lia |]. rewrite (wck_A a Ha). intros [[E | E] _]; discriminate E. }
        assert (Hb2 : b = 2 * (b / 2) \/ b = S (2 * (b / 2))) by dlia.
        destruct Hb2 as [E | E]; rewrite E.
        - apply Hinv; dlia.
        - apply (before_step _ _ (2 * (b / 2))); [apply Hinv; dlia | apply (wdp_res Γ H cs); [exact Hc | dlia]].
      Qed.

      (** (Bpre) Every slot below the acquire precedes it: invocations by
          (F2), responses by the acquire's tag [seq 0 a] (every spin entry
          is used here). *)
      Lemma wbefore_pre (Γ : list (Slot VE VF)) (H : FutureStore ES) (cs : list (RCall ES)) kt a v b :
        RunCtx k Γ H cs -> WCallsT kt a v cs -> 1 <= a -> b < 2 * a -> 2 * a < length Γ -> before (evs Γ) b (2 * a).
      Proof.
        intros Hc Hw Ha Hab Hb. pose proof (runctx_len k Γ H cs Hc) as Hl.
        assert (Hb2 : b = 2 * (b / 2) \/ b = S (2 * (b / 2))) by dlia.
        apply before_dprec. destruct Hb2 as [E | E]; rewrite E.
        - apply (wdp_inv Γ H cs kt a v (b / 2) a Hc Hw ltac:(lia) ltac:(dlia)).
          apply wnsi; [dlia |]. rewrite (wck_A a Ha). intros [_ E']. discriminate E'.
        - apply (wdp_dix Γ H cs kt a v (b / 2) a Hc Hw ltac:(lia) ltac:(dlia)).
          unfold wdixT. rewrite (wck_A a Ha). apply in_seq. dlia.
      Qed.

      (** (Brw) Every slot below the release write precedes it, except the
          floating responses of the acquire and the data writes.  Through
          (Bpre) and the acquire: no [seq 0 a] entry of the data writes or
          of the release write is used. *)
      Lemma wbefore_rw (Γ : list (Slot VE VF)) (H : FutureStore ES) (cs : list (RCall ES)) kt a v b :
        RunCtx k Γ H cs -> WCallsT kt a v cs -> 1 <= a -> b < 2 * a + 8 ->
        b <> 2 * a + 1 -> b <> 2 * a + 3 -> b <> 2 * a + 5 -> 2 * a + 8 < length Γ ->
        before (evs Γ) b (2 * a + 8).
      Proof.
        intros Hc Hw Ha Hb8 H1 H3 H5 Hb. pose proof (runctx_len k Γ H cs Hc) as Hl.
        replace (2 * a + 8) with (2 * (a + 4)) by lia.
        assert (Hrw : forall c', c' < a + 4 -> dprec (evs Γ) (2 * c') (2 * (a + 4))).
        { intros c' Hc'. apply (wdp_inv Γ H cs kt a v c' (a + 4) Hc Hw ltac:(lia) Hc').
          apply wnsi; [exact Hc' |]. rewrite (wck_RW a (a + 4)) by lia. intros [_ E]. discriminate E. }
        assert (Hcase : b <= 2 * a \/ b = 2 * a + 2 \/ b = 2 * a + 4 \/ b = 2 * a + 6 \/ b = 2 * a + 7) by lia.
        destruct Hcase as [Hle | [-> | [-> | [-> | ->]]]].
        - apply (before_step _ _ (2 * a)); [| apply Hrw; lia].
          destruct (Nat.eq_dec b (2 * a)) as [-> | Hne]; [apply before_refl |].
          apply (wbefore_pre Γ H cs kt a v b Hc Hw Ha); lia.
        - apply before_dprec. replace (2 * a + 2) with (2 * (a + 1)) by lia. apply Hrw. lia.
        - apply before_dprec. replace (2 * a + 4) with (2 * (a + 2)) by lia. apply Hrw. lia.
        - apply before_dprec. replace (2 * a + 6) with (2 * (a + 3)) by lia. apply Hrw. lia.
        - apply before_dprec. replace (2 * a + 7) with (S (2 * (a + 3))) by lia.
          apply (wdp_dix Γ H cs kt a v (a + 3) (a + 4) Hc Hw ltac:(lia) ltac:(lia)).
          unfold wdixT. rewrite (wck_RW a (a + 4)) by lia. apply in_or_app. right. left. reflexivity.
      Qed.

      (** (Bres) An invocation precedes its response. *)
      Lemma wbefore_res (Γ : list (Slot VE VF)) (H : FutureStore ES) (cs : list (RCall ES)) c :
        RunCtx k Γ H cs -> c < length cs -> before (evs Γ) (2 * c) (S (2 * c)).
      Proof. intros Hc Hj. apply before_dprec. exact (wdp_res Γ H cs c Hc Hj). Qed.

      (** ** Part 6. One lemma for every [NewSlotOK] *)

      (** The postcondition of the source of a fact-carrying edge implies
          the in-edge: the kinds of the two calls are fixed by the edge, and
          every [WKW] parameter reads the same absolute position [2a - 1]. *)
      Lemma est_in a (L : list (TaggedEvent ES)) n d (evd ev : TaggedEvent ES) :
        1 <= a -> (2 * a <= n -> 2 <= a) -> n < 2 * a + 10 -> FE (wck a (n / 2)) (n mod 2) n d ->
        vat L d = evv evd -> (n mod 2 = 1 -> evh evd = evh ev) ->
        Impl IS (wka (wpost_k (wck a (d / 2)) (d mod 2) L d evd)) (wka (win_k (wck a (n / 2)) (n mod 2) L n ev d)).
      Proof.
        intros Ha1 Ha2 Hn Hfe Hv Hh. revert Hfe Hh.
        destruct (wck a (n / 2)) eqn:Ek; pose proof (wck_inv a (n / 2) _ Ek) as Ic; cbv beta iota in Ic;
          destruct (n mod 2) as [| [| r]] eqn:Er; cbn [FE win_k]; intros Hfe Hh; try contradiction; try (exfalso; dlia).
        - (* spin <- faa or previous spin: WKP *)
          subst d. rewrite Nat.eqb_refl.
          assert (Ed : (n - 2) / 2 = n / 2 - 1 /\ (n - 2) mod 2 = 0) by dlia. destruct Ed as [-> ->].
          destruct (Nat.eq_dec (n / 2) 1) as [E1 | E1].
          + rewrite E1. cbn [Nat.sub]. rewrite wck_F. cbn [wpost_k]. intros s _ Hs. exact Hs.
          + rewrite (wck_S a (n / 2 - 1)) by lia. cbn [wpost_k wka]. intros s _ (w & _ & Hk & Hl & H2).
            split; [| split; [exact Hl | exact H2]]. exact (kheld_weaken _ _ s (fun _ _ _ _ _ => Logic.I) Hk).
        - (* spin response <- its invocation *)
          subst d. rewrite Nat.eqb_refl.
          assert (Ed : (n - 1) / 2 = n / 2 /\ (n - 1) mod 2 = 0) by dlia. destruct Ed as [-> ->].
          rewrite Ek. cbn [wpost_k]. rewrite (Hh eq_refl). intros s _ Hs. exact Hs.
        - (* acquire <- last spin response *)
          subst d. rewrite Nat.eqb_refl. assert (Ha : 2 <= a) by (apply Ha2; dlia).
          assert (Ed : (n - 1) / 2 = a - 1 /\ (n - 1) mod 2 = 1) by dlia. destruct Ed as [-> ->].
          rewrite (wck_S a (a - 1)) by lia. cbn [wpost_k]. rewrite gvat_lt by dlia. rewrite Hv. intros s _ Hs. exact Hs.
        - (* wr x <- acquire *)
          subst d. rewrite Nat.eqb_refl.
          assert (Ed : (n - 2) / 2 = a /\ (n - 2) mod 2 = 0) by dlia. destruct Ed as [-> ->].
          rewrite (wck_A a Ha1). cbn [wpost_k]. rewrite !gvat_lt by dlia. replace (n - 2 - 1) with (n - 3) by lia.
          intros s _ Hs. exact Hs.
        - (* wr y <- wr x *)
          subst d. rewrite Nat.eqb_refl.
          assert (Ed : (n - 2) / 2 = a + 1 /\ (n - 2) mod 2 = 0) by dlia. destruct Ed as [-> ->].
          rewrite wck_X. cbn [wpost_k]. rewrite !gvat_lt by dlia. replace (n - 2 - 3) with (n - 5) by lia.
          intros s _ Hs. exact Hs.
        - (* release read <- acquire *)
          subst d. rewrite Nat.eqb_refl.
          assert (Ed : (n - 6) / 2 = a /\ (n - 6) mod 2 = 0) by dlia. destruct Ed as [-> ->].
          rewrite (wck_A a Ha1). cbn [wpost_k]. rewrite !gvat_lt by dlia. replace (n - 6 - 1) with (n - 7) by lia.
          intros s _ Hs. exact Hs.
        - (* release read response <- its invocation *)
          subst d. rewrite Nat.eqb_refl.
          assert (Ed : (n - 1) / 2 = n / 2 /\ (n - 1) mod 2 = 0) by dlia. destruct Ed as [-> ->].
          rewrite Ek. cbn [wpost_k]. rewrite (Hh eq_refl). intros s _ Hs. exact Hs.
        - (* release write <- wr y, <- release read response *)
          assert (En : n = 2 * a + 8) by dlia.
          destruct Hfe as [-> | ->].
          + rewrite Nat.eqb_refl.
            assert (Ed : (n - 4) / 2 = a + 2 /\ (n - 4) mod 2 = 0) by dlia. destruct Ed as [-> ->].
            rewrite wck_Y. cbn [wpost_k]. rewrite !gvat_lt by dlia. replace (n - 4 - 5) with (n - 9) by lia.
            intros s _ Hs. exact Hs.
          + rewrite (proj2 (Nat.eqb_neq (n - 1) (n - 4))) by lia. rewrite Nat.eqb_refl.
            assert (Ed : (n - 1) / 2 = a + 3 /\ (n - 1) mod 2 = 1) by dlia. destruct Ed as [-> ->].
            rewrite wck_RR. cbn [wpost_k]. rewrite gvat_lt by lia. rewrite Hv. intros s _ Hs. exact Hs.
        - (* release write response <- its invocation *)
          subst d. rewrite Nat.eqb_refl.
          assert (Ed : (n - 1) / 2 = n / 2 /\ (n - 1) mod 2 = 0) by dlia. destruct Ed as [-> ->].
          rewrite Ek. cbn [wpost_k]. intros s _ Hs. exact Hs.
      Qed.

      (** The [ns_update] premise of a slot. *)
      Definition SUpd a (L : list (TaggedEvent ES)) (n : nat) (ev : TaggedEvent ES) : Prop :=
        EvUpdate IS (sl_guar (wslot a L n ev)) k (untag ev)
          (fun s => sl_start (wslot a L n ev) s /\ forall d, sl_in (wslot a L n ev) d s) (sl_post (wslot a L n ev)).

      (** The generic slot lemma: a slot [wslot a (evs Γ) (length Γ) ev]
          appended to a context of canonical slots satisfies [NewSlotOK],
          given its event update.  [Γx] is a run context of the writer
          (with at most [a + 5] calls) that extends [Γ ++ [sl]]: the order
          facts are read off it ([kin_edge], [wbefore0], [wbefore_acq],
          [wbefore_pre], [wbefore_rw]).  Every assertion is [GF]- and
          [RS]-stable; the two [Gsl] slots and the start are separated by
          the order from every assertion they would break (plan §2.10,
          [wnew]). *)
      Lemma wnew kt a v (Γ : list (Slot VE VF)) (ev : TaggedEvent ES) (Γx : list (Slot VE VF)) (Hx : FutureStore ES)
          (csx : list (RCall ES)) (rest : list (Slot VE VF)) :
        1 <= a -> (2 <= length Γ -> 2 <= a) ->
        RunCtx k Γx Hx csx -> WCallsT kt a v csx -> length csx <= a + 5 ->
        Γx = (Γ ++ [wslot a (evs Γ) (length Γ) ev]) ++ rest -> SlotsOK a Γ ->
        SUpd a (evs Γ) (length Γ) ev ->
        NewSlotOK IS RS GS k Pinit Γ (wslot a (evs Γ) (length Γ) ev).
      Proof.
        intros Ha1 Ha2 Hc Hw Hlc HΓx Hok Hupd.
        unfold SUpd in Hupd. cbn [wslot sl_ev sl_start sl_in sl_post sl_guar] in Hupd.
        pose proof (runctx_len k Γx Hx csx Hc) as Hlen.
        assert (Hlx : length Γ < length Γx) by (rewrite HΓx, !length_app; cbn; lia).
        assert (Hbx : forall a' b, b <= length Γ -> before (evs Γx) a' b ->
                        before (evs (Γ ++ [wslot a (evs Γ) (length Γ) ev])) a' b).
        { intros a' b Hb Hbf. rewrite HΓx, evs_app in Hbf.
          apply (before_app_iff (evs (Γ ++ [wslot a (evs Γ) (length Γ) ev])) (evs rest) a' b) in Hbf;
            [exact Hbf | rewrite length_evs, length_app; cbn; lia]. }
        assert (Hbo : forall a' b, b < length Γ -> before (evs Γx) a' b -> before (evs Γ) a' b).
        { intros a' b Hb Hbf. apply Hbx in Hbf; [| lia]. rewrite evs_app in Hbf.
          apply (before_app_iff (evs Γ) (evs [wslot a (evs Γ) (length Γ) ev]) a' b) in Hbf;
            [exact Hbf | rewrite length_evs; exact Hb]. }
        assert (Hdx : forall a' b, b <= length Γ -> dprec (evs Γx) a' b ->
                        dprec (evs (Γ ++ [wslot a (evs Γ) (length Γ) ev])) a' b).
        { intros a' b Hb Hd. rewrite HΓx, evs_app in Hd.
          apply (dprec_app_iff (evs (Γ ++ [wslot a (evs Γ) (length Γ) ev])) (evs rest) a' b) in Hd;
            [exact Hd | rewrite length_evs, length_app; cbn; lia]. }
        assert (Hevx : evs Γx = evs Γ ++ ev :: evs rest) by (rewrite HΓx, !evs_app, <- app_assoc; reflexivity).
        assert (Hhat : forall p, p < length Γ -> hat (evs Γx) p = hat (evs Γ) p).
        { intros p Hp. rewrite Hevx. apply hat_app. rewrite length_evs. exact Hp. }
        assert (Hhn : hat (evs Γx) (length Γ) = evh ev).
        { rewrite Hevx. unfold hat. rewrite nth_error_app2 by (rewrite length_evs; lia).
          rewrite length_evs, Nat.sub_diag. reflexivity. }
        assert (Hjn : forall j sj, nth_error Γ j = Some sj -> j < length Γ)
          by (intros j sj Hj; apply nth_error_Some; rewrite Hj; discriminate).
        assert (Ha2' : 2 * a <= length Γ -> 2 <= a) by (intros; apply Ha2; lia).
        assert (Hn10 : length Γ < 2 * a + 10) by lia.
        constructor; cbn [wslot sl_ev sl_start sl_in sl_post sl_guar].
        - (* ns_guar *) intros s s' Hg. exact (wguar_gs _ _ s s' Hg).
        - (* ns_update *)
          intros σ p γ γ' [Hst Hin] HI Hge σ' Hs. apply (Hupd σ p γ γ'); [| exact HI | exact Hge | exact Hs].
          split; [exact Hst |]. intros d. unfold win.
          destruct (wk_triv (win_k (wck a (length Γ / 2)) (length Γ mod 2) (evs Γ) (length Γ) ev d)) as [E | Hne];
            [rewrite E; exact Logic.I |].
          apply Hin. apply Hdx; [lia |].
          apply (kin_edge Γx Hx csx kt a v); [exact Hc | exact Hw | exact Hlc | exact Hlx | exact Ha1 |].
          exact (win_fe _ _ _ _ _ _ Hne).
        - (* ns_est_start *) apply wstart_est.
        - (* ns_est_in *)
          intros d sd Hd Hsd. rewrite (Hok d sd Hsd). cbn [wslot sl_post sl_in sl_ev]. unfold win, wpost.
          destruct (wk_triv (win_k (wck a (length Γ / 2)) (length Γ mod 2) (evs Γ) (length Γ) ev d)) as [E | Hne];
            [rewrite E; intros s _ _; exact Logic.I |].
          pose proof (win_fe _ _ _ _ _ _ Hne) as Hfe.
          apply (est_in a (evs Γ) (length Γ) d (sl_ev sd) ev Ha1 Ha2' Hn10 Hfe (vat_evs Γ d sd Hsd)).
          intros Hodd. destruct (fe_props a (length Γ) d Ha1 Hfe) as (Hdn & _ & Hd1).
          specialize (Hd1 Hodd).
          assert (Hj : exists j, length Γ = S (2 * j) /\ d = 2 * j) by (exists (d / 2); dlia).
          destruct Hj as (j & Hnj & ->).
          rewrite <- (hat_evs Γ (2 * j) sd Hsd), <- (Hhat (2 * j)) by lia.
          rewrite (hat_pair Γx Hx csx j Hc) by lia. rewrite <- Hnj. exact Hhn.
        - (* ns_R_start *) apply wstart_stable.
        - (* ns_R_in *) intros d _. unfold win. apply wka_stable_r.
        - (* ns_if_new_start *)
          intros g sg Hg. destruct Γ as [| x Γ']; [destruct g; discriminate Hg |]. apply Stable_true.
        - (* ns_if_new_in *)
          intros d g sg Hd Hg Hnb. rewrite (Hok g sg Hg). cbn [wslot sl_guar]. unfold win.
          destruct (wk_triv (win_k (wck a (length Γ / 2)) (length Γ mod 2) (evs Γ) (length Γ) ev d)) as [E | Hne];
            [rewrite E; apply Stable_true |].
          pose proof (win_fe _ _ _ _ _ _ Hne) as Hfe.
          destruct (wguar_cases (wck a (g / 2)) (g mod 2)) as [-> | (Hgs & ->)]; [apply wka_stable_f |].
          exfalso. apply Hnb. pose proof (Hjn g sg Hg) as Hgn.
          destruct (fe_props a (length Γ) d Ha1 Hfe) as (Hdn & Hd2a & Hd1).
          destruct Hgs as [[Ec | Ec] Er]; pose proof (wck_inv a (g / 2) _ Ec) as Ic; cbv beta iota in Ic.
          + assert (Eg : g = 2 * a) by dlia. subst g.
            apply Hbo; [exact Hdn |]. apply (wbefore_acq Γx Hx csx kt a v d Hc Hw Ha1); [apply Hd2a; lia | lia].
          + assert (Eg : g = 2 * a + 8 /\ length Γ = 2 * a + 9) by dlia. destruct Eg as [-> En].
            rewrite (Hd1 ltac:(rewrite En; dlia)). rewrite En. replace (2 * a + 9 - 1) with (2 * a + 8) by lia.
            apply before_refl.
        - (* ns_if_old_start *)
          intros y sy Hy Hnb. rewrite (Hok y sy Hy). cbn [wslot sl_start]. destruct y as [| y]; [| apply Stable_true].
          exfalso. apply Hnb. apply Hbx; [lia |]. exact (wbefore0 Γx Hx csx kt a v (length Γ) Hc Hw Hlx).
        - (* ns_if_old_in *)
          intros y sy d Hy Hnb Hd. rewrite (Hok y sy Hy). cbn [wslot sl_in sl_ev]. unfold win.
          destruct (wk_triv (win_k (wck a (y / 2)) (y mod 2) (evs Γ) y (sl_ev sy) d)) as [E | Hne];
            [rewrite E; apply Stable_true |].
          destruct (wguar_cases (wck a (length Γ / 2)) (length Γ mod 2)) as [-> | (Hgs & ->)]; [apply wka_stable_f |].
          exfalso. pose proof (Hjn y sy Hy) as Hyn.
          destruct Hgs as [[Ec | Ec] Er]; pose proof (wck_inv a (length Γ / 2) _ Ec) as Ic; cbv beta iota in Ic.
          + apply Hnb. apply Hbx; [lia |].
            assert (En : length Γ = 2 * a) by dlia. rewrite En.
            apply (wbefore_pre Γx Hx csx kt a v y Hc Hw Ha1); lia.
          + assert (En : length Γ = 2 * a + 8) by dlia.
            destruct (Nat.eq_dec y (2 * a + 1)) as [-> | Ny1].
            { apply Hne. replace ((2 * a + 1) / 2) with a by dlia. replace ((2 * a + 1) mod 2) with 1 by dlia.
              rewrite (wck_A a Ha1). reflexivity. }
            destruct (Nat.eq_dec y (2 * a + 3)) as [-> | Ny3].
            { apply Hne. replace ((2 * a + 3) / 2) with (a + 1) by dlia. replace ((2 * a + 3) mod 2) with 1 by dlia.
              rewrite wck_X. reflexivity. }
            destruct (Nat.eq_dec y (2 * a + 5)) as [-> | Ny5].
            { apply Hne. replace ((2 * a + 5) / 2) with (a + 2) by dlia. replace ((2 * a + 5) mod 2) with 1 by dlia.
              rewrite wck_Y. reflexivity. }
            apply Hnb. apply Hbx; [lia |]. rewrite En.
            apply (wbefore_rw Γx Hx csx kt a v y Hc Hw Ha1); lia.
      Qed.

      (** ** Part 7. The event updates ([ns_update]), one per kind of slot *)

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
          rg s (So i) = v + 1 /\ (bx = true -> rg s (Sx i) = vx) /\ (by_ = true -> rg s (Sy i) = vy) /\
          A i = (vx, vy) /\ Nat.even v = true.
      Proof.
        intros ((A & Pf & P & Hp & Hl & Hr) & (A' & Pf' & P' & Hp' & Hh & Hq & Hx & Hy & Ha) & Ev).
        rewrite Hp in Hp'. injection Hp' as <- <- <-. exists A, Pf, P. auto 10.
      Qed.

      Lemma aw_intro v bx by_ s A Pf P :
        ps_poss s = POk (A, Pf) P -> lin_lookup k (@ls_lini FS wop0) P ->
        In (@RelaxedTraceLin.Build_Op FS k wop0 tt) Pf -> Holder si i k P (ps_ghost s) ->
        rg s (So i) = v + 1 -> (bx = true -> rg s (Sx i) = vx) -> (by_ = true -> rg s (Sy i) = vy) ->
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
          abstract state and does not remove a write of [owner_i]. *)
      Lemma gf_intro (σ σ' : State VE) p (γ γ' : Ghost ES FS) :
        GS k (σ, p, γ) (σ', p, γ') -> incl γ' γ ->
        (forall e, In e γ -> se_owner e = k -> isWrSo i (gop si e) -> In e γ') ->
        fst (fst σ') (So i) = fst (fst σ) (So i) ->
        (fst (fst σ') (Sx i) = fst (fst σ) (Sx i) \/ fst (fst σ') (Sx i) = vx) ->
        (fst (fst σ') (Sy i) = fst (fst σ) (Sy i) \/ fst (fst σ') (Sy i) = vy) ->
        GF (σ, p, γ) (σ', p, γ').
      Proof. intros HG Hi Hk Hq Hx Hy. split; [exact HG |]. split; [reflexivity |]. auto. Qed.

      (** The emission keeps every other entry. *)
      Lemma keep_other (g1 g2 : Ghost ES FS) x :
        ~ isWrSo i (gop si x) ->
        forall e, In e (g1 ++ x :: g2) -> se_owner e = k -> isWrSo i (gop si e) -> In e (g1 ++ g2).
      Proof. intros Hx e He _ Hq. apply (in_rm g1 g2 x e He). intros ->. exact (Hx Hq). Qed.

      (** Of two distinct entries, an emission removes at most one. *)
      Lemma two_rm (g1 g2 : Ghost ES FS) x e1 e2 :
        e1 <> e2 -> In e1 (g1 ++ x :: g2) -> In e2 (g1 ++ x :: g2) -> In e1 (g1 ++ g2) \/ In e2 (g1 ++ g2).
      Proof.
        intros Hne H1 H2. apply in_app_or in H1 as [H1 | [H1 | H1]]; [left; apply in_or_app; left; exact H1 | | left; apply in_or_app; right; exact H1].
        right. apply in_app_or in H2 as [H2 | [H2 | H2]]; [apply in_or_app; left; exact H2 | | apply in_or_app; right; exact H2].
        exfalso. apply Hne. rewrite <- H1, <- H2. reflexivity.
      Qed.

      (** *** Call 0, the faa ([updF]): the start facts give the footprint;
          the emitted entry is its only faa, so afterwards [k] holds
          instance [i]; its two pending writes of [owner_i] are its acquire
          and its release write, distinct by their handles (the prophesied
          ticket and release value may give the same operation). *)
      Lemma updF hu (P : Assn VE VF) :
        (forall s, P s -> WStart s) -> EvUpdate IS GF k (IE wt hu (sFaa (Sn i) 2)) P WP.
      Proof.
        intros HP σ p γ γ' Hpre HI Hge σ' Hst.
        destruct (HP _ Hpre) as ((A & Pf & P0 & Hp & Hl) & evs & (_ & τ & w & hF & hss & hA & hX & hY & hR & hW & Hne & Hnd & ->) & Hgh).
        cbn [ps_poss ps_ghost ps_mem fst snd] in Hp, Hgh. subst p.
        pose proof HI as (A' & Pf' & P' & Hp' & Hru & HC). cbn in Hp'. injection Hp' as <- <- <-.
        cbn [regs ps_mem ps_ghost fst snd] in Hru, HC.
        pose proof Hge as Hge0. destruct (ghost_emit_ie si k wt hu (sFaa (Sn i) 2) γ γ' Hge0) as (g1 & g2 & Hγ & Hγ' & _).
        subst γ γ'.
        pose proof (ic_gnd _ _ _ _ _ _ _ HC) as Hgnd.
        assert (Hx : In (Build_ScheduledEvent k (IE wt hu (sFaa (Sn i) 2))) (g1 ++ Build_ScheduledEvent k (IE wt hu (sFaa (Sn i) 2)) :: g2))
          by (apply in_or_app; right; left; reflexivity).
        assert (Hxn : ~ In (Build_ScheduledEvent k (IE wt hu (sFaa (Sn i) 2))) (g1 ++ g2)) by exact (NoDup_remove_2 _ _ _ Hgnd).
        assert (Hin : forall ev, In ev (IE wt hF (sFaa (Sn i) 2) :: map (fun hs => IE wt hs (sRd (So i))) hss ++
                                      [IE wt hA (sWr (So i) (τ + 1)); IE wt hX (sWr (Sx i) vx); IE wt hY (sWr (Sy i) vy);
                                       IE wt hR (sRd (So i)); IE wt hW (sWr (So i) (w + 1))]) ->
                          In (Build_ScheduledEvent k ev) (g1 ++ Build_ScheduledEvent k (IE wt hu (sFaa (Sn i) 2)) :: g2)).
        { intros ev Hev. apply (Hgh (Build_ScheduledEvent k ev) eq_refl). exists ev. split; [exact Hev | reflexivity]. }
        (* the emitted faa is the footprint's faa *)
        assert (Eh : hu = hF).
        { destruct (proj1 (Hgh (Build_ScheduledEvent k (IE wt hu (sFaa (Sn i) 2))) eq_refl) Hx) as (ev' & Hev' & Hxe).
          injection Hxe as Hxe. subst ev'.
          destruct Hev' as [E | Hev']; [apply IE_inj in E as (_ & E & _); symmetry; exact E |].
          exfalso. apply in_app_or in Hev' as [Hm | Hm].
          - apply in_map_iff in Hm as (hs & E & _). apply IE_inj in E as (_ & _ & E). discriminate E.
          - destruct Hm as [E | [E | [E | [E | [E | []]]]]]; apply IE_inj in E as (_ & _ & E); discriminate E. }
        subst hu.
        (* afterwards [k] owns no faa *)
        assert (Hnf : ~ Owns si k (isFaa i) (g1 ++ g2)).
        { intros (e & He & Ho & (n0 & Hq)).
          pose proof (incl_remove_mid si g1 g2 (Build_ScheduledEvent k (IE wt hF (sFaa (Sn i) 2))) e He) as He0.
          destruct (proj1 (Hgh e Ho) He0) as (ev & Hev & ->). unfold gop in Hq.
          destruct Hev as [<- | Hev]; [exact (Hxn He) |].
          apply in_app_or in Hev as [Hm | Hm].
          - apply in_map_iff in Hm as (hs & <- & _). cbn in Hq. discriminate Hq.
          - destruct Hm as [<- | [<- | [<- | [<- | [<- | []]]]]]; cbn in Hq; discriminate Hq. }
        assert (Hne_e : forall hj o, o <> sFaa (Sn i) 2 ->
                          Build_ScheduledEvent k (IE wt hj o) <> Build_ScheduledEvent k (IE wt hF (sFaa (Sn i) 2))).
        { intros hj o Ho E. apply (f_equal (gop si)) in E. cbn in E. exact (Ho E). }
        assert (HwA : In (Build_ScheduledEvent k (IE wt hA (sWr (So i) (τ + 1)))) (g1 ++ g2)).
        { apply (in_rm g1 g2 _ _ (Hin _ ltac:(right; apply in_or_app; right; left; reflexivity))).
          apply Hne_e. discriminate. }
        assert (HwW : In (Build_ScheduledEvent k (IE wt hW (sWr (So i) (w + 1)))) (g1 ++ g2)).
        { apply (in_rm g1 g2 _ _ (Hin _ ltac:(right; apply in_or_app; right; do 4 right; left; reflexivity))).
          apply Hne_e. discriminate. }
        (* the acquire and the release write are distinct entries: [hA ≠ hW] *)
        assert (HAW : hA <> hW).
        { intros E. apply (NoDup_remove_2 (hF :: hss) [hX; hY; hR; hW] hA Hnd). rewrite E.
          right. apply in_or_app. right. do 3 right. left. reflexivity. }
        assert (Hdis : Build_ScheduledEvent k (IE wt hA (sWr (So i) (τ + 1))) <>
                       Build_ScheduledEvent k (IE wt hW (sWr (So i) (w + 1)))).
        { intros E. apply (f_equal se_event) in E. cbn in E. apply IE_inj in E as (_ & E & _). exact (HAW E). }
        (* the coupling of the write at [ls_inv]: its pending acquire *)
        assert (Hcoup : forall ls, lin_lookup k ls P0 -> Coup si k ls (g1 ++ g2)).
        { intros ls Hls. rewrite (RelaxedHoareInherit.lookup_unique_gen P0 k _ _ (ic_wf _ _ _ _ _ _ _ HC) Hls Hl).
          unfold Coup. cbn. intros _.
          exists (Build_ScheduledEvent k (IE wt hA (sWr (So i) (τ + 1)))). split; [exact HwA | split; reflexivity]. }
        destruct (isl_faa si tw k wt hF i 2 σ σ' A Pf P0 _ _ HI Hge Hst Hcoup) as [HI' HG].
        pose proof (step_ie_faa σ σ' wt hF (Sn i) 2 Hst) as Hregs.
        exists (POk (A, Pf) P0). split; [apply rt_refl |]. split; [| split; [exact HI' |]].
        - split; [| split].
          + exists A, Pf, P0. split; [reflexivity |]. split; [| exact Logic.I].
            split; [exists vx, vy, (@ls_inv FS wop0); split; [exact Hl | reflexivity] |].
            split; [exact Hnf |]. exists (Build_ScheduledEvent k (IE wt hA (sWr (So i) (τ + 1)))).
            split; [exact HwA |]. split; [reflexivity | exists (τ + 1); reflexivity].
          + exists A, Pf, P0. split; [reflexivity | exact Hl].
          + exists (Build_ScheduledEvent k (IE wt hA (sWr (So i) (τ + 1)))),
              (Build_ScheduledEvent k (IE wt hW (sWr (So i) (w + 1)))).
            split; [exact Hdis |]. split; [exact HwA |]. split; [exact HwW |]. split; [reflexivity |]. split; [reflexivity |].
            split; [exists (τ + 1); reflexivity | exists (w + 1); reflexivity].
        - apply gf_intro; [exact HG | apply incl_remove_mid | | | |].
          + apply keep_other. intros (v0 & Hv). cbn in Hv. discriminate Hv.
          + rewrite Hregs. apply upd_neq_q. discriminate.
          + left. rewrite Hregs. apply upd_neq_x. discriminate.
          + left. rewrite Hregs. apply upd_neq_y. discriminate.
      Qed.

      (** *** A spin's emission ([updS]): no register is written
          ([isl_inv_noreg]); the coupling is a pending write of [owner_i]
          ([KTwo]); the record holds [owner_i] ([read_inv_mine]). *)
      Lemma updS hs (P : Assn VE VF) :
        (forall s, P s -> WP s) -> EvUpdate IS GF k (IE wt hs (sRd (So i))) P (WS1 hs).
      Proof.
        intros HP σ p γ γ' Hpre HI Hge σ' Hst.
        destruct (HP _ Hpre) as ((A & Pf & P0 & Hp & Hh & _) & (A1 & Pf1 & P1 & Hp1 & Hl) & H2).
        cbn [ps_poss ps_ghost ps_mem fst snd] in Hp, Hp1, Hh, H2. subst p. injection Hp1 as <- <- <-.
        pose proof HI as (A' & Pf' & P' & Hp' & Hru & HC). cbn in Hp'. injection Hp' as <- <- <-.
        cbn [regs ps_mem ps_ghost fst snd] in Hru, HC.
        pose proof Hge as Hge0. destruct (ghost_emit_ie si k wt hs (sRd (So i)) γ γ' Hge0) as (g1 & g2 & Hγ & Hγ' & _).
        subst γ γ'.
        destruct H2 as (e1 & e2 & Hne & He1 & He2 & Ho1 & Ho2 & Hq1 & Hq2).
        assert (Hkeep : forall e, In e (g1 ++ Build_ScheduledEvent k (IE wt hs (sRd (So i))) :: g2) -> isWrSo i (gop si e) ->
                          In e (g1 ++ g2)).
        { intros e He Hq. apply (in_rm g1 g2 _ e He). intros ->. destruct Hq as (v0 & Hv). cbn in Hv. discriminate Hv. }
        pose proof (Hkeep e1 He1 Hq1) as He1'. pose proof (Hkeep e2 He2 Hq2) as He2'.
        assert (Hcoup : forall ls, lin_lookup k ls P0 -> Coup si k ls (g1 ++ g2)).
        { intros ls Hls. rewrite (RelaxedHoareInherit.lookup_unique_gen P0 k _ _ (ic_wf _ _ _ _ _ _ _ HC) Hls Hl).
          unfold Coup. cbn. intros _. exists e1. split; [exact He1' |]. split; [exact Ho1 | exact (wrso_atso i _ Hq1)]. }
        destruct (isl_inv_noreg si tw k wt hs (sRd (So i)) σ σ' A Pf P0 _ _ HI Hge Hst eq_refl Hcoup) as [HI' HG].
        destruct (read_inv_mine wt hs (So i) σ σ' Hru Hst) as [Hregs Hmine].
        exists (POk (A, Pf) P0). split; [apply rt_refl |]. split; [| split; [exact HI' |]].
        - exists (fst (fst σ) (So i)). split; [exact Hmine |]. split; [| split].
          + exists A, Pf, P0. split; [reflexivity |]. split.
            * apply (holder_emit si i k P0 g1 g2 _ Hh). intros [_ (v0 & Hv)]. cbn in Hv. discriminate Hv.
            * unfold regs. cbn [ps_mem fst]. rewrite Hregs. reflexivity.
          + exists A, Pf, P0. split; [reflexivity | exact Hl].
          + exists e1, e2. auto 10.
        - apply gf_intro; [exact HG | apply incl_remove_mid | | rewrite Hregs; reflexivity | left; rewrite Hregs; reflexivity |
                           left; rewrite Hregs; reflexivity].
          intros e He _ Hq. exact (Hkeep e He Hq).
      Qed.

      (** *** A spin's response [o] ([updSr]): the record identifies [o]
          with [owner_i] ([eihl_mine_res]). *)
      Lemma updSr hs (o : nat) (P : Assn VE VF) :
        (forall s, P s -> WS1 hs s) ->
        EvUpdate IS GF k (Build_ThreadEvent wt (@ResEv ES hs (sRd (So i)) o)) P (WS2 o).
      Proof.
        intros HP σ p γ γ' Hpre HI Hge σ' Hst. cbn in Hge. subst γ'.
        destruct (HP _ Hpre) as (w & Hm & Hh & Hl & H2).
        pose proof (eihl_mine_res (E := ES) δS (wt, hs) _ (sRd (So i)) o σ σ' Hm Hst) as E.
        apply rd_rec_inj in E. subst w.
        destruct (isl_response si tw k wt hs (sRd (So i)) o σ σ' p γ HI Hst) as [HI' HG].
        pose proof (step_res σ σ' wt hs (sRd (So i)) o Hst) as Hregs.
        exists p. split; [apply rt_refl |]. split; [| split; [exact HI' |]].
        - split; [| split; [exact Hl | exact H2]].
          destruct Hh as (A & Pf & P0 & Hp & Hh & Hq). exists A, Pf, P0. split; [exact Hp |]. split; [exact Hh |].
          unfold regs in *. cbn [ps_mem fst] in *. rewrite Hregs. exact Hq.
        - apply gf_intro; [exact HG | intros x Hx; exact Hx | intros e He _ _; exact He | rewrite Hregs; reflexivity |
                           left; rewrite Hregs; reflexivity | left; rewrite Hregs; reflexivity].
      Qed.

      (** *** The acquire [wr owner_i (w+1)] ([updA]): the linearization
          point ([isl_wr_lp]; readiness by [ready_write], premise [Hsi]);
          [w] is even by [holder_inv_even]. *)
      Lemma updA w hu (P : Assn VE VF) :
        (forall s, P s -> WS2 w s) ->
        EvUpdate IS (GS k) k (IE wt hu (sWr (So i) (w + 1))) P (AW w false false).
      Proof.
        intros HP σ p γ γ' Hpre HI Hge σ' Hst.
        destruct (HP _ Hpre) as ((A & Pf & P0 & Hp & Hh & Hq) & (A1' & Pf1 & P1 & Hp1 & Hl) & H2).
        cbn [ps_poss ps_ghost ps_mem fst snd] in *. subst p.
        injection Hp1 as <- <- <-.
        pose proof HI as (A' & Pf' & P' & Hp' & Hru & HC). cbn in Hp'. injection Hp' as <- <- <-.
        cbn [regs ps_mem ps_ghost fst snd] in Hru, HC, Hq.
        pose proof Hge as Hge0. destruct (ghost_emit_ie si k wt hu (sWr (So i) (w + 1)) γ γ' Hge0) as (g1 & g2 & Hγ & Hγ' & _).
        assert (Hown : Owns si k (isWrSo i) γ').
        { destruct H2 as (e1 & e2 & Hne & He1 & He2 & Ho1 & Ho2 & Hq1 & Hq2). cbn in He1, He2. subst γ γ'.
          destruct (two_rm g1 g2 _ e1 e2 Hne He1 He2) as [E1 | E2]; [exists e1 | exists e2]; auto. }
        destruct (isl_wr_lp si tw Hsi wt h i vx vy w hu σ σ' A Pf P0 γ γ' HI Hl Hh Hq Hge Hst Hown)
          as (P' & Hu & Hps & HI' & HG).
        pose proof (lin_invoke_update_is_update _ _ _ _ _ Hu) as Hu2.
        assert (Hev : Nat.even w = true).
        { rewrite <- Hq. exact (holder_inv_even _ _ _ _ _ _ _ HC i k vx vy Hh Hl). }
        exists (POk (Aupd A i (vx, vy), @RelaxedTraceLin.Build_Op FS k wop0 tt :: Pf) P').
        split; [exact Hps |]. split; [| split; [exact HI' | exact HG]].
        apply (aw_intro w false false _ (Aupd A i (vx, vy)) (@RelaxedTraceLin.Build_Op FS k wop0 tt :: Pf) P');
          cbn [ps_poss ps_ghost ps_mem fst snd];
          [reflexivity | exact (lin_update_target _ _ _ _ _ Hu2) | left; reflexivity | | | discriminate | discriminate |
           apply aupd_same | exact Hev].
        - split; [exists vx, vy, (@ls_lini FS wop0); split; [exact (lin_update_target _ _ _ _ _ Hu2) | reflexivity] |].
          split; [| exact Hown]. subst γ γ'. intros H. apply (proj1 (proj2 Hh)).
          exact (owns_incl si k _ _ _ (incl_remove_mid si g1 g2 _) H).
        - unfold regs. cbn [ps_mem fst]. rewrite (step_ie_wr σ σ' wt hu (So i) (w + 1) Hst). apply upd_so_same.
      Qed.

      (** *** Any response that changes nothing but the underlay record
          ([upd_res]). *)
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

      (** *** The data writes ([upd_data], [isl_wr_data]; [owner_i] is odd
          after the acquire and [k] still holds instance [i]). *)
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
        assert (Hodd : Nat.even (fst (fst σ) (So i)) = false).
        { rewrite Hq, Nat.add_1_r, Nat.even_succ, <- Nat.negb_even, Ev. reflexivity. }
        assert (Hl' : l = Sx i \/ l = Sy i) by (destruct Hlw as [(-> & _) | (-> & _)]; auto).
        assert (Hlq : l <> So i) by (destruct Hl' as [-> | ->]; discriminate).
        destruct (isl_wr_data si tw wt h i vx vy l w hu σ σ' A Pf P0 γ γ' HI (lini_hasop P0 Hl) (lini_not_inv P0 Hwf Hl)
                    Hh Hodd Hl' Hge Hst) as [HI' HG].
        pose proof (step_ie_wr σ σ' wt hu l w Hst) as Hregs.
        pose proof Hge as Hge0. destruct (ghost_emit_ie si k wt hu (sWr l w) γ γ' Hge0) as (g1 & g2 & Hγ & Hγ' & _). subst γ γ'.
        assert (Hnw : ~ isWrSo i (gop si (Build_ScheduledEvent k (IE wt hu (sWr l w))))).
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

      (** *** The release read's emission ([updRR]): no register is written
          ([isl_inv_noreg]); [k] has linearized, so its coupling holds
          whatever its ghost ([coup_lin_write]); its record holds
          [owner_i]. *)
      Lemma updRR hr v (P : Assn VE VF) :
        (forall s, P s -> AW v false false s) -> EvUpdate IS GF k (IE wt hr (sRd (So i))) P (WR1 hr).
      Proof.
        intros HP σ p γ γ' Hpre HI Hge σ' Hst.
        destruct (aw_inv v false false _ (HP _ Hpre)) as (A & Pf & P0 & Hp & Hl & Hr & Hh & Hq & _ & _ & Ha & Ev).
        cbn [ps_poss ps_ghost ps_mem fst snd] in *. subst p.
        pose proof HI as (A' & Pf' & P' & Hp' & Hru & HC). cbn in Hp'. injection Hp' as <- <- <-.
        cbn [regs ps_mem ps_ghost fst snd] in Hru, HC.
        pose proof (ic_wf _ _ _ _ _ _ _ HC) as Hwf.
        destruct (isl_inv_noreg si tw k wt hr (sRd (So i)) σ σ' A Pf P0 γ γ' HI Hge Hst eq_refl
                    (coup_lin_write si k i vx vy P0 γ' Hwf (lini_hasop P0 Hl) (lini_not_inv P0 Hwf Hl))) as [HI' HG].
        destruct (read_inv_mine wt hr (So i) σ σ' Hru Hst) as [Hregs Hmine].
        pose proof Hge as Hge0. destruct (ghost_emit_ie si k wt hr (sRd (So i)) γ γ' Hge0) as (g1 & g2 & Hγ & Hγ' & _).
        subst γ γ'.
        exists (POk (A, Pf) P0). split; [apply rt_refl |]. split; [| split; [exact HI' |]].
        - exists (fst (fst σ) (So i)). split; [exact Hmine |].
          exists A, Pf, P0. split; [reflexivity |]. split.
          + apply (holder_emit si i k P0 g1 g2 _ Hh). intros [_ (v0 & Hv)]. cbn in Hv. discriminate Hv.
          + unfold regs. cbn [ps_mem fst]. rewrite Hregs. reflexivity.
        - apply gf_intro; [exact HG | apply incl_remove_mid | | rewrite Hregs; reflexivity | left; rewrite Hregs; reflexivity |
                           left; rewrite Hregs; reflexivity].
          apply keep_other. intros (v0 & Hv). cbn in Hv. discriminate Hv.
      Qed.

      (** *** The release read's response [u] ([updRRr]): [owner_i = u]. *)
      Lemma updRRr hr (u : nat) (P : Assn VE VF) :
        (forall s, P s -> WR1 hr s) ->
        EvUpdate IS GF k (Build_ThreadEvent wt (@ResEv ES hr (sRd (So i)) u)) P (WR2 u).
      Proof.
        intros HP σ p γ γ' Hpre HI Hge σ' Hst. cbn in Hge. subst γ'.
        destruct (HP _ Hpre) as (w & Hm & Hh).
        pose proof (eihl_mine_res (E := ES) δS (wt, hr) _ (sRd (So i)) u σ σ' Hm Hst) as E.
        apply rd_rec_inj in E. subst w.
        destruct (isl_response si tw k wt hr (sRd (So i)) u σ σ' p γ HI Hst) as [HI' HG].
        pose proof (step_res σ σ' wt hr (sRd (So i)) u Hst) as Hregs.
        exists p. split; [apply rt_refl |]. split; [| split; [exact HI' |]].
        - destruct Hh as (A & Pf & P0 & Hp & Hh & Hq). exists A, Pf, P0. split; [exact Hp |]. split; [exact Hh |].
          unfold regs in *. cbn [ps_mem fst] in *. rewrite Hregs. exact Hq.
        - apply gf_intro; [exact HG | intros x Hx; exact Hx | intros e He _ _; exact He | rewrite Hregs; reflexivity |
                           left; rewrite Hregs; reflexivity | left; rewrite Hregs; reflexivity].
      Qed.

      (** *** The release write [wr owner_i (u+1)] ([updRW], [isl_wr_rel]
          with [w := u]): [AW v true true] gives [owner_i = v+1] with [v]
          even and the data registers; [WR2 u] gives [owner_i = u]; so
          [u = v+1] is odd. *)
      Lemma updRW v u hu (P : Assn VE VF) :
        (forall s, P s -> AW v true true s /\ WR2 u s) -> EvUpdate IS (GS k) k (IE wt hu (sWr (So i) (u + 1))) P KLin.
      Proof.
        intros HP σ p γ γ' Hpre HI Hge σ' Hst.
        destruct (HP _ Hpre) as [Haw Hr2].
        destruct (aw_inv v true true _ Haw) as (A & Pf & P0 & Hp & Hl & Hr & Hh & Hq & Hx & Hy & Ha & Ev).
        destruct Hr2 as (A2 & Pf2 & P2 & Hp2 & _ & Hu).
        rewrite Hp in Hp2. injection Hp2 as <- <- <-.
        cbn [ps_poss ps_ghost ps_mem fst snd] in Hp, Hh. subst p.
        pose proof HI as (A' & Pf' & P' & Hp' & Hru & HC). cbn in Hp'. injection Hp' as <- <- <-.
        cbn [regs ps_mem ps_ghost fst snd] in Hru, HC.
        pose proof (ic_wf _ _ _ _ _ _ _ HC) as Hwf.
        unfold regs in Hq, Hx, Hy, Hu. cbn [ps_mem fst] in Hq, Hx, Hy, Hu.
        assert (Euv : u = v + 1) by (rewrite <- Hu, Hq; reflexivity).
        assert (Hodd : Nat.even u = false) by (rewrite Euv, Nat.add_1_r, Nat.even_succ, <- Nat.negb_even, Ev; reflexivity).
        destruct (isl_wr_rel si tw wt h i vx vy u hu σ σ' A Pf P0 γ γ' HI (lini_hasop P0 Hl) (lini_not_inv P0 Hwf Hl)
                    Hh Hu Hodd (Hx eq_refl) (Hy eq_refl) Ha Hge Hst) as [HI' HG].
        exists (POk (A, Pf) P0). split; [apply rt_refl |]. split; [| split; [exact HI' | exact HG]].
        exists A, Pf, P0. auto.
      Qed.

      (** ** Part 8. The updates in slot form ([SUpd]), one per position *)

      Lemma supd_eq a L n ev c r :
        wck a (n / 2) = c -> n mod 2 = r ->
        (SUpd a L n ev <->
         EvUpdate IS (wguar c r) k (untag ev) (fun s => wstart n s /\ forall d, wka (win_k c r L n ev d) s)
           (wka (wpost_k c r L n ev))).
      Proof. intros <- <-. reflexivity. Qed.

      (** Position 0: the faa. *)
      Lemma supd_F0 a L ev hu : untag ev = IE wt hu (sFaa (Sn i) 2) -> SUpd a L 0 ev.
      Proof.
        intros Hu. apply (proj2 (supd_eq a L 0 ev CF 0 (wck_F a) eq_refl)). cbn [wguar wpost_k]. rewrite Hu.
        apply (updF hu). intros s [Hs _]. exact Hs.
      Qed.

      (** A spin's invocation: its in-edge from the previous call. *)
      Lemma supd_S0 a L n ev hs :
        n mod 2 = 0 -> 1 <= n / 2 -> n / 2 < a -> untag ev = IE wt hs (sRd (So i)) -> SUpd a L n ev.
      Proof.
        intros Hm H1 H2 Hu. assert (Hh : evh ev = hs) by (unfold evh; rewrite Hu; reflexivity).
        apply (proj2 (supd_eq a L n ev CS 0 (wck_S a (n / 2) H1 H2) Hm)). cbn [wguar win_k wpost_k]. rewrite Hu, Hh.
        apply (updS hs). intros s [_ Hin]. specialize (Hin (n - 2)). rewrite Nat.eqb_refl in Hin. exact Hin.
      Qed.

      (** A spin's response. *)
      Lemma supd_S1 a L n ev hs (o : nat) :
        n mod 2 = 1 -> 1 <= n / 2 -> n / 2 < a -> untag ev = Build_ThreadEvent wt (@ResEv ES hs (sRd (So i)) o) ->
        SUpd a L n ev.
      Proof.
        intros Hm H1 H2 Hu. assert (Hh : evh ev = hs) by (unfold evh; rewrite Hu; reflexivity).
        assert (Hv : evv ev = o) by (unfold evv; rewrite Hu; reflexivity).
        apply (proj2 (supd_eq a L n ev CS 1 (wck_S a (n / 2) H1 H2) Hm)). cbn [wguar win_k wpost_k]. rewrite Hu, Hh, Hv.
        apply (updSr hs o). intros s [_ Hin]. specialize (Hin (n - 1)). rewrite Nat.eqb_refl in Hin. exact Hin.
      Qed.

      (** The acquire: its in-edge from the last spin's response, whose
          value [w] is the ticket it writes [+1]. *)
      Lemma supd_A0 a L n ev hu w :
        n mod 2 = 0 -> n / 2 = a -> 1 <= a -> untag ev = IE wt hu (sWr (So i) (w + 1)) -> gvat L n (n - 1) = w ->
        SUpd a L n ev.
      Proof.
        intros Hm Hn Ha Hu Hw.
        apply (proj2 (supd_eq a L n ev CA 0 ltac:(rewrite Hn; exact (wck_A a Ha)) Hm)). cbn [wguar win_k wpost_k].
        rewrite Hu, Hw. apply (updA w hu). intros s [_ Hin]. specialize (Hin (n - 1)). rewrite Nat.eqb_refl in Hin.
        exact Hin.
      Qed.

      (** [wr x]: its in-edge from the acquire. *)
      Lemma supd_X0 a L n ev hu :
        n mod 2 = 0 -> n / 2 = a + 1 -> untag ev = IE wt hu (sWr (Sx i) vx) -> SUpd a L n ev.
      Proof.
        intros Hm Hn Hu.
        apply (proj2 (supd_eq a L n ev CX 0 ltac:(rewrite Hn; exact (wck_X a)) Hm)). cbn [wguar win_k wpost_k].
        rewrite Hu. apply (upd_data (gvat L n (n - 3)) hu (Sx i) vx false false true false); [| left; auto].
        intros s [_ Hin]. specialize (Hin (n - 2)). rewrite Nat.eqb_refl in Hin. exact Hin.
      Qed.

      (** [wr y]: its in-edge from [wr x]. *)
      Lemma supd_Y0 a L n ev hu :
        n mod 2 = 0 -> n / 2 = a + 2 -> untag ev = IE wt hu (sWr (Sy i) vy) -> SUpd a L n ev.
      Proof.
        intros Hm Hn Hu.
        apply (proj2 (supd_eq a L n ev CY 0 ltac:(rewrite Hn; exact (wck_Y a)) Hm)). cbn [wguar win_k wpost_k].
        rewrite Hu. apply (upd_data (gvat L n (n - 5)) hu (Sy i) vy true false true true); [| right; auto].
        intros s [_ Hin]. specialize (Hin (n - 2)). rewrite Nat.eqb_refl in Hin. exact Hin.
      Qed.

      (** The release read: its in-edge from the acquire. *)
      Lemma supd_RR0 a L n ev hr :
        n mod 2 = 0 -> n / 2 = a + 3 -> untag ev = IE wt hr (sRd (So i)) -> SUpd a L n ev.
      Proof.
        intros Hm Hn Hu. assert (Hh : evh ev = hr) by (unfold evh; rewrite Hu; reflexivity).
        apply (proj2 (supd_eq a L n ev CRR 0 ltac:(rewrite Hn; exact (wck_RR a)) Hm)). cbn [wguar win_k wpost_k].
        rewrite Hu, Hh. apply (updRR hr (gvat L n (n - 7))).
        intros s [_ Hin]. specialize (Hin (n - 6)). rewrite Nat.eqb_refl in Hin. exact Hin.
      Qed.

      (** The release read's response. *)
      Lemma supd_RR1 a L n ev hr (u : nat) :
        n mod 2 = 1 -> n / 2 = a + 3 -> untag ev = Build_ThreadEvent wt (@ResEv ES hr (sRd (So i)) u) -> SUpd a L n ev.
      Proof.
        intros Hm Hn Hu. assert (Hh : evh ev = hr) by (unfold evh; rewrite Hu; reflexivity).
        assert (Hv : evv ev = u) by (unfold evv; rewrite Hu; reflexivity).
        apply (proj2 (supd_eq a L n ev CRR 1 ltac:(rewrite Hn; exact (wck_RR a)) Hm)). cbn [wguar win_k wpost_k].
        rewrite Hu, Hh, Hv. apply (updRRr hr u).
        intros s [_ Hin]. specialize (Hin (n - 1)). rewrite Nat.eqb_refl in Hin. exact Hin.
      Qed.

      (** The release write: its in-edges from [wr y] and from the release
          read's response, whose value [u] it writes [+1]. *)
      Lemma supd_RW0 a L n ev hu u :
        n mod 2 = 0 -> a + 4 <= n / 2 -> untag ev = IE wt hu (sWr (So i) (u + 1)) -> gvat L n (n - 1) = u ->
        SUpd a L n ev.
      Proof.
        intros Hm Hn Hu Hw.
        assert (Hn8 : 8 <= n) by dlia.
        apply (proj2 (supd_eq a L n ev CRW 0 (wck_RW a (n / 2) Hn) Hm)). cbn [wguar win_k wpost_k].
        rewrite Hu. apply (updRW (gvat L n (n - 9)) u hu).
        intros s [_ Hin]. pose proof (Hin (n - 4)) as H4. pose proof (Hin (n - 1)) as H1.
        rewrite Nat.eqb_refl in H4. rewrite (proj2 (Nat.eqb_neq (n - 1) (n - 4))), Nat.eqb_refl, Hw in H1 by lia.
        split; [exact H4 | exact H1].
      Qed.

      (** The release write's response: [KLin] is carried. *)
      Lemma supd_RW1 a L n ev hu o (r : sar o) :
        n mod 2 = 1 -> a + 4 <= n / 2 -> untag ev = Build_ThreadEvent wt (@ResEv ES hu o r) -> SUpd a L n ev.
      Proof.
        intros Hm Hn Hu.
        apply (proj2 (supd_eq a L n ev CRW 1 (wck_RW a (n / 2) Hn) Hm)). cbn [wguar win_k wpost_k].
        rewrite Hu. apply (upd_res hu o r).
        intros σ p γ σ' [_ Hin]. specialize (Hin (n - 1)). rewrite Nat.eqb_refl in Hin. exact Hin.
      Qed.

      (** The responses with a [True] in-edge and post: the faa, the
          acquire and the data writes. *)
      Lemma supd_resT a L n ev hu o (r : sar o) :
        n mod 2 = 1 -> (wck a (n / 2) = CF \/ wck a (n / 2) = CA \/ wck a (n / 2) = CX \/ wck a (n / 2) = CY) ->
        untag ev = Build_ThreadEvent wt (@ResEv ES hu o r) -> SUpd a L n ev.
      Proof.
        intros Hm Hc Hu.
        destruct Hc as [Hc | [Hc | [Hc | Hc]]]; apply (proj2 (supd_eq a L n ev _ 1 Hc Hm)); cbn [wguar win_k wpost_k];
          rewrite Hu; apply (upd_res hu o r); intros; exact Logic.I.
      Qed.

    End Call.
  End Write.
End RelaxedHoareSLTKWriteKit.
