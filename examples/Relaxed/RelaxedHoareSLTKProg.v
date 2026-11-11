(** * RelaxedHoareSLTKProg: the program layer of the RLHL SeqLock of
      Fig. 4 (ticket lock inlined) over per-instance local
      release-acquire memory with fetch-and-add

    Plan: [.rocq-review/tasks/RLHL-seqlock-ticket-lra.md] §1 (author
    decisions of 2026-11-10): the SeqLock of the paper's Fig. 4 built on
    the ticket lock of §6.3, per instance [i] over one LRA memory
    [LRA[{next_i, owner_i, x_i, y_i}]], where [owner_i] is also the
    version.  This file is the TK (ticket lock) counterpart of
    [RelaxedHoareSLLRAProg], the barrier-free seqcount without a lock,
    with the renaming of plan §0 ([Sq] → [So], [sllra] → [sltk]).  It
    holds the definitions and the program-level facts: relation and
    blocking facts, the exact tags of the writer, and productions.

    ** The objects

    - Underlay [E_L].  Locations [Sn i] ([next_i]), [So i] ([owner_i]),
      [Sx i], [Sy i] for every instance [i : nat]; operations [sRd l],
      [sWr l v] and [sFaa l n] (returns the old value and adds [n]); the
      sequential register file [δS] (one value per location, multi-copy
      atomic, no store forwarding; the faa case is that of
      [WHWQSpec.δRC]).  All modes are [Local].  Semi-independence
      [sindep] ([sindep_iff]) is textually SLLRA's: different locations,
      and either different instances, or an older plain write and a
      younger plain read.  Within an instance it is I_RA of
      LRA[{next_i, owner_i, x_i, y_i}] with fetch-and-add: I_RA contains
      only (plain write, plain read of another location), and a
      fetch-and-add is neither, so it is ordered with every call of its
      instance in both directions ([faa_not_sindep_l],
      [faa_not_sindep_r], [faa_blocks]).  Across instances every pair may
      reorder, fetch-and-add included ([cross_inst_sindep]): the cross
      part of the tensor ⊗_i LRA[{next_i, owner_i, x_i, y_i}] with
      [Local] modes ([sindep_lra_tensor]), encoded directly as one
      signature.
    - Overlay.  [FOp], [δF], [A0] and [F2 si] are those of
      [RelaxedHoareSL2Prog] (alias [SP]); the target relation [slx], the
      guard predicate [P1], [div] and [sk] are those of
      [RelaxedHoareSLLRAProg] (alias [LP], used through abbreviations; the
      inner SLLRA module is never imported).  So every statement of the
      form [F2 slx], [EI δF], [(A0, [])] is literally the SLLRA one.
    - Program (author decision 1, the ticket lock inlined):
      - writer [wnext]: [k <- faa(next_i, 2); repeat o <- rd(owner_i)
        until o = k; wr(owner_i, k+1); wr(x_i, vx); wr(y_i, vy);
        v <- rd(owner_i); wr(owner_i, v+1)].  The state [WS k n] is the
        spin loop (any number of spins); [WA k a] is the acquire, call
        [a] = 1 + number of spins;
      - reader [rnext]: Fig. 4's reader, [repeat { q1 <- rd(owner_i);
        if q1 odd: continue; a <- rd(x_i); b <- rd(y_i);
        q2 <- rd(owner_i); if q1 = q2: return (a, b) }], early
        [continue] included.  [rok] is kept for the reader kit
        ([rok_eqb]).
    - Tags (written by hand, plan §1.4).  The paper's policy
      (Appendix/implementation-details.tex l.99-111: a call depends on its
      arguments, and a control-ordered call also on κ;
      [ctrlops_Mem = {wrt}]) applied to the inlined body of decision 1,
      with κ per method body (l.298-303).  After the spin loop
      κ = {faa, every spin} = [seq 0 a], so the acquire (also by data:
      [k] comes from the faa), [wr x] and [wr y] carry [seq 0 a], and the
      release write [seq 0 a ++ [a + 3]] (data: the release read, call
      [a + 3]).  The faa, the spins, the release read and every reader
      call are untagged (reads are not control-ordered; the faa is the
      first call, κ = ∅).  [wnext_tags] fixes the exact operation and tag
      list of every writer state (the table of plan §1.4); the production
      lemmas of Part 6 give upper bounds on the tags.
    - The guard [M2w si tw] (P1: only [tw i] writes instance [i]; a write
      by another thread runs [div], so such an invocation never occurs,
      [exec_P1]), as in SLLRA; the [Guard] section is copied for this
      file's [M2]/[M2w].

    ** Blocking facts (Part 4)
    - [lb_crossing], [sb_crossing], [cross_inst_sindep]: calls of
      different instances never block each other (the LB and SB
      directions), fetch-and-add included.
    - [same_loc_blocking], [rd_order], [wr_order] (faa → spin,
      spin → spin, spin → acquire, acquire → [wr x] → [wr y] → release
      write, acquire → release read → release write), [faa_blocks].
    - [same_inst_wr_rd], [wr_xy_rr_cross]: within an instance an older
      plain write and a younger plain read of another location may cross;
      in particular the release read may pass the data writes, so nothing
      may rely on their order.

    ** Method executions (Part 6)
    - [wr_prod]: one spin; 14 events on handles [h .. h+6]; tags within
      the faa, the spin and the release read ([h], [h+1], [h+5]).
      [wr_prod2]: two spins, the first failing (the back edge of the spin
      loop); 16 events; tags within [h], [h+1], [h+2], [h+6].
      [wr_guard_prod], [wr_guard_none].
    - [rd_prod] (a validating first iteration), [rd_skip_prod] (an odd
      first read, Fig. 4's early [continue], then a validating
      iteration), [rd_retry_prod_gen] (an even first read, a failed
      validation, then a validating iteration).  The reader is untagged.

    ** Tactics (Part 5)
    Ports of SLLRA's.  [ex_step] keeps [Nat.even]/[Nat.eqb] folded, and
    each production rewrites the branch condition explicitly; [deps_within]
    walks the event list with [Forall_cons] and accepts a disjunctive tag
    bound; [cross_ok] has one more branch, for a three-source tag bound;
    [ei_inv] is unchanged, and its second alternative also solves a
    fetch-and-add invocation.

    ** Scope
    - Underlay: LRA of trace.tex Ex. ex:local-ra with fetch-and-add, a
      sequential, multi-copy-atomic register file with the relation
      [sindep]; it is the tensor ⊗_i LRA[{next_i, owner_i, x_i, y_i}] with
      [Local] modes, encoded as one signature.
    - The paper's LRA is over the register specification of
      trace.tex Ex. ex:mem-cell (l.72-83), with [rd] and [wrt];
      fetch-and-add is an operation of RCMem (l.198-206).  This
      development adds fetch-and-add to LRA as a [δS] case, with I_RA
      unchanged and mode [Local].
    - Each SeqLock has one writer thread (P1, the guard of [M2w]).  The
      machine [wnext] has the spin loop for every number of spins;
      [wr_prod] produces one spin, [wr_prod2] two (the first returning a
      value other than the ticket), and the writer derivation
      [RelaxedHoareSLTKWrite.write_provable] covers every number of
      spins.
    - The tags are the policy applied to the inlined body of decision 1
      (above), as [wnext_tags] states them.

    ** K / S / P / R
    - K: all 49 [Lemma]/[Theorem]s of this file, and [SLoc_eq_dec], are
      closed under the global context ([Print Assumptions], Rocq 9.2.0,
      2026-11-10).
    - S: as listed above: program-level productions (one spin, two spins;
      validating, skipped and failed reader iterations), the exact tags of
      the writer ([wnext_tags]), and relation and blocking facts.
    - P: paper (the PLDI draft at
      [async-ccal/POPL2027/relaxed linearizability/PLDI]; line numbers of
      2026-11-10): Fig. 4 (figures/OverviewComposition.tex l.24-36), with
      the ticket lock of implex.tex §6.3 (l.228-239) inlined; the
      dependency policy, Appendix/implementation-details.tex l.99-111,
      with κ per method body (l.298-303), and the tags are this policy
      applied to the inlined body; LRA, trace.tex Ex. ex:local-ra
      (l.248-255), over the register specification with [rd] and [wrt],
      to which this development adds fetch-and-add (above).
    - R: reviewer W1 (the abstract claim that the RLHL SeqLock admits LB),
      now for the SeqLock of Fig. 4 itself (author decision 2026-11-10). *)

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
Require Import models.view.PrefixView.
Require Import examples.Relaxed.RelaxedHoareSL2Prog examples.Relaxed.RelaxedHoareSLLRAProg.

Import ListNotations.

Module RelaxedHoareSLTKProg.
  Import LinCCALBase.
  Import RelaxedSig.
  Import RelaxedLTSSpec.
  Import RelaxedLang.
  Import RelaxedSemantics.
  Import RelaxedHoareRun.

  (** ** Part 1. The underlay [E_L]: per-instance LRA registers with
      fetch-and-add *)

  (** Locations of instance [i]: [Sn i] is the ticket counter [next_i],
      [So i] is [owner_i] (also the SeqLock version), [Sx i] and [Sy i]
      are the data cells. *)
  Inductive SLoc : Type := Sn (i : nat) | So (i : nat) | Sx (i : nat) | Sy (i : nat).

  Definition SLoc_eq_dec (a b : SLoc) : {a = b} + {a <> b}.
  Proof. decide equality; apply Nat.eq_dec. Defined.

  Definition sl_beq (a b : SLoc) : bool :=
    match a, b with
    | Sn i, Sn j | So i, So j | Sx i, Sx j | Sy i, Sy j => Nat.eqb i j
    | _, _ => false
    end.

  Lemma sl_beq_spec a b : sl_beq a b = true <-> a = b.
  Proof.
    destruct a, b; cbn; try (split; intros H; discriminate H);
      rewrite Nat.eqb_eq; split; intros H; first [subst; reflexivity | injection H as H; exact H].
  Qed.

  Lemma sl_beq_refl a : sl_beq a a = true.
  Proof. apply sl_beq_spec. reflexivity. Qed.

  Lemma sl_beq_false_iff a b : sl_beq a b = false <-> a <> b.
  Proof. rewrite <- not_true_iff_false, sl_beq_spec. reflexivity. Qed.

  Lemma sl_beq_false a b : a <> b -> sl_beq a b = false.
  Proof. intros Hn. destruct (sl_beq a b) eqn:E; [apply sl_beq_spec in E; contradiction | reflexivity]. Qed.

  (** The instance of a location. *)
  Definition linst (l : SLoc) : nat := match l with Sn i | So i | Sx i | Sy i => i end.

  (** The operations: read, write and fetch-and-add (no barriers).
      [sFaa l n] returns the old value of [l] and adds [n]. *)
  Inductive SOp : Type :=
  | sRd (l : SLoc)
  | sWr (l : SLoc) (v : nat)
  | sFaa (l : SLoc) (n : nat).

  Definition sar (o : SOp) : Type := match o with sRd _ => nat | sWr _ _ => unit | sFaa _ _ => nat end.

  Definition SSig : Sig.t := {| Sig.op := SOp; Sig.ar := sar |}.

  Definition oloc (o : SOp) : SLoc := match o with sRd l | sWr l _ | sFaa l _ => l end.
  Definition oinst (o : SOp) : nat := linst (oloc o).
  (** Plain writes and plain reads only: a fetch-and-add is neither. *)
  Definition is_wr (o : SOp) : bool := match o with sWr _ _ => true | _ => false end.
  Definition is_rd (o : SOp) : bool := match o with sRd _ => true | _ => false end.
  Definition is_faa (o : SOp) : bool := match o with sFaa _ _ => true | _ => false end.

  (** Semi-independence, as a boolean so that closed instances compute:
      different locations, and different instances or (older plain write,
      younger plain read).  Textually that of [RelaxedHoareSLLRAProg]. *)
  Definition sindep_b (o o' : SOp) : bool :=
    negb (sl_beq (oloc o) (oloc o')) && (negb (Nat.eqb (oinst o) (oinst o')) || (is_wr o && is_rd o')).

  Definition sindep (o o' : SOp) : Prop := sindep_b o o' = true.

  Definition E_L : RelaxedSig.t :=
    {| effect := SSig; handle := nat; semi_independent := sindep; mode := fun _ => Local |}.

  Lemma sindep_dec o o' : {sindep o o'} + {~ sindep o o'}.
  Proof. unfold sindep. destruct (sindep_b o o'); [left; reflexivity | right; discriminate]. Defined.

  Lemma sindep_iff o o' :
    sindep o o' <->
    oloc o <> oloc o' /\ (oinst o <> oinst o' \/ (is_wr o = true /\ is_rd o' = true)).
  Proof.
    unfold sindep, sindep_b.
    rewrite andb_true_iff, orb_true_iff, !negb_true_iff, sl_beq_false_iff, Nat.eqb_neq, andb_true_iff.
    reflexivity.
  Qed.

  (** Two calls at one location are never semi-independent; in particular
      [sindep] is irreflexive. *)
  Lemma sindep_same_loc o o' : oloc o = oloc o' -> ~ sindep o o'.
  Proof. intros E H. apply sindep_iff in H as [H _]. contradiction. Qed.

  (** Calls of different instances are always semi-independent (a
      fetch-and-add included). *)
  Lemma cross_inst_sindep o o' : oinst o <> oinst o' -> sindep o o'.
  Proof.
    intros Hn. apply sindep_iff. split; [| left; exact Hn].
    intros E. apply Hn. unfold oinst. rewrite E. reflexivity.
  Qed.

  (** Within one instance, [sindep] is I_RA: an older plain write and a
      younger plain read of a different location. *)
  Lemma sindep_same_inst o o' :
    oinst o = oinst o' ->
    (sindep o o' <-> oloc o <> oloc o' /\ is_wr o = true /\ is_rd o' = true).
  Proof.
    intros E. rewrite sindep_iff. split.
    - intros [Hl [Hi | Hw]]; [contradiction | auto].
    - intros [Hl Hw]. auto.
  Qed.

  (** A fetch-and-add is ordered with every call of its instance, in both
      directions. *)
  Lemma faa_not_sindep_l o o' : is_faa o = true -> oinst o = oinst o' -> ~ sindep o o'.
  Proof.
    intros Hf E H. apply (sindep_same_inst o o' E) in H as (_ & Hw & _).
    destruct o; cbn in Hf, Hw; discriminate.
  Qed.

  Lemma faa_not_sindep_r o o' : is_faa o' = true -> oinst o = oinst o' -> ~ sindep o o'.
  Proof.
    intros Hf E H. apply (sindep_same_inst o o' E) in H as (_ & _ & Hr).
    destruct o'; cbn in Hf, Hr; discriminate.
  Qed.

  (** The split of [sindep] into the internal relation of each LRA
      instance and the cross part of the tensor of LRA instances with
      [Local] modes (every cross pair). *)
  Definition I_RA_inst (o o' : SOp) : Prop :=
    oinst o = oinst o' /\ oloc o <> oloc o' /\ is_wr o = true /\ is_rd o' = true.

  Lemma sindep_lra_tensor o o' : sindep o o' <-> oinst o <> oinst o' \/ I_RA_inst o o'.
  Proof.
    unfold I_RA_inst. split.
    - intros H. destruct (Nat.eq_dec (oinst o) (oinst o')) as [E | Hn]; [right | left; exact Hn].
      split; [exact E |]. exact (proj1 (sindep_same_inst o o' E) H).
    - intros [Hn | (E & Hr)]; [exact (cross_inst_sindep o o' Hn) | exact (proj2 (sindep_same_inst o o' E) Hr)].
  Qed.

  Lemma E_L_well_formed : RelaxedSig.well_formed E_L.
  Proof.
    constructor; cbn.
    - intros o H. exact (sindep_same_loc o o eq_refl H).
    - intros; exact I.
    - intros; exact I.
  Qed.

  (** *** The sequential register file *)

  Definition Regs : Type := SLoc -> nat.

  Definition regs0 : Regs := fun _ => 0.

  Definition upd (m : Regs) (l : SLoc) (v : nat) : Regs :=
    fun l' => if sl_beq l l' then v else m l'.

  Lemma upd_eq m l v : upd m l v l = v.
  Proof. unfold upd. rewrite sl_beq_refl. reflexivity. Qed.

  Lemma upd_neq m l l' v : l <> l' -> upd m l v l' = m l'.
  Proof. intros Hn. unfold upd. rewrite (sl_beq_false _ _ Hn). reflexivity. Qed.

  (** The fetch-and-add case follows [WHWQSpec.δRC] ([RCFaa]): it returns
      the old value and adds its argument. *)
  Definition δS (m : Regs) (o : SOp) : sar o -> Regs -> Prop :=
    match o as o0 return sar o0 -> Regs -> Prop with
    | sRd l => fun r m' => r = m l /\ m' = m
    | sWr l v => fun _ m' => m' = upd m l v
    | sFaa l n => fun r m' => r = m l /\ m' = upd m l (m l + n)
    end.

  Definition natv (x : RelaxedTraceLin.Op E_L) : nat :=
    match RelaxedTraceLin.op_op x as o return sar o -> nat with
    | sRd _ => fun r => r
    | sWr _ _ => fun _ => 0
    | sFaa _ _ => fun r => r
    end (RelaxedTraceLin.op_ret x).

  Lemma natv_rd u l (r : nat) : natv (@RelaxedTraceLin.Build_Op E_L u (sRd l) r) = r.
  Proof. reflexivity. Qed.

  Lemma rd_rec_inj u l (r1 r2 : nat) :
    @RelaxedTraceLin.Build_Op E_L u (sRd l) r1 = @RelaxedTraceLin.Build_Op E_L u (sRd l) r2 -> r1 = r2.
  Proof. intros H. exact (f_equal natv H). Qed.

  (** ** Part 2. The overlay: that of [RelaxedHoareSL2Prog], reused

      The overlay operations, [δF], [A0] and [F2 si] are SL2's (alias
      [SP]); the target relation [slx] and the guard predicate [P1] are
      SLLRA's (alias [LP]).  The inner SLLRA module is never imported,
      because it defines the same underlay names. *)

  Module SP := RelaxedHoareSL2Prog.
  Module LP := RelaxedHoareSLLRAProg.

  Abbreviation FOp := SP.FOp.
  Abbreviation fW := SP.fW.
  Abbreviation fR := SP.fR.
  Abbreviation far := SP.far.
  Abbreviation finst := SP.finst.
  Abbreviation F2 := SP.F2.
  Abbreviation AS := SP.AS.
  Abbreviation A0 := SP.A0.
  Abbreviation Aupd := SP.Aupd.
  Abbreviation δF := SP.δF.
  Abbreviation slRA := SP.slRA.
  Abbreviation slsi := SP.slsi.

  (** The target relation, the guard predicate, the diverging program and
      the call-key helper of [RelaxedHoareSLLRAProg] depend only on the
      overlay; they are reused as they are. *)
  Abbreviation slx := LP.slx.
  Abbreviation P1 := LP.P1.
  Abbreviation div := LP.div.
  Abbreviation sk := LP.sk.

  (** ** Part 3. The programs and the modules *)

  (** Writer states.  [W0] is before the faa; [WS k n]: ticket [k], the
      spin call about to be made has index [n] (first spin: 1);
      [WA k a]: the acquire is call [a] = 1 + number of spins; [WX], [WY],
      [WR]: before [wr x], [wr y] and the release read; [WW k a v]: [v] is
      the value of the release read. *)
  Inductive WSt : Type :=
  | W0
  | WS (k n : nat)
  | WA (k a : nat)
  | WX (k a : nat) | WY (k a : nat) | WR (k a : nat)
  | WW (k a v : nat)
  | WD.

  (** The writer (plan §1.4).  The acquire, [wr x] and [wr y] are tagged
      with [seq 0 a] (the faa and every spin read: κ after the spin loop,
      plus the data dependency of [k + 1] on the faa); the release write
      with [seq 0 a ++ [a + 3]] (κ, plus the data dependency on the
      release read, call [a + 3]).  The other calls are untagged. *)
  Definition wnext (i vx vy : nat) (st : WSt) : SStep SSig WSt unit :=
    match st with
    | W0 => SCall (sFaa (Sn i) 2) [] (fun k => WS k 1)
    | WS k n => SCall (sRd (So i)) [] (fun o => if Nat.eqb o k then WA k (S n) else WS k (S n))
    | WA k a => SCall (sWr (So i) (k + 1)) (seq 0 a) (fun _ => WX k a)
    | WX k a => SCall (sWr (Sx i) vx) (seq 0 a) (fun _ => WY k a)
    | WY k a => SCall (sWr (Sy i) vy) (seq 0 a) (fun _ => WR k a)
    | WR k a => SCall (sRd (So i)) [] (fun v => WW k a v)
    | WW k a v => SCall (sWr (So i) (v + 1)) (seq 0 a ++ [a + 3]) (fun _ => WD)
    | WD => SDone tt
    end.

  (** The exact operation and tag list of every writer state, i.e. the
      table of plan §1.4: the faa, the spins and the release read are
      untagged; the acquire, [wr x] and [wr y] carry [seq 0 a]; the
      release write carries [seq 0 a ++ [a + 3]].  ([wr_prod] and
      [wr_prod2] give upper bounds on the tags.) *)
  Lemma wnext_tags i vx vy :
    (exists f, wnext i vx vy W0 = SCall (sFaa (Sn i) 2) [] f) /\
    (forall k n, exists f, wnext i vx vy (WS k n) = SCall (sRd (So i)) [] f) /\
    (forall k a, exists f, wnext i vx vy (WA k a) = SCall (sWr (So i) (k + 1)) (seq 0 a) f) /\
    (forall k a, exists f, wnext i vx vy (WX k a) = SCall (sWr (Sx i) vx) (seq 0 a) f) /\
    (forall k a, exists f, wnext i vx vy (WY k a) = SCall (sWr (Sy i) vy) (seq 0 a) f) /\
    (forall k a, exists f, wnext i vx vy (WR k a) = SCall (sRd (So i)) [] f) /\
    (forall k a v, exists f, wnext i vx vy (WW k a v) = SCall (sWr (So i) (v + 1)) (seq 0 a ++ [a + 3]) f) /\
    wnext i vx vy WD = SDone tt.
  Proof.
    split; [eexists; reflexivity |].
    split; [intros; eexists; reflexivity |].
    split; [intros; eexists; reflexivity |].
    split; [intros; eexists; reflexivity |].
    split; [intros; eexists; reflexivity |].
    split; [intros; eexists; reflexivity |].
    split; [intros; eexists; reflexivity |].
    reflexivity.
  Qed.

  (** Reader states: [RG] begins an iteration; [RX s], [RY s a],
      [RT s a c] carry the values read so far; [RD a c] is done. *)
  Inductive RSt : Type := RG | RX (s : nat) | RY (s a : nat) | RT (s a c : nat) | RD (a c : nat).

  (** [rok] is kept for the reader kit: the validation of an iteration
      that read [s] first and [s'] last. *)
  Definition rok (s s' : nat) : bool := Nat.even s && Nat.eqb s s'.

  Lemma rok_true s : Nat.even s = true -> rok s s = true.
  Proof. intros H. unfold rok. rewrite H, Nat.eqb_refl. reflexivity. Qed.

  Lemma rok_spec s s' : rok s s' = true <-> Nat.even s = true /\ s = s'.
  Proof. unfold rok. rewrite andb_true_iff, Nat.eqb_eq. tauto. Qed.

  Lemma rok_eqb s s' : Nat.even s = true -> rok s s' = Nat.eqb s s'.
  Proof. intros H. unfold rok. rewrite H. reflexivity. Qed.

  (** The reader of Fig. 4; no call is tagged.  An odd first read
      restarts the iteration ("if q1 is odd: continue"); otherwise the
      iteration validates iff the last read equals the first. *)
  Definition rnext (i : nat) (st : RSt) : SStep SSig RSt (nat * nat) :=
    match st with
    | RG => SCall (sRd (So i)) [] (fun s => if Nat.even s then RX s else RG)
    | RX s => SCall (sRd (Sx i)) [] (fun a => RY s a)
    | RY s a => SCall (sRd (Sy i)) [] (fun c => RT s a c)
    | RT s a c => SCall (sRd (So i)) [] (fun s' => if Nat.eqb s s' then RD a c else RG)
    | RD a c => SDone (a, c)
    end.

  Definition M2 (si : FOp -> FOp -> Prop) : RelaxedModuleImpl E_L (F2 si) :=
    fun op _ =>
      match op as o return Prog E_L (far o) with
      | fW i vx vy => run (G := E_L) (wnext i vx vy) [] W0
      | fR i => run (G := E_L) (rnext i) [] RG
      end.

  (** *** The guarded module [M2w] (precondition P1 by a thread guard) *)

  Definition M2w (si : FOp -> FOp -> Prop) (tw : nat -> tid) : RelaxedModuleImpl E_L (F2 si) :=
    fun op t =>
      match op as o return Prog E_L (far o) with
      | fW i vx vy => if Pos.eqb t (tw i) then M2 si (fW i vx vy) t else div
      | fR i => M2 si (fR i) t
      end.

  (** The guard section of [RelaxedHoareSLLRAProg], for this file's [M2]
      and [M2w]. *)
  Section Guard.
    Import RelaxedModuleSemantics.
    Context (si : FOp -> FOp -> Prop) (tw : nat -> tid).
    Context (V : LTS E_L).

    Lemma exec_guard (c c' : TaggedModuleConfig V) evs :
      module_execution_tagged V (M2 si) c evs c' ->
      (forall t h i vx vy, In (OverlayEvent (Build_ThreadEvent t (@InvEv (F2 si) h (fW i vx vy)))) evs -> t = tw i) ->
      module_execution_tagged V (M2w si tw) c evs c'.
    Proof.
      induction 1 as [c | c1 c2 c3 ev trace Hstep Hexec IH]; intros Hg; [constructor |].
      econstructor; [| apply IH; intros t h i vx vy Hin; apply (Hg t h i vx vy); right; exact Hin].
      destruct Hstep as [t h op q pool queue used tr ret Hfc Hm Hft | cand q q' pool queue queue' used Hsel Hlts
                        | t h op ret q pool pool' queue used Hfin Hdone].
      - apply tagged_invoke; [exact Hfc | | exact Hft].
        destruct op as [i vx vy | i]; [| exact Hm].
        assert (Ht : t = tw i) by (apply (Hg t h i vx vy); left; reflexivity). subst t.
        cbn [M2w]. rewrite Pos.eqb_refl. exact Hm.
      - apply tagged_underlay; assumption.
      - apply tagged_return; assumption.
    Qed.

    Theorem mtraces_guard σ0 s :
      RelaxedHoareCompLin.MTraces V (M2 si) σ0 s -> P1 tw s -> RelaxedHoareCompLin.MTraces V (M2w si tw) σ0 s.
    Proof.
      intros (evs & c & Hex & Hs) HP. exists evs, c. split; [| exact Hs].
      apply (exec_guard _ _ _ Hex). intros t h i vx vy Hin. apply (HP t h i vx vy). rewrite <- Hs.
      exact (LP.overlay_events_in _ _ Hin).
    Qed.

    Lemma exec_unguard (c c' : TaggedModuleConfig V) evs :
      module_execution_tagged V (M2w si tw) c evs c' ->
      module_execution_tagged V (M2 si) c evs c'.
    Proof.
      induction 1 as [c | c1 c2 c3 ev trace Hstep Hexec IH]; [constructor |].
      econstructor; [| exact IH].
      destruct Hstep as [t h op q pool queue used tr ret Hfc Hm Hft | cand q q' pool queue queue' used Hsel Hlts
                        | t h op ret q pool pool' queue used Hfin Hdone].
      - apply tagged_invoke; [exact Hfc | | exact Hft].
        destruct op as [i vx vy | i]; [| exact Hm]. cbn [M2w] in Hm.
        destruct (Pos.eqb t (tw i)); [exact Hm | exfalso; exact (LP.div_no_produce t tr ret Hm)].
      - apply tagged_underlay; assumption.
      - apply tagged_return; assumption.
    Qed.

    Theorem mtraces_unguard σ0 s :
      RelaxedHoareCompLin.MTraces V (M2w si tw) σ0 s -> RelaxedHoareCompLin.MTraces V (M2 si) σ0 s.
    Proof. intros (evs & c & Hex & Hs). exists evs, c. split; [exact (exec_unguard _ _ _ Hex) | exact Hs]. Qed.

    Lemma exec_P1 (c c' : TaggedModuleConfig V) evs :
      module_execution_tagged V (M2w si tw) c evs c' ->
      forall t h i vx vy, In (OverlayEvent (Build_ThreadEvent t (@InvEv (F2 si) h (fW i vx vy)))) evs -> t = tw i.
    Proof.
      induction 1 as [c | c1 c2 c3 ev trace Hstep Hexec IH]; intros t0 h0 i0 vx0 vy0 Hin; [destruct Hin |].
      destruct Hin as [Heq | Hin]; [| exact (IH t0 h0 i0 vx0 vy0 Hin)]. subst ev.
      inversion Hstep as [t h op q pool queue used tr ret Hfc Hm Hft E1 E2 E3 | | ]; subst.
      cbn [M2w] in Hm. destruct (Pos.eqb_spec t0 (tw i0)) as [-> | Hne]; [reflexivity |].
      exfalso. exact (LP.div_no_produce t0 tr ret Hm).
    Qed.

    Theorem mtraces_guard_P1 σ0 s : RelaxedHoareCompLin.MTraces V (M2w si tw) σ0 s -> P1 tw s.
    Proof.
      intros (evs & c & Hex & Hs) t h i vx vy Hin. rewrite <- Hs in Hin.
      apply (exec_P1 _ _ _ Hex t h i vx vy). clear - Hin.
      induction evs as [| ev evs IH]; cbn in Hin; [destruct Hin |].
      destruct ev as [e | e]; cbn in Hin.
      - right. exact (IH Hin).
      - destruct Hin as [<- | Hin]; [left; reflexivity | right; exact (IH Hin)].
    Qed.
  End Guard.

  (** ** Part 4. Blocking facts *)

  (** The operations of a read iteration of instance [j], and of a write
      of instance [i] with one spin, ticket [k] and release value [v]. *)
  Definition rd_ops (j : nat) : list SOp := [sRd (So j); sRd (Sx j); sRd (Sy j)].

  Definition wr_ops (i k v vx vy : nat) : list SOp :=
    [sFaa (Sn i) 2; sRd (So i); sWr (So i) (k + 1); sWr (Sx i) vx; sWr (Sy i) vy; sRd (So i); sWr (So i) (v + 1)].

  Lemma rd_ops_inst j o : In o (rd_ops j) -> oinst o = j.
  Proof. intros H. repeat (destruct H as [<- | H]; [reflexivity |]). destruct H. Qed.

  Lemma wr_ops_inst i k v vx vy o : In o (wr_ops i k v vx vy) -> oinst o = i.
  Proof. intros H. repeat (destruct H as [<- | H]; [reflexivity |]). destruct H. Qed.

  (** Older read of instance [j], younger write of instance [i ≠ j]:
      no pair is ordered, the faa included, so the write may overtake the
      whole read (the LB direction). *)
  Lemma lb_crossing i j k v vx vy c w :
    i <> j -> In c (rd_ops j) -> In w (wr_ops i k v vx vy) -> sindep c w.
  Proof.
    intros Hij Hc Hw. apply cross_inst_sindep.
    rewrite (rd_ops_inst j c Hc), (wr_ops_inst i k v vx vy w Hw). congruence.
  Qed.

  (** Older write of instance [i], younger read of instance [j ≠ i]: no
      pair is ordered either (the SB direction). *)
  Lemma sb_crossing i j k v vx vy w c :
    i <> j -> In w (wr_ops i k v vx vy) -> In c (rd_ops j) -> sindep w c.
  Proof.
    intros Hij Hw Hc. apply cross_inst_sindep.
    rewrite (wr_ops_inst i k v vx vy w Hw), (rd_ops_inst j c Hc). exact Hij.
  Qed.

  (** Calls of one instance at one location are ordered. *)
  Lemma same_loc_blocking i v w a :
    ~ sindep (sRd (So i)) (sRd (So i)) /\ ~ sindep (sRd (So i)) (sWr (So i) w) /\
    ~ sindep (sWr (So i) v) (sRd (So i)) /\ ~ sindep (sWr (So i) v) (sWr (So i) w) /\
    ~ sindep (sRd (Sx i)) (sWr (Sx i) a) /\ ~ sindep (sWr (Sx i) a) (sRd (Sx i)) /\
    ~ sindep (sRd (Sy i)) (sWr (Sy i) a) /\ ~ sindep (sWr (Sy i) a) (sRd (Sy i)).
  Proof. repeat split; apply sindep_same_loc; reflexivity. Qed.

  (** Within an instance, reads never cross reads. *)
  Lemma rd_rd_blocking l l' : linst l = linst l' -> ~ sindep (sRd l) (sRd l').
  Proof.
    intros E H. apply (sindep_same_inst (sRd l) (sRd l') E) in H as (_ & H & _). discriminate H.
  Qed.

  (** Within an instance, writes never cross writes, and a read never
      crosses a younger write. *)
  Lemma wr_wr_blocking l l' v v' : linst l = linst l' -> ~ sindep (sWr l v) (sWr l' v').
  Proof.
    intros E H. apply (sindep_same_inst (sWr l v) (sWr l' v') E) in H as (_ & _ & H). discriminate H.
  Qed.

  Lemma rd_wr_blocking l l' v : linst l = linst l' -> ~ sindep (sRd l) (sWr l' v).
  Proof.
    intros E H. apply (sindep_same_inst (sRd l) (sWr l' v) E) in H as (_ & H & _). discriminate H.
  Qed.

  (** Within an instance, an older plain write and a younger plain read of
      another location may cross. *)
  Lemma same_inst_wr_rd l l' v : linst l = linst l' -> l <> l' -> sindep (sWr l v) (sRd l').
  Proof. intros E Hn. apply (sindep_same_inst (sWr l v) (sRd l') E). cbn. auto. Qed.

  (** A fetch-and-add on [next_i] is ordered with every call of instance
      [i], older or younger. *)
  Lemma faa_blocks i n o : oinst o = i -> ~ sindep (sFaa (Sn i) n) o /\ ~ sindep o (sFaa (Sn i) n).
  Proof.
    intros E. split.
    - apply faa_not_sindep_l; [reflexivity | exact (eq_sym E)].
    - apply faa_not_sindep_r; [reflexivity | exact E].
  Qed.

  (** The order inside a reader iteration: [G → X → Y → T]; [T] before the
      next iteration's [G], and a skipped [G] before the next [G]. *)
  Lemma rd_order i :
    ~ sindep (sRd (So i)) (sRd (Sx i)) /\ ~ sindep (sRd (Sx i)) (sRd (Sy i)) /\
    ~ sindep (sRd (Sy i)) (sRd (So i)) /\ ~ sindep (sRd (So i)) (sRd (So i)).
  Proof. repeat split; apply rd_rd_blocking; reflexivity. Qed.

  (** The order inside a write: faa → spin, spin → spin, spin → acquire,
      acquire → [wr x] → [wr y] → release write, and acquire → release
      read → release write. *)
  Lemma wr_order i k v vx vy :
    ~ sindep (sFaa (Sn i) 2) (sRd (So i)) /\ ~ sindep (sRd (So i)) (sRd (So i)) /\
    ~ sindep (sRd (So i)) (sWr (So i) (k + 1)) /\
    ~ sindep (sWr (So i) (k + 1)) (sWr (Sx i) vx) /\ ~ sindep (sWr (Sx i) vx) (sWr (Sy i) vy) /\
    ~ sindep (sWr (Sy i) vy) (sWr (So i) (v + 1)) /\
    ~ sindep (sWr (So i) (k + 1)) (sRd (So i)) /\ ~ sindep (sRd (So i)) (sWr (So i) (v + 1)).
  Proof.
    split; [exact (proj1 (faa_blocks i 2 (sRd (So i)) eq_refl)) |].
    split; [apply rd_rd_blocking; reflexivity |].
    split; [apply rd_wr_blocking; reflexivity |].
    split; [apply wr_wr_blocking; reflexivity |].
    split; [apply wr_wr_blocking; reflexivity |].
    split; [apply wr_wr_blocking; reflexivity |].
    split; [apply sindep_same_loc; reflexivity |].
    apply rd_wr_blocking; reflexivity.
  Qed.

  (** The release read may pass the data writes (an older plain write and
      a younger plain read of another location).  Nothing may rely on
      their order. *)
  Lemma wr_xy_rr_cross i vx vy :
    sindep (sWr (Sx i) vx) (sRd (So i)) /\ sindep (sWr (Sy i) vy) (sRd (So i)).
  Proof. split; apply same_inst_wr_rd; first [reflexivity | discriminate]. Qed.

  (** *** Lifting to the module frontier *)

  Lemma inv_cross_iff (e c : TaggedEvent E_L) t h h' o o' :
    untag e = Build_ThreadEvent t (@InvEv E_L h o) ->
    untag c = Build_ThreadEvent t (@InvEv E_L h' o') ->
    RelaxedModuleSemantics.tagged_can_cross e c <-> sindep o o'.
  Proof.
    intros He Hc. unfold RelaxedModuleSemantics.tagged_can_cross, RelaxedModuleSemantics.must_precede.
    rewrite He, Hc. cbn. split.
    - intros [Hne | [_ Hn]]; [contradiction Hne; reflexivity |].
      destruct (sindep_dec o o') as [Hs | Hs]; [exact Hs | contradiction].
    - intros Hs. right. split; [reflexivity |]. intros Hn. exact (Hn Hs).
  Qed.

  (** A same-location invocation queued earlier on the same thread blocks
      a candidate invocation. *)
  Lemma same_loc_blocks_select {F : RelaxedSig.t} (cand e : RelaxedModuleSemantics.TaggedScheduledEvent E_L F)
      queue queue' pre post t h h' o o' :
    untag (RelaxedModuleSemantics.ts_event e) = Build_ThreadEvent t (@InvEv E_L h o) ->
    untag (RelaxedModuleSemantics.ts_event cand) = Build_ThreadEvent t (@InvEv E_L h' o') ->
    oloc o = oloc o' ->
    queue = pre ++ cand :: post -> ~ In cand pre -> In e pre ->
    ~ RelaxedModuleSemantics.select_frontier_tagged cand queue queue'.
  Proof.
    intros He Hc Hl Hq Hnin Hin. apply (LP.select_blocked cand e queue queue' pre post Hq Hnin Hin).
    rewrite (inv_cross_iff _ _ t h h' o o' He Hc). exact (sindep_same_loc o o' Hl).
  Qed.

  (** ** Part 5. Tactics (ports of RelaxedHoareSLLRAProg Part 5) *)

  Ltac ex_wait v :=
    match goal with
    | |- program_execution_tagged ?t (Build_ProgramConfig (@Wait ?E ?R _ (@MkFutureRef _ ?o ?h) ?k) ?H) _ _ =>
        eapply tagged_execution_emit;
        [ eapply (@tagged_wait_pending E R t o h v k H); apply resolve_here | cbn beta ]
    end.

  (** [Nat.even] and [Nat.eqb] stay folded, so that the branch conditions
      of [wnext] and [rnext] on symbolic values can be rewritten. *)
  Ltac ex_step hh v :=
    rewrite run_unfold; cbn -[run Nat.even Nat.eqb];
    eapply tagged_execution_emit;
    [ apply tagged_futureD with (h := hh); unfold handle_fresh; cbn; lia
    | cbn beta ];
    ex_wait v.

  Ltac ex_done := rewrite run_unfold; cbn -[run]; apply tagged_execution_refl.

  Ltac deps_none :=
    repeat constructor; intros q Hq; cbn in Hq;
    first [ solve [destruct Hq as [(ix & Hi & _) _]; destruct Hi]
          | destruct Hq ].

  (** Every tag entry of an event is one of the handles of the goal's
      disjunction.  Unlike SLLRA's single-handle [deps_within], it walks
      the list with [Forall_cons] instead of [repeat constructor]:
      [constructor] also applies the [or] constructors under the binder
      [q] of a disjunctive bound (with that form this file did not
      compile in reasonable time). *)
  Ltac deps_within_one Hq :=
    first [ solve [destruct Hq]
          | solve [let ix := fresh "ix" in let Hi := fresh "Hi" in let Hn := fresh "Hn" in
                   destruct Hq as [(ix & Hi & Hn) _]; cbn in Hi;
                   repeat (destruct Hi as [<- | Hi]; [cbn in Hn; injection Hn as <-; solve [auto 6] |]);
                   destruct Hi] ].

  Ltac deps_within :=
    repeat (apply Forall_cons; [let q := fresh "q" in let Hq := fresh "Hq" in
                                intros q Hq; cbn in Hq; deps_within_one Hq |]);
    apply Forall_nil.

  Ltac untag_rw := repeat match goal with H : untag ?m = _ |- context [untag ?m] => rewrite H end.

  Ltac untag_rw_in Hx :=
    repeat match goal with H : untag ?m = _ |- _ => match type of Hx with context [untag m] => rewrite H in Hx end end.

  Ltac unpack_forall Hx :=
    repeat match type of Hx with
           | Forall _ (_ :: _) => let D := fresh "D" in apply Forall_cons_iff in Hx as [D Hx]; cbv beta in D
           end.

  Ltac not_dep :=
    let i := fresh "i" in
    let Hi := fresh "Hi" in
    let Hn := fresh "Hn" in
    intros [(i & Hi & Hn) _]; cbn in Hi;
    repeat (destruct Hi as [<- | Hi]; [cbn in Hn; try discriminate Hn; try (injection Hn as Hn; discriminate Hn) |]);
    try exact Hi.

  Ltac sindep_ok :=
    let Hn := fresh "Hn" in
    intros Hn; apply Hn; unfold sindep, sindep_b; cbn; reflexivity.

  (** As SLLRA's [cross_ok], with one more branch for a tag bound with
      three sources (a write: faa, spin, release read). *)
  Ltac cross_ok :=
    first
      [ left; cbn [RelaxedModuleSemantics.ts_event]; untag_rw; cbn; first [discriminate | assumption | congruence]
      | right; split; [cbn [RelaxedModuleSemantics.ts_event]; untag_rw; reflexivity |];
        unfold RelaxedModuleSemantics.must_precede; cbn [RelaxedModuleSemantics.ts_event]; untag_rw; cbn;
        first
          [ solve [discriminate]
          | solve [let H := fresh in intros H; exact H]
          | solve [sindep_ok]
          | solve [match goal with Hd : forall q, ~ tev_deps ?m q |- ~ tev_deps ?m _ => apply Hd end]
          | solve [match goal with Hd : forall q, tev_deps ?m q -> q = _ |- ~ tev_deps ?m _ =>
                     let H := fresh in intros H; apply Hd in H; discriminate H end]
          | solve [match goal with Hd : forall q, tev_deps ?m q -> q = _ \/ q = _ \/ q = _ |- ~ tev_deps ?m _ =>
                     let H := fresh in intros H; apply Hd in H; destruct H as [H | [H | H]]; discriminate H end]
          | solve [not_dep] ] ].

  Ltac m_next := apply RelaxedModuleSemantics.tagged_select_next; [cross_ok |].
  Ltac m_here := apply RelaxedModuleSemantics.tagged_select_here.

  (** The second alternative also solves a fetch-and-add invocation
      ([r = m l /\ m' = upd m l (m l + n)]). *)
  Ltac ei_inv :=
    cbn; untag_rw; cbn;
    first [ exists tt; eexists; split; reflexivity
          | eexists _, _; split; [split; reflexivity | reflexivity] ].
  Ltac ei_res pre := cbn; untag_rw; cbn; exists pre; eexists; split; reflexivity.

  Ltac m_step k m sel lts :=
    eapply RelaxedModuleSemantics.tagged_module_execution_cons;
    [ apply RelaxedModuleSemantics.tagged_underlay with
        (candidate := @RelaxedModuleSemantics.Build_TaggedScheduledEvent _ _ k m);
      [ cbn; sel | lts ]
    | ].

  Ltac m_finish :=
    first [ apply RelaxedModuleSemantics.finish_here
          | eapply RelaxedModuleSemantics.finish_next; [ | m_finish ]; discriminate ].

  Ltac m_return o :=
    eapply RelaxedModuleSemantics.tagged_module_execution_cons;
    [ eapply RelaxedModuleSemantics.tagged_return with (op := o);
      [ m_finish
      | cbn; intros Hin; repeat (destruct Hin as [Hin | Hin]; [discriminate Hin |]); exact Hin ]
    | ].

  (** ** Part 6. Method executions *)

  (** The untagged events of one reader iteration on handles [h .. h+3]
      that reads [s], [a], [c], [s']. *)
  Definition rd_iter_evs (t : tid) (i h s a c s' : nat) : list (ThreadEvent E_L) :=
    [Build_ThreadEvent t (@InvEv E_L h (sRd (So i))); Build_ThreadEvent t (@ResEv E_L h (sRd (So i)) s);
     Build_ThreadEvent t (@InvEv E_L (h + 1) (sRd (Sx i))); Build_ThreadEvent t (@ResEv E_L (h + 1) (sRd (Sx i)) a);
     Build_ThreadEvent t (@InvEv E_L (h + 2) (sRd (Sy i))); Build_ThreadEvent t (@ResEv E_L (h + 2) (sRd (Sy i)) c);
     Build_ThreadEvent t (@InvEv E_L (h + 3) (sRd (So i))); Build_ThreadEvent t (@ResEv E_L (h + 3) (sRd (So i)) s')].

  (** The untagged events of a skipped iteration on handle [h]: a first
      read of [owner_i] that returns [s] (odd), then "continue". *)
  Definition rd_skip_evs (t : tid) (i h s : nat) : list (ThreadEvent E_L) :=
    [Build_ThreadEvent t (@InvEv E_L h (sRd (So i))); Build_ThreadEvent t (@ResEv E_L h (sRd (So i)) s)].

  (** A read that validates at its first iteration. *)
  Lemma rd_prod si t i h s a c :
    Nat.even s = true ->
    exists tr, program_produces_tagged t (M2 si (fR i) t) tr (a, c) /\
      map untag tr = rd_iter_evs t i h s a c s /\ Forall (fun m : TaggedEvent E_L => forall q, ~ tev_deps m q) tr.
  Proof.
    intros Hs. eexists. split; [eexists; split |].
    - unfold initial_program. cbn [M2].
      ex_step h s. rewrite Hs. ex_step (h + 1) a. ex_step (h + 2) c. ex_step (h + 3) s.
      rewrite Nat.eqb_refl. ex_done.
    - constructor. repeat constructor.
    - split; [reflexivity | deps_none].
  Qed.

  (** A read whose first read of [owner_i] is odd (Fig. 4's early
      "continue") and whose next iteration validates (10 events, handles
      [h .. h+4]). *)
  Lemma rd_skip_prod si t i h s1 s a c :
    Nat.even s1 = false -> Nat.even s = true ->
    exists tr, program_produces_tagged t (M2 si (fR i) t) tr (a, c) /\
      map untag tr = rd_skip_evs t i h s1 ++ rd_iter_evs t i (h + 1) s a c s /\
      Forall (fun m : TaggedEvent E_L => forall q, ~ tev_deps m q) tr.
  Proof.
    intros Hs1 Hs. eexists. split; [eexists; split |].
    - unfold initial_program. cbn [M2].
      ex_step h s1. rewrite Hs1.
      ex_step (h + 1) s. rewrite Hs. ex_step (h + 1 + 1) a. ex_step (h + 1 + 2) c. ex_step (h + 1 + 3) s.
      rewrite Nat.eqb_refl. ex_done.
    - constructor. repeat constructor.
    - split; [reflexivity | deps_none].
  Qed.

  (** A read whose first iteration reads an even [s1] but fails
      validation ([s1 ≠ s1']) and whose second validates (16 events,
      handles [h .. h+7]). *)
  Lemma rd_retry_prod_gen si t i h s1 a1 c1 s1' s a c :
    Nat.even s1 = true -> s1 <> s1' -> Nat.even s = true ->
    exists tr, program_produces_tagged t (M2 si (fR i) t) tr (a, c) /\
      map untag tr = rd_iter_evs t i h s1 a1 c1 s1' ++ rd_iter_evs t i (h + 4) s a c s /\
      Forall (fun m : TaggedEvent E_L => forall q, ~ tev_deps m q) tr.
  Proof.
    intros Hs1 Hne Hs. eexists. split; [eexists; split |].
    - unfold initial_program. cbn [M2].
      ex_step h s1. rewrite Hs1. ex_step (h + 1) a1. ex_step (h + 2) c1. ex_step (h + 3) s1'.
      rewrite (proj2 (Nat.eqb_neq s1 s1') Hne).
      ex_step (h + 4) s. rewrite Hs. ex_step (h + 4 + 1) a. ex_step (h + 4 + 2) c. ex_step (h + 4 + 3) s.
      rewrite Nat.eqb_refl. ex_done.
    - constructor. repeat constructor.
    - split; [reflexivity | deps_none].
  Qed.

  (** The untagged events of a write on handles [h .. h+6] that takes the
      ticket [k], spins once (reading [k]) and reads [v] in its release
      (14 events). *)
  Definition wr_evs (t : tid) (i h k v vx vy : nat) : list (ThreadEvent E_L) :=
    [Build_ThreadEvent t (@InvEv E_L h (sFaa (Sn i) 2)); Build_ThreadEvent t (@ResEv E_L h (sFaa (Sn i) 2) k);
     Build_ThreadEvent t (@InvEv E_L (h + 1) (sRd (So i))); Build_ThreadEvent t (@ResEv E_L (h + 1) (sRd (So i)) k);
     Build_ThreadEvent t (@InvEv E_L (h + 2) (sWr (So i) (k + 1)));
     Build_ThreadEvent t (@ResEv E_L (h + 2) (sWr (So i) (k + 1)) tt);
     Build_ThreadEvent t (@InvEv E_L (h + 3) (sWr (Sx i) vx)); Build_ThreadEvent t (@ResEv E_L (h + 3) (sWr (Sx i) vx) tt);
     Build_ThreadEvent t (@InvEv E_L (h + 4) (sWr (Sy i) vy)); Build_ThreadEvent t (@ResEv E_L (h + 4) (sWr (Sy i) vy) tt);
     Build_ThreadEvent t (@InvEv E_L (h + 5) (sRd (So i))); Build_ThreadEvent t (@ResEv E_L (h + 5) (sRd (So i)) v);
     Build_ThreadEvent t (@InvEv E_L (h + 6) (sWr (So i) (v + 1)));
     Build_ThreadEvent t (@ResEv E_L (h + 6) (sWr (So i) (v + 1)) tt)].

  (** A write with one spin, for every handle base [h], ticket [k] and
      release value [v]; its tags are within the faa ([h]), the spin
      ([h + 1]) and the release read ([h + 5]). *)
  Lemma wr_prod si t i h k v vx vy :
    exists tr, program_produces_tagged t (M2 si (fW i vx vy) t) tr tt /\
      map untag tr = wr_evs t i h k v vx vy /\
      Forall (fun m : TaggedEvent E_L => forall q, tev_deps m q -> q = h \/ q = h + 1 \/ q = h + 5) tr.
  Proof.
    eexists. split; [eexists; split |].
    - unfold initial_program. cbn [M2].
      ex_step h k. ex_step (h + 1) k. rewrite Nat.eqb_refl.
      ex_step (h + 2) tt. ex_step (h + 3) tt. ex_step (h + 4) tt. ex_step (h + 5) v. ex_step (h + 6) tt.
      ex_done.
    - constructor. repeat constructor.
    - split; [reflexivity | deps_within].
  Qed.

  (** The untagged events of a write on handles [h .. h+7] that takes the
      ticket [k] and spins twice: the first spin reads [o] (≠ [k] in
      [wr_prod2]), the second reads [k] (16 events). *)
  Definition wr_evs2 (t : tid) (i h k o v vx vy : nat) : list (ThreadEvent E_L) :=
    [Build_ThreadEvent t (@InvEv E_L h (sFaa (Sn i) 2)); Build_ThreadEvent t (@ResEv E_L h (sFaa (Sn i) 2) k);
     Build_ThreadEvent t (@InvEv E_L (h + 1) (sRd (So i))); Build_ThreadEvent t (@ResEv E_L (h + 1) (sRd (So i)) o);
     Build_ThreadEvent t (@InvEv E_L (h + 2) (sRd (So i))); Build_ThreadEvent t (@ResEv E_L (h + 2) (sRd (So i)) k);
     Build_ThreadEvent t (@InvEv E_L (h + 3) (sWr (So i) (k + 1)));
     Build_ThreadEvent t (@ResEv E_L (h + 3) (sWr (So i) (k + 1)) tt);
     Build_ThreadEvent t (@InvEv E_L (h + 4) (sWr (Sx i) vx)); Build_ThreadEvent t (@ResEv E_L (h + 4) (sWr (Sx i) vx) tt);
     Build_ThreadEvent t (@InvEv E_L (h + 5) (sWr (Sy i) vy)); Build_ThreadEvent t (@ResEv E_L (h + 5) (sWr (Sy i) vy) tt);
     Build_ThreadEvent t (@InvEv E_L (h + 6) (sRd (So i))); Build_ThreadEvent t (@ResEv E_L (h + 6) (sRd (So i)) v);
     Build_ThreadEvent t (@InvEv E_L (h + 7) (sWr (So i) (v + 1)));
     Build_ThreadEvent t (@ResEv E_L (h + 7) (sWr (So i) (v + 1)) tt)].

  (** A write whose first spin fails ([o ≠ k]) and whose second succeeds:
      the back edge of the spin loop at the program level.  Its tags are
      within the faa ([h]), the two spins ([h + 1], [h + 2]) and the
      release read ([h + 6]). *)
  Lemma wr_prod2 si t i h k o v vx vy :
    o <> k ->
    exists tr, program_produces_tagged t (M2 si (fW i vx vy) t) tr tt /\
      map untag tr = wr_evs2 t i h k o v vx vy /\
      Forall (fun m : TaggedEvent E_L =>
                forall q, tev_deps m q -> q = h \/ q = h + 1 \/ q = h + 2 \/ q = h + 6) tr.
  Proof.
    intros Hne. eexists. split; [eexists; split |].
    - unfold initial_program. cbn [M2].
      ex_step h k. ex_step (h + 1) o. rewrite (proj2 (Nat.eqb_neq o k) Hne).
      ex_step (h + 2) k. rewrite Nat.eqb_refl.
      ex_step (h + 3) tt. ex_step (h + 4) tt. ex_step (h + 5) tt. ex_step (h + 6) v. ex_step (h + 7) tt.
      ex_done.
    - constructor. repeat constructor.
    - split; [reflexivity | deps_within].
  Qed.

  Lemma wr_guard_prod si tw t i h k v vx vy :
    tw i = t ->
    exists tr, program_produces_tagged t (M2w si tw (fW i vx vy) t) tr tt /\
      map untag tr = wr_evs t i h k v vx vy /\
      Forall (fun m : TaggedEvent E_L => forall q, tev_deps m q -> q = h \/ q = h + 1 \/ q = h + 5) tr.
  Proof.
    intros Ht. destruct (wr_prod si t i h k v vx vy) as (tr & Hp & Hm & Hd).
    exists tr. split; [| split; assumption].
    cbn [M2w]. rewrite Ht, Pos.eqb_refl. exact Hp.
  Qed.

  Lemma wr_guard_none si tw t i vx vy tr r :
    t <> tw i -> ~ program_produces_tagged t (M2w si tw (fW i vx vy) t) tr r.
  Proof.
    intros Hne. cbn [M2w]. destruct (Pos.eqb_spec t (tw i)) as [E | _]; [contradiction | apply LP.div_no_produce].
  Qed.

End RelaxedHoareSLTKProg.
