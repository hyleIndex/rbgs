(** * RelaxedHoareSLLRAProg: the program layer of the RLHL SeqLock over
      per-instance local release-acquire memory (LRA)

    SeqLocks over LRA, one memory per instance, so that two composed
    SeqLocks admit load buffering.  This file is a port of
    [RelaxedHoareSL2Prog] with the barriers removed and the underlay
    relation changed.  It holds the definitions and the execution-level
    facts on which the RLHL derivations ([RelaxedHoareSLLRAWrite],
    [RelaxedHoareSLLRARead]) and the execution results
    ([RelaxedHoareSLLRAExec], [RelaxedHoareSLLRAMP],
    [RelaxedHoareSLLRAOOTA]) are built.

    ** The objects

    - Underlay [E_L].  Registers [Sq i], [Sx i], [Sy i] for every
      instance [i : nat]; operations [sRd l] and [sWr l v] (no barriers);
      the sequential register file [δS] (one value per location,
      multi-copy atomic, no store forwarding).  All modes are [Local].
      Semi-independence [sindep] ([sindep_iff]): different locations,
      and either different instances, or an older write and a younger
      read.  Within one instance this is I_RA of LRA[{q_i, x_i, y_i}]
      (Ex. [ex:local-ra] of the paper: only a later read may pass an
      earlier write to a different location); across instances every
      pair may reorder, which is the cross part of the tensor
      ⊗_i LRA[L_i] when every mode is [local] (Def. [def:tensor-sig] of
      the paper).  [sindep_lra_tensor] states
      this split.  The tensor itself is encoded directly as one
      signature, as [RelaxedHoareSL2Prog] does for its shared memory.
    - Overlay [F2 si].  [fW i vx vy], [fR i]; the sequential pair
      specification [δF] from [A0].  The target relation is [slx]: every
      pair of calls on different instances (the tensor ⊗_i SL_i with
      [I_i = ∅] and every mode [local]).  [slRA] (from SL2, older write
      and younger read of another instance) is kept for the contrast
      results of [RelaxedHoareSLLRAExec].
    - Program.  The SL2 writer and reader without [wmb]/[rmb]:
      - writer (single writer, cached v): [v <- rd Sq_i;
        wr Sq_i (v+1) [dix 0]; wr Sx_i vx; wr Sy_i vy;
        wr Sq_i (v+2) [dix 0]];
      - reader: [s <- rd Sq_i; a <- rd Sx_i; c <- rd Sy_i;
        s' <- rd Sq_i; if rok s s' then ret (a, c) else loop].
      Under [sindep], reads never cross reads and writes never cross
      writes within an instance, and [rd Sq_i]/[wr Sq_i] share a
      location, so the invocations of each call are totally ordered
      ([rd_order], [wr_order]); the responses are not ordered with later
      invocations unless tagged.  No tag other than the data dependency of
      the counter writes is needed.  This matches the paper's dependency
      policy for memory, in which only writes are control-ordered: the
      reader has no write and the writer has no branch.  Within an
      instance, [sindep] has the shape of I_TSO: an older write and a
      younger read of another location.
    - The guard [M2w si tw] (P1: only [tw i] writes instance [i]; a
      write by another thread runs [div], so such an invocation never
      occurs, [exec_P1]), as in SL2.

    ** Blocking facts (Part 4)
    - [cross_inst_sindep]: calls of different instances never block each
      other.  This is what lets a write of instance [i] overtake an
      older read of instance [j ≠ i] (the LB direction), unlike SL2,
      where the older read's [rmb] blocks it ([RelaxedHoareSL2Prog.lb_blocking]).
    - [same_loc_blocking], [rd_order], [wr_order], [same_inst_wr_rd]
      (within an instance, an older write and a younger read of another
      location may cross).

    ** Scope
    - The underlay is the sequential, multi-copy-atomic register file
      with the relation [sindep]: the tensor ⊗_i LRA[L_i] with [Local]
      modes, encoded as one signature.
    - Writer: single writer per instance, closing increment from the
      cached opening read (as SL2's WRd).
    - Tags: reads are untagged, and the two counter writes are tagged
      with the opening read, the tags of the paper's dependency policy
      for memory (§[app:impl-sources] of the TR).
    - Each instance has one writer thread (P1), enforced by the guard
      [M2w], as in SL2.

    ** K / S / P / R
    - K: every [Lemma]/[Theorem] of this file (and of
      [RelaxedHoareSLLRAExec], 55 results together) is closed under the
      global context ([Print Assumptions], Rocq 9.2.0, 2026-11-10).
    - S: as listed above.
    - P: the seqcount SeqLock of §[sec:rlhl-seqlock] of the TR without
      its barriers, over the reads and writes of LRA (Ex. [ex:local-ra]),
      one memory per instance under the tensor (§[sec:trace:tensor]).
      The SeqLock of App. [app:rlhl-lra] of the TR is its ticket-lock
      counterpart, [RelaxedHoareSLTKProg].
    - R: the program layer on which two composed RLHL SeqLocks admit
      load buffering. *)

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
Require Import examples.Relaxed.RelaxedHoareSL2Prog.

Import ListNotations.

Module RelaxedHoareSLLRAProg.
  Import LinCCALBase.
  Import RelaxedSig.
  Import RelaxedLTSSpec.
  Import RelaxedLang.
  Import RelaxedSemantics.
  Import RelaxedHoareRun.

  (** ** Part 1. The underlay [E_L]: per-instance LRA registers *)

  Inductive SLoc : Type := Sq (i : nat) | Sx (i : nat) | Sy (i : nat).

  Definition SLoc_eq_dec (a b : SLoc) : {a = b} + {a <> b}.
  Proof. decide equality; apply Nat.eq_dec. Defined.

  Definition sl_beq (a b : SLoc) : bool :=
    match a, b with
    | Sq i, Sq j | Sx i, Sx j | Sy i, Sy j => Nat.eqb i j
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
  Definition linst (l : SLoc) : nat := match l with Sq i | Sx i | Sy i => i end.

  (** The operations: read and write (no barriers). *)
  Inductive SOp : Type :=
  | sRd (l : SLoc)
  | sWr (l : SLoc) (v : nat).

  Definition sar (o : SOp) : Type := match o with sRd _ => nat | sWr _ _ => unit end.

  Definition SSig : Sig.t := {| Sig.op := SOp; Sig.ar := sar |}.

  Definition oloc (o : SOp) : SLoc := match o with sRd l | sWr l _ => l end.
  Definition oinst (o : SOp) : nat := linst (oloc o).
  Definition is_wr (o : SOp) : bool := match o with sWr _ _ => true | sRd _ => false end.
  Definition is_rd (o : SOp) : bool := match o with sRd _ => true | sWr _ _ => false end.

  (** Semi-independence, as a boolean so that closed instances compute:
      different locations, and different instances or (older write,
      younger read). *)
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

  (** Calls of different instances are always semi-independent. *)
  Lemma cross_inst_sindep o o' : oinst o <> oinst o' -> sindep o o'.
  Proof.
    intros Hn. apply sindep_iff. split; [| left; exact Hn].
    intros E. apply Hn. unfold oinst. rewrite E. reflexivity.
  Qed.

  (** Within one instance, [sindep] is I_RA: an older write and a younger
      read of a different location. *)
  Lemma sindep_same_inst o o' :
    oinst o = oinst o' ->
    (sindep o o' <-> oloc o <> oloc o' /\ is_wr o = true /\ is_rd o' = true).
  Proof.
    intros E. rewrite sindep_iff. split.
    - intros [Hl [Hi | Hw]]; [contradiction | auto].
    - intros [Hl Hw]. auto.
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

  Definition δS (m : Regs) (o : SOp) : sar o -> Regs -> Prop :=
    match o as o0 return sar o0 -> Regs -> Prop with
    | sRd l => fun r m' => r = m l /\ m' = m
    | sWr l v => fun _ m' => m' = upd m l v
    end.

  Definition natv (x : RelaxedTraceLin.Op E_L) : nat :=
    match RelaxedTraceLin.op_op x as o return sar o -> nat with
    | sRd _ => fun r => r
    | sWr _ _ => fun _ => 0
    end (RelaxedTraceLin.op_ret x).

  Lemma natv_rd u l (r : nat) : natv (@RelaxedTraceLin.Build_Op E_L u (sRd l) r) = r.
  Proof. reflexivity. Qed.

  Lemma rd_rec_inj u l (r1 r2 : nat) :
    @RelaxedTraceLin.Build_Op E_L u (sRd l) r1 = @RelaxedTraceLin.Build_Op E_L u (sRd l) r2 -> r1 = r2.
  Proof. intros H. exact (f_equal natv H). Qed.

  (** ** Part 2. The overlay: that of [RelaxedHoareSL2Prog], reused

      The overlay operations, the sequential pair specification [δF],
      [A0] and [F2 si] are SL2's, so that SL2's trace-level results (for
      example [RelaxedHoareSL2Exec.lb2_rel_lin_slsi_gen] and
      [lb2_not_rel_lin]) apply to this module's traces unchanged.  Only
      the underlay, the programs and the target relation [slx] are new. *)

  Module SP := RelaxedHoareSL2Prog.

  Notation FOp := SP.FOp.
  Notation fW := SP.fW.
  Notation fR := SP.fR.
  Notation far := SP.far.
  Notation finst := SP.finst.
  Notation F2 := SP.F2.
  Notation AS := SP.AS.
  Notation A0 := SP.A0.
  Notation Aupd := SP.Aupd.
  Notation δF := SP.δF.
  Notation slRA := SP.slRA.
  Notation slsi := SP.slsi.

  (** The target relation: every pair of calls on different instances
      (the tensor of the instances, each with an empty relation and
      [Local] modes). *)
  Definition slx (o o' : FOp) : Prop := finst o <> finst o'.

  Lemma slx_irrefl o : ~ slx o o.
  Proof. unfold slx. auto. Qed.

  Lemma slRA_slx o o' : slRA o o' -> slx o o'.
  Proof. destruct o, o'; cbn; unfold slx; cbn; tauto. Qed.

  Lemma slsi_slx o o' : slsi o o' -> slx o o'.
  Proof. destruct o, o'; cbn; unfold slx; cbn; tauto. Qed.

  Lemma F2_slx_well_formed : RelaxedSig.well_formed (F2 slx).
  Proof. apply SP.F2_well_formed. exact slx_irrefl. Qed.

  (** ** Part 3. The programs and the modules *)

  (** Writer states: [W0] before [rd Sq_i]; then, with the value [v]
      read, before each of its four remaining calls. *)
  Inductive WSt : Type := W0 | W1 (v : nat) | W2 (v : nat) | W3 (v : nat) | W4 (v : nat) | WD.

  (** The writer: call 0 reads [Sq i]; the two writes of [Sq i] are
      tagged with call 0 ([[0]]), the data dependency of their values. *)
  Definition wnext (i vx vy : nat) (st : WSt) : SStep SSig WSt unit :=
    match st with
    | W0 => SCall (sRd (Sq i)) [] (fun v => W1 v)
    | W1 v => SCall (sWr (Sq i) (v + 1)) [0] (fun _ => W2 v)
    | W2 v => SCall (sWr (Sx i) vx) [] (fun _ => W3 v)
    | W3 v => SCall (sWr (Sy i) vy) [] (fun _ => W4 v)
    | W4 v => SCall (sWr (Sq i) (v + 2)) [0] (fun _ => WD)
    | WD => SDone tt
    end.

  (** Reader states: [RG] begins an iteration; [RX s], [RY s a],
      [RT s a c] carry the values read so far; [RD a c] is done. *)
  Inductive RSt : Type := RG | RX (s : nat) | RY (s a : nat) | RT (s a c : nat) | RD (a c : nat).

  Definition rok (s s' : nat) : bool := Nat.even s && Nat.eqb s s'.

  Lemma rok_true s : Nat.even s = true -> rok s s = true.
  Proof. intros H. unfold rok. rewrite H, Nat.eqb_refl. reflexivity. Qed.

  Lemma rok_spec s s' : rok s s' = true <-> Nat.even s = true /\ s = s'.
  Proof. unfold rok. rewrite andb_true_iff, Nat.eqb_eq. tauto. Qed.

  (** The reader; no call is tagged. *)
  Definition rnext (i : nat) (st : RSt) : SStep SSig RSt (nat * nat) :=
    match st with
    | RG => SCall (sRd (Sq i)) [] (fun s => RX s)
    | RX s => SCall (sRd (Sx i)) [] (fun a => RY s a)
    | RY s a => SCall (sRd (Sy i)) [] (fun c => RT s a c)
    | RT s a c => SCall (sRd (Sq i)) [] (fun s' => if rok s s' then RD a c else RG)
    | RD a c => SDone (a, c)
    end.

  Definition M2 (si : FOp -> FOp -> Prop) : RelaxedModuleImpl E_L (F2 si) :=
    fun op _ =>
      match op as o return Prog E_L (far o) with
      | fW i vx vy => run (G := E_L) (wnext i vx vy) [] W0
      | fR i => run (G := E_L) (rnext i) [] RG
      end.

  (** *** The guarded module [M2w] (precondition P1 by a thread guard) *)

  CoFixpoint div {E : RelaxedSig.t} {R : Type} : Prog E R := Tau div.

  Lemma div_unfold {E R} : @div E R = Tau div.
  Proof. rewrite (PPid div) at 1. reflexivity. Qed.

  Lemma div_no_produce {E R} t (tr : list (TaggedEvent E)) (r : R) : ~ program_produces_tagged t div tr r.
  Proof.
    intros (c' & Hex & Hterm).
    assert (Hinv : forall (c : ProgramConfig E R) tr c', program_execution_tagged t c tr c' ->
                     pc_prog c = div -> pc_prog c' = div).
    { clear. intros c tr c' H. induction H as [c | c1 c2 c3 tr Hs Hx IH | c1 c2 c3 m tr Hs Hx IH]; intros Hc; auto;
        apply IH; destruct c1 as [p H]; cbn in Hc; subst p; rewrite div_unfold in Hs; inversion Hs; subst; cbn;
        first [reflexivity | symmetry; apply div_unfold]. }
    specialize (Hinv _ _ _ Hex eq_refl). destruct Hterm as [H0 r0 _]. cbn in Hinv. rewrite div_unfold in Hinv.
    discriminate.
  Qed.

  Definition M2w (si : FOp -> FOp -> Prop) (tw : nat -> tid) : RelaxedModuleImpl E_L (F2 si) :=
    fun op t =>
      match op as o return Prog E_L (far o) with
      | fW i vx vy => if Pos.eqb t (tw i) then M2 si (fW i vx vy) t else div
      | fR i => M2 si (fR i) t
      end.

  Definition P1 {si : FOp -> FOp -> Prop} (tw : nat -> tid) (s : list (ThreadEvent (F2 si))) : Prop :=
    forall t h i vx vy, In (Build_ThreadEvent t (@InvEv (F2 si) h (fW i vx vy))) s -> t = tw i.

  Lemma overlay_events_in {E F : RelaxedSig.t} (evs : list (RelaxedModuleSemantics.ModuleEvent E F)) e :
    In (RelaxedModuleSemantics.OverlayEvent e) evs -> In e (RelaxedGSim.overlay_events evs).
  Proof.
    induction evs as [| ev evs IH]; [intros [] |]. intros [Heq | Hin].
    - subst ev. cbn. left. reflexivity.
    - cbn. apply in_or_app. right. exact (IH Hin).
  Qed.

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
      exact (overlay_events_in _ _ Hin).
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
        destruct (Pos.eqb t (tw i)); [exact Hm | exfalso; exact (div_no_produce t tr ret Hm)].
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
      exfalso. exact (div_no_produce t0 tr ret Hm).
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

  (** The operations of a read of instance [j] and of a write of
      instance [i] having read [v]. *)
  Definition rd_ops (j : nat) : list SOp := [sRd (Sq j); sRd (Sx j); sRd (Sy j)].

  Definition wr_ops (i v vx vy : nat) : list SOp :=
    [sRd (Sq i); sWr (Sq i) (v + 1); sWr (Sx i) vx; sWr (Sy i) vy; sWr (Sq i) (v + 2)].

  Lemma rd_ops_inst j o : In o (rd_ops j) -> oinst o = j.
  Proof. intros H. repeat (destruct H as [<- | H]; [reflexivity |]). destruct H. Qed.

  Lemma wr_ops_inst i v vx vy o : In o (wr_ops i v vx vy) -> oinst o = i.
  Proof. intros H. repeat (destruct H as [<- | H]; [reflexivity |]). destruct H. Qed.

  (** Older read of instance [j], younger write of instance [i ≠ j]:
      no pair is ordered, so the write may overtake the whole read (the
      LB direction).  Contrast [RelaxedHoareSL2Prog.lb_blocking]. *)
  Lemma lb_crossing i j v vx vy c w :
    i <> j -> In c (rd_ops j) -> In w (wr_ops i v vx vy) -> sindep c w.
  Proof.
    intros Hij Hc Hw. apply cross_inst_sindep.
    rewrite (rd_ops_inst j c Hc), (wr_ops_inst i v vx vy w Hw). congruence.
  Qed.

  (** Older write of instance [i], younger read of instance [j ≠ i]: no
      pair is ordered either (the SB direction). *)
  Lemma sb_crossing i j v vx vy w c :
    i <> j -> In w (wr_ops i v vx vy) -> In c (rd_ops j) -> sindep w c.
  Proof.
    intros Hij Hw Hc. apply cross_inst_sindep.
    rewrite (wr_ops_inst i v vx vy w Hw), (rd_ops_inst j c Hc). exact Hij.
  Qed.

  (** Calls of one instance at one location are ordered. *)
  Lemma same_loc_blocking i v w a :
    ~ sindep (sRd (Sq i)) (sRd (Sq i)) /\ ~ sindep (sRd (Sq i)) (sWr (Sq i) w) /\
    ~ sindep (sWr (Sq i) v) (sRd (Sq i)) /\ ~ sindep (sWr (Sq i) v) (sWr (Sq i) w) /\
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

  (** Within an instance, an older write and a younger read of another
      location may cross. *)
  Lemma same_inst_wr_rd l l' v : linst l = linst l' -> l <> l' -> sindep (sWr l v) (sRd l').
  Proof. intros E Hn. apply (sindep_same_inst (sWr l v) (sRd l') E). cbn. auto. Qed.

  (** The order inside a reader iteration: [G → X → Y → T], and [T] before
      the next iteration's [G]. *)
  Lemma rd_order i :
    ~ sindep (sRd (Sq i)) (sRd (Sx i)) /\ ~ sindep (sRd (Sx i)) (sRd (Sy i)) /\
    ~ sindep (sRd (Sy i)) (sRd (Sq i)) /\ ~ sindep (sRd (Sq i)) (sRd (Sq i)).
  Proof. repeat split; apply rd_rd_blocking; reflexivity. Qed.

  (** The order inside a write: [rd Sq_i → wr Sq_i → wr x → wr y → wr Sq_i]. *)
  Lemma wr_order i v vx vy :
    ~ sindep (sRd (Sq i)) (sWr (Sq i) (v + 1)) /\ ~ sindep (sWr (Sq i) (v + 1)) (sWr (Sx i) vx) /\
    ~ sindep (sWr (Sx i) vx) (sWr (Sy i) vy) /\ ~ sindep (sWr (Sy i) vy) (sWr (Sq i) (v + 2)).
  Proof.
    repeat split; first [apply rd_wr_blocking | apply wr_wr_blocking]; reflexivity.
  Qed.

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

  Lemma select_blocked {E F : RelaxedSig.t} (cand e : RelaxedModuleSemantics.TaggedScheduledEvent E F)
      (queue queue' : RelaxedModuleSemantics.TaggedQueue E F) pre post :
    queue = pre ++ cand :: post -> ~ In cand pre -> In e pre ->
    ~ RelaxedModuleSemantics.tagged_can_cross (RelaxedModuleSemantics.ts_event e) (RelaxedModuleSemantics.ts_event cand) ->
    ~ RelaxedModuleSemantics.select_frontier_tagged cand queue queue'.
  Proof.
    intros Hq Hnin Hin Hnc Hsel. revert pre Hq Hnin Hin.
    induction Hsel as [suffix | earlier queue queue' Hcross Hsel IH]; intros pre Hq Hnin Hin.
    - destruct pre as [| x pre]; [destruct Hin |]. injection Hq as -> _. apply Hnin. left. reflexivity.
    - destruct pre as [| x pre]; [destruct Hin |]. injection Hq as -> Hq.
      destruct Hin as [-> | Hin]; [exact (Hnc Hcross) |].
      apply (IH pre Hq); [intros H; apply Hnin; right; exact H | exact Hin].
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
    intros He Hc Hl Hq Hnin Hin. apply (select_blocked cand e queue queue' pre post Hq Hnin Hin).
    rewrite (inv_cross_iff _ _ t h h' o o' He Hc). exact (sindep_same_loc o o' Hl).
  Qed.

  (** ** Part 5. Tactics (ports of RelaxedHoareSL2Prog Part 5) *)

  Ltac ex_wait v :=
    match goal with
    | |- program_execution_tagged ?t (Build_ProgramConfig (@Wait ?E ?R _ (@MkFutureRef _ ?o ?h) ?k) ?H) _ _ =>
        eapply tagged_execution_emit;
        [ eapply (@tagged_wait_pending E R t o h v k H); apply resolve_here | cbn beta ]
    end.

  Ltac rok_simpl :=
    repeat match goal with
           | |- context [rok ?a ?b] =>
               let x := eval cbv in (rok a b) in
               match x with
               | true => change (rok a b) with true
               | false => change (rok a b) with false
               end
           end.

  Ltac ex_step hh v :=
    rewrite run_unfold; rok_simpl; cbn -[run rok];
    eapply tagged_execution_emit;
    [ apply tagged_futureD with (h := hh); unfold handle_fresh; cbn; lia
    | cbn beta ];
    ex_wait v.

  Ltac ex_done := rewrite run_unfold; cbn -[run]; apply tagged_execution_refl.

  Ltac deps_none :=
    repeat constructor; intros q Hq; cbn in Hq;
    first [ solve [destruct Hq as [(ix & Hi & _) _]; destruct Hi]
          | destruct Hq ].

  Ltac deps_within :=
    repeat constructor; intros q Hq; cbn in Hq;
    first [ solve [destruct Hq as [(ix & Hi & Hn) _]; destruct Hi as [<- | []]; cbn in Hn; injection Hn as <-; reflexivity]
          | solve [destruct Hq as [(ix & Hi & _) _]; destruct Hi]
          | destruct Hq ].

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
          | solve [not_dep] ] ].

  Ltac m_next := apply RelaxedModuleSemantics.tagged_select_next; [cross_ok |].
  Ltac m_here := apply RelaxedModuleSemantics.tagged_select_here.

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
    [Build_ThreadEvent t (@InvEv E_L h (sRd (Sq i))); Build_ThreadEvent t (@ResEv E_L h (sRd (Sq i)) s);
     Build_ThreadEvent t (@InvEv E_L (h + 1) (sRd (Sx i))); Build_ThreadEvent t (@ResEv E_L (h + 1) (sRd (Sx i)) a);
     Build_ThreadEvent t (@InvEv E_L (h + 2) (sRd (Sy i))); Build_ThreadEvent t (@ResEv E_L (h + 2) (sRd (Sy i)) c);
     Build_ThreadEvent t (@InvEv E_L (h + 3) (sRd (Sq i))); Build_ThreadEvent t (@ResEv E_L (h + 3) (sRd (Sq i)) s')].

  (** The untagged events of a write on handles [h .. h+4] that reads
      [v] from [Sq i]. *)
  Definition wr_evs (t : tid) (i h v vx vy : nat) : list (ThreadEvent E_L) :=
    [Build_ThreadEvent t (@InvEv E_L h (sRd (Sq i))); Build_ThreadEvent t (@ResEv E_L h (sRd (Sq i)) v);
     Build_ThreadEvent t (@InvEv E_L (h + 1) (sWr (Sq i) (v + 1)));
     Build_ThreadEvent t (@ResEv E_L (h + 1) (sWr (Sq i) (v + 1)) tt);
     Build_ThreadEvent t (@InvEv E_L (h + 2) (sWr (Sx i) vx)); Build_ThreadEvent t (@ResEv E_L (h + 2) (sWr (Sx i) vx) tt);
     Build_ThreadEvent t (@InvEv E_L (h + 3) (sWr (Sy i) vy)); Build_ThreadEvent t (@ResEv E_L (h + 3) (sWr (Sy i) vy) tt);
     Build_ThreadEvent t (@InvEv E_L (h + 4) (sWr (Sq i) (v + 2)));
     Build_ThreadEvent t (@ResEv E_L (h + 4) (sWr (Sq i) (v + 2)) tt)].

  (** A read that validates at its first iteration. *)
  Lemma rd_prod si t i h s a c :
    Nat.even s = true ->
    exists tr, program_produces_tagged t (M2 si (fR i) t) tr (a, c) /\
      map untag tr = rd_iter_evs t i h s a c s /\ Forall (fun m : TaggedEvent E_L => forall q, ~ tev_deps m q) tr.
  Proof.
    intros Hs. eexists. split; [eexists; split |].
    - unfold initial_program. cbn [M2].
      ex_step h s. ex_step (h + 1) a. ex_step (h + 2) c. ex_step (h + 3) s.
      rewrite (rok_true s Hs). ex_done.
    - constructor. repeat constructor.
    - split; [reflexivity | deps_none].
  Qed.

  (** A read whose first iteration fails validation and whose second
      validates (16 events, handles [h .. h+7]). *)
  Lemma rd_retry_prod_gen si t i h s1 a1 c1 s1' s a c :
    rok s1 s1' = false -> Nat.even s = true ->
    exists tr, program_produces_tagged t (M2 si (fR i) t) tr (a, c) /\
      map untag tr = rd_iter_evs t i h s1 a1 c1 s1' ++ rd_iter_evs t i (h + 4) s a c s /\
      Forall (fun m : TaggedEvent E_L => forall q, ~ tev_deps m q) tr.
  Proof.
    intros Hf Hs. eexists. split; [eexists; split |].
    - unfold initial_program. cbn [M2].
      ex_step h s1. ex_step (h + 1) a1. ex_step (h + 2) c1. ex_step (h + 3) s1'.
      rewrite Hf.
      ex_step (h + 4) s. ex_step (h + 4 + 1) a. ex_step (h + 4 + 2) c. ex_step (h + 4 + 3) s.
      rewrite (rok_true s Hs). ex_done.
    - constructor. repeat constructor.
    - split; [reflexivity | deps_none].
  Qed.

  (** A write, for every handle base [h] and every value [v] read from
      [Sq i]; its tags are within its first handle. *)
  Lemma wr_prod si t i h v vx vy :
    exists tr, program_produces_tagged t (M2 si (fW i vx vy) t) tr tt /\
      map untag tr = wr_evs t i h v vx vy /\ Forall (fun m : TaggedEvent E_L => forall q, tev_deps m q -> q = h) tr.
  Proof.
    eexists. split; [eexists; split |].
    - unfold initial_program. cbn [M2].
      ex_step h v. ex_step (h + 1) tt. ex_step (h + 2) tt. ex_step (h + 3) tt. ex_step (h + 4) tt. ex_done.
    - constructor. repeat constructor.
    - split; [reflexivity | deps_within].
  Qed.

  Lemma wr_guard_prod si tw t i h v vx vy :
    tw i = t ->
    exists tr, program_produces_tagged t (M2w si tw (fW i vx vy) t) tr tt /\
      map untag tr = wr_evs t i h v vx vy /\ Forall (fun m : TaggedEvent E_L => forall q, tev_deps m q -> q = h) tr.
  Proof.
    intros Ht. destruct (wr_prod si t i h v vx vy) as (tr & Hp & Hm & Hd).
    exists tr. split; [| split; assumption].
    cbn [M2w]. rewrite Ht, Pos.eqb_refl. exact Hp.
  Qed.

  Lemma wr_guard_none si tw t i vx vy tr r :
    t <> tw i -> ~ program_produces_tagged t (M2w si tw (fW i vx vy) t) tr r.
  Proof.
    intros Hne. cbn [M2w]. destruct (Pos.eqb_spec t (tw i)) as [E | _]; [contradiction | apply div_no_produce].
  Qed.

  Definition sk (si : FOp -> FOp -> Prop) (t : tid) (h : nat) : CallKey (F2 si) := (t, h).

End RelaxedHoareSLLRAProg.
