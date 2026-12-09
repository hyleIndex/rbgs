(** * Declarative characterization (Theorem mem:thm:decl) and the
      fixed-witness correspondence (Thm. thm:mem-main, Cor. mem:cor:mem-main)

    For an execution candidate [X] and an admissible [pre]:
    [X] is [I]-OMCA-consistent with respect to [pre] iff some trace of
    the hidden buffered memory [ν_E[Locs]] presents [X] and respects [pre].

    The semi-independence relation [I] is any relation on invocations
    that relates no two invocations at the same location; by
    Lemma mem:lem:shape this covers [RC.I], and also [TSO.I] and [PSO.I]
    (Def. mem:def:instances), so the theorem is stated for the mode-induced
    relation of every instance ([declarative_RC], [declarative_TSO],
    [declarative_PSO]).

    The fixed-witness form (Thm. thm:mem-main, Cor. mem:cor:mem-main,
    [witness_characterization]), for the same [I], [X] and [pre]: a
    well-formed witness [(mo, rf)] is consistent iff some drained trace
    [sb ∈ V_E[Locs]] has [hide sb] presenting [X] and respecting [pre],
    its reads use the sources [rf], and its writes are published in the
    order [mo] at each location ([Pending.realizes sb w]).
    - For an arbitrary pair of relations [w], a drained [sb ∈ V_E[Locs]]
      whose hiding presents [X] and respects [pre] and which realizes [w]
      makes [w] well-formed ([witness_characterization_wf]).
    - The realizing trace can be chosen with flush blocks that carry
      pairwise distinct handles, none of which is the handle of an
      operation of [X] ([witness_characterization_fresh]).
    - [witness_characterization_dep] is the statement for the required
      order [pre = P_{I,dep} = (po \ I) ∪ dep] of Thm. thm:mem-main, for
      a relation [dep] on the operations of [X] with [P_{I,dep}] acyclic,
      and [witness_characterization_dep_fresh] is the same statement with
      fresh flush handles.
    - [witness_characterization_dep_handles]: when the operations of [X]
      carry handles that are unique within each thread, the realizing
      trace of Thm. thm:mem-main can be chosen with handles that are
      unique within each thread ([thread_unique_handles]), as in the
      traces of Def. mem:def:model.
    - The instances are [witness_characterization_RC],
      [witness_characterization_TSO] and [witness_characterization_PSO].
    - Every relation [pre] with [pre_0 ⊆ pre ⊆ po] is admissible
      ([admissible_sub_po]); in particular [po] is.

    The hypothesis that [I] relates no two invocations at the same location
    is needed.  For a relation [Iwr] that relates a write to a read of its
    location ([Examples.SameLocWR]), the candidate [wrt(x, 1); rd(x) // 0]
    of one thread has a drained trace of [V_E[Locs]] that issues the read
    first; the trace realizes the well-formed witness in which the read
    returns the initial value, and that witness violates (D1), through the
    cycle [po_loc ; rb] ([Examples.SameLocWR.counterexample]).  [Iwr] is
    the semi-independence relation of a relaxed effect signature
    [cell_rsig C Iwr] on the cell signature of the [RC] instance
    ([RelaxedSig.well_formed]).  The candidate carries handles unique
    within its thread, and the trace has fresh flush handles, handles
    unique within its thread and a single write, so it issues the writes
    of each thread in increasing handle order ([writes_in_handle_order]).
    So Thm. thm:mem-main, read for the relation [I = E.I] of an arbitrary
    relaxed effect signature [E] on the cell signature, is false, already
    in its "if" direction, for [P_{I,dep}], and for candidates and
    realizing traces with all of these properties
    ([witness_characterization_needs_HI_ordered],
    [witness_characterization_needs_HI_wf]).  [Examples.SameLoc] is the
    same failure for a relation [Iw] that relates two writes at one
    location: the trace issues and publishes the second write first, and
    the realized witness closes the cycle [po_loc ; mo]
    ([witness_characterization_needs_HI]).

    Weak outcomes are realized ([Examples]): a drained trace of [V_RC]
    realizes the load-buffering witness, whose [po ∪ rf] is cyclic
    ([Examples.LB]), and a drained trace of [V_TSO] realizes the
    store-buffering witness, whose [po ∪ rf ∪ mo ∪ rb] is cyclic
    ([Examples.SB]); by the characterization both witnesses are
    consistent.  [Examples.SBF] is store buffering in which each thread
    first reads its own write: for every well-formed witness of it,
    [pre_0 ∪ rf ∪ mo ∪ rb] is cyclic, with [pre_0 = po \ I_TSO]; a drained
    trace of [V_TSO] realizes its witness, with the reads of the own
    writes served by store forwarding, so the witness is consistent.  The
    realizing trace issues the operations of each thread in program
    order: it respects [po], and the witness is consistent for
    [pre = po] as well ([Examples.SBF.realized_po],
    [Examples.SBF.consistent_po]).  Its observation is a trace of the
    hidden memory [ν_TSO] ([Examples.SBF.in_nu]); its flush blocks carry
    fresh handles ([Examples.SBF.sb_fresh]), and its handles are unique
    within each thread ([Examples.SBF.sb_handles]). *)

Require Import Stdlib.Lists.List.
Require Import Stdlib.Arith.Arith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.PArith.PArith.
Require Import Stdlib.Sorting.Permutation.
Require Import Stdlib.Relations.Relation_Definitions.
Require Import Stdlib.Relations.Relation_Operators.

Require Import models.RelaxedSignature.
Require Import memory.Prelude.
Require Import memory.Cell.
Require Import memory.Declarative.
Require Import memory.Pending.
Require Import memory.Extraction.
Require Import memory.Realization.

Module Equivalence.

  Import Cell Decl.

  Section Equivalence.
    Context (C : Cfg).

    Variable I : cell_op C -> cell_op C -> Prop.
    Hypothesis HI : forall m m', I m m' -> op_loc m <> op_loc m'.

    Variable X : cand C.
    Hypothesis HX : wf_cand X.

    Variable pre : relation (block C).
    Hypothesis Hadm : admissible X I pre.

    Theorem declarative_characterization :
      (exists w, wf_witness X w /\ consistent X I w pre) <->
      (exists s, nu I s /\ presents s X /\ respects s pre).
    Proof.
      split.
      - intros (w & Hw & HD1 & HD2).
        apply (Realization.realization C I HI X HX pre Hadm w Hw HD1 HD2).
      - intros (s & Hnu & Hpres & Hresp).
        apply (Extraction.extraction C I HI X HX pre Hadm s Hpres Hresp Hnu).
    Qed.

    (** ** The fixed-witness characterization (Thm. thm:mem-main,
        Cor. mem:cor:mem-main) *)

    (** A well-formed witness [w] is consistent iff some drained trace of
        [V_E[Locs]] presents [X] (after hiding), respects [pre], and
        realizes [w]: its reads use the sources [rf w] and its writes are
        published in the order [mo w] at each location. *)
    Theorem witness_characterization (w : witness C) (Hw : wf_witness X w) :
      consistent X I w pre <->
      exists sb, V I sb /\ Pending.drained sb /\ presents (hide sb) X /\
                 respects (hide sb) pre /\ Pending.realizes sb w.
    Proof.
      split.
      - intros [HD1 HD2].
        exact (Realization.realization_witness C I HI X HX pre Hadm w Hw HD1 HD2).
      - intros (sb & HV & Hdr & Hpres & Hresp & Hreal).
        exact (Extraction.extraction_witness C I HI X HX pre Hadm (hide sb) Hpres Hresp
                 sb w HV Hdr eq_refl Hreal).
    Qed.

    (** The same statement for an arbitrary pair of relations [w]: if a
        drained trace of [V_E[Locs]] whose hiding presents [X] and respects
        [pre] realizes [w], then [w] is well-formed. *)
    Theorem witness_characterization_wf (w : witness C) :
      (wf_witness X w /\ consistent X I w pre) <->
      exists sb, V I sb /\ Pending.drained sb /\ presents (hide sb) X /\
                 respects (hide sb) pre /\ Pending.realizes sb w.
    Proof.
      split.
      - intros [Hw Hc]. apply witness_characterization; auto.
      - intros (sb & HV & Hdr & Hpres & Hresp & Hreal). split.
        + exact (Extraction.extraction_witness_wf C I HI X HX pre Hadm (hide sb) Hpres Hresp
                   sb w HV Hdr eq_refl Hreal).
        + exact (Extraction.extraction_witness C I HI X HX pre Hadm (hide sb) Hpres Hresp
                   sb w HV Hdr eq_refl Hreal).
    Qed.

    (** The characterization with fresh flush handles: the realizing trace
        can be chosen with flush blocks that carry pairwise distinct
        handles, none of which is the handle of an operation of [X]. *)
    Theorem witness_characterization_fresh (w : witness C) (Hw : wf_witness X w) :
      consistent X I w pre <->
      exists sb, V I sb /\ Pending.drained sb /\ presents (hide sb) X /\
                 respects (hide sb) pre /\ Pending.realizes sb w /\
                 Pending.fresh_flush_handles X sb.
    Proof.
      split.
      - intros [HD1 HD2].
        exact (Realization.realization_witness_fresh C I HI X HX pre Hadm w Hw HD1 HD2).
      - intros (sb & HV & Hdr & Hpres & Hresp & Hreal & _).
        apply witness_characterization; [exact Hw |]. exists sb. auto.
    Qed.

  End Equivalence.

  (** ** Handles unique within each thread

      The traces of Def. mem:def:model carry handles that are unique
      within each thread.  [thread_unique_handles s]: two blocks of [s] of
      one thread that carry one handle are at the same position of [s]. *)

  Definition thread_unique_handles {C : Cfg} (s : trace C) : Prop :=
    forall i j a b, nth_error s i = Some a -> nth_error s j = Some b ->
      b_tid a = b_tid b -> b_handle a = b_handle b -> i = j.

  (** When the operations of [X] carry handles that are unique within each
      thread, every trace whose hiding presents [X] and whose flush blocks
      carry fresh handles has handles unique within each thread. *)
  Lemma fresh_thread_unique_handles {C : Cfg} (X : cand C) (HX : wf_cand X)
      (HXh : forall a b, In a (ops X) -> In b (ops X) ->
               b_tid a = b_tid b -> b_handle a = b_handle b -> a = b)
      (s : trace C) :
    presents (hide s) X -> Pending.fresh_flush_handles X s -> thread_unique_handles s.
  Proof.
    intros Hpres [Hff Hfo] i j a b Hi Hj Ht Hh.
    assert (Hnd : NoDup (hide s)).
    { eapply Permutation_NoDup; [apply Permutation_sym; exact Hpres | apply (ops_nodup HX)]. }
    assert (Hops : forall k c, nth_error s k = Some c -> ~ is_flush c -> In c (ops X)).
    { intros k c Hk Hc. apply (Permutation_in _ Hpres). apply In_hide.
      split; [eapply nth_error_In; eauto | exact Hc]. }
    assert (Hfl : forall c : block C, is_flush c \/ ~ is_flush c) by (intros []; cbn; tauto).
    destruct (Hfl a) as [Ha | Ha]; destruct (Hfl b) as [Hb | Hb].
    - (* two flush blocks *)
      destruct a as [? ? ? ? ? | ? ? ? ? ? | ta ha xa]; cbn in Ha; try contradiction.
      destruct b as [? ? ? ? ? | ? ? ? ? ? | tb hb xb]; cbn in Hb; try contradiction.
      cbn in Hh. subst hb. exact (Hff i j ta tb ha xa xb Hi Hj).
    - (* a flush block and an operation *)
      destruct a as [? ? ? ? ? | ? ? ? ? ? | ta ha xa]; cbn in Ha; try contradiction.
      cbn in Hh. exfalso. exact (Hfo i ta ha xa b Hi (Hops j b Hj Hb) (eq_sym Hh)).
    - destruct b as [? ? ? ? ? | ? ? ? ? ? | tb hb xb]; cbn in Hb; try contradiction.
      cbn in Hh. exfalso. exact (Hfo j tb hb xb a Hj (Hops i a Hi Ha) Hh).
    - (* two operations: equal, and each occurs once *)
      assert (E : a = b) by (apply HXh; auto; eapply Hops; eauto). subst b.
      exact (Pending.at_idx_unique C s Hnd i j a Ha Hi Hj).
  Qed.

  (** [writes_in_handle_order s]: each thread of [s] issues its writes in
      increasing handle order (the side condition of [V↑_TSO] in
      [memory/TSO.v], for every configuration). *)
  Definition writes_in_handle_order {C : Cfg} (s : trace C) : Prop :=
    forall i j a b,
      i < j -> nth_error s i = Some a -> nth_error s j = Some b ->
      is_write a -> is_write b -> b_tid a = b_tid b -> b_handle a < b_handle b.

  (** ** Relations between [pre_0] and [po]

      Every relation [pre] with [pre_0 ⊆ pre ⊆ po] is admissible; in
      particular [po] is. *)
  Lemma admissible_sub_po {C : Cfg} (I : cell_op C -> cell_op C -> Prop) (X : cand C)
      (HX : wf_cand X) (pre : relation (block C)) :
    pre0 X I ⊆ pre -> pre ⊆ po X -> admissible X I pre.
  Proof.
    intros Hlo Hhi. split; [exact Hlo |]. split.
    - apply acyclic_incl with (S := po X); [exact Hhi |].
      assert (Htc : forall a b, tc (po X) a b -> po X a b).
      { intros a b H. induction H as [a b H | a b c _ IH1 _ IH2]; [exact H | eapply (po_trans HX); eauto]. }
      intros a Ha. exact (po_irrefl HX a (Htc a a Ha)).
    - intros a b H. apply Hhi in H. apply (po_dom HX) in H. tauto.
  Qed.

  (** ** The required order [P_{I,dep}] *)

  (** Thm. thm:mem-main and Cor. mem:cor:mem-main fix
      [pre = P_{I,dep} = (po \ I) ∪ dep] for a relation [dep] on the
      operations of [X] with [P_{I,dep}] acyclic. *)

  Section Dep.
    Context (C : Cfg).

    Variable I : cell_op C -> cell_op C -> Prop.
    Hypothesis HI : forall m m', I m m' -> op_loc m <> op_loc m'.

    Variable X : cand C.
    Hypothesis HX : wf_cand X.

    Variable dep : relation (block C).
    Hypothesis Hdep : forall a b, dep a b -> In a (ops X) /\ In b (ops X).
    Hypothesis Hacyc : acyclic (pre0 X I ∪ dep).

    Lemma admissible_dep : admissible X I (pre0 X I ∪ dep).
    Proof.
      split; [| split; [exact Hacyc |]].
      - intros a b H. left. exact H.
      - intros a b [[Hpo _] | H]; [| exact (Hdep a b H)].
        destruct (po_dom HX a b Hpo) as (Ha & Hb & _). auto.
    Qed.

    Theorem witness_characterization_dep (w : witness C) (Hw : wf_witness X w) :
      consistent X I w (pre0 X I ∪ dep) <->
      exists sb, V I sb /\ Pending.drained sb /\ presents (hide sb) X /\
                 respects (hide sb) (pre0 X I ∪ dep) /\ Pending.realizes sb w.
    Proof. apply witness_characterization; auto. apply admissible_dep. Qed.

    (** Thm. thm:mem-main with fresh flush handles: the realizing trace
        can be chosen with flush blocks that carry pairwise distinct
        handles, none of which is the handle of an operation of [X]. *)
    Theorem witness_characterization_dep_fresh (w : witness C) (Hw : wf_witness X w) :
      consistent X I w (pre0 X I ∪ dep) <->
      exists sb, V I sb /\ Pending.drained sb /\ presents (hide sb) X /\
                 respects (hide sb) (pre0 X I ∪ dep) /\ Pending.realizes sb w /\
                 Pending.fresh_flush_handles X sb.
    Proof. apply witness_characterization_fresh; auto. apply admissible_dep. Qed.

    (** When the operations of [X] carry handles that are unique within
        each thread, the realizing trace of Thm. thm:mem-main can be chosen
        with handles that are unique within each thread, as in the traces
        of Def. mem:def:model. *)
    Corollary witness_characterization_dep_handles (w : witness C) (Hw : wf_witness X w)
        (HXh : forall a b, In a (ops X) -> In b (ops X) ->
                 b_tid a = b_tid b -> b_handle a = b_handle b -> a = b) :
      consistent X I w (pre0 X I ∪ dep) <->
      exists sb, V I sb /\ Pending.drained sb /\ presents (hide sb) X /\
                 respects (hide sb) (pre0 X I ∪ dep) /\ Pending.realizes sb w /\
                 Pending.fresh_flush_handles X sb /\ thread_unique_handles sb.
    Proof.
      split.
      - intros Hc. apply (proj1 (witness_characterization_dep_fresh w Hw)) in Hc.
        destruct Hc as (sb & HV & Hdr & Hpres & Hresp & Hreal & Hfr).
        exists sb. split; [exact HV |]. split; [exact Hdr |]. split; [exact Hpres |].
        split; [exact Hresp |]. split; [exact Hreal |]. split; [exact Hfr |].
        exact (fresh_thread_unique_handles X HX HXh sb Hpres Hfr).
      - intros (sb & HV & Hdr & Hpres & Hresp & Hreal & Hfr & _).
        apply (proj2 (witness_characterization_dep_fresh w Hw)).
        exists sb. split; [exact HV |]. split; [exact Hdr |]. split; [exact Hpres |].
        split; [exact Hresp |]. split; [exact Hreal | exact Hfr].
    Qed.

  End Dep.

  (** ** The instances *)

  Section Instances.
    Import Cell.Instances.
    Context (Loc : Type) (dec : forall x y : Loc, {x = y} + {x <> y}).

    (** The mode-induced relations of all three instances relate no two
        invocations at the same location. *)
    Lemma mode_indep_cross (Cf : Cfg) m m' :
      mode_indep (C := Cf) m m' -> op_loc m <> op_loc m'.
    Proof. intros (H & _ & _). exact H. Qed.

    Theorem declarative_RC (X : cand (RC_cfg dec)) (HX : wf_cand X)
        (pre : relation (block (RC_cfg dec))) (Hadm : admissible X (mode_indep (C := RC_cfg dec)) pre) :
      (exists w, wf_witness X w /\ consistent X (mode_indep (C := RC_cfg dec)) w pre) <->
      (exists s, nu (mode_indep (C := RC_cfg dec)) s /\ presents s X /\ respects s pre).
    Proof. apply declarative_characterization; auto. apply mode_indep_cross. Qed.

    Theorem declarative_TSO (X : cand (TSO_cfg dec)) (HX : wf_cand X)
        (pre : relation (block (TSO_cfg dec))) (Hadm : admissible X (mode_indep (C := TSO_cfg dec)) pre) :
      (exists w, wf_witness X w /\ consistent X (mode_indep (C := TSO_cfg dec)) w pre) <->
      (exists s, nu (mode_indep (C := TSO_cfg dec)) s /\ presents s X /\ respects s pre).
    Proof. apply declarative_characterization; auto. apply mode_indep_cross. Qed.

    Theorem declarative_PSO (X : cand (PSO_cfg dec)) (HX : wf_cand X)
        (pre : relation (block (PSO_cfg dec))) (Hadm : admissible X (mode_indep (C := PSO_cfg dec)) pre) :
      (exists w, wf_witness X w /\ consistent X (mode_indep (C := PSO_cfg dec)) w pre) <->
      (exists s, nu (mode_indep (C := PSO_cfg dec)) s /\ presents s X /\ respects s pre).
    Proof. apply declarative_characterization; auto. apply mode_indep_cross. Qed.

    (** The fixed-witness characterization for the three instances. *)

    Theorem witness_characterization_RC (X : cand (RC_cfg dec)) (HX : wf_cand X)
        (pre : relation (block (RC_cfg dec))) (Hadm : admissible X (mode_indep (C := RC_cfg dec)) pre)
        (w : witness (RC_cfg dec)) (Hw : wf_witness X w) :
      consistent X (mode_indep (C := RC_cfg dec)) w pre <->
      exists sb, V (mode_indep (C := RC_cfg dec)) sb /\ Pending.drained sb /\
                 presents (hide sb) X /\ respects (hide sb) pre /\ Pending.realizes sb w.
    Proof. apply witness_characterization; auto. apply mode_indep_cross. Qed.

    Theorem witness_characterization_TSO (X : cand (TSO_cfg dec)) (HX : wf_cand X)
        (pre : relation (block (TSO_cfg dec))) (Hadm : admissible X (mode_indep (C := TSO_cfg dec)) pre)
        (w : witness (TSO_cfg dec)) (Hw : wf_witness X w) :
      consistent X (mode_indep (C := TSO_cfg dec)) w pre <->
      exists sb, V (mode_indep (C := TSO_cfg dec)) sb /\ Pending.drained sb /\
                 presents (hide sb) X /\ respects (hide sb) pre /\ Pending.realizes sb w.
    Proof. apply witness_characterization; auto. apply mode_indep_cross. Qed.

    Theorem witness_characterization_PSO (X : cand (PSO_cfg dec)) (HX : wf_cand X)
        (pre : relation (block (PSO_cfg dec))) (Hadm : admissible X (mode_indep (C := PSO_cfg dec)) pre)
        (w : witness (PSO_cfg dec)) (Hw : wf_witness X w) :
      consistent X (mode_indep (C := PSO_cfg dec)) w pre <->
      exists sb, V (mode_indep (C := PSO_cfg dec)) sb /\ Pending.drained sb /\
                 presents (hide sb) X /\ respects (hide sb) pre /\ Pending.realizes sb w.
    Proof. apply witness_characterization; auto. apply mode_indep_cross. Qed.

  End Instances.

  (** ** Relaxed cell signatures with a given relation

      [cell_rsig C I] is the relaxed effect signature on [Cell_M[Loc]] with
      semi-independence relation [I] and the access modes of [C]
      (Def. def:relaxed-effect).  A flush has mode [fence], so when
      [cell_rsig C I] is well-formed, [I] relates no flush
      ([cell_rsig_flush]).  For the mode-induced relation it is
      [Cell.CellRSig C] ([cell_rsig_mode_indep]). *)

  Definition cell_rsig (C : Cfg) (I : cell_op C -> cell_op C -> Prop) : RelaxedSig.t :=
    {| RelaxedSig.effect := CellSig C;
       RelaxedSig.handle := nat;
       RelaxedSig.semi_independent := I;
       RelaxedSig.mode := access |}.

  Lemma cell_rsig_mode_indep (C : Cfg) : cell_rsig C mode_indep = CellRSig C.
  Proof. reflexivity. Qed.

  Lemma cell_rsig_flush (C : Cfg) (I : cell_op C -> cell_op C -> Prop) :
    RelaxedSig.well_formed (cell_rsig C I) ->
    forall x m, ~ I (flush x) m /\ ~ I m (flush x).
  Proof.
    intros HE x m. split; intros H.
    - exact (RelaxedSig.semi_independent_left_compatible HE (flush x) m H).
    - exact (RelaxedSig.semi_independent_right_compatible HE m (flush x) H).
  Qed.

  (** ** Examples

      Concrete candidates over two locations, with traces checked block by
      block against the buffered cell and the publication contract. *)

  Module Examples.
    Import Cell.Instances Pending ListNotations.

    Inductive Loc2 : Type := lx | ly.

    Definition Loc2_dec : forall a b : Loc2, {a = b} + {a <> b}.
    Proof. decide equality. Defined.

    (** *** Checking a given trace *)

    Lemma contract_by_index {C : Cfg} (I : cell_op C -> cell_op C -> Prop) (s : trace C) :
      (forall i t h x m, nth_error s i = Some (BF t h x) ->
         hd_error (proj x (pend t (firstn i s))) = Some m ->
         forall m', In m' (pend t (firstn i s)) -> b_handle m' < b_handle m ->
         I (b_inv m') (b_inv m)) ->
      contract I s.
    Proof.
      intros H s1 t h x s2 m -> Hm m' Hin Hlt.
      assert (Hf : firstn (length s1) (s1 ++ BF t h x :: s2) = s1).
      { rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r. reflexivity. }
      apply (H (length s1) t h x m).
      - rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
      - rewrite Hf. exact Hm.
      - rewrite Hf. exact Hin.
      - exact Hlt.
    Qed.

    Lemma drained_by_threads {C : Cfg} (ts : list tid) (s : trace C) :
      (forall b, In b s -> In (b_tid b) ts) -> (forall t, In t ts -> pend t s = []) -> drained s.
    Proof.
      intros Hts H t. destruct (pend t s) as [| b l] eqn:Hp; [reflexivity |].
      assert (Hb : In b (pend t s)) by (rewrite Hp; left; reflexivity).
      apply pend_In in Hb. destruct Hb as (Hb & _ & Ht). subst t.
      rewrite H in Hp; [discriminate | apply Hts; exact Hb].
    Qed.

    Lemma acyclic_empty {A : Type} (R : relation A) : (forall a b, ~ R a b) -> acyclic R.
    Proof.
      intros H a Ha. induction Ha as [a b Hab | a b c _ IH _ _]; [exact (H a b Hab) | exact IH].
    Qed.

    (** Enumerate the blocks of a concrete trace at a variable index. *)
    Ltac enum_idx i H := repeat (destruct i as [| i]; cbn in H; try discriminate H).

    (** The candidate whose program order is "same thread, smaller handle". *)
    Definition po_of {C : Cfg} (l : list (block C)) : relation (block C) :=
      fun a b => In a l /\ In b l /\ b_tid a = b_tid b /\ b_handle a < b_handle b.

    Lemma wf_cand_of {C : Cfg} (l : list (block C)) :
      (forall b, In b l -> ~ is_flush b) -> NoDup l ->
      (forall a b, In a l -> In b l -> b_tid a = b_tid b -> a <> b -> b_handle a <> b_handle b) ->
      wf_cand {| ops := l; po := po_of l |}.
    Proof.
      intros Hnf Hnd Hh. constructor; cbn.
      - exact Hnf.
      - exact Hnd.
      - intros a b (Ha & Hb & Ht & _). auto.
      - intros a (_ & _ & _ & H). lia.
      - intros a b c (Ha & Hb & Ht1 & H1) (_ & Hc & Ht2 & H2). repeat split; auto; [congruence | lia].
      - intros a b Ha Hb Ht Hne.
        destruct (lt_dec (b_handle a) (b_handle b)) as [Hlt | Hge].
        + left. repeat split; auto.
        + right. repeat split; auto. specialize (Hh a b Ha Hb Ht Hne). lia.
      - intros a b (_ & _ & _ & H) _ _. exact H.
    Qed.

    Ltac in_list H := cbn in H; repeat (destruct H as [<- | H]); try contradiction.

    (** *** Same-location semi-independence

        One thread writes [x := 1] and then [x := 2].  [Iw] relates the
        first write to the second, so [pre_0 = po \ I] is empty and the
        publication contract lets the trace issue [x := 2] first and
        publish it first.  That trace realizes [mo = {(x := 2, x := 1)}],
        which closes the (D1) cycle [po_loc ; mo].

        [Iw] is the semi-independence relation of a relaxed effect
        signature on the cell signature of the [RC] instance
        ([Iw_well_formed]), and the trace has fresh flush handles and
        handles unique within its thread ([sb_fresh], [sb_handles]). *)

    Module SameLoc.
      Abbreviation C := (RC_cfg Loc2_dec).

      Definition w1 : block C := @BW C 1%positive 1 lx 1 wrlx.
      Definition w2 : block C := @BW C 1%positive 2 lx 2 wrlx.

      Definition Iw (m m' : cell_op C) : Prop :=
        m = @wrt C lx 1 wrlx /\ m' = @wrt C lx 2 wrlx.

      (** [cell_rsig C Iw] is a relaxed effect signature
          (Def. def:relaxed-effect): [Iw] is irreflexive and satisfies the
          mode condition, since both writes are relaxed. *)
      Lemma Iw_well_formed : RelaxedSig.well_formed (cell_rsig C Iw).
      Proof.
        constructor; cbn.
        - intros m [-> H]. discriminate H.
        - intros m m' [-> ->]. exact Logic.I.
        - intros m m' [-> ->]. exact Logic.I.
      Qed.

      Definition X : cand C := {| ops := [w1; w2]; po := po_of [w1; w2] |}.

      Definition w : witness C := {| mo := fun a b => a = w2 /\ b = w1; rf := fun _ _ => False |}.

      Definition sb : trace C := [w2; w1; @BF C 1%positive 3 lx; @BF C 1%positive 4 lx].

      Lemma wf : wf_cand X.
      Proof.
        apply wf_cand_of.
        - intros b H. in_list H; cbn; tauto.
        - repeat constructor; cbn; intuition discriminate.
        - intros a b Ha Hb. in_list Ha; in_list Hb; cbn; intros; congruence.
      Qed.

      Lemma pre0_empty a b : ~ pre0 X Iw a b.
      Proof.
        intros [(Ha & Hb & Ht & Hh) Hn]. in_list Ha; in_list Hb; cbn in Hh; try lia.
        apply Hn. split; reflexivity.
      Qed.

      Lemma adm : admissible X Iw (pre0 X Iw).
      Proof.
        split; [| split].
        - intros a b H. exact H.
        - apply acyclic_empty. exact pre0_empty.
        - intros a b H. exfalso. exact (pre0_empty a b H).
      Qed.

      Lemma wf_w : wf_witness X w.
      Proof.
        constructor; cbn.
        - intros a b [-> ->]. cbn. intuition auto.
        - intros a [-> H]. discriminate H.
        - intros a b c [-> ->] [H _]. discriminate H.
        - intros a b Ha Hb Hwa Hwb Hl Hne. in_list Ha; in_list Hb; tauto.
        - intros u r [].
        - intros u u' r [].
        - intros r Hr Hrd. in_list Hr; contradiction.
      Qed.

      (** The witness publishes [w2] before [w1], against program order at
          one location: (D1) fails, whatever the required order. *)
      Lemma not_D1 : ~ D1 X w.
      Proof.
        intros HD1. apply (HD1 w1).
        eapply t_trans with (y := w2); apply t_step.
        - left. left. left. split; [| reflexivity].
          split; [left; reflexivity |]. split; [right; left; reflexivity |].
          split; [reflexivity | cbn; lia].
        - left. right. split; reflexivity.
      Qed.

      Lemma not_consistent : ~ consistent X Iw w (pre0 X Iw).
      Proof. intros [HD1 _]. exact (not_D1 HD1). Qed.

      Lemma removes_char j a : removes C sb j a -> (j = 2 /\ a = w2) \/ (j = 3 /\ a = w1).
      Proof.
        intros [[h Hf] Hh]. unfold at_idx in Hf. unfold head_at, pfx in Hh.
        enum_idx j Hf; injection Hf as Ht _ Hl; rewrite <- Ht, <- Hl in Hh; cbn in Hh;
          injection Hh as <-; auto.
      Qed.

      Lemma sb_V : V Iw sb.
      Proof.
        split.
        - apply contract_by_index. intros i t h x m Hi Hm m' Hin Hlt.
          enum_idx i Hi; injection Hi as <- _ <-; cbn in Hm, Hin; injection Hm as <-;
            in_list Hin; cbn in Hlt; try lia. split; reflexivity.
        - intros x. apply VBuf_proj_iff. intros i b Hi Hloc.
          enum_idx i Hi; injection Hi as <-; subst x; cbn; try exact Logic.I; discriminate.
      Qed.

      Lemma sb_drained : drained sb.
      Proof.
        apply drained_by_threads with (ts := [1%positive]).
        - intros b Hb. in_list Hb; left; reflexivity.
        - intros t [<- | []]. reflexivity.
      Qed.

      Lemma sb_presents : presents (hide sb) X.
      Proof. apply perm_swap. Qed.

      Lemma sb_respects : respects (hide sb) (pre0 X Iw).
      Proof. intros a b H. exfalso. exact (pre0_empty a b H). Qed.

      Lemma sb_realizes : realizes sb w.
      Proof.
        split.
        - intros a b. cbn. split.
          + intros [-> ->]. split; [exact Logic.I |]. split; [exact Logic.I |]. split; [reflexivity |].
            exists 2, 3. split; [| split; [| lia]]; (split; [eexists; reflexivity | reflexivity]).
          + intros (_ & _ & _ & ja & jb & Ha & Hb & Hlt).
            apply removes_char in Ha. apply removes_char in Hb.
            destruct Ha as [[-> ->] | [-> ->]]; destruct Hb as [[-> ->] | [-> ->]]; try lia. auto.
        - intros u r. cbn. split; [intros [] |].
          intros (_ & Hr & _ & i & Hi & _). unfold at_idx in Hi.
          enum_idx i Hi; injection Hi as <-; exact Hr.
      Qed.

      (** The two flush blocks carry the handles [3] and [4], outside the
          handles [1] and [2] of the writes. *)
      Lemma sb_fresh : fresh_flush_handles X sb.
      Proof.
        split.
        - intros i j t t' h x x' Hi Hj. unfold at_idx in Hi, Hj.
          enum_idx i Hi; enum_idx j Hj; inversion Hi; inversion Hj; subst; first [reflexivity | lia].
        - intros i t h x b Hi Hb. unfold at_idx in Hi.
          enum_idx i Hi; injection Hi as <- <- <-; in_list Hb; cbn; discriminate.
      Qed.

      Lemma sb_handles : thread_unique_handles sb.
      Proof.
        apply (fresh_thread_unique_handles X wf); [| exact sb_presents | exact sb_fresh].
        intros a b Ha Hb. in_list Ha; in_list Hb; cbn; intros; first [reflexivity | discriminate].
      Qed.

      Theorem counterexample :
        RelaxedSig.well_formed (cell_rsig C Iw) /\
        (forall m m', Iw m m' -> op_loc m = op_loc m') /\
        wf_cand X /\ admissible X Iw (pre0 X Iw) /\ wf_witness X w /\
        ~ consistent X Iw w (pre0 X Iw) /\
        exists sb, V Iw sb /\ drained sb /\ presents (hide sb) X /\
                   respects (hide sb) (pre0 X Iw) /\ realizes sb w /\
                   fresh_flush_handles X sb /\ thread_unique_handles sb.
      Proof.
        split; [exact Iw_well_formed |].
        split; [intros m m' [-> ->]; reflexivity |].
        split; [exact wf |]. split; [exact adm |]. split; [exact wf_w |].
        split; [exact not_consistent |].
        exists sb. split; [exact sb_V |]. split; [exact sb_drained |].
        split; [exact sb_presents |]. split; [exact sb_respects |].
        split; [exact sb_realizes |]. split; [exact sb_fresh | exact sb_handles].
      Qed.
    End SameLoc.

    (** *** A write and a read of its location

        One thread writes [x := 1] and then reads [x], which returns the
        initial value [0].  [Iwr] relates the write to the read, so
        [pre_0 = po \ I] is empty, and the trace issues the read first,
        then the write, then the flush that publishes it.  The trace
        realizes the witness in which the read has no source; that witness
        is well-formed, and [rb] relates the read to the write, which
        closes the (D1) cycle [po_loc ; rb].

        [Iwr] is the semi-independence relation of a relaxed effect
        signature on the cell signature of the [RC] instance
        ([Iwr_well_formed]).  The candidate has handles unique within its
        thread, and the trace has fresh flush handles, handles unique
        within its thread and a single write, so each thread issues its
        writes in increasing handle order ([sb_fresh], [sb_handles],
        [sb_writes]). *)

    Module SameLocWR.
      Abbreviation C := (RC_cfg Loc2_dec).

      Definition w1 : block C := @BW C 1%positive 1 lx 1 wrlx.
      Definition r1 : block C := @BR C 1%positive 2 lx rrlx 0.

      Definition Iwr (m m' : cell_op C) : Prop :=
        m = @wrt C lx 1 wrlx /\ m' = @rd C lx rrlx.

      (** [cell_rsig C Iwr] is a relaxed effect signature
          (Def. def:relaxed-effect): [Iwr] is irreflexive and satisfies the
          mode condition, since the write and the read are relaxed. *)
      Lemma Iwr_well_formed : RelaxedSig.well_formed (cell_rsig C Iwr).
      Proof.
        constructor; cbn.
        - intros m [-> H]. discriminate H.
        - intros m m' [-> ->]. exact Logic.I.
        - intros m m' [-> ->]. exact Logic.I.
      Qed.

      Definition X : cand C := {| ops := [w1; r1]; po := po_of [w1; r1] |}.

      Definition w : witness C := {| mo := fun _ _ => False; rf := fun _ _ => False |}.

      Definition sb : trace C := [r1; w1; @BF C 1%positive 3 lx].

      Lemma wf : wf_cand X.
      Proof.
        apply wf_cand_of.
        - intros b H. in_list H; cbn; tauto.
        - repeat constructor; cbn; intuition discriminate.
        - intros a b Ha Hb. in_list Ha; in_list Hb; cbn; intros; congruence.
      Qed.

      Lemma handles_unique a b :
        In a (ops X) -> In b (ops X) -> b_tid a = b_tid b -> b_handle a = b_handle b -> a = b.
      Proof. intros Ha Hb. in_list Ha; in_list Hb; cbn; intros; first [reflexivity | discriminate]. Qed.

      Lemma pre0_empty a b : ~ pre0 X Iwr a b.
      Proof.
        intros [(Ha & Hb & Ht & Hh) Hn]. in_list Ha; in_list Hb; cbn in Hh; try lia.
        apply Hn. split; reflexivity.
      Qed.

      Lemma adm : admissible X Iwr (pre0 X Iwr).
      Proof.
        split; [| split].
        - intros a b H. exact H.
        - apply acyclic_empty. exact pre0_empty.
        - intros a b H. exfalso. exact (pre0_empty a b H).
      Qed.

      Lemma wf_w : wf_witness X w.
      Proof.
        constructor; cbn.
        - intros a b [].
        - intros a [].
        - intros a b c [].
        - intros a b Ha Hb Hwa Hwb Hl Hne. in_list Ha; in_list Hb; cbn in Hwa, Hwb; try contradiction;
            exfalso; exact (Hne eq_refl).
        - intros u r [].
        - intros u u' r [].
        - intros r Hr Hrd Hno. in_list Hr; cbn in Hrd; first [contradiction | reflexivity].
      Qed.

      (** The read has no source, so it is [rb]-before the write, which is
          [po]-before it at the same location: (D1) fails, whatever the
          required order. *)
      Lemma not_D1 : ~ D1 X w.
      Proof.
        intros HD1. apply (HD1 w1).
        eapply t_trans with (y := r1); apply t_step.
        - left. left. left. split; [| reflexivity].
          split; [left; reflexivity |]. split; [right; left; reflexivity |].
          split; [reflexivity | cbn; lia].
        - right. split; [right; left; reflexivity |]. split; [left; reflexivity |].
          split; [exact Logic.I |]. split; [exact Logic.I |]. split; [reflexivity |].
          intros u0 [].
      Qed.

      Lemma not_consistent : ~ consistent X Iwr w (pre0 X Iwr).
      Proof. intros [HD1 _]. exact (not_D1 HD1). Qed.

      Lemma removes_char j a : removes C sb j a -> j = 2 /\ a = w1.
      Proof.
        intros [[h Hf] Hh]. unfold at_idx in Hf. unfold head_at, pfx in Hh.
        enum_idx j Hf; injection Hf as Ht _ Hl; rewrite <- Ht, <- Hl in Hh; cbn in Hh;
          injection Hh as <-; auto.
      Qed.

      Lemma sb_V : V Iwr sb.
      Proof.
        split.
        - apply contract_by_index. intros i t h x m Hi Hm m' Hin Hlt.
          enum_idx i Hi; injection Hi as <- _ <-; cbn in Hm, Hin; injection Hm as <-;
            in_list Hin; cbn in Hlt; lia.
        - intros x. apply VBuf_proj_iff. intros i b Hi Hloc.
          enum_idx i Hi; injection Hi as <-; subst x; cbn;
            first [exact Logic.I | discriminate | left; split; [discriminate | reflexivity]
                  | right; split; reflexivity].
      Qed.

      Lemma sb_drained : drained sb.
      Proof.
        apply drained_by_threads with (ts := [1%positive]).
        - intros b Hb. in_list Hb; left; reflexivity.
        - intros t [<- | []]. reflexivity.
      Qed.

      Lemma sb_presents : presents (hide sb) X.
      Proof. apply perm_swap. Qed.

      Lemma sb_respects : respects (hide sb) (pre0 X Iwr).
      Proof. intros a b H. exfalso. exact (pre0_empty a b H). Qed.

      Lemma sb_realizes : realizes sb w.
      Proof.
        split.
        - intros a b. cbn. split; [intros [] |].
          intros (_ & _ & _ & ja & jb & Ha & Hb & Hlt).
          apply removes_char in Ha. apply removes_char in Hb. lia.
        - intros u r. cbn. split; [intros [] |].
          intros (_ & Hr & _ & i & Hi & Hcase). unfold at_idx in Hi.
          enum_idx i Hi; injection Hi as <-; cbn in Hr; try contradiction.
          destruct Hcase as [[Hlast _] | [_ (j & (_ & Hj & _) & _)]]; [| lia].
          unfold last_at, pfx in Hlast. cbn in Hlast. discriminate Hlast.
      Qed.

      (** The flush block carries the handle [3], outside the handles [1]
          and [2] of the write and the read. *)
      Lemma sb_fresh : fresh_flush_handles X sb.
      Proof.
        split.
        - intros i j t t' h x x' Hi Hj. unfold at_idx in Hi, Hj.
          enum_idx i Hi; enum_idx j Hj; inversion Hi; inversion Hj; subst; first [reflexivity | lia].
        - intros i t h x b Hi Hb. unfold at_idx in Hi.
          enum_idx i Hi; injection Hi as <- <- <-; in_list Hb; cbn; discriminate.
      Qed.

      Lemma sb_handles : thread_unique_handles sb.
      Proof.
        apply (fresh_thread_unique_handles X wf); [exact handles_unique | exact sb_presents | exact sb_fresh].
      Qed.

      (** The trace issues one write. *)
      Lemma sb_writes : writes_in_handle_order sb.
      Proof.
        intros i j a b Hij Hi Hj Ha Hb _.
        enum_idx i Hi; injection Hi as <-; cbn in Ha; try contradiction;
          enum_idx j Hj; injection Hj as <-; cbn in Hb; try contradiction; lia.
      Qed.

      Theorem counterexample :
        RelaxedSig.well_formed (cell_rsig C Iwr) /\
        (forall m m', Iwr m m' -> op_loc m = op_loc m') /\
        wf_cand X /\
        (forall a b, In a (ops X) -> In b (ops X) ->
           b_tid a = b_tid b -> b_handle a = b_handle b -> a = b) /\
        admissible X Iwr (pre0 X Iwr) /\ wf_witness X w /\
        ~ consistent X Iwr w (pre0 X Iwr) /\
        exists sb, V Iwr sb /\ drained sb /\ presents (hide sb) X /\
                   respects (hide sb) (pre0 X Iwr) /\ realizes sb w /\
                   fresh_flush_handles X sb /\ thread_unique_handles sb /\
                   writes_in_handle_order sb.
      Proof.
        split; [exact Iwr_well_formed |].
        split; [intros m m' [-> ->]; reflexivity |].
        split; [exact wf |]. split; [exact handles_unique |].
        split; [exact adm |]. split; [exact wf_w |].
        split; [exact not_consistent |].
        exists sb. split; [exact sb_V |]. split; [exact sb_drained |].
        split; [exact sb_presents |]. split; [exact sb_respects |].
        split; [exact sb_realizes |]. split; [exact sb_fresh |].
        split; [exact sb_handles | exact sb_writes].
      Qed.
    End SameLocWR.

    (** *** Load buffering under [RC]

        T1: [rd(x) // 1; wrt(y, 1)]      T2: [rd(y) // 1; wrt(x, 1)]
        All accesses are relaxed, so [pre_0] is empty. *)

    Module LB.
      Abbreviation C := (RC_cfg Loc2_dec).
      Abbreviation Imode := (mode_indep (C := C)).

      Definition rx : block C := @BR C 1%positive 1 lx rrlx 1.
      Definition wy : block C := @BW C 1%positive 2 ly 1 wrlx.
      Definition ry : block C := @BR C 2%positive 1 ly rrlx 1.
      Definition wx : block C := @BW C 2%positive 2 lx 1 wrlx.

      Definition opsl : list (block C) := [rx; wy; ry; wx].
      Definition X : cand C := {| ops := opsl; po := po_of opsl |}.

      Definition w : witness C :=
        {| mo := fun _ _ => False; rf := fun u r => (u = wy /\ r = ry) \/ (u = wx /\ r = rx) |}.

      Definition sb : trace C := [wy; wx; @BF C 1%positive 0 ly; @BF C 2%positive 0 lx; rx; ry].

      Lemma wf : wf_cand X.
      Proof.
        apply wf_cand_of.
        - intros b H. in_list H; cbn; tauto.
        - repeat constructor; cbn; intuition discriminate.
        - intros a b Ha Hb. in_list Ha; in_list Hb; cbn; intros; congruence.
      Qed.

      Lemma pre0_empty a b : ~ pre0 X Imode a b.
      Proof.
        intros [(Ha & Hb & Ht & Hh) Hn]. in_list Ha; in_list Hb; cbn in Ht, Hh; try lia; try discriminate Ht;
          apply Hn; cbn; apply RC_shape_RW; first [discriminate | split; reflexivity].
      Qed.

      Lemma adm : admissible X Imode (pre0 X Imode).
      Proof.
        split; [| split].
        - intros a b H. exact H.
        - apply acyclic_empty. exact pre0_empty.
        - intros a b H. exfalso. exact (pre0_empty a b H).
      Qed.

      Lemma wf_w : wf_witness X w.
      Proof.
        constructor; cbn.
        - intros a b [].
        - intros a [].
        - intros a b c [].
        - intros a b Ha Hb Hwa Hwb Hl Hne. in_list Ha; in_list Hb; cbn in *; try tauto; discriminate.
        - intros u r [[-> ->] | [-> ->]]; cbn; intuition auto.
        - intros u u' r [[-> ->] | [-> ->]] [[-> H] | [-> H]]; auto; discriminate H.
        - intros r Hr Hrd Hno. in_list Hr; cbn in Hrd; try contradiction.
          + exfalso. apply (Hno wx). right. split; reflexivity.
          + exfalso. apply (Hno wy). left. split; reflexivity.
      Qed.

      (** The outcome is a load-buffering cycle: [po ∪ rf] is cyclic, so
          RC11's no-thin-air axiom rejects it. *)
      Lemma weak : ~ acyclic (po X ∪ rf w).
      Proof.
        intros H. apply (H rx).
        eapply t_trans with (y := wy); [apply t_step; left; cbn; repeat split; cbn; auto; lia |].
        eapply t_trans with (y := ry); [apply t_step; right; left; split; reflexivity |].
        eapply t_trans with (y := wx); [apply t_step; left; cbn; repeat split; cbn; auto 10; lia |].
        apply t_step. right. right. split; reflexivity.
      Qed.

      Lemma removes_char j a : removes C sb j a -> (j = 2 /\ a = wy) \/ (j = 3 /\ a = wx).
      Proof.
        intros [[h Hf] Hh]. unfold at_idx in Hf. unfold head_at, pfx in Hh.
        enum_idx j Hf; injection Hf as Ht _ Hl; rewrite <- Ht, <- Hl in Hh; cbn in Hh;
          injection Hh as <-; auto.
      Qed.

      Lemma sb_V : V Imode sb.
      Proof.
        split.
        - apply contract_by_index. intros i t h x m Hi Hm m' Hin Hlt.
          enum_idx i Hi; injection Hi as <- _ <-; cbn in Hm, Hin; injection Hm as <-;
            in_list Hin; cbn in Hlt; lia.
        - intros x. apply VBuf_proj_iff. intros i b Hi Hloc.
          enum_idx i Hi; injection Hi as <-; subst x; cbn;
            first [exact Logic.I | discriminate | left; split; [discriminate | reflexivity]
                  | right; split; reflexivity].
      Qed.

      Lemma sb_drained : drained sb.
      Proof.
        apply drained_by_threads with (ts := [1%positive; 2%positive]).
        - intros b Hb. in_list Hb; cbn; auto.
        - intros t [<- | [<- | []]]; reflexivity.
      Qed.

      Lemma sb_presents : presents (hide sb) X.
      Proof.
        apply NoDup_Permutation.
        - repeat constructor; cbn; intuition discriminate.
        - repeat constructor; cbn; intuition discriminate.
        - intros b. cbn. tauto.
      Qed.

      Lemma sb_respects : respects (hide sb) (pre0 X Imode).
      Proof. intros a b H. exfalso. exact (pre0_empty a b H). Qed.

      Lemma sb_realizes : realizes sb w.
      Proof.
        split.
        - intros a b. cbn. split; [intros [] |].
          intros (_ & _ & Hl & ja & jb & Ha & Hb & Hlt).
          apply removes_char in Ha. apply removes_char in Hb.
          destruct Ha as [[-> ->] | [-> ->]]; destruct Hb as [[-> ->] | [-> ->]];
            first [lia | discriminate Hl].
        - intros u r. cbn. split.
          + intros [[-> ->] | [-> ->]].
            * split; [exact Logic.I |]. split; [exact Logic.I |]. split; [reflexivity |].
              exists 5. split; [reflexivity |]. right. split; [reflexivity |].
              exists 2. split; [| split; [exists 0; reflexivity | reflexivity]].
              split; [exists 1%positive, 0; reflexivity |]. split; [lia |].
              intros j t' Hj [h Hf]. unfold at_idx in Hf.
              do 6 (destruct j as [| j]; [cbn in Hf; first [lia | discriminate Hf] |]). lia.
            * split; [exact Logic.I |]. split; [exact Logic.I |]. split; [reflexivity |].
              exists 4. split; [reflexivity |]. right. split; [reflexivity |].
              exists 3. split; [| split; [exists 0; reflexivity | reflexivity]].
              split; [exists 2%positive, 0; reflexivity |]. split; [lia |].
              intros j t' Hj. lia.
          + intros (_ & Hr & Hl & i & Hi & Hcase). unfold at_idx in Hi.
            enum_idx i Hi; injection Hi as <-; cbn in Hr; try contradiction;
              destruct Hcase as [[Hlast Ht] | [_ (j & _ & Hrj)]];
              first [ unfold last_at, pfx in Hlast; rewrite Hl, Ht in Hlast; cbn in Hlast; discriminate Hlast
                    | apply removes_char in Hrj; destruct Hrj as [[_ ->] | [_ ->]]; cbn in Hl;
                      first [discriminate Hl | auto] ].
      Qed.

      (** A drained trace of [V_RC] realizes the load-buffering witness: the
          writes are issued and published before the reads, which the
          empty [pre_0] allows. *)
      Theorem realized :
        exists sb, V Imode sb /\ drained sb /\ presents (hide sb) X /\
                   respects (hide sb) (pre0 X Imode) /\ realizes sb w.
      Proof.
        exists sb. split; [exact sb_V |]. split; [exact sb_drained |].
        split; [exact sb_presents |]. split; [exact sb_respects | exact sb_realizes].
      Qed.

      (** Hence, by [witness_characterization_RC], the witness is
          consistent. *)
      Corollary consistent_w : consistent X Imode w (pre0 X Imode).
      Proof. apply (witness_characterization_RC Loc2 Loc2_dec X wf (pre0 X Imode) adm w wf_w). exact realized. Qed.
    End LB.

    (** *** Store buffering under [TSO]

        T1: [wrt(x, 1); rd(y) // 0]      T2: [wrt(y, 1); rd(x) // 0] *)

    Module SB.
      Abbreviation C := (TSO_cfg Loc2_dec).
      Abbreviation Imode := (mode_indep (C := C)).

      Definition wx : block C := @BW C 1%positive 1 lx 1 tt.
      Definition ry : block C := @BR C 1%positive 2 ly tt 0.
      Definition wy : block C := @BW C 2%positive 1 ly 1 tt.
      Definition rx : block C := @BR C 2%positive 2 lx tt 0.

      Definition opsl : list (block C) := [wx; ry; wy; rx].
      Definition X : cand C := {| ops := opsl; po := po_of opsl |}.

      Definition w : witness C := {| mo := fun _ _ => False; rf := fun _ _ => False |}.

      Definition sb : trace C := [wx; wy; ry; rx; @BF C 1%positive 0 lx; @BF C 2%positive 0 ly].

      Lemma wf : wf_cand X.
      Proof.
        apply wf_cand_of.
        - intros b H. in_list H; cbn; tauto.
        - repeat constructor; cbn; intuition discriminate.
        - intros a b Ha Hb. in_list Ha; in_list Hb; cbn; intros; congruence.
      Qed.

      Lemma pre0_empty a b : ~ pre0 X Imode a b.
      Proof.
        intros [(Ha & Hb & Ht & Hh) Hn]. in_list Ha; in_list Hb; cbn in Ht, Hh; try lia; try discriminate Ht;
          apply Hn; cbn; apply TSO_indep_iff; cbn; (split; [discriminate | auto]).
      Qed.

      Lemma adm : admissible X Imode (pre0 X Imode).
      Proof.
        split; [| split].
        - intros a b H. exact H.
        - apply acyclic_empty. exact pre0_empty.
        - intros a b H. exfalso. exact (pre0_empty a b H).
      Qed.

      Lemma wf_w : wf_witness X w.
      Proof.
        constructor; cbn.
        - intros a b [].
        - intros a [].
        - intros a b c [].
        - intros a b Ha Hb Hwa Hwb Hl Hne. in_list Ha; in_list Hb; cbn in *; try tauto; discriminate.
        - intros u r [].
        - intros u u' r [].
        - intros r Hr Hrd Hno. in_list Hr; cbn in Hrd; first [contradiction | reflexivity].
      Qed.

      (** The outcome is a store-buffering cycle: [po ∪ rf ∪ mo ∪ rb] is
          cyclic, so no sequentially consistent execution has it. *)
      Lemma weak : ~ acyclic (po X ∪ rf w ∪ mo w ∪ rb X w).
      Proof.
        intros H. apply (H wx).
        eapply t_trans with (y := ry); [apply t_step; left; left; left; cbn; repeat split; cbn; auto; lia |].
        eapply t_trans with (y := wy); [apply t_step; right; cbn; repeat split; cbn; auto 10 |].
        eapply t_trans with (y := rx); [apply t_step; left; left; left; cbn; repeat split; cbn; auto 10; lia |].
        apply t_step. right. cbn. repeat split; cbn; auto 10.
      Qed.

      Lemma removes_char j a : removes C sb j a -> (j = 4 /\ a = wx) \/ (j = 5 /\ a = wy).
      Proof.
        intros [[h Hf] Hh]. unfold at_idx in Hf. unfold head_at, pfx in Hh.
        enum_idx j Hf; injection Hf as Ht _ Hl; rewrite <- Ht, <- Hl in Hh; cbn in Hh;
          injection Hh as <-; auto.
      Qed.

      Lemma sb_V : V Imode sb.
      Proof.
        split.
        - apply contract_by_index. intros i t h x m Hi Hm m' Hin Hlt.
          enum_idx i Hi; injection Hi as <- _ <-; cbn in Hm, Hin; injection Hm as <-;
            in_list Hin; cbn in Hlt; lia.
        - intros x. apply VBuf_proj_iff. intros i b Hi Hloc.
          enum_idx i Hi; injection Hi as <-; subst x; cbn;
            first [exact Logic.I | discriminate | left; split; [discriminate | reflexivity]
                  | right; split; reflexivity].
      Qed.

      Lemma sb_drained : drained sb.
      Proof.
        apply drained_by_threads with (ts := [1%positive; 2%positive]).
        - intros b Hb. in_list Hb; cbn; auto.
        - intros t [<- | [<- | []]]; reflexivity.
      Qed.

      Lemma sb_presents : presents (hide sb) X.
      Proof.
        apply NoDup_Permutation.
        - repeat constructor; cbn; intuition discriminate.
        - repeat constructor; cbn; intuition discriminate.
        - intros b. cbn. tauto.
      Qed.

      Lemma sb_respects : respects (hide sb) (pre0 X Imode).
      Proof. intros a b H. exfalso. exact (pre0_empty a b H). Qed.

      Lemma sb_realizes : realizes sb w.
      Proof.
        split.
        - intros a b. cbn. split; [intros [] |].
          intros (_ & _ & Hl & ja & jb & Ha & Hb & Hlt).
          apply removes_char in Ha. apply removes_char in Hb.
          destruct Ha as [[-> ->] | [-> ->]]; destruct Hb as [[-> ->] | [-> ->]];
            first [lia | discriminate Hl].
        - intros u r. cbn. split; [intros [] |].
          intros (_ & Hr & Hl & i & Hi & Hcase). unfold at_idx in Hi.
          enum_idx i Hi; injection Hi as <-; cbn in Hr; try contradiction;
            destruct Hcase as [[Hlast Ht] | [_ (j & ([t' [h Hf]] & Hj & _) & _)]];
            first [ unfold last_at, pfx in Hlast; rewrite Hl, Ht in Hlast; cbn in Hlast; discriminate Hlast
                  | unfold at_idx in Hf; do 3 (destruct j as [| j]; [cbn in Hf; first [lia | discriminate Hf] |]); lia ].
      Qed.

      (** A drained trace of [V_TSO] realizes the store-buffering witness:
          both writes are still buffered when the reads read the initial
          values. *)
      Theorem realized :
        exists sb, V Imode sb /\ drained sb /\ presents (hide sb) X /\
                   respects (hide sb) (pre0 X Imode) /\ realizes sb w.
      Proof.
        exists sb. split; [exact sb_V |]. split; [exact sb_drained |].
        split; [exact sb_presents |]. split; [exact sb_respects | exact sb_realizes].
      Qed.

      (** Hence, by [witness_characterization_TSO], the witness is
          consistent. *)
      Corollary consistent_w : consistent X Imode w (pre0 X Imode).
      Proof. apply (witness_characterization_TSO Loc2 Loc2_dec X wf (pre0 X Imode) adm w wf_w). exact realized. Qed.
    End SB.

    (** *** Store buffering with store forwarding under [TSO]

        T1: [wrt(x, 1); rd(x) // 1; rd(y) // 0]
        T2: [wrt(y, 1); rd(y) // 1; rd(x) // 0]

        Each thread reads its own write ([rfi]) and then the initial value
        of the other location.  [pre_0 = po \ I_TSO] keeps the pairs
        [wrt(x, 1) → rd(x)] (one location) and [rd(x) → rd(y)] (two
        reads), so the axiom [acyclic(pre_0 ∪ rf ∪ mo ∪ rb)], sequential
        consistency with the store–load pairs of [po] at two locations
        dropped, rejects every well-formed witness ([weak]).  (D2) with
        [rf] in place of [rfe] rejects the witness ([global_rf_cyclic]).
        A drained trace of [V_TSO] realizes it ([realized]): the first
        read of each thread is served by store forwarding, and the second
        read of each thread reads the initial value while the other
        thread's write is pending ([forwarding]).  By
        [witness_characterization_TSO] the witness is consistent
        ([consistent_w]).

        The trace issues the operations of each thread in program order,
        so its observation respects all of [po], including the pair
        [wrt(x, 1) → rd(y)] of the first and third operation of T1, which
        [pre_0] relates only through [rd(x)] ([respects_po]).  [po] is
        admissible ([adm_po]), and the witness is consistent for
        [pre = po] ([realized_po], [consistent_po]).  The observation of
        the trace is a trace of the hidden memory [ν_TSO] ([in_nu]); the
        trace has fresh flush handles and handles unique within each
        thread ([sb_fresh], [sb_handles]). *)

    Module SBF.
      Abbreviation C := (TSO_cfg Loc2_dec).
      Abbreviation Imode := (mode_indep (C := C)).

      Definition wx : block C := @BW C 1%positive 1 lx 1 tt.
      Definition rx1 : block C := @BR C 1%positive 2 lx tt 1.
      Definition ry1 : block C := @BR C 1%positive 3 ly tt 0.
      Definition wy : block C := @BW C 2%positive 1 ly 1 tt.
      Definition ry2 : block C := @BR C 2%positive 2 ly tt 1.
      Definition rx2 : block C := @BR C 2%positive 3 lx tt 0.

      Definition opsl : list (block C) := [wx; rx1; ry1; wy; ry2; rx2].
      Definition X : cand C := {| ops := opsl; po := po_of opsl |}.

      (** Each thread's first read reads its own write; the other reads
          read the initial value. *)
      Definition w : witness C :=
        {| mo := fun _ _ => False; rf := fun u r => (u = wx /\ r = rx1) \/ (u = wy /\ r = ry2) |}.

      (** Both writes are issued, each thread reads its own write back and
          then reads the other location, and only then are both writes
          published. *)
      Definition sb : trace C :=
        [wx; rx1; wy; ry2; ry1; rx2; @BF C 1%positive 4 lx; @BF C 2%positive 5 ly].

      Lemma wf : wf_cand X.
      Proof.
        apply wf_cand_of.
        - intros b H. in_list H; cbn; tauto.
        - repeat constructor; cbn; intuition discriminate.
        - intros a b Ha Hb. in_list Ha; in_list Hb; cbn; intros; congruence.
      Qed.

      (** [pre_0] has four pairs: a write and a read of its location, and
          two reads, in each thread. *)
      Lemma pre0_char a b :
        pre0 X Imode a b ->
        (a = wx /\ b = rx1) \/ (a = rx1 /\ b = ry1) \/ (a = wy /\ b = ry2) \/ (a = ry2 /\ b = rx2).
      Proof.
        intros [(Ha & Hb & Ht & Hh) Hn]. unfold I_blk in Hn. rewrite TSO_indep_iff in Hn.
        in_list Ha; in_list Hb; cbn in Ht, Hh; try lia; try discriminate Ht; auto 6;
          exfalso; apply Hn; cbn; (split; [discriminate | auto]).
      Qed.

      Lemma pre0_edges :
        pre0 X Imode wx rx1 /\ pre0 X Imode rx1 ry1 /\ pre0 X Imode wy ry2 /\ pre0 X Imode ry2 rx2.
      Proof.
        repeat split; cbn; auto 10; try lia;
          unfold I_blk; rewrite TSO_indep_iff; cbn; tauto.
      Qed.

      Lemma adm : admissible X Imode (pre0 X Imode).
      Proof.
        split; [| split].
        - intros a b H. exact H.
        - apply (acyclic_by_nat_potential (b_handle (C := C))).
          intros a b [(_ & _ & _ & Hh) _]. exact Hh.
        - intros a b [H _]. apply (po_dom wf) in H. tauto.
      Qed.

      Lemma wf_w : wf_witness X w.
      Proof.
        constructor; cbn.
        - intros a b [].
        - intros a [].
        - intros a b c [].
        - intros a b Ha Hb Hwa Hwb Hl Hne. in_list Ha; in_list Hb; cbn in *; try tauto; discriminate.
        - intros u r [[-> ->] | [-> ->]]; cbn; intuition auto.
        - intros u u' r [[-> ->] | [-> ->]] [[-> H] | [-> H]]; auto; discriminate H.
        - intros r Hr Hrd Hno. in_list Hr; cbn in Hrd; try contradiction; try reflexivity.
          + exfalso. apply (Hno wx). left. split; reflexivity.
          + exfalso. apply (Hno wy). right. split; reflexivity.
      Qed.

      (** For every well-formed witness, the reads of the initial values
          are [rb]-before the writes of the other thread. *)
      Lemma rb_init (w' : witness C) (Hw' : wf_witness X w') : rb X w' ry1 wy /\ rb X w' rx2 wx.
      Proof.
        split; (split; [cbn; tauto |]); (split; [cbn; tauto |]);
          (split; [exact Logic.I |]); (split; [exact Logic.I |]); (split; [reflexivity |]);
          intros u0 Hu0; pose proof (rf_dom Hw' _ _ Hu0) as (Hin & _ & Hwu & _ & Hl & Hv);
          in_list Hin; cbn in Hwu, Hl, Hv; first [contradiction | discriminate].
      Qed.

      (** Sequential consistency with the store–load pairs of [po] at two
          locations dropped rejects the outcome: for every well-formed
          witness, [pre_0 ∪ rf ∪ mo ∪ rb] has the cycle
          [wx → rx1 → ry1 → wy → ry2 → rx2 → wx]. *)
      Lemma weak (w' : witness C) (Hw' : wf_witness X w') :
        ~ acyclic (pre0 X Imode ∪ rf w' ∪ mo w' ∪ rb X w').
      Proof.
        destruct pre0_edges as (H1 & H2 & H3 & H4). destruct (rb_init w' Hw') as [Hry Hrx].
        intros H. apply (H wx).
        eapply t_trans with (y := rx1); [apply t_step; left; left; left; exact H1 |].
        eapply t_trans with (y := ry1); [apply t_step; left; left; left; exact H2 |].
        eapply t_trans with (y := wy); [apply t_step; right; exact Hry |].
        eapply t_trans with (y := ry2); [apply t_step; left; left; left; exact H3 |].
        eapply t_trans with (y := rx2); [apply t_step; left; left; left; exact H4 |].
        apply t_step. right. exact Hrx.
      Qed.

      (** (D2) with [rf] in place of [rfe] rejects the witness: the cycle
          [wx → rx1 → ry1 → wy → ry2 → rx2 → wx] uses the internal [rf]
          edges and two [ppo] edges. *)
      Lemma global_rf_cyclic : ~ acyclic (ppo X Imode (pre0 X Imode) ∪ rf w ∪ mo w ∪ rb X w).
      Proof.
        destruct pre0_edges as (_ & H2 & _ & H4). destruct (rb_init w wf_w) as [Hry Hrx].
        intros H. apply (H wx).
        eapply t_trans with (y := rx1); [apply t_step; left; left; right; left; split; reflexivity |].
        eapply t_trans with (y := ry1).
        { apply t_step. left. left. left. left. split; [exact Logic.I | apply t_step; exact H2]. }
        eapply t_trans with (y := wy); [apply t_step; right; exact Hry |].
        eapply t_trans with (y := ry2); [apply t_step; left; left; right; right; split; reflexivity |].
        eapply t_trans with (y := rx2).
        { apply t_step. left. left. left. left. split; [exact Logic.I | apply t_step; exact H4]. }
        apply t_step. right. exact Hrx.
      Qed.

      Lemma removes_char j a : removes C sb j a -> (j = 6 /\ a = wx) \/ (j = 7 /\ a = wy).
      Proof.
        intros [[h Hf] Hh]. unfold at_idx in Hf. unfold head_at, pfx in Hh.
        enum_idx j Hf; injection Hf as Ht _ Hl; rewrite <- Ht, <- Hl in Hh; cbn in Hh;
          injection Hh as <-; auto.
      Qed.

      Lemma sb_V : V Imode sb.
      Proof.
        split.
        - apply contract_by_index. intros i t h x m Hi Hm m' Hin Hlt.
          enum_idx i Hi; injection Hi as <- _ <-; cbn in Hm, Hin; injection Hm as <-;
            in_list Hin; cbn in Hlt; lia.
        - intros x. apply VBuf_proj_iff. intros i b Hi Hloc.
          enum_idx i Hi; injection Hi as <-; subst x; cbn;
            first [exact Logic.I | discriminate | left; split; [discriminate | reflexivity]
                  | right; split; reflexivity].
      Qed.

      Lemma sb_drained : drained sb.
      Proof.
        apply drained_by_threads with (ts := [1%positive; 2%positive]).
        - intros b Hb. in_list Hb; cbn; auto.
        - intros t [<- | [<- | []]]; reflexivity.
      Qed.

      Lemma sb_presents : presents (hide sb) X.
      Proof.
        apply NoDup_Permutation.
        - repeat constructor; cbn; intuition discriminate.
        - repeat constructor; cbn; intuition discriminate.
        - intros b. cbn. tauto.
      Qed.

      Lemma sb_respects : respects (hide sb) (pre0 X Imode).
      Proof.
        intros a b H. apply pre0_char in H.
        destruct H as [[-> ->] | [[-> ->] | [[-> ->] | [-> ->]]]].
        - exists 0, 1. auto.
        - exists 1, 4. auto.
        - exists 2, 3. auto.
        - exists 3, 5. auto.
      Qed.

      Lemma sb_realizes : realizes sb w.
      Proof.
        split.
        - intros a b. cbn. split; [intros [] |].
          intros (_ & _ & Hl & ja & jb & Ha & Hb & Hlt).
          apply removes_char in Ha. apply removes_char in Hb.
          destruct Ha as [[-> ->] | [-> ->]]; destruct Hb as [[-> ->] | [-> ->]];
            first [lia | discriminate Hl].
        - intros u r. cbn. split.
          + intros [[-> ->] | [-> ->]].
            * split; [exact Logic.I |]. split; [exact Logic.I |]. split; [reflexivity |].
              exists 1. split; [reflexivity |]. left. split; reflexivity.
            * split; [exact Logic.I |]. split; [exact Logic.I |]. split; [reflexivity |].
              exists 3. split; [reflexivity |]. left. split; reflexivity.
          + intros (_ & Hr & Hl & i & Hi & Hcase). unfold at_idx in Hi.
            enum_idx i Hi; injection Hi as <-; cbn in Hr; try contradiction;
              destruct Hcase as [[Hlast Ht] | [_ (j & ([t' [h Hf]] & Hj & _) & _)]];
              first
                [ unfold last_at, pfx in Hlast; rewrite Hl, Ht in Hlast; cbn in Hlast;
                  first [ discriminate Hlast
                        | injection Hlast as <-; first [left; split; reflexivity | right; split; reflexivity] ]
                | unfold at_idx in Hf;
                  do 6 (destruct j as [| j]; [cbn in Hf; first [lia | discriminate Hf] |]); lia ].
      Qed.

      (** The reads served by store forwarding: at its position, [rx1]
          finds [wx] as the youngest pending write of its thread at [x], and
          [ry2] finds [wy] at [y] ([RdF]).  When [ry1] and [rx2] read the
          initial values, [wy] and [wx] are pending. *)
      Lemma forwarding :
        (at_idx C sb 1 rx1 /\ last_at C sb 1 wx) /\ (at_idx C sb 3 ry2 /\ last_at C sb 3 wy) /\
        (at_idx C sb 4 ry1 /\ pending C sb 4 wy) /\ (at_idx C sb 5 rx2 /\ pending C sb 5 wx).
      Proof. cbn. repeat split; auto. Qed.

      (** A drained trace of [V_TSO] realizes the witness. *)
      Theorem realized :
        exists sb, V Imode sb /\ drained sb /\ presents (hide sb) X /\
                   respects (hide sb) (pre0 X Imode) /\ realizes sb w.
      Proof.
        exists sb. split; [exact sb_V |]. split; [exact sb_drained |].
        split; [exact sb_presents |]. split; [exact sb_respects | exact sb_realizes].
      Qed.

      (** Hence, by [witness_characterization_TSO], the witness is
          consistent. *)
      Corollary consistent_w : consistent X Imode w (pre0 X Imode).
      Proof. apply (witness_characterization_TSO Loc2 Loc2_dec X wf (pre0 X Imode) adm w wf_w). exact realized. Qed.

      (** **** Program order

          Each thread's operations occur in the trace in program order:
          [wx, rx1, ry1] at positions 0, 1, 4 and [wy, ry2, rx2] at
          positions 2, 3, 5. *)
      Lemma respects_po : respects (hide sb) (po X).
      Proof.
        intros a b (Ha & Hb & Ht & Hh). in_list Ha; in_list Hb; cbn in Ht, Hh; try lia; try discriminate Ht.
        - exists 0, 1. split; [lia | split; reflexivity].
        - exists 0, 4. split; [lia | split; reflexivity].
        - exists 1, 4. split; [lia | split; reflexivity].
        - exists 2, 3. split; [lia | split; reflexivity].
        - exists 2, 5. split; [lia | split; reflexivity].
        - exists 3, 5. split; [lia | split; reflexivity].
      Qed.

      Lemma adm_po : admissible X Imode (po X).
      Proof.
        apply (admissible_sub_po Imode X wf); [intros a b [H _]; exact H | intros a b H; exact H].
      Qed.

      (** The same trace realizes the witness and respects [po]. *)
      Theorem realized_po :
        exists sb, V Imode sb /\ drained sb /\ presents (hide sb) X /\
                   respects (hide sb) (po X) /\ realizes sb w.
      Proof.
        exists sb. split; [exact sb_V |]. split; [exact sb_drained |].
        split; [exact sb_presents |]. split; [exact respects_po | exact sb_realizes].
      Qed.

      (** By [witness_characterization_TSO] for [pre = po], the witness is
          consistent for [po]. *)
      Corollary consistent_po : consistent X Imode w (po X).
      Proof. apply (witness_characterization_TSO Loc2 Loc2_dec X wf (po X) adm_po w wf_w). exact realized_po. Qed.

      (** The observation of the trace is a trace of [ν_TSO]. *)
      Lemma in_nu : nu Imode (hide sb).
      Proof. exists sb. split; [exact sb_V | reflexivity]. Qed.

      (** **** Handles

          The two flush blocks carry the handles [4] and [5], outside the
          handles [1], [2], [3] of the operations. *)
      Lemma sb_fresh : fresh_flush_handles X sb.
      Proof.
        split.
        - intros i j t t' h x x' Hi Hj. unfold at_idx in Hi, Hj.
          enum_idx i Hi; enum_idx j Hj; inversion Hi; inversion Hj; subst; first [reflexivity | lia].
        - intros i t h x b Hi Hb. unfold at_idx in Hi.
          enum_idx i Hi; injection Hi as <- <- <-; in_list Hb; cbn; discriminate.
      Qed.

      Lemma handles_unique a b :
        In a (ops X) -> In b (ops X) -> b_tid a = b_tid b -> b_handle a = b_handle b -> a = b.
      Proof. intros Ha Hb. in_list Ha; in_list Hb; cbn; intros; first [reflexivity | discriminate]. Qed.

      Lemma sb_handles : thread_unique_handles sb.
      Proof.
        apply (fresh_thread_unique_handles X wf); [exact handles_unique | exact sb_presents | exact sb_fresh].
      Qed.
    End SBF.

  End Examples.

  (** The fixed-witness characterization fails for a relation [I] that
      relates two writes at one location: the hypothesis [HI] of
      [witness_characterization] is needed. *)
  Theorem witness_characterization_needs_HI :
    ~ (forall (C : Cfg) (I : cell_op C -> cell_op C -> Prop) (X : cand C), wf_cand X ->
         forall pre, admissible X I pre -> forall w : witness C, wf_witness X w ->
         (consistent X I w pre <->
          exists sb, V I sb /\ Pending.drained sb /\ presents (hide sb) X /\
                     respects (hide sb) pre /\ Pending.realizes sb w)).
  Proof.
    intros H.
    destruct Examples.SameLoc.counterexample
      as (_ & _ & HX & Hadm & Hw & Hnc & sb & HV & Hdr & Hpres & Hresp & Hreal & _).
    apply Hnc. apply (H _ Examples.SameLoc.Iw Examples.SameLoc.X HX _ Hadm Examples.SameLoc.w Hw).
    exists sb. auto.
  Qed.

  (** Thm. thm:mem-main read for the relation [I = E.I] of an arbitrary
      relaxed effect signature [E] on the cell signature is false.  Its
      "if" direction already fails for the relations [I] for which
      [cell_rsig C I] is a relaxed effect signature, for candidates whose
      handles are unique within each thread, for the required orders
      [P_{I,dep}] with [dep] on the operations of [X] and [P_{I,dep}]
      acyclic, and for realizing traces whose flush blocks carry fresh
      handles, whose handles are unique within each thread, and in which
      each thread issues its writes in increasing handle order
      ([Examples.SameLocWR]). *)
  Theorem witness_characterization_needs_HI_ordered :
    ~ (forall (C : Cfg) (I : cell_op C -> cell_op C -> Prop),
         RelaxedSig.well_formed (cell_rsig C I) ->
         forall X : cand C, wf_cand X ->
         (forall a b, In a (ops X) -> In b (ops X) ->
            b_tid a = b_tid b -> b_handle a = b_handle b -> a = b) ->
         forall dep : relation (block C),
         (forall a b, dep a b -> In a (ops X) /\ In b (ops X)) ->
         acyclic (pre0 X I ∪ dep) ->
         forall w : witness C, wf_witness X w ->
         (exists sb, V I sb /\ Pending.drained sb /\ presents (hide sb) X /\
                     respects (hide sb) (pre0 X I ∪ dep) /\ Pending.realizes sb w /\
                     Pending.fresh_flush_handles X sb /\ thread_unique_handles sb /\
                     writes_in_handle_order sb) ->
         consistent X I w (pre0 X I ∪ dep)).
  Proof.
    intros H.
    destruct Examples.SameLocWR.counterexample
      as (HE & _ & HX & HXh & _ & Hw & _ & sb & HV & Hdr & Hpres & _ & Hreal & Hfr & Hu & Ho).
    assert (Hnone : forall a b,
               ~ (pre0 Examples.SameLocWR.X Examples.SameLocWR.Iwr ∪ (fun _ _ => False)) a b).
    { intros a b [Hp | []]. exact (Examples.SameLocWR.pre0_empty a b Hp). }
    apply Examples.SameLocWR.not_D1.
    refine (proj1 (H _ Examples.SameLocWR.Iwr HE Examples.SameLocWR.X HX HXh (fun _ _ => False)
                     (fun a b (Hab : False) => match Hab with end)
                     (Examples.acyclic_empty _ Hnone) Examples.SameLocWR.w Hw _)).
    exists sb. split; [exact HV |]. split; [exact Hdr |]. split; [exact Hpres |].
    split; [intros a b Hab; exfalso; exact (Hnone a b Hab) |].
    split; [exact Hreal |]. split; [exact Hfr |]. split; [exact Hu | exact Ho].
  Qed.

  (** The same, without the conditions on the handles of the candidate
      and on the issue order of the writes. *)
  Theorem witness_characterization_needs_HI_wf :
    ~ (forall (C : Cfg) (I : cell_op C -> cell_op C -> Prop),
         RelaxedSig.well_formed (cell_rsig C I) ->
         forall X : cand C, wf_cand X ->
         forall dep : relation (block C),
         (forall a b, dep a b -> In a (ops X) /\ In b (ops X)) ->
         acyclic (pre0 X I ∪ dep) ->
         forall w : witness C, wf_witness X w ->
         (exists sb, V I sb /\ Pending.drained sb /\ presents (hide sb) X /\
                     respects (hide sb) (pre0 X I ∪ dep) /\ Pending.realizes sb w /\
                     Pending.fresh_flush_handles X sb /\ thread_unique_handles sb) ->
         consistent X I w (pre0 X I ∪ dep)).
  Proof.
    intros H. apply witness_characterization_needs_HI_ordered.
    intros C I HE X HX _ dep Hdep Hacyc w Hw (sb & HV & Hdr & Hpres & Hresp & Hreal & Hfr & Hu & _).
    apply (H C I HE X HX dep Hdep Hacyc w Hw). exists sb. auto 7.
  Qed.

End Equivalence.
