(** * TSO consistency is the read/write TSO model of "Herding cats"

    [AMT]: J. Alglave, L. Maranget, M. Tautschnig, "Herding Cats:
    Modelling, Simulation, Testing, and Data Mining for Weak Memory",
    ACM TOPLAS 36(2), 2014.  Section and figure numbers below are those
    of arXiv:1308.6810v5.

    [AMT] defines a model of weak memory by four axioms (§4.2, Fig. 5)
    over an execution [(E, po, co, rf)] and an architecture
    [(ppo, fences, prop)] (§4.1), with [po-loc] the same-location part of
    [po], [fr = rf⁻¹;co], [com = co ∪ rf ∪ fr], and [rfe], [fre] the
    parts of [rf], [fr] between distinct threads (§4.1):

      SC PER LOCATION   acyclic(po-loc ∪ com)
      NO THIN AIR       acyclic(hb)               hb = ppo ∪ fences ∪ rfe
      OBSERVATION       irreflexive(fre ; prop ; hb* )
      PROPAGATION       acyclic(co ∪ prop)

    It instantiates the model to TSO (§4.8, Fig. 21):

      ppo = po \ WR,   fences = mfence,   prop = ppo ∪ fences ∪ rfe ∪ fr.

    This file states the four axioms once, over an arbitrary event type
    ([amt]), and the TSO instance for the candidates and witnesses of
    [memory/Declarative.v].  The fragment is that of plain reads and
    writes: a candidate's operations are reads and writes of the cell
    signature, with no fence and no read-modify-write, so [mfence] is the
    empty relation.  The coherence order [co] of [AMT] is the witness's
    [mo].  The TSO instance is given in two forms.

    - [amt_tso X w] keeps the initial writes implicit, as in
      [memory/Declarative.v]: its events are the operations of [X], and
      [fr] is [Decl.rb].  For a well-formed witness, [fr] relates a read
      to every write [mo]-after its source and a read without source to
      every write of its location ([fr_iff]).
    - [amt_tso_init X w] has the initial writes as events, as in [AMT]
      (§4.1: the initial state sets every location to [0], and the
      initial write of a location is [co]-before every other write of
      it).  Its events are [ev C]: an initial write [Ini x] for every
      location [x] and the operations [Ev b] of [X].  The initial writes
      belong to no thread, so [rf] from an initial write is external
      ([rfe]).  For a well-formed witness [w], [rf_i] and [co_i] are well
      formed in the sense of [AMT]: [rf_i] maps every read of [X] to
      exactly one write of its location and value ([rf_i_func],
      [rf_i_total], [rf_i_dom]), and [co_i] is a strict total order on the
      writes of each location ([co_i_irrefl], [co_i_trans], [co_i_total],
      [co_i_dom]).
      [amt_tso_init_iff]: for every well-formed witness [w],
      [amt_tso_init X w <-> amt_tso X w].

    Results, for the TSO instance [TSO_cfg dec], its mode-induced
    semi-independence relation [I] (a write followed by a read of another
    location, [Cell.Instances.TSO_indep_iff]), and every well-formed
    candidate [X]:

    - [ppo_pre0_tso]: [ppo X I (pre0 X I) = po \ WR], the equation
      [[R];P_TSO⁺ ∪ (P_TSO ∩ (W × W)) = ppo_TSO] of
      Sec. sec:mem:strong-mca, with [P_TSO = pre0 X I = po \ I];
      [ppo_pre_tso]: the same equation for every [pre] with
      [P_TSO ⊆ pre ⊆ po], since [[R];pre⁺ = [R];po];
    - [admissible_pre0]: [pre0 X I] is admissible;
    - [consistent_pre_tso], [tso_amt_pre]: for every [pre] with
      [P_TSO ⊆ pre ⊆ po] and every witness [w],
      [consistent X I w pre <-> consistent X I w (pre0 X I)], and both
      are [amt_tso X w]: consistency for [I_TSO] does not depend on the
      part of [po] that a client adds to [P_TSO];
    - [tso_amt]: for every witness [w],
      [consistent X I w (pre0 X I) <-> amt_tso X w], the first sentence
      of the TSO clause of Thm. thm:memory-model-relations ([dep = ∅]):
      (D1) is SC PER LOCATION, (D2) is PROPAGATION, and PROPAGATION
      implies NO THIN AIR and OBSERVATION ([amt_sc_propagation]);
    - [tso_amt_init]: for every well-formed witness [w],
      [consistent X I w (pre0 X I) <-> amt_tso_init X w];
    - [amt_tso_T1_T2b]: for every well-formed witness [w], [amt_tso X w]
      iff (T1) and (T2b) of Cor. mem:cor:tso-graph-trace hold, that is,
      [∀x. acyclic(po_x ∪ rf_x ∪ mo_x ∪ rb_x)] and
      [acyclic(ppo_TSO ∪ rfe ∪ mo ∪ rb)];
    - [tso_amt_witness]: for every well-formed witness [w], [amt_tso X w]
      iff some drained trace [sb ∈ V_TSO[Locs]] has [hide sb] presenting
      [X] and respecting [P_TSO = pre0 X I], and realizes [w]
      ([Pending.realizes]: its reads use the sources [rf w], and its
      flush blocks publish the writes of each location in the order
      [mo w]).  This is Cor. mem:cor:mem-main for [I = I_TSO] and
      [dep = ∅], from [Equivalence.witness_characterization_TSO].
      [tso_amt_witness_wf] states the same for every pair of relations
      [w], with [wf_witness X w] on the left; [tso_amt_witness_po] states
      it with traces whose observation respects all of [po];
    - [tso_graph_trace], Cor. mem:cor:tso-graph-trace: for every
      well-formed witness [w], (T1) ∧ (T2b) hold iff some drained FIFO
      trace [sb] of the cells has [hide sb] presenting [X] and respecting
      [P_TSO], and realizes [w].  [tso_graph_trace_heads] states the same
      with the operational form [flush_heads] of FIFO publication.

    A trace of the cells is a trace [s] with [∀x. VBuf x (proj x s)]: every
    block is enabled at its location.  It is FIFO ([fifo s]) when it
    publishes the writes of each thread in issue order: of two writes of
    one thread, the one issued first is published first.  The operational
    form is [flush_heads s]: every flush block of a thread [t] at [x]
    finds the head of [pend t] (the pending writes of [t], in issue order)
    at [x], and publishes it ([flush_heads_removes]).  On a trace in which
    every non-flush block occurs once, [flush_heads s] implies [fifo s]
    ([flush_heads_fifo]); on such a trace that is moreover a drained
    trace of the cells, [fifo s] implies [flush_heads s]
    ([fifo_flush_heads]).  For every trace [sb]
    whose observation [hide sb] presents [X] and respects [P_TSO]:

    - [tso_wr_handle_order]: each thread issues its writes in increasing
      handle order, the side condition of [V↑_TSO] in [memory/TSO.v];
    - [tso_V_flush_heads]: [sb ∈ V_TSO[Locs]] iff [sb] is a trace of the
      cells with [flush_heads sb].  One direction is [TSO.flush_head];
      the other is [flush_heads_contract]: on a trace issuing each
      thread's writes in increasing handle order, [flush_heads] implies
      the publication contract of [TSO];
    - [tso_V_fifo]: if [sb] is drained, [sb ∈ V_TSO[Locs]] iff [sb] is a
      FIFO trace of the cells.

    Store forwarding ([Equivalence.Examples.SBF]: each of two threads
    writes one location, reads its own write back, and reads the initial
    value of the other location): the witness of this outcome satisfies
    the TSO model of [AMT], with implicit and with explicit initial writes
    ([sbf_amt_tso], [sbf_amt_tso_init]), the witness is consistent for
    every [pre] with [P_TSO ⊆ pre ⊆ po] ([sbf_consistent_pre]), and the
    erasure of the drained trace of [V_TSO] that realizes it, in which the
    reads of the own writes are served by forwarding, is a trace of the
    x86-TSO machine ([sbf_machine]).

    [fr_iff], [fr_i_Ev], [amt_tso_init_iff], [tso_amt_init],
    [rf_i_total], [fifo_flush_heads], [tso_V_fifo], [tso_amt_witness],
    [tso_amt_witness_wf], [tso_amt_witness_po], [tso_graph_trace],
    [tso_graph_trace_heads], [sbf_amt_tso], [sbf_amt_tso_init] and
    [sbf_consistent_pre] use [Classical_Prop.classic]; the other results
    are axiom-free. *)

Require Import Stdlib.Lists.List.
Require Import Stdlib.Setoids.Setoid.
Require Import Stdlib.Relations.Relation_Definitions.
Require Import Stdlib.Relations.Relation_Operators.
Require Import Stdlib.Logic.Classical.
Require Import Stdlib.Sorting.Sorted.
Require Import Stdlib.Sorting.Permutation.
Require Import Stdlib.Arith.Arith.
Require Import Stdlib.micromega.Lia.

Require Import models.RelaxedSignature.
Require Import memory.Prelude.
Require Import memory.Cell.
Require Import memory.Declarative.
Require Import memory.Pending.
Require Import memory.Equivalence.
Require Import memory.TSO.

Import ListNotations.

Set Implicit Arguments.

Module TSOAMT.

  Import Cell Decl.

  (** ** Relation algebra *)

  (** Reflexive-transitive closure. *)
  Definition rstar (A : Type) (R : relation A) (a b : A) : Prop := a = b \/ tc R a b.

  (** Two relations with the same edges are acyclic together. *)
  Lemma acyclic_same (A : Type) (R S : relation A) :
    (forall a b, R a b <-> S a b) -> (acyclic R <-> acyclic S).
  Proof.
    intros H. split; apply acyclic_incl; intros a b Hab; apply H; exact Hab.
  Qed.

  (** ** The model of [AMT] (§4.2, Fig. 5) *)

  Section Axioms.
    Context (A : Type).

    (** Communications [com = co ∪ rf ∪ fr]. *)
    Definition com (co rf fr : relation A) : relation A := co ∪ rf ∪ fr.

    (** Happens-before [hb = ppo ∪ fences ∪ rfe]. *)
    Definition hb (ppo fences rfe : relation A) : relation A := ppo ∪ fences ∪ rfe.

    Definition sc_per_location (po_loc co rf fr : relation A) : Prop :=
      acyclic (po_loc ∪ com co rf fr).

    Definition no_thin_air (ppo fences rfe : relation A) : Prop :=
      acyclic (hb ppo fences rfe).

    Definition observation (fre prop ppo fences rfe : relation A) : Prop :=
      irreflexive (fre ;; prop ;; rstar (hb ppo fences rfe)).

    Definition propagation (co prop : relation A) : Prop :=
      acyclic (co ∪ prop).

    (** The model of Fig. 5, for an execution with program order on the
        same location [po_loc], coherence [co], read-from [rf] and the
        derived [fr], [rfe], [fre], and for an architecture
        [(ppo, fences, prop)]. *)
    Definition amt (po_loc co rf fr rfe fre ppo fences prop : relation A) : Prop :=
      sc_per_location po_loc co rf fr /\
      no_thin_air ppo fences rfe /\
      observation fre prop ppo fences rfe /\
      propagation co prop.

    (** When [prop] contains [hb] and [fre], PROPAGATION implies
        NO THIN AIR and OBSERVATION. *)
    Lemma propagation_hb_fre (co fre prop ppo fences rfe : relation A) :
      hb ppo fences rfe ⊆ prop ->
      fre ⊆ prop ->
      propagation co prop ->
      no_thin_air ppo fences rfe /\ observation fre prop ppo fences rfe.
    Proof.
      intros Hhb Hfre Hprop.
      assert (Hhb' : hb ppo fences rfe ⊆ co ∪ prop).
      { intros a b H. right. apply Hhb. exact H. }
      split.
      - eapply acyclic_incl; [exact Hhb' | exact Hprop].
      - intros x (y & Hxy & z & Hyz & Hzx).
        apply (Hprop x).
        apply t_trans with y; [apply t_step; right; apply Hfre; exact Hxy |].
        destruct Hzx as [Hzx | Hzx].
        + subst z. apply t_step. right. exact Hyz.
        + apply t_trans with z; [apply t_step; right; exact Hyz |].
          eapply tc_incl; [exact Hhb' | exact Hzx].
    Qed.

    (** For such a [prop], the model is SC PER LOCATION and PROPAGATION. *)
    Lemma amt_sc_propagation (po_loc co rf fr rfe fre ppo fences prop : relation A) :
      hb ppo fences rfe ⊆ prop ->
      fre ⊆ prop ->
      (amt po_loc co rf fr rfe fre ppo fences prop <->
       sc_per_location po_loc co rf fr /\ propagation co prop).
    Proof.
      intros Hhb Hfre. split.
      - intros (H1 & _ & _ & H4). split; assumption.
      - intros [H1 H4].
        destruct (propagation_hb_fre Hhb Hfre H4) as [H2 H3].
        repeat split; assumption.
    Qed.

  End Axioms.

  (** ** The TSO instance with implicit initial writes (§4.8, Fig. 21) *)

  Section Model.
    Context (C : Cfg).
    Abbreviation block := (block C).

    (** Write--read pairs (§4.1). *)
    Definition WR (a b : block) : Prop := is_write a /\ is_read b.

    (** From-read [fr = rf⁻¹;co], with the initial write implicit
        ([fr_iff] below), and its external part. *)
    Definition fr (X : cand C) (w : witness C) : relation block := rb X w.
    Definition fre (X : cand C) (w : witness C) : relation block := rbe X w.

    Definition ppo_tso (X : cand C) : relation block := po X \ WR.

    (** The candidates contain no fence instruction, so no pair of
        operations is separated by an [mfence]. *)
    Definition mfence (a b : block) : Prop := False.

    (** [fences = ffence ∪ lwfence] with [ffence = mfence] and
        [lwfence = ∅]. *)
    Definition fences_tso : relation block := mfence.

    Definition prop_tso (X : cand C) (w : witness C) : relation block :=
      ppo_tso X ∪ fences_tso ∪ rfe X w ∪ fr X w.

    Definition amt_tso (X : cand C) (w : witness C) : Prop :=
      amt (po_loc X) (mo w) (rf w) (fr X w) (rfe X w) (fre X w)
          (ppo_tso X) fences_tso (prop_tso X w).

    (** [fr] is [rf⁻¹;co] with the initial write of each location
        [co]-before every write of that location: a read with a source
        [u0] is related to the writes [mo]-after [u0], and a read without
        source to every write of its location. *)
    Lemma fr_iff (X : cand C) (w : witness C) (Hw : wf_witness X w) (r u : block) :
      fr X w r u <->
      (exists u0, rf w u0 r /\ mo w u0 u) \/
      (In r (ops X) /\ is_read r /\ (forall u0, ~ rf w u0 r) /\
       In u (ops X) /\ is_write u /\ b_loc r = b_loc u).
    Proof.
      split.
      - intros (Hr & Hu & Hrd & Hwu & Hloc & Hsrc).
        destruct (classic (exists u0, rf w u0 r)) as [[u0 Hu0] | Hno].
        + left. exists u0. split; [exact Hu0 | apply Hsrc; exact Hu0].
        + right. repeat split; auto.
          intros u0 Hu0. apply Hno. exists u0. exact Hu0.
      - intros [(u0 & Hrf & Hmo) | (Hr & Hrd & Hno & Hu & Hwu & Hloc)].
        + destruct (rf_dom Hw _ _ Hrf) as (_ & Hr & _ & Hrd & Hl1 & _).
          destruct (mo_dom Hw _ _ Hmo) as (_ & Hu & _ & Hwu & Hl2).
          unfold fr, rb. repeat split; auto.
          * congruence.
          * intros u1 Hu1. assert (u1 = u0) by (eapply (rf_func Hw); eauto).
            subst u1. exact Hmo.
        + unfold fr, rb. repeat split; auto.
          intros u0 Hu0. exfalso. exact (Hno u0 Hu0).
    Qed.

    (** SC PER LOCATION is (D1). *)
    Lemma sc_per_location_D1 (X : cand C) (w : witness C) :
      sc_per_location (po_loc X) (mo w) (rf w) (fr X w) <-> D1 X w.
    Proof.
      unfold sc_per_location, D1. apply acyclic_same.
      intros a b. unfold com, coh, fr, rel_union. tauto.
    Qed.

    Lemma hb_prop_tso (X : cand C) (w : witness C) :
      hb (ppo_tso X) fences_tso (rfe X w) ⊆ prop_tso X w.
    Proof. intros a b H. unfold hb, prop_tso, rel_union in *. tauto. Qed.

    Lemma fre_prop_tso (X : cand C) (w : witness C) :
      fre X w ⊆ prop_tso X w.
    Proof. intros a b [H _]. right. exact H. Qed.

    (** The TSO model is SC PER LOCATION and PROPAGATION. *)
    Lemma amt_tso_sc_propagation (X : cand C) (w : witness C) :
      amt_tso X w <->
      sc_per_location (po_loc X) (mo w) (rf w) (fr X w) /\ propagation (mo w) (prop_tso X w).
    Proof. apply amt_sc_propagation; [apply hb_prop_tso | apply fre_prop_tso]. Qed.

  End Model.

  (** ** The TSO instance with explicit initial writes *)

  Section InitWrites.
    Context (C : Cfg).
    Abbreviation block := (block C).

    (** Events: the initial write of every location, and the operations. *)
    Inductive ev : Type :=
    | Ini (x : Loc C)
    | Ev (b : block).

    Definition ev_loc (e : ev) : Loc C := match e with Ini x => x | Ev b => b_loc b end.
    Definition ev_val (e : ev) : nat := match e with Ini _ => 0 | Ev b => b_val b end.
    Definition ev_is_write (e : ev) : Prop := match e with Ini _ => True | Ev b => is_write b end.
    Definition ev_is_read (e : ev) : Prop := match e with Ini _ => False | Ev b => is_read b end.

    (** Two events on distinct threads; an initial write is on no thread. *)
    Definition ext (e1 e2 : ev) : Prop :=
      match e1, e2 with
      | Ev a, Ev b => b_tid a <> b_tid b
      | _, _ => True
      end.

    (** The events of an execution of [X]: all initial writes and the
        operations of [X]. *)
    Definition in_exec (X : cand C) (e : ev) : Prop :=
      match e with Ini _ => True | Ev b => In b (ops X) end.

    Section Exec.
      Variable X : cand C.
      Variable w : witness C.

      (** Program order relates operations of [X] only. *)
      Definition po_i (e1 e2 : ev) : Prop :=
        match e1, e2 with Ev a, Ev b => po X a b | _, _ => False end.

      Definition po_loc_i (e1 e2 : ev) : Prop := po_i e1 e2 /\ ev_loc e1 = ev_loc e2.

      (** A read without [rf]-source in [w] reads from the initial write of
          its location. *)
      Definition rf_i (e1 e2 : ev) : Prop :=
        match e1, e2 with
        | Ev u, Ev r => rf w u r
        | Ini x, Ev r => In r (ops X) /\ is_read r /\ b_loc r = x /\ (forall u, ~ rf w u r)
        | _, Ini _ => False
        end.

      (** The initial write of a location is [co]-before every write of it. *)
      Definition co_i (e1 e2 : ev) : Prop :=
        match e1, e2 with
        | Ev a, Ev b => mo w a b
        | Ini x, Ev b => In b (ops X) /\ is_write b /\ b_loc b = x
        | _, Ini _ => False
        end.

      Definition fr_i (e1 e2 : ev) : Prop := exists e0, rf_i e0 e1 /\ co_i e0 e2.
      Definition rfe_i (e1 e2 : ev) : Prop := rf_i e1 e2 /\ ext e1 e2.
      Definition fre_i (e1 e2 : ev) : Prop := fr_i e1 e2 /\ ext e1 e2.

      Definition WR_i (e1 e2 : ev) : Prop := ev_is_write e1 /\ ev_is_read e2.
      Definition ppo_i : relation ev := po_i \ WR_i.
      Definition fences_i (e1 e2 : ev) : Prop := False.
      Definition prop_i : relation ev := ppo_i ∪ fences_i ∪ rfe_i ∪ fr_i.

      Definition amt_tso_init : Prop :=
        amt po_loc_i co_i rf_i fr_i rfe_i fre_i ppo_i fences_i prop_i.

      Lemma amt_tso_init_sc_propagation :
        amt_tso_init <-> sc_per_location po_loc_i co_i rf_i fr_i /\ propagation co_i prop_i.
      Proof.
        apply amt_sc_propagation.
        - intros a b H. unfold hb, prop_i, rel_union in *. tauto.
        - intros a b [H _]. right. exact H.
      Qed.

      (** *** The explicit execution is well formed *)

      Hypothesis Hw : wf_witness X w.

      Lemma rf_i_dom e1 e2 :
        rf_i e1 e2 ->
        in_exec X e1 /\ in_exec X e2 /\ ev_is_write e1 /\ ev_is_read e2 /\
        ev_loc e1 = ev_loc e2 /\ ev_val e1 = ev_val e2.
      Proof.
        destruct e1 as [x | u], e2 as [y | r]; cbn; try tauto.
        - intros (Hr & Hrd & Hl & Hno). repeat split; auto.
          symmetry. apply (rf_init Hw r Hr Hrd Hno).
        - intros H. apply (rf_dom Hw _ _ H).
      Qed.

      Lemma rf_i_func e1 e1' e2 : rf_i e1 e2 -> rf_i e1' e2 -> e1 = e1'.
      Proof.
        destruct e2 as [y | r]; [destruct e1; cbn; tauto |].
        destruct e1 as [x | u], e1' as [x' | u']; cbn.
        - intros (_ & _ & Hl & _) (_ & _ & Hl' & _). congruence.
        - intros (_ & _ & _ & Hno) H. exfalso. exact (Hno u' H).
        - intros H (_ & _ & _ & Hno). exfalso. exact (Hno u H).
        - intros H H'. f_equal. eapply (rf_func Hw); eauto.
      Qed.

      Lemma rf_i_total r : In r (ops X) -> is_read r -> exists e, rf_i e (Ev r).
      Proof.
        intros Hr Hrd.
        destruct (classic (exists u, rf w u r)) as [[u Hu] | Hno].
        - exists (Ev u). exact Hu.
        - exists (Ini (b_loc r)). cbn. repeat split; auto.
          intros u Hu. apply Hno. exists u. exact Hu.
      Qed.

      Lemma co_i_dom e1 e2 :
        co_i e1 e2 ->
        in_exec X e1 /\ in_exec X e2 /\ ev_is_write e1 /\ ev_is_write e2 /\
        ev_loc e1 = ev_loc e2.
      Proof.
        destruct e1 as [x | a], e2 as [y | b]; cbn; try tauto.
        - intros (Hb & Hwb & Hl). auto.
        - intros H. apply (mo_dom Hw _ _ H).
      Qed.

      Lemma co_i_irrefl : irreflexive co_i.
      Proof.
        intros [x | a]; cbn; [tauto |]. apply (mo_irrefl Hw).
      Qed.

      Lemma co_i_trans e1 e2 e3 : co_i e1 e2 -> co_i e2 e3 -> co_i e1 e3.
      Proof.
        destruct e1 as [x | a], e2 as [y | b], e3 as [z | c]; cbn; try tauto.
        - intros (_ & _ & Hl) H.
          destruct (mo_dom Hw _ _ H) as (_ & Hc & _ & Hwc & Hl'). repeat split; auto. congruence.
        - apply (mo_trans Hw).
      Qed.

      Lemma co_i_total e1 e2 :
        in_exec X e1 -> in_exec X e2 -> ev_is_write e1 -> ev_is_write e2 ->
        ev_loc e1 = ev_loc e2 -> e1 <> e2 ->
        co_i e1 e2 \/ co_i e2 e1.
      Proof.
        destruct e1 as [x | a], e2 as [y | b]; cbn; intros H1 H2 Hw1 Hw2 Hl Hne.
        - exfalso. apply Hne. congruence.
        - left. auto.
        - right. auto.
        - apply (mo_total Hw H1 H2 Hw1 Hw2 Hl). congruence.
      Qed.

    End Exec.

    (** *** Lifting acyclicity across the initial writes *)

    Lemma tc_last (R : relation ev) e1 e2 : tc R e1 e2 -> exists e, R e e2.
    Proof. intros H. induction H; eauto. Qed.

    (** A relation on events with no edge into an initial write is
        acyclic iff its restriction to operations is. *)
    Lemma acyclic_lift (R : relation block) (Re : relation ev) :
      (forall e x, ~ Re e (Ini x)) ->
      (forall a b, Re (Ev a) (Ev b) <-> R a b) ->
      (acyclic Re <-> acyclic R).
    Proof.
      intros Hini HR.
      assert (Hev : forall e1 e2, tc Re e1 e2 -> exists b, e2 = Ev b).
      { intros e1 e2 H. destruct (tc_last H) as [e He].
        destruct e2 as [x | b]; [exfalso; exact (Hini _ _ He) | eauto]. }
      assert (Hdown : forall e1 e2, tc Re e1 e2 -> forall a b, e1 = Ev a -> e2 = Ev b -> tc R a b).
      { intros e1 e2 H. induction H as [e1 e2 H | e1 e2 e3 H12 IH12 H23 IH23];
          intros a b Ha Hb; subst.
        - apply t_step. apply HR. exact H.
        - destruct (Hev _ _ H12) as [c ->].
          apply t_trans with c; [apply IH12 | apply IH23]; reflexivity. }
      assert (Hup : forall a b, tc R a b -> tc Re (Ev a) (Ev b)).
      { intros a b H. induction H as [a b H | a b c _ IH1 _ IH2].
        - apply t_step. apply HR. exact H.
        - eapply t_trans; eauto. }
      split.
      - intros Hac a Ha. apply (Hac (Ev a)). apply Hup. exact Ha.
      - intros Hac e He. destruct (Hev _ _ He) as [b ->]. apply (Hac b). eapply Hdown; eauto.
    Qed.

    (** On operations, [fr_i] is [fr]. *)
    Lemma fr_i_Ev (X : cand C) (w : witness C) (Hw : wf_witness X w) (r u : block) :
      fr_i X w (Ev r) (Ev u) <-> fr X w r u.
    Proof.
      rewrite fr_iff by exact Hw. split.
      - intros ([x | u0] & Hrf & Hco); cbn in Hrf, Hco.
        + destruct Hrf as (Hr & Hrd & Hl & Hno). destruct Hco as (Hu & Hwu & Hl').
          right. repeat split; auto. congruence.
        + left. exists u0. auto.
      - intros [(u0 & Hrf & Hmo) | (Hr & Hrd & Hno & Hu & Hwu & Hl)].
        + exists (Ev u0). cbn. auto.
        + exists (Ini (b_loc r)). cbn. repeat split; auto.
    Qed.

    (** The two forms of the TSO model agree. *)
    Theorem amt_tso_init_iff (X : cand C) (w : witness C) (Hw : wf_witness X w) :
      amt_tso_init X w <-> amt_tso X w.
    Proof.
      rewrite amt_tso_init_sc_propagation, amt_tso_sc_propagation.
      unfold sc_per_location, propagation.
      assert (E1 : acyclic (po_loc_i X ∪ com (co_i X w) (rf_i X w) (fr_i X w)) <->
                   acyclic (po_loc X ∪ com (mo w) (rf w) (fr X w))).
      { apply acyclic_lift.
        - intros e x H. unfold rel_union, com, po_loc_i, fr_i in H.
          destruct H as [[Hpo _] | [[Hco | Hrf] | (e0 & _ & Hco)]].
          + destruct e; exact Hpo.
          + destruct e; exact Hco.
          + destruct e; exact Hrf.
          + destruct e0; exact Hco.
        - intros a b. unfold com, po_loc_i, po_loc, rel_union. cbn.
          rewrite fr_i_Ev by exact Hw. tauto. }
      assert (E2 : acyclic (co_i X w ∪ prop_i X w) <-> acyclic (mo w ∪ prop_tso X w)).
      { apply acyclic_lift.
        - intros e x H. unfold rel_union, prop_i, ppo_i, rel_minus, rfe_i, fr_i, fences_i in H.
          destruct H as [Hco | [[[[Hpo _] | Hf] | [Hrf _]] | (e0 & _ & Hco)]].
          + destruct e; exact Hco.
          + destruct e; exact Hpo.
          + exact Hf.
          + destruct e; exact Hrf.
          + destruct e0; exact Hco.
        - intros a b. unfold prop_i, prop_tso, ppo_i, ppo_tso, rel_union, rel_minus, rfe_i,
            fences_i, fences_tso, mfence, WR_i, WR. cbn.
          rewrite fr_i_Ev by exact Hw. unfold rfe. tauto. }
      rewrite E1, E2. reflexivity.
    Qed.

  End InitWrites.

  Arguments Ini {C} x.
  Arguments Ev {C} b.

  (** ** TSO consistency and the TSO model of [AMT] *)

  Section TSO.
    Import Cell.Instances.
    Context (Loc : Type) (dec : forall x y : Loc, {x = y} + {x <> y}).
    Abbreviation C := (TSO_cfg dec).
    Abbreviation block := (Cell.block C).
    Abbreviation I := (mode_indep (C := C)).

    Lemma write_read_excl (b : block) : is_write b -> is_read b -> False.
    Proof. destruct b; cbn; tauto. Qed.

    Lemma op_is_write_inv (b : block) : op_is_write (b_inv b) <-> is_write b.
    Proof. destruct b; cbn; tauto. Qed.

    Lemma op_is_read_inv (b : block) : op_is_read (b_inv b) <-> is_read b.
    Proof. destruct b; cbn; tauto. Qed.

    (** [I] lifted to operations: a write followed by a read of another
        location. *)
    Lemma I_blk_tso (a b : block) :
      I_blk I a b <-> (b_loc a <> b_loc b /\ is_write a /\ is_read b).
    Proof.
      unfold I_blk. rewrite TSO_indep_iff, !b_loc_inv, op_is_write_inv, op_is_read_inv.
      tauto.
    Qed.

    Section Cand.
      Variable X : cand C.
      Hypothesis HX : wf_cand X.

      Lemma ops_write_or_read (b : block) : In b (ops X) -> is_write b \/ is_read b.
      Proof.
        intros Hb. pose proof (ops_noflush HX b Hb). destruct b; cbn in *; tauto.
      Qed.

      Lemma pre0_tc_po (a b : block) : tc (pre0 X I) a b -> po X a b.
      Proof.
        intros H. induction H as [a b [Hpo _] | a b c _ IH1 _ IH2].
        - exact Hpo.
        - eapply (po_trans HX); eauto.
      Qed.

      (** The equation [[R];P_TSO⁺ ∪ (P_TSO ∩ (W × W)) = ppo_TSO]
          (Sec. sec:mem:strong-mca). *)
      Theorem ppo_pre0_tso (a b : block) :
        ppo X I (pre0 X I) a b <-> ppo_tso X a b.
      Proof.
        split.
        - intros [[Hr Htc] | [[Hpo _] [_ Hwb]]].
          + split; [apply pre0_tc_po; exact Htc |].
            intros [Hwa _]. exact (write_read_excl a Hwa Hr).
          + split; [exact Hpo |].
            intros [_ Hrb]. exact (write_read_excl b Hwb Hrb).
        - intros [Hpo HWR].
          destruct (po_dom HX _ _ Hpo) as (Ha & Hb & _).
          destruct (ops_write_or_read a Ha) as [Hwa | Hra].
          + destruct (ops_write_or_read b Hb) as [Hwb | Hrb].
            * right. split; [split; [exact Hpo |] | split; assumption].
              intros HI. apply I_blk_tso in HI. destruct HI as (_ & _ & Hrb).
              exact (write_read_excl b Hwb Hrb).
            * exfalso. apply HWR. split; assumption.
          + left. split; [exact Hra |]. apply t_step. split; [exact Hpo |].
            intros HI. apply I_blk_tso in HI. destruct HI as (_ & Hwa & _).
            exact (write_read_excl a Hwa Hra).
      Qed.

      Theorem admissible_pre0 : admissible X I (pre0 X I).
      Proof.
        split; [intros a b H; exact H |]. split.
        - intros a Ha. apply (po_irrefl HX a). apply pre0_tc_po. exact Ha.
        - intros a b [Hpo _]. destruct (po_dom HX _ _ Hpo) as (Ha & Hb & _). auto.
      Qed.

      (** For every [pre] with [P_TSO ⊆ pre ⊆ po], [ppo_pre = ppo_TSO]:
          [I_TSO] relates no pair whose first operation is a read, so
          [[R];pre⁺ = [R];po = [R];P_TSO]. *)
      Theorem ppo_pre_tso (pre : relation block) (Hlo : pre0 X I ⊆ pre) (Hhi : pre ⊆ po X)
          (a b : block) :
        ppo X I pre a b <-> ppo_tso X a b.
      Proof.
        rewrite <- ppo_pre0_tso. split.
        - intros [[Hr Htc] | H]; [| right; exact H].
          left. split; [exact Hr |]. apply t_step. split.
          + clear Hr. induction Htc as [a b H | a b c _ IH1 _ IH2];
              [exact (Hhi a b H) | eapply (po_trans HX); eauto].
          + intros HI. apply I_blk_tso in HI. destruct HI as (_ & Hwa & _).
            exact (write_read_excl a Hwa Hr).
        - intros [[Hr Htc] | H]; [| right; exact H].
          left. split; [exact Hr |]. exact (tc_incl Hlo Htc).
      Qed.

      Section Witness.
        Variable w : witness C.

        (** The relation of (D2) for [pre = pre0 X I] is the relation of
            (T2b). *)
        Lemma Dc_pre0_tso (a b : block) :
          Dc X I w (pre0 X I) a b <-> (ppo_tso X ∪ rfe X w ∪ mo w ∪ rb X w) a b.
        Proof.
          unfold Dc, rel_union. rewrite ppo_pre0_tso. tauto.
        Qed.

        (** PROPAGATION is (D2). *)
        Lemma propagation_tso_D2 :
          propagation (mo w) (prop_tso X w) <-> D2 X I w (pre0 X I).
        Proof.
          unfold propagation, D2. apply acyclic_same.
          intros a b. rewrite Dc_pre0_tso.
          unfold prop_tso, fences_tso, mfence, fr, rel_union. tauto.
        Qed.

        (** The first sentence of the TSO clause of
            Thm. thm:memory-model-relations: for [I = I_TSO] and
            [dep = ∅], consistency (D1) ∧ (D2) is consistency with the TSO
            model of [AMT]. *)
        Theorem tso_amt : consistent X I w (pre0 X I) <-> amt_tso X w.
        Proof.
          rewrite amt_tso_sc_propagation, sc_per_location_D1, propagation_tso_D2.
          reflexivity.
        Qed.

        (** Consistency for [I_TSO] is the same for every [pre] with
            [P_TSO ⊆ pre ⊆ po]: (D2) depends on [pre] through [ppo_pre],
            which is [ppo_TSO] for all of them ([ppo_pre_tso]). *)
        Theorem consistent_pre_tso (pre : relation block) (Hlo : pre0 X I ⊆ pre)
            (Hhi : pre ⊆ po X) :
          consistent X I w pre <-> consistent X I w (pre0 X I).
        Proof.
          unfold consistent, D2.
          assert (E : forall a b, Dc X I w pre a b <-> Dc X I w (pre0 X I) a b).
          { intros a b. unfold Dc, rel_union.
            rewrite (ppo_pre_tso Hlo Hhi),
                    (@ppo_pre_tso (pre0 X I) (fun _ _ H => H) (fun a b (H : pre0 X I a b) => proj1 H)).
            tauto. }
          rewrite (acyclic_same _ _ E). reflexivity.
        Qed.

        (** Hence, for every such [pre], consistency is consistency with
            the TSO model of [AMT]. *)
        Corollary tso_amt_pre (pre : relation block) (Hlo : pre0 X I ⊆ pre) (Hhi : pre ⊆ po X) :
          consistent X I w pre <-> amt_tso X w.
        Proof. rewrite (consistent_pre_tso Hlo Hhi). apply tso_amt. Qed.

        Hypothesis Hw : wf_witness X w.

        (** The same, with the initial writes as events. *)
        Theorem tso_amt_init : consistent X I w (pre0 X I) <-> amt_tso_init X w.
        Proof.
          rewrite (amt_tso_init_iff Hw). apply tso_amt.
        Qed.

        (** The TSO model of [AMT] is (T1) ∧ (T2b)
            (Cor. mem:cor:tso-graph-trace). *)
        Theorem amt_tso_T1_T2b :
          amt_tso X w <->
          (forall x, acyclic (coh_at X w x)) /\
          acyclic (ppo_tso X ∪ rfe X w ∪ mo w ∪ rb X w).
        Proof.
          rewrite <- tso_amt. unfold consistent, D2.
          rewrite (D1_per_loc Hw).
          rewrite (acyclic_same _ _ Dc_pre0_tso).
          tauto.
        Qed.

      End Witness.
    End Cand.

    (** ** FIFO traces *)

    (** A trace is FIFO when it publishes the writes of each thread in
        issue order: of two writes of one thread, the one whose write block
        comes first is published by the earlier flush block. *)
    Definition fifo (s : Cell.trace C) : Prop :=
      forall a b ia ib ja jb,
        b_tid a = b_tid b ->
        Pending.at_idx C s ia a -> Pending.at_idx C s ib b -> ia < ib ->
        Pending.removes C s ja a -> Pending.removes C s jb b -> ja < jb.

    (** The operational form: every flush block of a thread [t] at [x]
        finds the head of [pend t] (the pending writes of [t], in issue
        order) at [x], and publishes it ([flush_heads_removes]). *)
    Definition flush_heads (s : Cell.trace C) : Prop :=
      forall i t h x, nth_error s i = Some (BF t h x) ->
        exists u rest, pend t (firstn i s) = u :: rest /\ b_loc u = x.

    Lemma flush_heads_removes (s : Cell.trace C) i t h x u rest :
      nth_error s i = Some (BF t h x) -> pend t (firstn i s) = u :: rest -> b_loc u = x ->
      Pending.removes C s i u.
    Proof.
      intros Hi Hp Hl.
      assert (Hu : b_tid u = t).
      { assert (Hin : In u (pend t (firstn i s))) by (rewrite Hp; left; reflexivity).
        apply pend_In in Hin. tauto. }
      split.
      - exists h. unfold Pending.at_idx. rewrite Hu, Hl. exact Hi.
      - unfold Pending.head_at, Pending.pfx. rewrite Hu, Hp, proj_cons.
        replace (at_loc (b_loc u) u) with true by (symmetry; apply at_loc_true; reflexivity).
        reflexivity.
    Qed.

    Lemma write_not_flush (b : block) : is_write b -> ~ is_flush b.
    Proof. destruct b; cbn; tauto. Qed.

    (** On a trace in which every non-flush block occurs once, the
        operational form gives publication in issue order. *)
    Lemma flush_heads_fifo (s : Cell.trace C) :
      NoDup (hide s) -> flush_heads s -> fifo s.
    Proof.
      intros Hnd Hf a b ia ib ja jb Ht Hia Hib Hlt Hra Hrb.
      assert (Hwa : is_write a) by (eapply Pending.removes_write; exact Hra).
      assert (Hwb : is_write b) by (eapply Pending.removes_write; exact Hrb).
      destruct (lt_eq_lt_dec ja jb) as [[H | H] | H]; [exact H | exfalso | exfalso].
      - subst jb. assert (a = b) by (eapply Pending.removes_head_unique; eauto). subst b.
        assert (ia = ib).
        { apply (Pending.at_idx_unique C s Hnd ia ib a (write_not_flush a Hwa) Hia Hib). }
        lia.
      - (* [b] is published first, while [a] is pending *)
        destruct Hrb as [[h Hfb] Hhb].
        destruct (Hf _ _ _ _ Hfb) as (u & rest & Hp & Hl).
        assert (Hub : u = b).
        { eapply Pending.removes_head_unique; [| split; [exists h; exact Hfb | exact Hhb]].
          eapply flush_heads_removes; eauto. }
        subst u.
        assert (Hib_jb : ib < jb).
        { eapply (Pending.removes_after_idx C s Hnd); [split; [exists h; exact Hfb | exact Hhb] | exact Hib]. }
        assert (Hpa : Pending.pending C s jb a).
        { apply (Pending.pending_interval C s Hnd ia ja a jb Hia Hra). lia. }
        unfold Pending.pending, Pending.pfx in Hpa. rewrite Ht, Hp in Hpa.
        destruct Hpa as [Hab | Hin].
        + subst b. assert (ia = ib).
          { apply (Pending.at_idx_unique C s Hnd ia ib a (write_not_flush a Hwa) Hia Hib). }
          lia.
        + assert (Hba : before s b a).
          { apply (Pending.before_pfx C s jb). apply (Pending.before_pend C (b_tid b)).
            unfold Pending.pfx. rewrite Hp. apply before_cons_head. exact Hin. }
          apply (before_asym_u (l := s) (x := a) (y := b));
            [apply (Pending.unique_occ_nonflush C s Hnd); apply write_not_flush; exact Hwa
            | apply (Pending.unique_occ_nonflush C s Hnd); apply write_not_flush; exact Hwb
            | exists ia, ib; auto
            | exact Hba].
    Qed.

    (** Conversely, on a drained trace in which every non-flush block
        occurs once and every block is enabled, publication in issue order
        gives the operational form. *)
    Lemma fifo_flush_heads (s : Cell.trace C) :
      NoDup (hide s) -> (forall x, enabled_along x s) -> Pending.drained s ->
      fifo s -> flush_heads s.
    Proof.
      intros Hnd Hen Hdr Hf i t h x Hi.
      assert (Hne : proj x (pend t (firstn i s)) <> []).
      { apply (flush_enabled_iff x (firstn i s) t h). exact (Hen x i (BF t h x) Hi eq_refl). }
      destruct (pend t (firstn i s)) as [| u rest] eqn:Hp; [exfalso; apply Hne; reflexivity |].
      exists u, rest. split; [reflexivity |].
      destruct (Loc_eq_dec C (b_loc u) x) as [Hl | Hl]; [exact Hl | exfalso].
      destruct (Pending.flush_effective C s Hen i t x (ex_intro _ h Hi)) as (w & Hrw & Hwt & Hwx).
      assert (Hut : b_tid u = t /\ is_write u).
      { assert (Hin : In u (pend t (firstn i s))) by (rewrite Hp; left; reflexivity).
        apply pend_In in Hin. tauto. }
      destruct Hut as [Hut Hwu].
      assert (Hpu : Pending.pending C s i u).
      { unfold Pending.pending, Pending.pfx. rewrite Hut, Hp. left. reflexivity. }
      assert (Hpw : Pending.pending C s i w) by (apply Pending.removes_pending; exact Hrw).
      assert (Hww : is_write w) by (eapply Pending.removes_write; exact Hrw).
      destruct (Pending.pending_idx C s i u Hpu) as (iu & Hiu & Hatu).
      destruct (Pending.pending_idx C s i w Hpw) as (iw & Hiw & Hatw).
      (* [u] precedes [w] in [pend t], hence in [s] *)
      assert (Huw : u <> w) by (intros ->; exact (Hl Hwx)).
      assert (Hbef : before s u w).
      { apply (Pending.before_pfx C s i). apply (Pending.before_pend C t).
        unfold Pending.pfx. rewrite Hp. apply before_cons_head.
        unfold Pending.pending, Pending.pfx in Hpw. rewrite Hwt, Hp in Hpw.
        destruct Hpw as [Heq | Hin]; [exfalso; exact (Huw Heq) | exact Hin]. }
      assert (Hiuw : iu < iw).
      { destruct Hbef as (i1 & i2 & H12 & H1 & H2).
        assert (i1 = iu) by (apply (Pending.at_idx_unique C s Hnd i1 iu u (write_not_flush u Hwu)); auto).
        assert (i2 = iw) by (apply (Pending.at_idx_unique C s Hnd i2 iw w (write_not_flush w Hww)); auto).
        subst. exact H12. }
      (* the drained trace publishes [u], after [i] *)
      assert (Hnp : ~ Pending.pending C s (length s) u).
      { unfold Pending.pending. rewrite Pending.pfx_all, Hdr. intros []. }
      assert (Hlen : iu < length s) by (eapply Pending.at_idx_lt; exact Hatu).
      destruct (Pending.issued_not_pending_removed C s Hnd iu u (length s) Hatu Hwu Hlen Hnp)
        as (ju & Hju & Hru).
      assert (Hju_i : ju < i) by (apply (Hf u w iu iw ju i); auto; congruence).
      apply (Pending.pending_iff C s Hnd i u Hwu) in Hpu.
      destruct Hpu as (iu' & Hatu' & _ & Hno).
      assert (iu' = iu) by (apply (Pending.at_idx_unique C s Hnd iu' iu u (write_not_flush u Hwu)); auto).
      subst iu'. apply (Hno ju); [lia | exact Hru].
    Qed.

    (** On a trace whose threads issue their writes in increasing handle
        order, the operational form satisfies the publication contract of
        [TSO]: the published write is the head of [pend t], which is sorted
        by handle ([TSO.pend_sorted]), so no pending write of [t] has a
        smaller handle. *)
    Lemma flush_heads_contract (s : Cell.trace C) :
      TSO.wr_handle_order Loc dec s -> flush_heads s -> contract I s.
    Proof.
      intros Hho Hf s1 t h x s2 m Hs Hm m' Hm' Hlt. exfalso.
      assert (Hi : nth_error s (length s1) = Some (BF t h x)).
      { rewrite Hs. rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity. }
      destruct (Hf _ _ _ _ Hi) as (u & rest & Hp & Hl).
      assert (Hfs : firstn (length s1) s = s1).
      { rewrite Hs. rewrite firstn_app, Nat.sub_diag, firstn_all, firstn_O, app_nil_r.
        reflexivity. }
      rewrite Hfs in Hp.
      rewrite Hp, proj_cons in Hm.
      replace (at_loc x u) with true in Hm by (symmetry; apply at_loc_true; exact Hl).
      cbn in Hm. injection Hm as Hmu. subst m.
      assert (Hho1 : TSO.wr_handle_order Loc dec s1).
      { apply (TSO.wr_handle_order_prefix Loc dec s1 (BF t h x :: s2)). rewrite <- Hs. exact Hho. }
      pose proof (TSO.pend_sorted Loc dec s1 t Hho1) as Hsorted. rewrite Hp in Hsorted.
      apply StronglySorted_inv in Hsorted. destruct Hsorted as [_ Hall].
      rewrite Hp in Hm'. destruct Hm' as [Heq | Hm']; [subst m'; lia |].
      rewrite Forall_forall in Hall. specialize (Hall m' Hm'). unfold TSO.hlt in Hall. lia.
    Qed.

    (** ** The fixed-witness trace characterization (Cor. mem:cor:tso-graph-trace) *)

    Section Traces.
      Variable X : cand C.
      Hypothesis HX : wf_cand X.

      Lemma presents_NoDup (sb : Cell.trace C) : presents (hide sb) X -> NoDup (hide sb).
      Proof.
        intros Hpres.
        eapply Permutation_NoDup; [apply Permutation_sym; exact Hpres | exact (ops_nodup HX)].
      Qed.

      (** A trace whose observation presents [X] and respects
          [P_TSO = pre0 X I] issues the writes of each thread in program
          order, which is handle order by [po_handles]: the trace satisfies
          [TSO.wr_handle_order], the side condition of [V↑_TSO] in
          Prop. mem:prop:tso. *)
      Lemma tso_wr_handle_order (sb : Cell.trace C) :
        presents (hide sb) X -> respects (hide sb) (pre0 X I) -> TSO.wr_handle_order Loc dec sb.
      Proof.
        intros Hpres Hresp i j a b Hij Hi Hj Hwa Hwb Ht.
        pose proof (@presents_NoDup sb Hpres) as Hnd.
        assert (Hfa : negb (is_flushb a) = true) by (destruct a; cbn in *; tauto).
        assert (Hfb : negb (is_flushb b) = true) by (destruct b; cbn in *; tauto).
        assert (Hab : before (hide sb) a b).
        { unfold hide. apply before_filter; [exists i, j; auto | exact Hfa | exact Hfb]. }
        assert (Ha : In a (ops X)).
        { eapply Permutation_in; [exact Hpres |]. eapply before_In_l; exact Hab. }
        assert (Hb : In b (ops X)).
        { eapply Permutation_in; [exact Hpres |]. eapply before_In_r; exact Hab. }
        assert (Hne : a <> b) by (intros ->; exact (before_irrefl Hnd Hab)).
        destruct (po_total HX Ha Hb Ht Hne) as [Hpo | Hpo].
        - exact (po_handles HX a b Hpo Hwa Hwb).
        - exfalso. apply (before_irrefl Hnd (x := a)).
          eapply before_trans; [exact Hnd | exact Hab |]. apply Hresp.
          split; [exact Hpo |]. intros HI. apply I_blk_tso in HI.
          destruct HI as (_ & _ & Hra). exact (write_read_excl a Hwa Hra).
      Qed.

      (** On such a trace, a member of [V_TSO] has the operational FIFO
          form ([TSO.flush_head]). *)
      Lemma tso_flush_heads (sb : Cell.trace C) :
        V I sb -> presents (hide sb) X -> respects (hide sb) (pre0 X I) -> flush_heads sb.
      Proof.
        intros [Hc Hbuf] Hpres Hresp i t h x Hi.
        pose proof (@tso_wr_handle_order sb Hpres Hresp) as Hho.
        assert (Hsplit : sb = (firstn i sb ++ [BF t h x]) ++ skipn (S i) sb).
        { rewrite <- app_assoc. cbn. apply nth_error_split. exact Hi. }
        apply (TSO.flush_head Loc dec (firstn i sb) t h x).
        - apply (TSO.wr_handle_order_prefix Loc dec _ (skipn i sb)). rewrite firstn_skipn. exact Hho.
        - pose proof Hc as Hc'. rewrite Hsplit in Hc'. eapply contract_prefix. exact Hc'.
        - apply (flush_enabled_iff x (firstn i sb) t h).
          pose proof (proj1 (VBuf_proj_iff x sb) (Hbuf x)) as Hen.
          exact (Hen i (BF t h x) Hi eq_refl).
      Qed.

      (** On such a trace, membership in [V_TSO] is: every block is enabled
          at its location, and every flush block publishes the head of its
          thread's pending writes. *)
      Theorem tso_V_flush_heads (sb : Cell.trace C) :
        presents (hide sb) X -> respects (hide sb) (pre0 X I) ->
        (V I sb <-> (forall x, VBuf x (proj x sb)) /\ flush_heads sb).
      Proof.
        intros Hpres Hresp. split.
        - intros HV. split; [apply HV | exact (@tso_flush_heads sb HV Hpres Hresp)].
        - intros [Hbuf Hf]. split; [| exact Hbuf].
          apply flush_heads_contract; [exact (@tso_wr_handle_order sb Hpres Hresp) | exact Hf].
      Qed.

      (** The drained members of [V_TSO] whose observation presents [X]
          and respects [P_TSO] are the drained FIFO traces of the cells with
          that observation: every block is enabled at its location, and
          each thread's writes are published in issue order. *)
      Theorem tso_V_fifo (sb : Cell.trace C) :
        presents (hide sb) X -> respects (hide sb) (pre0 X I) -> Pending.drained sb ->
        (V I sb <-> (forall x, VBuf x (proj x sb)) /\ fifo sb).
      Proof.
        intros Hpres Hresp Hdr.
        pose proof (@presents_NoDup sb Hpres) as Hnd.
        rewrite (@tso_V_flush_heads sb Hpres Hresp). split.
        - intros [Hbuf Hf]. split; [exact Hbuf | exact (flush_heads_fifo Hnd Hf)].
        - intros [Hbuf Hf]. split; [exact Hbuf |].
          apply fifo_flush_heads; [exact Hnd | | exact Hdr | exact Hf].
          intros x. apply VBuf_proj_iff. exact (Hbuf x).
      Qed.

      (** The TSO instance of [Equivalence.witness_characterization]
          (Cor. mem:cor:mem-main with [I = I_TSO] and [dep = ∅]): a
          well-formed witness [w] satisfies the TSO model of [AMT] iff some
          drained trace [sb ∈ V_TSO[Locs]] has [hide sb] presenting [X] and
          respecting [P_TSO = pre0 X I], and realizes [w]. *)
      Corollary tso_amt_witness (w : witness C) (Hw : wf_witness X w) :
        amt_tso X w <->
        exists sb, V I sb /\ Pending.drained sb /\ presents (hide sb) X /\
                   respects (hide sb) (pre0 X I) /\ Pending.realizes sb w.
      Proof.
        rewrite <- (tso_amt HX w).
        exact (Equivalence.witness_characterization_TSO Loc dec X HX (pre0 X I)
                 (admissible_pre0 HX) w Hw).
      Qed.

      (** The same for an arbitrary pair of relations [w]: a drained trace
          [sb ∈ V_TSO[Locs]] whose observation presents [X] and respects
          [P_TSO], and which realizes [w], makes [w] well-formed. *)
      Corollary tso_amt_witness_wf (w : witness C) :
        (wf_witness X w /\ amt_tso X w) <->
        exists sb, V I sb /\ Pending.drained sb /\ presents (hide sb) X /\
                   respects (hide sb) (pre0 X I) /\ Pending.realizes sb w.
      Proof.
        rewrite <- (Equivalence.witness_characterization_wf C I (@Equivalence.mode_indep_cross C)
                      X HX (pre0 X I) (admissible_pre0 HX) w).
        split; intros [Hw H]; split; try exact Hw; apply (tso_amt HX w); exact H.
      Qed.

      (** The realizing trace can be chosen to respect all of [po]: a
          well-formed witness [w] satisfies the TSO model of [AMT] iff some
          drained trace [sb ∈ V_TSO[Locs]] has [hide sb] presenting [X] and
          respecting [po], and realizes [w].  This is
          [Equivalence.witness_characterization_TSO] for [pre = po]
          ([Equivalence.admissible_sub_po]) with [tso_amt_pre]. *)
      Corollary tso_amt_witness_po (w : witness C) (Hw : wf_witness X w) :
        amt_tso X w <->
        exists sb, V I sb /\ Pending.drained sb /\ presents (hide sb) X /\
                   respects (hide sb) (po X) /\ Pending.realizes sb w.
      Proof.
        rewrite <- (@tso_amt_pre X HX w (po X) (fun a b (H : pre0 X I a b) => proj1 H) (fun _ _ H => H)).
        apply (Equivalence.witness_characterization_TSO Loc dec X HX (po X)); [| exact Hw].
        apply (Equivalence.admissible_sub_po I X HX); [intros a b H; exact (proj1 H) | intros a b H; exact H].
      Qed.

      (** Cor. mem:cor:tso-graph-trace: a well-formed witness [w] satisfies
          (T1) and (T2b) iff some drained FIFO trace [sb] of the cells has
          [hide sb] presenting [X] and respecting [P_TSO], uses the sources
          [rf w] for its reads, and publishes the writes of each location in
          the order [mo w]. *)
      Theorem tso_graph_trace (w : witness C) (Hw : wf_witness X w) :
        ((forall x, acyclic (coh_at X w x)) /\
         acyclic (ppo_tso X ∪ rfe X w ∪ mo w ∪ rb X w)) <->
        exists sb, (forall x, VBuf x (proj x sb)) /\ fifo sb /\ Pending.drained sb /\
                   presents (hide sb) X /\ respects (hide sb) (pre0 X I) /\
                   Pending.realizes sb w.
      Proof.
        rewrite <- (amt_tso_T1_T2b HX Hw), (tso_amt_witness Hw). split.
        - intros (sb & HV & Hdr & Hpres & Hresp & Hreal). exists sb.
          apply (@tso_V_fifo sb Hpres Hresp Hdr) in HV. tauto.
        - intros (sb & Hbuf & Hf & Hdr & Hpres & Hresp & Hreal). exists sb.
          split; [apply (@tso_V_fifo sb Hpres Hresp Hdr); tauto | tauto].
      Qed.

      (** The same with the operational form of FIFO publication. *)
      Corollary tso_graph_trace_heads (w : witness C) (Hw : wf_witness X w) :
        ((forall x, acyclic (coh_at X w x)) /\
         acyclic (ppo_tso X ∪ rfe X w ∪ mo w ∪ rb X w)) <->
        exists sb, (forall x, VBuf x (proj x sb)) /\ flush_heads sb /\ Pending.drained sb /\
                   presents (hide sb) X /\ respects (hide sb) (pre0 X I) /\
                   Pending.realizes sb w.
      Proof.
        rewrite <- (amt_tso_T1_T2b HX Hw), (tso_amt_witness Hw). split.
        - intros (sb & HV & Hdr & Hpres & Hresp & Hreal). exists sb.
          apply (@tso_V_flush_heads sb Hpres Hresp) in HV. tauto.
        - intros (sb & Hbuf & Hf & Hdr & Hpres & Hresp & Hreal). exists sb.
          split; [apply (@tso_V_flush_heads sb Hpres Hresp); tauto | tauto].
      Qed.

    End Traces.
  End TSO.

  (** ** Store forwarding ([Equivalence.Examples.SBF])

      The store-buffering witness with store forwarding of
      [Equivalence.Examples.SBF] (each thread reads its own write, then the
      initial value of the other location) satisfies the TSO model of
      [AMT], with implicit and with explicit initial writes, it is
      consistent for every [pre] with [P_TSO ⊆ pre ⊆ po], and the
      erasure of the trace that realizes it is a trace of the x86-TSO
      machine of [memory/TSO.v]. *)

  Section SBF.
    Import Equivalence.Examples.

    Theorem sbf_amt_tso : amt_tso SBF.X SBF.w.
    Proof. apply (proj1 (tso_amt SBF.wf SBF.w)). exact SBF.consistent_w. Qed.

    Theorem sbf_amt_tso_init : amt_tso_init SBF.X SBF.w.
    Proof. apply (proj1 (tso_amt_init SBF.wf SBF.wf_w)). exact SBF.consistent_w. Qed.

    (** The witness is consistent for every [pre] with
        [P_TSO ⊆ pre ⊆ po], whatever part of [po] the client enforces. *)
    Theorem sbf_consistent_pre (pre : relation (Cell.block SBF.C)) :
      pre0 SBF.X SBF.Imode ⊆ pre -> pre ⊆ po SBF.X -> consistent SBF.X SBF.Imode SBF.w pre.
    Proof.
      intros Hlo Hhi. apply (proj2 (consistent_pre_tso SBF.wf SBF.w Hlo Hhi)).
      exact SBF.consistent_w.
    Qed.

    (** Each thread of the realizing trace issues one write, so the trace
        issues the writes of each thread in increasing handle order: it is
        in [V↑_TSO]. *)
    Theorem sbf_machine : TSO.Tr Loc2 Loc2_dec (TSO.erase Loc2 Loc2_dec SBF.sb).
    Proof.
      apply TSO.tso_traces. exists SBF.sb. split; [split; [exact SBF.sb_V |] | reflexivity].
      assert (Hw : forall k c, nth_error SBF.sb k = Some c -> is_write c ->
                     (k = 0 /\ c = SBF.wx) \/ (k = 2 /\ c = SBF.wy)).
      { intros k c Hk Hc.
        do 8 (destruct k as [| k]; cbn in Hk;
              [injection Hk as <-; cbn in Hc; first [contradiction | auto] |]).
        destruct k; discriminate Hk. }
      intros i j a b Hij Hi Hj Ha Hb Ht.
      destruct (Hw i a Hi Ha) as [[-> ->] | [-> ->]]; destruct (Hw j b Hj Hb) as [[-> ->] | [-> ->]];
        cbn in Ht |- *; first [lia | discriminate Ht].
    Qed.
  End SBF.

End TSOAMT.
