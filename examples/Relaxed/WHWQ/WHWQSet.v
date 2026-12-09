(** * WHWQSet: the weak Herlihy-Wing queue against [VFQ], the FIFO queue with abandonable pending dequeues, by a possibility-set simulation

    The weak Herlihy-Wing queue [WHWQProg.Mwhw] is verified against
    [VFQ := POQueueRLin.VFQ positive = EIA (δQ positive) (fun o => o = deq)]
    ([vfq_def]): the sequential FIFO queue [WHWQSpec.δQ] with blocking
    dequeues, presented effect at invocation, in which a pending dequeue
    may be abandoned.  The verification uses the possibility-set global
    simulation [RelaxedGSimSet.GSimSetRel]; the copy-cat inclusion, the
    realizer inclusion and the relaxed linearizability of the module are
    consequences of the set simulation [whw_gsimset]
    ([RelaxedGSimSet.gsimset_complin], [RelaxedGSimSet.gsimset_rlinp],
    [RelaxedGSimSetRefine.gsimset_rel_lin_traces] with
    [RelaxedGSimSetRefine.eia_hvf]).  This file is the canonical place of
    the end-to-end results on [Mwhw] against [VFQ].

    ** The target [VFQ]

    As in [RelaxedHoareSpec.EI], a call takes its effect at its abstract
    invocation, which records the result until the abstract response.  An
    abstract invocation of [deq] may also leave the queue unchanged and
    record nothing ([RelaxedGSimSetRefine.abandon_step]); the dequeue then
    never responds ([RelaxedGSimSetRefine.eia_abandon_no_res]), and its
    entry blocks no younger call of its thread
    ([RelaxedGSimSetRefine.lini_entry_allows]).  The abandonment step
    matches the dead step [POQueueRD.poqrd_dead] of the partial-order
    presentation ([POQueueRLin.back_deq_dead]).
    - Complete traces: a complete, well-formed path of [VFQ] from the
      empty queue takes no abandonment step and is a path of [EI δQ]
      ([RelaxedGSimSetRefine.eia_complete_iff]), and [VFQ] is a sound
      presentation of [νQ] on complete, well-formed paths
      ([RelaxedGSimSetRefine.eia_sound_pres]).
    - Prefixes: the realizer traces of [VFQ] from the empty queue contain
      those of [EI δQ] ([RelaxedGSimSetRefine.ptraces_ei_eia]) and the
      trace [deq inv (1,0); enq v inv (1,1); enq v res (1,1)]
      ([POQueueRLin.ne_vfq_ptraces]), which is not a realizer trace of
      [EI δQ] ([POQueueRLin.ne_ei_no_ptraces]).
    So [whw_complin_fifo], [whw_ptraces_fifo] and [whw_rlinp_fifo] are
    inclusions into the FIFO queue with abandonable pending dequeues, for
    every execution, complete or not; [whw_rel_lin_fifo] is relaxed
    linearizability to [νQ] for complete traces.

    ** Part 1: the weak Herlihy-Wing queue

    The module [Mwhw] with the choices D2′ and D3′ of [WHWQSpec] and
    positive values.
    - [whw_gsimset]: [exists S, GSimSetRel (EIhl δRC) VFQ Mwhw S], with [S]
      relating the initial configuration from the zero memory to the
      singleton of the empty queue [PossOk ([], []) []].  The relation is
      [POQueueRLin.SW]: [WHWQDeq.whw_rlhl2] read over the key-aware
      presentation [POQueueRDK] ([POQueueRLin.whw_rsim_k]), composed with
      the speculative linearization [POQueueRLin.Rlin] of [POQueueRDK]
      into sets of [VFQ] possibilities
      ([RelaxedGSimSetRefine.gsim_refine_gsimset]).  [POQueueRDK] is
      [POQueueRD] with the atomic state storing the whole call key of the
      dequeue in progress, so the response of that dequeue is the one
      step its atomic state enables.
    - [whw_gsimset_over_rsim]: the same set simulation sits over the
      global simulation [RSim Iq Rq Gq] of [WHWQTop.whw_rsim].  For every
      pair [(c, D)] it relates there is a key-aware possibility
      [PossOk ck pool] with [Rlin (PossOk ck pool) D], and [RSim Iq Rq Gq]
      relates [c] to its erasure [PossOk (kerase ck) pool]
      ([whw_rsim_erase], by [RelaxedGSimSetRefine.rsim_erase]).  The
      initial key-aware possibility erases to the initial possibility
      [PossOk poqr_init []] of [WHWQTop.whw_rsim] ([whw_rsim_init_erase]).
    - [whw_rlinp_fifo]: every overlay trace of [Mwhw] over [EIhl δRC] from
      [((mem0, []), [])], complete or not, is a realizer trace of [VFQ]
      from the empty queue ([RelaxedGSimSet.RLinP]).
    - [whw_ptraces_fifo]: every overlay trace of [Mwhw] over [EI δRC] from
      [(mem0, [])], complete or not, is a realizer trace of [VFQ] from the
      empty queue ([RelaxedGSimSet.PTraces]).
    - [whw_gsimset_ei]: a set simulation over [EI δRC]: the trace relation
      [RelaxedGSimSet.SC (EI δRC) VFQ Mwhw (mem0, []) ([], [])] of the
      completeness proof [RelaxedGSimSet.rlinp_gsimset] (a configuration
      reached by an execution with overlay trace [s] is related to the set
      [PReach VFQ ([], []) s]) is a [GSimSetRel (EI δRC) VFQ Mwhw], and it
      relates the initial configuration to the singleton of the empty
      queue.
    - [whw_complin_fifo]: [RCompLin Mwhw (EI δRC) (mem0, []) VFQ ([], [])].
      Every overlay trace of every execution of [Mwhw] over [EI δRC] from
      the zero memory, complete or not, is a trace of the copy-cat over
      [VFQ] from the empty queue.
    - [whw_rel_lin_fifo]: every complete overlay trace of [Mwhw] over
      [EI δRC] from the zero memory is relaxed-linearizable to [νQ] under
      [I(enq, deq)] ([semi_independent FP]).  Its statement is the
      statement of [WHWQTop.whw_rel_lin]; the proof goes through the set
      simulation and [RelaxedGSimSetRefine.eia_hvf].

    ** Part 2: no single-possibility simulation of [Mwhw]

    [WHWQExec.whw_scan_race] gives a configuration [c0] of [Mwhw] over
    [EI δRC] reached along [Pre_r] ([enq(1)] by thread 1 and [enq(2)] by
    thread 2 overlap, [enq(2)] returns) with two continuations: along
    [Fut_r1] a dequeue of thread 3 returns 2, along [Fut_r2] it returns 1.
    - [vfq_no_common_prefix]: no [VFQ] possibility reached from the empty
      queue along [Pre_r] continues along both [Fut_r1] and [Fut_r2]: its
      queue has a head [x] ([pre_r_ne]), and the dequeue of thread 3
      returns [x] along [Fut_r1] and along [Fut_r2] ([HeadJ]).
    - [whw_no_gsim_vfq]: no single-possibility global simulation
      [GSimRel (EI δRC) VFQ Mwhw S] relates the initial configuration to
      [PossOk ([], []) []].
    - [whw_no_gsim_ei]: no single-possibility global simulation
      [GSimRel (EI δRC) (EI (δQ positive)) Mwhw S] relates the initial
      configuration to [PossOk ([], []) []]
      ([RelaxedGSimSetRefine.pweaks_ei_eia] maps its runs to [VFQ]).

    ** Part 3: two overlapping enqueues give two queue orders

    For every value type [A] and values [a], [b]:
    - [rlin_two_orders]: two overlapping enqueues [enq a] (thread 1) and
      [enq b] (thread 2) that both return reach the key-aware possibility
      [POQueueRLin.ns_P4 a b] from [poqk_init] ([PReach]).  [Rlin] relates
      it to a set, and every set that [Rlin] relates to it contains the
      [VFQ] possibilities with the empty pool and the queues [[a; b]] and
      [[b; a]].  For [a <> b] the two differ ([rlin_two_orders_distinct]).
      Part 3 is a statement about the presentation [POQueueRDK] and the
      relation [Rlin]; Part 2 is the statement about [Mwhw].

    ** K / S

    - K ([Print Assumptions]): [vfq_def], [kerase_klift],
      [whw_rsim_erase], [whw_rsim_init_erase], [pre_r_ne],
      [vfq_no_common_prefix], [whw_no_gsim_vfq], [whw_no_gsim_ei], the
      lemmas of the invariants [EnqOnly] and [HeadJ], [ecompat_no_edges],
      [s4_live], [s4_lin] and [rlin_two_orders_distinct] are closed;
      [whw_gsimset], [whw_gsimset_over_rsim], [whw_rlinp_fifo],
      [whw_ptraces_fifo], [whw_gsimset_ei], [whw_complin_fifo] and
      [rlin_two_orders] use [Classical_Prop.classic]; [whw_rel_lin_fifo]
      uses [Classical_Prop.classic] and [Eqdep.Eq_rect_eq.eq_rect_eq].
    - S: [whw_gsimset], [whw_gsimset_over_rsim] and [whw_rlinp_fifo] are
      over [EIhl δRC] from [((mem0, []), [])]; [whw_ptraces_fifo],
      [whw_gsimset_ei], [whw_complin_fifo], [whw_rel_lin_fifo],
      [whw_no_gsim_vfq] and [whw_no_gsim_ei] are over [EI δRC] from
      [(mem0, [])] ([RelaxedHoareCompLinSpec.hlift_ei],
      [RelaxedHoareCompLinSpec.complin_hlift_under]).  Every target state
      is the empty queue [([], [])]. *)

Require Import Stdlib.Lists.List.
Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.PArith.PArith.
Require Import Stdlib.Relations.Relation_Operators.
Require Import Stdlib.Relations.Operators_Properties.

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
Require Import models.view.ViewLHL.
Require Import models.simlin.RelaxedGSim.
Require Import models.simlin.RelaxedHoareSpec.
Require Import models.simlin.RelaxedHoareCompLin.
Require Import models.simlin.RelaxedHoareBase.
Require Import models.simlin.RelaxedHoareGSim.
Require Import models.simlin.RelaxedHoareCompLinSpec.
Require Import models.simlin.RelaxedGSimSet.
Require Import models.simlin.RelaxedGSimSetRefine.
Require Import examples.Relaxed.WHWQ.WHWQSpec.
Require Import examples.Relaxed.WHWQ.POQueueR.
Require Import examples.Relaxed.WHWQ.POQueueRD.
Require Import examples.Relaxed.WHWQ.POQueueRExample.
Require Import examples.Relaxed.WHWQ.WHWQProg.
Require Import examples.Relaxed.WHWQ.WHWQExec.
Require Import examples.Relaxed.WHWQ.WHWQInv.
Require Import examples.Relaxed.WHWQ.WHWQDeq.
Require Import examples.Relaxed.WHWQ.WHWQTop.
Require Import examples.Relaxed.WHWQ.POQueueRLin.

Import ListNotations.

Module WHWQSet.
  Import LinCCALBase RelaxedSig RelaxedLTSSpec RelaxedTraceLin.
  Import RelaxedPossibility RelaxedModuleSemantics RelaxedGSim RelaxedHoareCompLin.
  Import RelaxedGSimSet RelaxedGSimSetRefine.

  (** ** Part 1: the weak Herlihy-Wing queue *)

  Section WHW.
    Import RelaxedHoareBase RelaxedHoareGSim RelaxedHoareCompLinSpec WHWQSpec POQueueR WHWQProg WHWQInv.

    Local Abbreviation FP := (FQ positive).
    Local Abbreviation VE := (EIhl (E := ERC) δRC).
    Local Abbreviation VE0 := (RelaxedHoareSpec.EI δRC).
    Local Abbreviation VFD := (POQueueRD.POQueueRD positive).
    Local Abbreviation VFK := (@POQueueRLin.POQueueRDK positive).
    Local Abbreviation VFQ := (POQueueRLin.VFQ positive).

    (** [VFQ] is [EIA δQ] with abandoned dequeues. *)
    Lemma vfq_def : VFQ = EIA (δQ positive) (fun o => o = @deq positive).
    Proof. reflexivity. Qed.

    (** A section of [kerase]. *)
    Definition klift (c : POQueueControl positive) : @POQueueRLin.KControl positive :=
      match c with
      | POQReady s => POQueueRLin.KReady s
      | POQAtomic s t => POQueueRLin.KAtomic s (t, 0)
      end.

    Lemma kerase_klift c : POQueueRLin.kerase (klift c) = c.
    Proof. destruct c; reflexivity. Qed.

    (** The simulation of [POQueueRLin.whw_rsim_k] erases to the
        simulation [RSim Iq Rq Gq] of [WHWQTop.whw_rsim]. *)
    Lemma whw_rsim_erase c p :
      RSim POQueueRLin.IqK POQueueRLin.RqK POQueueRLin.GqK c p ->
      RSim Iq Rq Gq c (perase (VF := VFD) (VF' := VFK) POQueueRLin.kerase p).
    Proof.
      exact (rsim_erase (VE := VE) (VF := VFD) (VF' := VFK) POQueueRLin.kerase klift kerase_klift
               (fun ev v v' H => POQueueRLin.poqk_step_erase ev v v' H) (fun _ _ H => match H with end)
               Iq Rq Gq c p).
    Qed.

    (** The set simulation over [EIhl δRC]. *)
    Theorem whw_gsimset :
      exists S, GSimSetRel VE VFQ Mwhw S /\
        S (initial_tagged_module VE ((mem0, []), [])) (fun p => p = @PossOk FP VFQ ([], []) []).
    Proof. exists POQueueRLin.SW. exact POQueueRLin.whw_sw_gsimset. Qed.

    (** [WHWQTop.whw_rsim] relates the initial configuration to the
        erasure of the initial key-aware possibility. *)
    Lemma whw_rsim_init_erase :
      perase (VF := VFD) (VF' := VFK) POQueueRLin.kerase (@PossOk FP VFK POQueueRLin.poqk_init []) =
      @PossOk FP VFD poqr_init [] /\
      RSim Iq Rq Gq (initial_tagged_module VE ((mem0, []), [])) (@PossOk FP VFD poqr_init []).
    Proof. split; [reflexivity | exact (proj2 WHWQTop.whw_rsim)]. Qed.

    (** The set simulation sits over the global simulation
        [RSim Iq Rq Gq] of [WHWQTop.whw_rsim]: it relates a configuration
        [c] to a set [D] when [D] is the speculative linearization [Rlin]
        of a key-aware possibility [PossOk ck pool] whose erasure
        [PossOk (kerase ck) pool] is related to [c] by [RSim Iq Rq Gq]. *)
    Theorem whw_gsimset_over_rsim :
      exists S, GSimSetRel VE VFQ Mwhw S /\
        S (initial_tagged_module VE ((mem0, []), [])) (fun p => p = @PossOk FP VFQ ([], []) []) /\
        GSimRel VE VFD Mwhw (RSim Iq Rq Gq) /\
        (forall c D, S c D -> exists (ck : @POQueueRLin.KControl positive) pool,
           RSim Iq Rq Gq c (@PossOk FP VFD (POQueueRLin.kerase ck) pool) /\
           POQueueRLin.Rlin (@PossOk FP VFK ck pool) D).
    Proof.
      exists POQueueRLin.SW. split; [exact (proj1 POQueueRLin.whw_sw_gsimset) |].
      split; [exact (proj2 POQueueRLin.whw_sw_gsimset) |].
      split; [exact (proj1 WHWQTop.whw_rsim) |].
      intros c D (p1 & Hrs & HR). destruct p1 as [ck pool |]; [| destruct HR].
      exists ck, pool. split; [exact (whw_rsim_erase _ _ Hrs) | exact HR].
    Qed.

    (** Every overlay trace of [Mwhw] over [EIhl δRC], complete or not, is
        a realizer trace of [VFQ] from the empty queue. *)
    Theorem whw_rlinp_fifo : RLinP VE VFQ Mwhw ((mem0, []), []) ([], []).
    Proof.
      destruct whw_gsimset as (S & HS & H0).
      exact (gsimset_rlinp VE VFQ Mwhw S ((mem0, []), []) ([], []) _ HS H0 (fun p Hp => Hp)).
    Qed.

    (** Every overlay trace of [Mwhw] over [EI δRC] from the zero memory,
        complete or not, is a realizer trace of [VFQ] from the empty
        queue. *)
    Corollary whw_ptraces_fifo s :
      MTraces VE0 Mwhw (mem0, []) s -> PTraces VFQ ([], []) s.
    Proof.
      intros Htr. apply (hlift_ei δRC Mwhw (mem0, []) s) in Htr. exact (whw_rlinp_fifo s Htr).
    Qed.

    (** The set simulation over [EI δRC]: the trace relation [SC] of the
        completeness proof [RelaxedGSimSet.rlinp_gsimset] relates a
        configuration reached by an execution with overlay trace [s] to
        the set [PReach VFQ ([], []) s] of the [VFQ] possibilities reached
        along [s]. *)
    Theorem whw_gsimset_ei :
      GSimSetRel VE0 VFQ Mwhw (SC VE0 VFQ Mwhw (mem0, []) ([], [])) /\
      SC VE0 VFQ Mwhw (mem0, []) ([], []) (initial_tagged_module VE0 (mem0, []))
        (fun p => p = @PossOk FP VFQ ([], []) []).
    Proof.
      split; [exact (rlinp_gsimset VE0 VFQ Mwhw (mem0, []) ([], []) whw_ptraces_fifo) |].
      exact (sc_init VE0 VFQ Mwhw (mem0, []) ([], [])).
    Qed.

    (** Copy-cat trace inclusion into [VFQ], for every execution of
        [Mwhw] over [EI δRC] from the zero memory, complete or not. *)
    Theorem whw_complin_fifo : RCompLin Mwhw VE0 (mem0, []) VFQ ([], []).
    Proof.
      destruct whw_gsimset as (S & HS & H0).
      apply (proj2 (complin_hlift_under Mwhw VE0 (mem0, []) VFQ ([], []))).
      exact (gsimset_complin VE VFQ Mwhw ([], []) S ((mem0, []), []) _ HS H0 (fun p Hp => Hp)).
    Qed.

    (** Relaxed linearizability of every complete trace of [Mwhw] over
        [EI δRC] from the zero memory to [νQ] under [I(enq, deq)].  The
        statement is the one of [WHWQTop.whw_rel_lin]. *)
    Theorem whw_rel_lin_fifo s :
      MTraces VE0 Mwhw (mem0, []) s -> PrefixView.complete s ->
      rel_lin (@PrefixView.sel FP) s (semi_independent FP) (νQ positive).
    Proof.
      intros Htr Hc. apply (hlift_ei δRC Mwhw (mem0, []) s) in Htr.
      destruct whw_gsimset as (S & HS & H0).
      exact (gsimset_rel_lin_traces VE VFQ Mwhw ([], []) (νQ positive) S ((mem0, []), []) _ HS H0
               (fun p Hp => Hp) (eia_hvf (δQ positive) (fun o => o = @deq positive) []) s Htr Hc).
    Qed.
  End WHW.

  (** ** Part 2: no single-possibility simulation of [Mwhw] into [VFQ] or [EI δQ]

      [WHWQExec.whw_scan_race] gives a configuration [c0] reached along
      [Pre_r = [ie t1 0 1; ie t2 0 2; re t2 0 2]] with two continuations,
      [Fut_r1] (thread 3 dequeues 2, then [enq(1)] returns) and [Fut_r2]
      ([enq(1)] returns, then thread 3 dequeues 1).  A [VFQ] possibility
      [p0] reached along [Pre_r] has a nonempty queue with head [x]
      ([pre_r_ne], invariant [EnqOnly]: every call is an enqueue, and an
      empty queue has every entry at [ls_inv]).  From [p0], the dequeue
      [(3, 0)] returns [x] along [Fut_r1] and along [Fut_r2] ([HeadJ]:
      while the dequeue has not taken its abstract invocation, [x] is the
      head of the queue, and a recorded or returned result of the dequeue
      is [x]), so [p0] does not continue along both
      ([vfq_no_common_prefix]).  A single-possibility simulation relates
      [c0] to one possibility, which would continue along both. *)

  Section NoSingle.
    Import WHWQSpec POQueueRExample WHWQProg WHWQExec.

    Local Abbreviation FP := (FQ positive).
    Local Abbreviation VE0 := (RelaxedHoareSpec.EI δRC).
    Local Abbreviation VFQ := (POQueueRLin.VFQ positive).
    Local Abbreviation k3 := ((3%positive, 0) : CallKey FP).

    Definition is_enq_op (o : Sig.op (RelaxedSig.effect FP)) : Prop :=
      match o with enq _ => True | deq => False end.

    (** *** The common prefix: every call is an enqueue *)

    (** Every entry and every record is an enqueue with a key other than
        [k3], and an empty queue has every entry at [ls_inv]. *)
    Definition EnqOnly (p : Poss VFQ) : Prop :=
      exists q recs pool, p = @PossOk FP VFQ (q, recs) pool /\
        lin_pool_well_formed pool /\
        (forall e, In e pool -> is_enq_op (POQueueRLin.op_of (lin_state FP e)) /\ lin_key e <> k3) /\
        (forall y, In y recs -> is_enq_op (op_op y) /\ op_key y <> k3) /\
        (q = [] -> forall e, In e pool -> POQueueRLin.is_inv (lin_state FP e) = true).

    (** The queue is nonempty. *)
    Definition QNonEmpty (p : Poss VFQ) : Prop :=
      exists x q recs pool, p = @PossOk FP VFQ (x :: q, recs) pool.

    Lemma enqonly_step p p' : poss_step VFQ p p' -> EnqOnly p -> EnqOnly p' /\ (QNonEmpty p -> QNonEmpty p').
    Proof.
      intros [o Ho] (q & recs & pool & -> & Hwf & He & Hr & Hq).
      assert (Hwf' : forall c' P', p' = @PossOk FP VFQ c' P' -> lin_pool_well_formed P').
      { intros c' P' ->. exact (poss_step_ok_well_formed VFQ _ _ _ _ (ex_intro _ o Ho) Hwf). }
      inversion Ho as [t h op st st' pl pl' Hlin Hlts | t h op ret st st' pl pl' Hlin Hlts
                      | t h op st pl Hlin Herr | t h op ret st pl Hlin Herr]; subst;
        [| | destruct Herr | destruct Herr].
      - destruct (liu_split _ _ _ _ _ Hlin) as (pre & post & -> & -> & _ & _).
        destruct (He _ (proj2 (in_mid _ _ _ _) (or_introl eq_refl))) as (Hop & Hk).
        cbn in Hop. rewrite make_lin_entry_key in Hk. destruct op as [v |]; [| destruct Hop].
        destruct Hlts as [Hlts | Hlts]; cbn in Hlts; [| destruct Hlts as [Hab _]; discriminate Hab].
        destruct Hlts as (r & q' & Hd & ->). cbn in Hd. subst q'. split.
        + exists (q ++ [v]), (@Build_Op FP (t, h) (enq v) r :: recs), (pre ++ make_lin_entry (t, h) (@ls_lini FP (enq v)) :: post).
          split; [reflexivity |]. split; [exact (Hwf' _ _ eq_refl) |]. split; [| split].
          * intros e Hin. apply in_mid in Hin as [-> | Hin].
            -- cbn. rewrite make_lin_entry_key. split; [exact I | exact Hk].
            -- apply He. apply in_mid. right. exact Hin.
          * intros y [<- | Hy]; [split; [exact I | exact Hk] | exact (Hr y Hy)].
          * intros Hnil. exfalso. destruct q; discriminate Hnil.
        + intros (x & q0 & recs0 & pool0 & Heq). injection Heq as -> -> _.
          exists x, (q0 ++ [v]), (@Build_Op FP (t, h) (enq v) r :: recs0), (pre ++ make_lin_entry (t, h) (@ls_lini FP (enq v)) :: post).
          reflexivity.
      - destruct (lu_split _ _ _ _ _ Hlin) as (pre & post & -> & -> & _).
        destruct (He _ (proj2 (in_mid _ _ _ _) (or_introl eq_refl))) as (Hop & Hk).
        cbn in Hop. rewrite make_lin_entry_key in Hk.
        destruct Hlts as [Hlts | Hlts]; cbn in Hlts; [| contradiction].
        destruct Hlts as (P1 & P2 & HP & ->). cbn in HP.
        assert (Hne : q <> []).
        { intros Hnil. specialize (Hq Hnil _ (proj2 (in_mid _ _ _ _) (or_introl eq_refl))). discriminate Hq. }
        split.
        + exists q, (P1 ++ P2), (pre ++ make_lin_entry (t, h) (@ls_linr FP op ret) :: post).
          split; [reflexivity |]. split; [exact (Hwf' _ _ eq_refl) |]. split; [| split].
          * intros e Hin. apply in_mid in Hin as [-> | Hin].
            -- cbn. rewrite make_lin_entry_key. split; [exact Hop | exact Hk].
            -- apply He. apply in_mid. right. exact Hin.
          * intros y Hy. apply Hr. rewrite HP. apply in_app_or in Hy as [Hy | Hy]; apply in_or_app; [left | right; right]; exact Hy.
          * intros Hnil. contradiction.
        + intros (x & q0 & recs0 & pool0 & Heq). injection Heq as -> -> _.
          exists x, q0, (P1 ++ P2), (pre ++ make_lin_entry (t, h) (@ls_linr FP op ret) :: post). reflexivity.
    Qed.

    Lemma enqonly_steps p p' : poss_steps VFQ p p' -> EnqOnly p -> EnqOnly p' /\ (QNonEmpty p -> QNonEmpty p').
    Proof.
      induction 1 as [p p' H | p | p p1 p' _ IH1 _ IH2]; intros HJ.
      - exact (enqonly_step p p' H HJ).
      - split; [exact HJ | tauto].
      - destruct (IH1 HJ) as [HJ1 HN1]. destruct (IH2 HJ1) as [HJ2 HN2]. split; [exact HJ2 | tauto].
    Qed.

    Lemma enqonly_weak_inv t h v p p' : (t, h) <> k3 ->
      pweak VFQ (Some (Build_ThreadEvent t (@InvEv FP h (enq v)))) p p' -> EnqOnly p -> EnqOnly p'.
    Proof.
      intros Hk (pa & pb & H1 & H2 & H3) HJ. apply (enqonly_steps _ _ H3).
      destruct (enqonly_steps _ _ H1 HJ) as ((q & recs & pool & -> & Hwf & He & Hr & Hq) & _).
      cbn in H2. inversion H2 as [st pl pl' Hins]; subst. inversion Hins as [pl0 Hfresh]; subst.
      exists q, recs, (make_lin_entry (t, h) (@ls_inv FP (enq v)) :: pool). split; [reflexivity |].
      split; [exact (poss_invoke_well_formed VFQ _ _ _ _ _ _ H2 Hwf) |]. split; [| split; [exact Hr |]].
      - intros e [<- | Hin]; [cbn; rewrite make_lin_entry_key; split; [exact I | exact Hk] | exact (He e Hin)].
      - intros Hnil e [<- | Hin]; [reflexivity | exact (Hq Hnil e Hin)].
    Qed.

    Lemma enqonly_weak_ret t h v p p' :
      pweak VFQ (Some (Build_ThreadEvent t (@ResEv FP h (enq v) tt))) p p' -> EnqOnly p -> EnqOnly p' /\ QNonEmpty p'.
    Proof.
      intros (pa & pb & H1 & H2 & H3) HJ.
      destruct (enqonly_steps _ _ H1 HJ) as ((q & recs & pool & -> & Hwf & He & Hr & Hq) & _).
      cbn in H2. inversion H2 as [st pl pl' Hrem]; subst.
      destruct (lr_split _ _ _ _ Hrem) as (pre & post & -> & -> & _).
      assert (Hne : q <> []).
      { intros Hnil. specialize (Hq Hnil _ (proj2 (in_mid _ _ _ _) (or_introl eq_refl))). discriminate Hq. }
      assert (HE : EnqOnly (@PossOk FP VFQ (q, recs) (pre ++ post))).
      { exists q, recs, (pre ++ post). split; [reflexivity |].
        split; [exact (poss_return_well_formed VFQ _ _ _ _ _ _ _ H2 Hwf) |]. split; [| split; [exact Hr |]].
        + intros e Hin. apply He. apply in_mid. right. exact Hin.
        + intros Hnil. contradiction. }
      destruct (enqonly_steps _ _ H3 HE) as [HE' HN']. split; [exact HE' | apply HN'].
      destruct q as [| x q]; [contradiction |]. exists x, q, recs, (pre ++ post). reflexivity.
    Qed.

    Lemma enqonly_init : EnqOnly (@PossOk FP VFQ ([], []) []).
    Proof.
      exists [], [], []. split; [reflexivity |]. split; [constructor |].
      split; [intros e [] |]. split; [intros y [] | intros _ e []].
    Qed.

    Lemma pre_r_ne p0 : pweaks VFQ (@PossOk FP VFQ ([], []) []) Pre_r p0 -> EnqOnly p0 /\ QNonEmpty p0.
    Proof.
      intros Hw. unfold Pre_r in Hw.
      apply pweaks_cons_inv in Hw as (p1 & W1 & Hw).
      apply pweaks_cons_inv in Hw as (p2 & W2 & Hw).
      apply pweaks_cons_inv in Hw as (p3 & W3 & Hw).
      apply pweaks_nil_inv in Hw.
      pose proof (enqonly_weak_inv 1%positive 0 1%positive _ _ ltac:(discriminate) W1 enqonly_init) as H1.
      pose proof (enqonly_weak_inv 2%positive 0 2%positive _ _ ltac:(discriminate) W2 H1) as H2.
      destruct (enqonly_weak_ret 2%positive 0 2%positive _ _ W3 H2) as [H3 N3].
      destruct (enqonly_steps _ _ Hw H3) as [H4 N4]. split; [exact H4 | exact (N4 N3)].
    Qed.

    (** *** The continuations: the dequeue [k3] returns the head [x]

        Every entry other than [k3] is an enqueue; the entry of [k3] is a
        dequeue whose returned result is [x]; every record of [k3] has
        the result [x]; while the entry of [k3] is at [ls_inv], [x] is the
        head of the queue. *)

    Definition HeadJ (x : positive) (p : Poss VFQ) : Prop :=
      exists q recs pool, p = @PossOk FP VFQ (q, recs) pool /\
        lin_pool_well_formed pool /\
        (forall e, In e pool -> lin_key e <> k3 -> is_enq_op (POQueueRLin.op_of (lin_state FP e))) /\
        (forall e, In e pool -> lin_key e = k3 -> POQueueRLin.op_of (lin_state FP e) = deq /\
           forall r, POQueueRLin.ls_deq_ret (lin_state FP e) = Some r -> r = x) /\
        (forall y, In y recs -> op_key y = k3 -> POQueueRLin.op_deq_ret y = Some x) /\
        ((forall e, In e pool -> lin_key e = k3 -> lin_state FP e = @ls_inv FP deq) -> exists q', q = x :: q').

    Lemma headj_step x p p' : poss_step VFQ p p' -> HeadJ x p -> HeadJ x p'.
    Proof.
      intros [o Ho] (q & recs & pool & -> & Hwf & He & Hk3 & Hr & Hq).
      assert (Hwf' : forall c' P', p' = @PossOk FP VFQ c' P' -> lin_pool_well_formed P').
      { intros c' P' ->. exact (poss_step_ok_well_formed VFQ _ _ _ _ (ex_intro _ o Ho) Hwf). }
      inversion Ho as [t h op st st' pl pl' Hlin Hlts | t h op ret st st' pl pl' Hlin Hlts
                      | t h op st pl Hlin Herr | t h op ret st pl Hlin Herr]; subst;
        [| | destruct Herr | destruct Herr].
      - destruct (liu_split _ _ _ _ _ Hlin) as (pre & post & -> & -> & _ & _).
        assert (Hoth : forall e, In e (pre ++ post) -> lin_key e <> (t, h)).
        { intros e Hin. rewrite <- (make_lin_entry_key (t, h) (ls_inv op)).
          exact (POQueueRLin.nodup_mid_other _ _ _ _ Hwf Hin). }
        assert (Hwf1 := Hwf' _ _ eq_refl).
        destruct (POQueueRLin.ckey_dec (t, h) k3) as [Ek | Nk].
        + (* the dequeue [k3] takes its abstract invocation *)
          destruct (Hk3 _ (proj2 (in_mid _ _ _ _) (or_introl eq_refl)) ltac:(rewrite make_lin_entry_key; exact Ek))
            as (Hop & _).
          cbn in Hop. subst op.
          assert (Hhead : exists q', q = x :: q').
          { apply Hq. intros e Hin Hke. apply in_mid in Hin as [-> | Hin]; [reflexivity |].
            exfalso. apply (Hoth e Hin). rewrite Hke. symmetry. exact Ek. }
          destruct Hhead as (q' & ->).
          assert (Hrest : forall e, In e (pre ++ make_lin_entry (t, h) (@ls_lini FP deq) :: post) ->
                    lin_key e = k3 -> e = make_lin_entry (t, h) (@ls_lini FP deq)).
          { intros e Hin Hke. apply in_mid in Hin as [-> | Hin]; [reflexivity |].
            exfalso. apply (Hoth e Hin). rewrite Hke. symmetry. exact Ek. }
          destruct Hlts as [Hlts | Hlts]; cbn in Hlts.
          * destruct Hlts as (r & q'' & Hd & ->). cbn in Hd. injection Hd as <- <-.
            exists q', (@Build_Op FP (t, h) deq x :: recs), (pre ++ make_lin_entry (t, h) (@ls_lini FP deq) :: post).
            split; [reflexivity |]. split; [exact Hwf1 |]. split; [| split; [| split]].
            -- intros e Hin Hke. apply in_mid in Hin as [-> | Hin].
               ++ exfalso. apply Hke. rewrite make_lin_entry_key. exact Ek.
               ++ apply He; [apply in_mid; right; exact Hin | exact Hke].
            -- intros e Hin Hke. rewrite (Hrest e Hin Hke). cbn. split; [reflexivity | intros r Hr'; discriminate Hr'].
            -- intros y [<- | Hy] Hky; [reflexivity | exact (Hr y Hy Hky)].
            -- intros Hall. specialize (Hall _ (proj2 (in_mid _ _ _ _) (or_introl eq_refl))
                                         ltac:(rewrite make_lin_entry_key; exact Ek)). discriminate Hall.
          * destruct Hlts as [_ ->].
            exists (x :: q'), recs, (pre ++ make_lin_entry (t, h) (@ls_lini FP deq) :: post).
            split; [reflexivity |]. split; [exact Hwf1 |]. split; [| split; [| split]].
            -- intros e Hin Hke. apply in_mid in Hin as [-> | Hin].
               ++ exfalso. apply Hke. rewrite make_lin_entry_key. exact Ek.
               ++ apply He; [apply in_mid; right; exact Hin | exact Hke].
            -- intros e Hin Hke. rewrite (Hrest e Hin Hke). cbn. split; [reflexivity | intros r Hr'; discriminate Hr'].
            -- exact Hr.
            -- intros Hall. specialize (Hall _ (proj2 (in_mid _ _ _ _) (or_introl eq_refl))
                                         ltac:(rewrite make_lin_entry_key; exact Ek)). discriminate Hall.
        + (* an enqueue takes its abstract invocation *)
          assert (Hop := He _ (proj2 (in_mid _ _ _ _) (or_introl eq_refl)) ltac:(rewrite make_lin_entry_key; exact Nk)).
          cbn in Hop. destruct op as [v |]; [| destruct Hop].
          destruct Hlts as [Hlts | Hlts]; cbn in Hlts; [| destruct Hlts as [Hab _]; discriminate Hab].
          destruct Hlts as (r & q'' & Hd & ->). cbn in Hd. subst q''.
          exists (q ++ [v]), (@Build_Op FP (t, h) (enq v) r :: recs), (pre ++ make_lin_entry (t, h) (@ls_lini FP (enq v)) :: post).
          split; [reflexivity |]. split; [exact Hwf1 |]. split; [| split; [| split]].
          * intros e Hin Hke. apply in_mid in Hin as [-> | Hin]; [exact I |].
            apply He; [apply in_mid; right; exact Hin | exact Hke].
          * intros e Hin Hke. apply in_mid in Hin as [-> | Hin].
            -- exfalso. apply Nk. rewrite <- Hke. symmetry. apply make_lin_entry_key.
            -- apply Hk3; [apply in_mid; right; exact Hin | exact Hke].
          * intros y [<- | Hy] Hky; [exfalso; exact (Nk Hky) | exact (Hr y Hy Hky)].
          * intros Hall. destruct Hq as (q' & ->).
            -- intros e Hin Hke. apply in_mid in Hin as [-> | Hin].
               ++ exfalso. apply Nk. rewrite <- Hke. symmetry. apply make_lin_entry_key.
               ++ apply Hall; [apply in_mid; right; exact Hin | exact Hke].
            -- exists (q' ++ [v]). reflexivity.
      - destruct (lu_split _ _ _ _ _ Hlin) as (pre & post & -> & -> & _).
        assert (Hwf1 := Hwf' _ _ eq_refl).
        destruct Hlts as [Hlts | Hlts]; cbn in Hlts; [| contradiction].
        destruct Hlts as (P1 & P2 & HP & ->). cbn in HP.
        assert (Hsub : forall y, In y (P1 ++ P2) -> In y recs).
        { intros y Hy. rewrite HP. apply in_app_or in Hy as [Hy | Hy]; apply in_or_app; [left | right; right]; exact Hy. }
        destruct (POQueueRLin.ckey_dec (t, h) k3) as [Ek | Nk].
        + destruct (Hk3 _ (proj2 (in_mid _ _ _ _) (or_introl eq_refl)) ltac:(rewrite make_lin_entry_key; exact Ek))
            as (Hop & _).
          cbn in Hop. subst op.
          assert (Hret : ret = x).
          { assert (Hin : In (@Build_Op FP (t, h) deq ret) recs) by (rewrite HP; apply in_or_app; right; left; reflexivity).
            pose proof (Hr _ Hin Ek) as Hx. cbn in Hx. injection Hx as Hx. exact Hx. }
          subst ret.
          exists q, (P1 ++ P2), (pre ++ make_lin_entry (t, h) (@ls_linr FP deq x) :: post).
          split; [reflexivity |]. split; [exact Hwf1 |]. split; [| split; [| split]].
          * intros e Hin Hke. apply in_mid in Hin as [-> | Hin].
            -- exfalso. apply Hke. rewrite make_lin_entry_key. exact Ek.
            -- apply He; [apply in_mid; right; exact Hin | exact Hke].
          * intros e Hin Hke. apply in_mid in Hin as [-> | Hin].
            -- cbn. split; [reflexivity | intros r Hr'; injection Hr' as <-; reflexivity].
            -- apply Hk3; [apply in_mid; right; exact Hin | exact Hke].
          * intros y Hy Hky. exact (Hr y (Hsub y Hy) Hky).
          * intros Hall. specialize (Hall _ (proj2 (in_mid _ _ _ _) (or_introl eq_refl))
                                       ltac:(rewrite make_lin_entry_key; exact Ek)). discriminate Hall.
        + exists q, (P1 ++ P2), (pre ++ make_lin_entry (t, h) (@ls_linr FP op ret) :: post).
          split; [reflexivity |]. split; [exact Hwf1 |]. split; [| split; [| split]].
          * intros e Hin Hke. apply in_mid in Hin as [-> | Hin].
            -- exact (He _ (proj2 (in_mid _ _ _ _) (or_introl eq_refl)) Hke).
            -- apply He; [apply in_mid; right; exact Hin | exact Hke].
          * intros e Hin Hke. apply in_mid in Hin as [-> | Hin].
            -- exfalso. apply Nk. rewrite <- Hke. symmetry. apply make_lin_entry_key.
            -- apply Hk3; [apply in_mid; right; exact Hin | exact Hke].
          * intros y Hy Hky. exact (Hr y (Hsub y Hy) Hky).
          * intros Hall. apply Hq. intros e Hin Hke. apply in_mid in Hin as [-> | Hin].
            -- exfalso. apply Nk. rewrite <- Hke. symmetry. apply make_lin_entry_key.
            -- apply Hall; [apply in_mid; right; exact Hin | exact Hke].
    Qed.

    Lemma headj_steps x p p' : poss_steps VFQ p p' -> HeadJ x p -> HeadJ x p'.
    Proof.
      induction 1 as [p p' H | p | p p1 p' _ IH1 _ IH2]; intros HJ.
      - exact (headj_step x p p' H HJ).
      - exact HJ.
      - exact (IH2 (IH1 HJ)).
    Qed.

    Lemma headj_init p0 : EnqOnly p0 -> QNonEmpty p0 -> exists x, HeadJ x p0.
    Proof.
      intros (q & recs & pool & -> & Hwf & He & Hr & _) (x & q' & recs' & pool' & Heq).
      injection Heq as -> <- <-. exists x, (x :: q'), recs, pool. split; [reflexivity |].
      split; [exact Hwf |]. split; [| split; [| split]].
      - intros e Hin _. exact (proj1 (He e Hin)).
      - intros e Hin Hke. exfalso. exact (proj2 (He e Hin) Hke).
      - intros y Hy Hky. exfalso. exact (proj2 (Hr y Hy) Hky).
      - intros _. exists q'. reflexivity.
    Qed.

    Lemma headj_weak_idq x p p' : pweak VFQ (Some (idq 3%positive 0)) p p' -> HeadJ x p -> HeadJ x p'.
    Proof.
      intros (pa & pb & H1 & H2 & H3) HJ. apply (headj_steps x _ _ H3).
      destruct (headj_steps x _ _ H1 HJ) as (q & recs & pool & -> & Hwf & He & Hk3 & Hr & Hq).
      cbn in H2. inversion H2 as [st pl pl' Hins]; subst. inversion Hins as [pl0 Hfresh]; subst.
      assert (Hno : forall e, In e pool -> lin_key e <> k3).
      { intros e Hin Hke. apply Hfresh. unfold lin_domain. apply in_map_iff. exists e. split; [exact Hke | exact Hin]. }
      exists q, recs, (make_lin_entry k3 (@ls_inv FP deq) :: pool). split; [reflexivity |].
      split; [exact (poss_invoke_well_formed VFQ _ _ _ _ _ _ H2 Hwf) |]. split; [| split; [| split; [exact Hr |]]].
      - intros e [<- | Hin] Hke; [exfalso; apply Hke; reflexivity | exact (He e Hin Hke)].
      - intros e [<- | Hin] Hke.
        + cbn. split; [reflexivity | intros r Hr'; discriminate Hr'].
        + exfalso. exact (Hno e Hin Hke).
      - intros _. apply Hq. intros e Hin Hke. exfalso. exact (Hno e Hin Hke).
    Qed.

    Lemma headj_weak_re1 x p p' : pweak VFQ (Some (re 1%positive 0 1%positive)) p p' -> HeadJ x p -> HeadJ x p'.
    Proof.
      intros (pa & pb & H1 & H2 & H3) HJ. apply (headj_steps x _ _ H3).
      destruct (headj_steps x _ _ H1 HJ) as (q & recs & pool & -> & Hwf & He & Hk3 & Hr & Hq).
      cbn in H2. inversion H2 as [st pl pl' Hrem]; subst.
      destruct (lr_split _ _ _ _ Hrem) as (pre & post & -> & -> & _).
      exists q, recs, (pre ++ post). split; [reflexivity |].
      split; [exact (poss_return_well_formed VFQ _ _ _ _ _ _ _ H2 Hwf) |]. split; [| split; [| split; [exact Hr |]]].
      - intros e Hin Hke. apply He; [apply in_mid; right; exact Hin | exact Hke].
      - intros e Hin Hke. apply Hk3; [apply in_mid; right; exact Hin | exact Hke].
      - intros Hall. apply Hq. intros e Hin Hke. apply in_mid in Hin as [-> | Hin].
        + discriminate Hke.
        + apply Hall; [exact Hin | exact Hke].
    Qed.

    Lemma headj_weak_rdq x r p p' : pweak VFQ (Some (rdq 3%positive 0 r)) p p' -> HeadJ x p -> r = x.
    Proof.
      intros (pa & pb & H1 & H2 & _) HJ.
      destruct (headj_steps x _ _ H1 HJ) as (q & recs & pool & -> & Hwf & He & Hk3 & Hr & Hq).
      cbn in H2. inversion H2 as [st pl pl' Hrem]; subst.
      apply lin_remove_source in Hrem. unfold lin_lookup in Hrem.
      destruct (Hk3 _ Hrem ltac:(rewrite make_lin_entry_key; reflexivity)) as (_ & Hx).
      apply Hx. reflexivity.
    Qed.

    (** No [VFQ] possibility reached along [Pre_r] continues along both
        [Fut_r1] and [Fut_r2]. *)
    Lemma vfq_no_common_prefix p0 p1 p2 :
      pweaks VFQ (@PossOk FP VFQ ([], []) []) Pre_r p0 -> pweaks VFQ p0 Fut_r1 p1 -> pweaks VFQ p0 Fut_r2 p2 -> False.
    Proof.
      intros H0 H1 H2.
      destruct (pre_r_ne p0 H0) as [HE HN]. destruct (headj_init p0 HE HN) as (x & HJ).
      unfold Fut_r1 in H1. unfold Fut_r2 in H2.
      apply pweaks_cons_inv in H1 as (pa & Wa & H1). apply pweaks_cons_inv in H1 as (pb & Wb & _).
      pose proof (headj_weak_rdq x 2%positive _ _ Wb (headj_weak_idq x _ _ Wa HJ)) as E2.
      apply pweaks_cons_inv in H2 as (pc & Wc & H2). apply pweaks_cons_inv in H2 as (pd & Wd & H2).
      apply pweaks_cons_inv in H2 as (pe & We & _).
      pose proof (headj_weak_rdq x 1%positive _ _ We (headj_weak_re1 x _ _ Wd (headj_weak_idq x _ _ Wc HJ))) as E1.
      rewrite <- E2 in E1. discriminate E1.
    Qed.

    (** The configuration [c0] of [WHWQExec.whw_scan_race] has the two
        continuations [Fut_r1] and [Fut_r2]: no single-possibility global
        simulation of [Mwhw] over [EI δRC] into [VFQ] relates the initial
        configuration to the empty queue. *)
    Theorem whw_no_gsim_vfq :
      ~ exists S, GSimRel VE0 VFQ Mwhw S /\
          S (initial_tagged_module VE0 (mem0, [])) (@PossOk FP VFQ ([], []) []).
    Proof.
      intros (S & HS & H0).
      destruct whw_scan_race as (evs0 & c0 & Hx0 & _ & Ho0 & (evs1 & c1 & Hx1 & _ & Ho1) & (evs2 & c2 & Hx2 & _ & Ho2)).
      pose proof (gsim_gsimset VE0 VFQ Mwhw S HS) as HSS.
      assert (Hrun : forall c c' evs p, S c p -> module_execution_tagged VE0 Mwhw c evs c' ->
                       exists p', S c' p' /\ pweaks VFQ p (overlay_events evs) p').
      { intros c c' evs p Hp Hx.
        destruct (pset_exec VE0 VFQ Mwhw _ _ _ _ HSS Hx (fun q => q = p)
                    (ex_intro _ p (conj Hp (fun q => iff_refl _)))) as (D' & (p' & Hp' & HD') & Hb).
        destruct (Hb p' (proj2 (HD' p') eq_refl)) as (q & Hq & Hw). cbn in Hq. subst q.
        exists p'. split; [exact Hp' | exact Hw]. }
      destruct (Hrun _ _ _ _ H0 Hx0) as (p0 & Hp0 & W0). rewrite Ho0 in W0.
      destruct (Hrun _ _ _ _ Hp0 Hx1) as (p1 & _ & W1). rewrite Ho1 in W1.
      destruct (Hrun _ _ _ _ Hp0 Hx2) as (p2 & _ & W2). rewrite Ho2 in W2.
      exact (vfq_no_common_prefix p0 p1 p2 W0 W1 W2).
    Qed.

    Theorem whw_no_gsim_ei :
      ~ exists S, GSimRel VE0 (RelaxedHoareSpec.EI (δQ positive)) Mwhw S /\
          S (initial_tagged_module VE0 (mem0, [])) (@PossOk FP (RelaxedHoareSpec.EI (δQ positive)) ([], []) []).
    Proof.
      intros (S & HS & H0).
      destruct whw_scan_race as (evs0 & c0 & Hx0 & _ & Ho0 & (evs1 & c1 & Hx1 & _ & Ho1) & (evs2 & c2 & Hx2 & _ & Ho2)).
      pose proof (gsim_gsimset VE0 _ Mwhw S HS) as HSS.
      assert (Hrun : forall c c' evs p, S c p -> module_execution_tagged VE0 Mwhw c evs c' ->
                       exists p', S c' p' /\ pweaks (RelaxedHoareSpec.EI (δQ positive)) p (overlay_events evs) p').
      { intros c c' evs p Hp Hx.
        destruct (pset_exec VE0 _ Mwhw _ _ _ _ HSS Hx (fun q => q = p)
                    (ex_intro _ p (conj Hp (fun q => iff_refl _)))) as (D' & (p' & Hp' & HD') & Hb).
        destruct (Hb p' (proj2 (HD' p') eq_refl)) as (q & Hq & Hw). cbn in Hq. subst q.
        exists p'. split; [exact Hp' | exact Hw]. }
      destruct (Hrun _ _ _ _ H0 Hx0) as (p0 & Hp0 & W0). rewrite Ho0 in W0.
      destruct (Hrun _ _ _ _ Hp0 Hx1) as (p1 & _ & W1). rewrite Ho1 in W1.
      destruct (Hrun _ _ _ _ Hp0 Hx2) as (p2 & _ & W2). rewrite Ho2 in W2.
      apply (pweaks_ei_eia (δQ positive) (fun o => o = @deq positive)) in W0, W1, W2.
      exact (vfq_no_common_prefix _ _ _ W0 W1 W2).
    Qed.
  End NoSingle.

  (** ** Part 3: two overlapping enqueues give two queue orders *)

  Section TwoOrders.
    Import WHWQSpec POQueueR.
    Context {A : Type} (a b : A).

    Local Abbreviation F := (FQ A).
    Local Abbreviation VF1 := (@POQueueRLin.POQueueRDK A).
    Local Abbreviation VF2 := (POQueueRLin.VFQ A).
    Local Abbreviation s4 := (POQueueRLin.ns_s4 a b).
    Local Abbreviation P4 := (POQueueRLin.ns_P4 a b).

    Lemma ecompat_no_edges (Ed : Edges) N : (forall n m, ~ Ed n m) -> POQueueRLin.ecompat Ed N.
    Proof.
      intros H. induction N as [| n N IH]; cbn; [exact I |]. split; [intros m _; exact (H n m) | exact IH].
    Qed.

    Lemma s4_live n : poq_live s4 n <-> n = 0 \/ n = 1.
    Proof.
      unfold poq_live, poq_is_vertex. cbn.
      split.
      - intros [Hv _]. unfold vertex_update in Hv.
        destruct (Nat.eq_dec 1 n) as [<- | H1]; [right; reflexivity |].
        destruct (Nat.eq_dec 0 n) as [<- | H0]; [left; reflexivity |].
        exfalso. apply Hv. reflexivity.
      - intros [-> | ->]; (split; [| intros []]).
        + rewrite vertex_update_other by discriminate. rewrite vertex_update_same. discriminate.
        + rewrite vertex_update_same. discriminate.
    Qed.

    Lemma s4_lin N q :
      NoDup N -> (forall n, In n N <-> n = 0 \/ n = 1) -> POQueueRLin.values_of s4 N q ->
      POQueueRLin.recs_fn s4 [] N = [] ->
      POQueueRLin.Lin P4 (@PossOk F VF2 (q, []) []).
    Proof.
      intros Hnd Hin Hq Hr. exists (fun _ => false), N. split; [intros m Hm; discriminate |]. split.
      - split; [exact Hnd |]. split; [apply ecompat_no_edges; exact (POQueueRLin.ns_s4_no_edges a b) |].
        intros n. rewrite Hin, s4_live. split; [intros H; split; [exact H | reflexivity] | intros [H _]; exact H].
      - exists q. split; [exact Hq |]. cbn [POQueueRLin.kpayload]. rewrite Hr. reflexivity.
    Qed.

    (** The [POQueueRDK] possibility [P4] is reached from [poqk_init] by
        two overlapping enqueues [enq a] (thread 1) and [enq b] (thread 2)
        that both return.  The relation [Rlin] of the set simulation
        relates it to a set, and every set it relates to [P4] holds the
        empty-pool [VFQ] possibilities with queues [[a; b]] and [[b; a]]. *)
    Theorem rlin_two_orders :
      PReach VF1 POQueueRLin.poqk_init
        [POQueueRLin.ns_e1 a; POQueueRLin.ns_e2 b; POQueueRLin.ns_e3 a; POQueueRLin.ns_e4 b] P4 /\
      (exists D, POQueueRLin.Rlin P4 D) /\
      (forall D, POQueueRLin.Rlin P4 D -> D (@PossOk F VF2 ([a; b], []) []) /\ D (@PossOk F VF2 ([b; a], []) [])).
    Proof.
      split; [| split].
      - split; [| do 2 eexists; reflexivity].
        apply (pweaks_cons VF1 _ _ _ _ _ (POQueueRLin.ns_w1 a)).
        apply (pweaks_cons VF1 _ _ _ _ _ (POQueueRLin.ns_w2 a b)).
        apply (pweaks_cons VF1 _ _ _ _ _ (POQueueRLin.ns_w3 a b)).
        apply (pweaks_cons VF1 _ _ _ _ _ (POQueueRLin.ns_w4 a b)).
        apply pweaks_nil. apply rt_refl.
      - assert (Hok : forall c pool, @is_ok F VF1 (PossOk c pool)) by (intros; do 2 eexists; reflexivity).
        pose proof (@POQueueRLin.poqrdk_pref A) as HR.
        destruct (pref_weak VF1 VF2 _ HR (Some (POQueueRLin.ns_e1 a)) _ _ _ POQueueRLin.poqrdk_pref_init
                    (POQueueRLin.ns_w1 a) (Hok _ _)) as (D1 & H1 & _).
        destruct (pref_weak VF1 VF2 _ HR _ _ _ _ H1 (POQueueRLin.ns_w2 a b) (Hok _ _)) as (D2 & H2 & _).
        destruct (pref_weak VF1 VF2 _ HR _ _ _ _ H2 (POQueueRLin.ns_w3 a b) (Hok _ _)) as (D3 & H3 & _).
        destruct (pref_weak VF1 VF2 _ HR _ _ _ _ H3 (POQueueRLin.ns_w4 a b) (Hok _ _)) as (D4 & H4 & _).
        exists D4. exact H4.
      - intros D [_ HD]. split; apply HD.
        + apply (s4_lin [0; 1]).
          * constructor; [intros [H | []]; discriminate | constructor; [intros [] | constructor]].
          * intros n. cbn. split; [intros [<- | [<- | []]]; auto | intros [<- | <-]; auto].
          * constructor; [reflexivity | constructor; [reflexivity | constructor]].
          * reflexivity.
        + apply (s4_lin [1; 0]).
          * constructor; [intros [H | []]; discriminate | constructor; [intros [] | constructor]].
          * intros n. cbn. split; [intros [<- | [<- | []]]; auto | intros [<- | <-]; auto].
          * constructor; [reflexivity | constructor; [reflexivity | constructor]].
          * reflexivity.
    Qed.

    (** With [a <> b], the two possibilities differ. *)
    Corollary rlin_two_orders_distinct :
      a <> b -> @PossOk F VF2 ([a; b], []) [] <> @PossOk F VF2 ([b; a], []) [].
    Proof. intros Hab H. injection H as H _. exact (Hab H). Qed.
  End TwoOrders.
End WHWQSet.
