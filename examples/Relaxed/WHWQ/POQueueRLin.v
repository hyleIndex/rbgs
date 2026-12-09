(** * POQueueRLin: the weak Herlihy-Wing queue against [VFQ], the FIFO queue with abandonable pending dequeues, by sets of possibilities

    This file builds a possibility-set simulation of the weak Herlihy-Wing
    queue [WHWQProg.Mwhw] against [VFQ positive]: the FIFO queue
    [WHWQSpec.δQ] with blocking dequeues, presented effect at invocation,
    in which a pending dequeue may be abandoned
    ([RelaxedGSimSetRefine.EIA]).  The composition is at the level of
    possibilities, with no intermediate module and no vertical
    composition:
    - [WHWQDeq.whw_rlhl2] (the RLHL proof of [Mwhw] over the
      partial-order presentation [POQueueRD]) is read over the key-aware
      presentation [POQueueRDK] (Parts 2, 4 and 5, with
      [RelaxedGSimSetRefine.rlhl2_transfer]);
    - [POQueueRDK] refines into sets of [VFQ] possibilities (Part 3);
    - [RelaxedGSimSetRefine.gsim_refine_gsimset] composes the two
      (Part 5).
    [WHWQSet] derives the end-to-end results on [Mwhw] from the set
    simulation [whw_sw_gsimset].

    ** The target [VFQ]

    [VFQ A := EIA (δQ A) (fun o => o = deq)] has the states and the steps
    of [RelaxedHoareSpec.EI (δQ A)]: the effect of a call happens at its
    abstract invocation, which records the result until the abstract
    response.  It has one more step, the abandonment of a dequeue: an
    abstract invocation of [deq] that leaves the queue unchanged and
    records nothing ([RelaxedGSimSetRefine.abandon_step]), so that the
    dequeue never responds ([RelaxedGSimSetRefine.eia_abandon_no_res]).
    The entry of an abandoned dequeue is at [ls_lini deq] and blocks no
    younger call of its thread
    ([RelaxedGSimSetRefine.lini_entry_allows]).  The abandonment step
    matches the dead step [poqrd_dead] of the partial-order presentation
    ([back_deq_dead]).
    - Complete traces: a complete, well-formed path of [VFQ] from the
      empty queue takes no abandonment step and is a path of [EI δQ]
      ([RelaxedGSimSetRefine.eia_complete_iff]); [VFQ] is a sound
      presentation of [νQ] on complete, well-formed paths
      ([RelaxedGSimSetRefine.eia_sound_pres]).
    - Prefixes: every realizer trace of [EI δQ] is a realizer trace of
      [VFQ] ([RelaxedGSimSetRefine.ptraces_ei_eia]).  The trace
      [deq inv (1,0); enq v inv (1,1); enq v res (1,1)], in which thread 1
      abandons a dequeue on the empty queue and then enqueues, is a
      realizer trace of [VFQ] from the empty queue ([ne_vfq_ptraces]) and
      not a realizer trace of [EI δQ] ([ne_ei_no_ptraces]): in [EI δQ] the
      pending dequeue blocks the younger enqueue of its thread, since
      [(deq, enq)] is not semi-independent ([qsi]).
    The inclusions into [VFQ] ([poqrdk_complin], and [whw_complin_fifo],
    [whw_ptraces_fifo] of [WHWQSet]) are inclusions into this queue with
    abandonable pending dequeues; the relaxed linearizability to [νQ]
    ([poqrdk_rel_lin], and [whw_rel_lin_fifo] of [WHWQSet]) is a property
    of complete traces.

    ** Part 1: [poqrd_no_pref]

    For every inhabited [A] and every relation [R] with
    [R (PossOk poqr_init []) D0] and [D0 ⊆ {PossOk ([], []) []}],
    [~ PRefSet (POQueueRD A) (VFQ A) R].  The atomic state [POQAtomic s t]
    of [POQueueRD] stores the thread of the dequeue in progress.  In the
    possibility LTS of [POQueueRD], the response step that follows the
    invocation of the dequeue [(t, h1)] is taken at the key [(t, h0)] of an
    older dead dequeue of the same thread.  The witness is the prefix
    [deq inv (1,0); enq v inv (1,2); enq v res (1,2); deq inv (1,1);
    deq res v (1,0)], in which the dequeue [(1,0)] returns a value that its
    own thread enqueued after invoking it.  It is a realizer trace of
    [POQueueRD] from [poqr_init] ([nb_poqrd_ptraces]), and a realizer trace
    of neither [VFQ] ([nb_vfq_no_ptraces]) nor [EI δQ]
    ([nb_ei_no_ptraces]) from the empty queue: [(deq, enq)] is not
    semi-independent ([qsi]), and the invariant [nbJ] of the matching
    [VFQ] possibilities excludes the response of [(1,0)] ([nbJ_e5]).

    ** Part 2: [POQueueRDK]

    [POQueueRDK] is [POQueueRD] with the atomic state [KAtomic s (t, h)]
    storing the whole call key, so the response of the dequeue [(t, h)] is
    the one step enabled in it.  [kerase] maps every path of [POQueueRDK]
    to a path of [POQueueRD] ([poqk_path_erase]), hence
    [poqrdk_sound : ViewLHL.sound_pres (νQ A) POQueueRDK poqk_init].

    ** Part 3: the speculative linearization [Rlin]

    [Rlin (PossOk c pool) D] holds when the invariant [KWf c pool] holds and
    [D] is the set [Lin (PossOk c pool)] of the [VFQ] possibilities
    [LinForm c pool Om N]:
    - [Om] is a set of pending vertices omitted from the [VFQ] queue; the
      entries of their enqueues are at [ls_inv];
    - [N] is a topological order ([topo]) of the other live vertices, head
      first, compatible with the edges of the partial order;
    - the [VFQ] queue is the list of the values of [N] ([values_of]);
    - the [VFQ] records are those of the pending enqueues in [N], in the
      order of [N], newest first ([recs_fn]);
    - the dequeue in progress ([KAtomic s k]) is at [ls_inv]; every other
      entry keeps its phase ([ph2]); in particular a dead dequeue stays at
      [ls_lini], an abandoned dequeue of [VFQ].
    The set holds every order compatible with the partial order.  Two
    overlapping enqueues stay unordered until a dequeue returns one of
    them: the response of a dequeue of a minimal complete vertex [n]
    selects the orders that start with [n] ([back_deq_res]).  An [enq-inv]
    linearizes the new enqueue together with the pending enqueues ordered
    after it ([back_enq_inv], [lin_all]).  The set is nonempty: the live
    vertices in increasing order of identifier, none omitted, form one of
    its elements ([lin_nonempty], [topo_exists]).

    - [poqrdk_pref : PRefSet POQueueRDK (VFQ A) Rlin];
    - [poqrdk_pref_init :
         Rlin (PossOk poqk_init []) (fun p => p = PossOk ([], []) [])];
    - [poqrdk_complin]: every module [M] with a global simulation
      [GSimRel VE POQueueRDK M S1] that relates its initial configuration to
      [PossOk poqk_init []] satisfies [RCompLin M VE σ0 (VFQ A) ([], [])];
    - [poqrdk_rel_lin]: every complete trace of such a module is relaxed
      linearizable w.r.t. [qsi] and [νQ A].

    ** Part 3b: why a set, and why abandoned dequeues

    - [poqrdk_no_singleton]: the order of two overlapping enqueues is
      fixed by the dequeue that later returns one of them, so a single
      [VFQ] possibility per [POQueueRDK] possibility does not suffice.  For
      every [A] with two distinct values [a] and [b], no [R] whose sets have
      at most one element satisfies [PRefSet POQueueRDK (VFQ A) R] together
      with [R (PossOk poqk_init []) D0] and [D0 ⊆ {PossOk ([], []) []}].
      The witness: [enq a] (thread 1) and [enq b] (thread 2) overlap and
      return; a dequeue of thread 3 may then return [a] or [b] in
      [POQueueRDK], and a [VFQ] possibility in which both enqueues have
      returned has its dequeue return the head of its queue
      ([ns_deq_head]).
    - [poqrdk_no_pref_ei]: for every [A] and [v : A], no [R] with
      [R (PossOk poqk_init []) D0] and [D0 ⊆ {PossOk ([], []) []}] satisfies
      [PRefSet POQueueRDK (EI (δQ A)) R].  The witness: thread 1 invokes a
      dequeue that [POQueueRDK] abandons, then enqueues [v] and returns.
      In [EI δQ] the dequeue stays at [ls_inv deq] over the empty queue and
      blocks the enqueue of its thread ([(deq, enq)] is not
      semi-independent), so no matching possibility lets the enqueue return
      ([EJ_stuck]).  The same trace is a realizer trace of [VFQ]
      ([ne_vfq_ptraces]) and not of [EI δQ] ([ne_ei_no_ptraces]).
    These two results are statements about the presentation [POQueueRDK];
    [WHWQSet.whw_no_gsim_vfq] and [WHWQSet.whw_no_gsim_ei] are the
    statements about the module [Mwhw].

    ** Part 4: runs of guarantee steps lift to [POQueueRDK]

    [ksteps_lift]: a run of [POQueueRD] steps from a [POQReady] state to a
    [POQReady] state that keeps every key other than [k] in its phase
    consists of steps at [k] ([RelaxedGSimSetRefine.step_at_shape],
    [RelaxedGSimSetRefine.steps_rank]), and it lifts to a run of
    [POQueueRDK].

    ** Part 5: the set simulation of the weak Herlihy-Wing queue

    Over the underlay [EIhl δRC] from [((mem0, []), [])], with the choices
    D2′ and D3′ of [WHWQSpec] and positive values:
    - [whw_glift]: [RelaxedGSimSetRefine.GLift kerase Iq Gq].  The
      guarantee [Gq k] keeps every key other than [k] in its phase, and
      [Iq] keeps the state in [POQReady] with a duplicate-free pool;
    - [whw_rlhl2_k]: [WHWQDeq.whw_rlhl2] over [POQueueRDK] from [poqk_init]
      ([RelaxedGSimSetRefine.rlhl2_transfer]); [whw_rsim_k]: its global
      simulation [RSim IqK RqK GqK];
    - [whw_sw_gsimset]: [GSimSetRel (EIhl δRC) (VFQ positive) Mwhw SW],
      and [SW] relates the initial configuration to the singleton of the
      empty queue.  [SW c D] holds when [RSim IqK RqK GqK] relates [c] to a
      [POQueueRDK] possibility [p1] with [Rlin p1 D].

    ** K / S

    - K ([Print Assumptions]): [poqrd_no_pref], [nb_poqrd_ptraces],
      [nb_vfq_no_ptraces], [nb_ei_no_ptraces], [poqrdk_sound],
      [poqrdk_pref_init], [poqrdk_no_singleton], [poqrdk_no_pref_ei],
      [ne_vfq_ptraces], [ne_ei_no_ptraces], [ksteps_lift], [whw_glift],
      [whw_rlhl2_k] and [whw_rsim_k] are closed; [poqrdk_pref],
      [poqrdk_complin] and [whw_sw_gsimset] use [Classical_Prop.classic];
      [poqrdk_rel_lin] uses [Classical_Prop.classic] and
      [Eqdep.Eq_rect_eq.eq_rect_eq].
    - S: Parts 1 to 4 are generic in the value type [A] ([poqrdk_no_singleton]
      takes two distinct values; Part 1 and [poqrdk_no_pref_ei] take one
      value [v]); [poqrdk_complin] and [poqrdk_rel_lin] are generic in the
      underlay and the module.  Part 5 is the module [Mwhw] of [WHWQProg]
      over [EIhl δRC] from the zero memory. *)

Require Import Stdlib.Lists.List.
Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.PArith.PArith.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Relations.Relation_Operators.
Require Import Stdlib.Relations.Operators_Properties.
Require Import Stdlib.FSets.FMapPositive.
Require Import Stdlib.Logic.Classical_Prop.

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
Require Import examples.Relaxed.WHWQ.WHWQProg.
Require Import examples.Relaxed.WHWQ.WHWQInv.
Require Import examples.Relaxed.WHWQ.WHWQDeq.

Import ListNotations.

Module POQueueRLin.
  Import LinCCALBase RelaxedSig RelaxedLTSSpec RelaxedTraceLin.
  Import RelaxedPossibility RelaxedModuleSemantics RelaxedGSim RelaxedHoareCompLin.
  Import RelaxedGSimSet RelaxedGSimSetRefine.
  Import WHWQSpec POQueueR POQueueRD.

  (** ** The target: the FIFO queue, effect at invocation, with abandoned dequeues *)

  Definition VFQ (A : Type) : LTS (FQ A) := EIA (δQ A) (fun o => o = @deq A).

  (** ** Pool lemmas *)

  Section PoolLemmas.
    Context {F : RelaxedSig.t}.

    Lemma lin_domain_app (l1 l2 : LinPool F) : lin_domain (l1 ++ l2) = lin_domain l1 ++ lin_domain l2.
    Proof. unfold lin_domain. apply map_app. Qed.

    Lemma in_domain_iff (k : CallKey F) (pool : LinPool F) :
      In k (lin_domain pool) <-> exists e, In e pool /\ lin_key e = k.
    Proof.
      unfold lin_domain. rewrite in_map_iff. split; intros (e & H1 & H2); exists e; tauto.
    Qed.

    (** Invocation update in [pre ++ [e0]] at the key of [e0]. *)
    Lemma liu_last t h op (pre : LinPool F) e0 pool' :
      lin_invoke_update t h op (pre ++ [e0]) pool' -> lin_key e0 = (t, h) ->
      ~ In (t, h) (lin_domain pre) ->
      e0 = make_lin_entry (t, h) (ls_inv op) /\ pool' = pre ++ [make_lin_entry (t, h) (ls_lini op)].
    Proof.
      revert pool'. induction pre as [| a pre IH]; intros pool' Hu Hk Hn; cbn in Hu.
      - inversion Hu; subst.
        + split; reflexivity.
        + exfalso. apply Hneq. exact Hk.
      - inversion Hu; subst.
        + exfalso. apply Hn. left. apply make_lin_entry_key.
        + destruct (IH pool'0 Hupdate Hk) as [-> ->].
          * intros Hin. apply Hn. right. exact Hin.
          * split; reflexivity.
    Qed.

    (** Invocation update in [pre ++ [e0]] at another key. *)
    Lemma liu_not_last t h op (pre : LinPool F) e0 pool' :
      lin_invoke_update t h op (pre ++ [e0]) pool' -> lin_key e0 <> (t, h) ->
      exists pre', pool' = pre' ++ [e0] /\ lin_domain pre' = lin_domain pre /\
                   older_entry_allows_invocation t op e0 /\ In (t, h) (lin_domain pre).
    Proof.
      revert pool'. induction pre as [| a pre IH]; intros pool' Hu Hk; cbn in Hu.
      - inversion Hu; subst.
        + exfalso. apply Hk. apply make_lin_entry_key.
        + match goal with H : lin_invoke_update _ _ _ [] _ |- _ => inversion H end.
      - inversion Hu; subst.
        + exists (make_lin_entry (t, h) (ls_lini op) :: pre). split; [reflexivity |]. split.
          * reflexivity.
          * split.
            -- unfold invocation_ready in Hready. rewrite Forall_forall in Hready. apply Hready. apply in_or_app. right. left. reflexivity.
            -- left. apply make_lin_entry_key.
        + destruct (IH pool'0 Hupdate Hk) as (pre' & -> & Hd & Ha & Hin).
          exists (a :: pre'). split; [reflexivity |]. split; [unfold lin_domain in Hd |- *; cbn; rewrite Hd; reflexivity |].
          split; [exact Ha | right; exact Hin].
    Qed.

    Lemma lu_last k b a (pre : LinPool F) e0 pool' :
      lin_update k b a (pre ++ [e0]) pool' -> lin_key e0 = k -> ~ In k (lin_domain pre) ->
      e0 = make_lin_entry k b /\ pool' = pre ++ [make_lin_entry k a].
    Proof.
      revert pool'. induction pre as [| x pre IH]; intros pool' Hu Hk Hn; cbn in Hu.
      - inversion Hu; subst.
        + split; reflexivity.
        + exfalso. apply Hneq. reflexivity.
      - inversion Hu; subst.
        + exfalso. apply Hn. left. apply make_lin_entry_key.
        + destruct (IH pool'0 Hupdate eq_refl) as [Hx ->].
          * intros Hin. apply Hn. right. exact Hin.
          * split; [exact Hx | reflexivity].
    Qed.

    Lemma lu_not_last k b a (pre : LinPool F) e0 pool' :
      lin_update k b a (pre ++ [e0]) pool' -> lin_key e0 <> k ->
      exists pre', pool' = pre' ++ [e0] /\ lin_domain pre' = lin_domain pre.
    Proof.
      revert pool'. induction pre as [| x pre IH]; intros pool' Hu Hk; cbn in Hu.
      - inversion Hu; subst.
        + exfalso. apply Hk. apply make_lin_entry_key.
        + match goal with H : lin_update _ _ _ [] _ |- _ => inversion H end.
      - inversion Hu; subst.
        + exists (make_lin_entry k a :: pre). split; [reflexivity |].
          reflexivity.
        + destruct (IH pool'0 Hupdate Hk) as (pre' & -> & Hd).
          exists (x :: pre'). split; [reflexivity | unfold lin_domain in Hd |- *; cbn; rewrite Hd; reflexivity].
    Qed.

    Lemma lr_not_last k st (pre : LinPool F) e0 pool' :
      lin_remove k st (pre ++ [e0]) pool' -> lin_key e0 <> k ->
      exists pre', pool' = pre' ++ [e0] /\ (forall e, In e pre' -> In e pre).
    Proof.
      revert pool'. induction pre as [| x pre IH]; intros pool' Hr Hk; cbn in Hr.
      - inversion Hr; subst.
        + exfalso. apply Hk. apply make_lin_entry_key.
        + match goal with H : lin_remove _ _ [] _ |- _ => inversion H end.
      - inversion Hr; subst.
        + exists pre. split; [reflexivity | intros e He; right; exact He].
        + destruct (IH pool'0 Hremove Hk) as (pre' & -> & Hs).
          exists (x :: pre'). split; [reflexivity |].
          intros e [<- | He]; [left; reflexivity | right; exact (Hs e He)].
    Qed.

    Lemma nodup_same_key (pool : LinPool F) e e' :
      NoDup (lin_domain pool) -> In e pool -> In e' pool -> lin_key e = lin_key e' -> e = e'.
    Proof.
      induction pool as [| a pool IH]; intros Hnd He He' Hk; [destruct He |].
      cbn in Hnd. inversion Hnd as [| ? ? Hna Hnd']; subst.
      destruct He as [<- | He], He' as [<- | He']; [reflexivity | | | exact (IH Hnd' He He' Hk)].
      - exfalso. apply Hna. rewrite Hk. apply in_map. exact He'.
      - exfalso. apply Hna. rewrite <- Hk. apply in_map. exact He.
    Qed.

    Lemma entry_eta (e : LinEntry F) : e = make_lin_entry (lin_key e) (lin_state F e).
    Proof. destruct e; reflexivity. Qed.

    Lemma lr_build k st (pre post : LinPool F) :
      ~ In k (lin_domain pre) -> lin_remove k st (pre ++ make_lin_entry k st :: post) (pre ++ post).
    Proof.
      induction pre as [| a pre IH]; intros Hn; cbn.
      - constructor.
      - apply lin_remove_next; [intros H; apply Hn; left; exact H |].
        apply IH. intros H; apply Hn; right; exact H.
    Qed.

    Lemma liu_map (f g : LinEntry F -> LinEntry F) t h op pre e0 e0' post :
      (forall e, lin_key (f e) = lin_key e) -> ~ In (t, h) (lin_domain pre) ->
      f e0 = make_lin_entry (t, h) (ls_inv op) -> g e0' = make_lin_entry (t, h) (ls_lini op) ->
      (forall e, In e pre -> f e = g e) -> (forall e, In e post -> f e = g e) ->
      Forall (fun e => older_entry_allows_invocation t op (f e)) post ->
      lin_invoke_update t h op (map f (pre ++ e0 :: post)) (map g (pre ++ e0' :: post)).
    Proof.
      intros Hk Hn H0 H0' Hpre Hpost Hr. induction pre as [| a pre IH]; cbn.
      - rewrite H0, H0'. rewrite (map_ext_in g f post) by (intros e He; symmetry; exact (Hpost e He)).
        constructor. unfold invocation_ready. apply Forall_map. exact Hr.
      - rewrite <- (Hpre a (or_introl eq_refl)). apply lin_invoke_update_next.
        + rewrite Hk. intros Heq. apply Hn. left. exact Heq.
        + apply IH; [intros Hin; apply Hn; right; exact Hin | intros e He; apply Hpre; right; exact He].
    Qed.

    Lemma lu_map (f g : LinEntry F -> LinEntry F) k b a pre e0 e0' post :
      (forall e, lin_key (f e) = lin_key e) -> ~ In k (lin_domain pre) ->
      f e0 = make_lin_entry k b -> g e0' = make_lin_entry k a ->
      (forall e, In e pre -> f e = g e) -> (forall e, In e post -> f e = g e) ->
      lin_update k b a (map f (pre ++ e0 :: post)) (map g (pre ++ e0' :: post)).
    Proof.
      intros Hk Hn H0 H0' Hpre Hpost. induction pre as [| x pre IH]; cbn.
      - rewrite H0, H0'. rewrite (map_ext_in g f post) by (intros e He; symmetry; exact (Hpost e He)).
        constructor.
      - rewrite <- (Hpre x (or_introl eq_refl)). apply lin_update_next.
        + rewrite Hk. intros Heq. apply Hn. left. exact Heq.
        + apply IH; [intros Hin; apply Hn; right; exact Hin | intros e He; apply Hpre; right; exact He].
    Qed.

    (** Readiness of every abstractly invoked entry w.r.t. its older suffix. *)
    Definition op_of (st : LinState F) : Sig.op (RelaxedSig.effect F) :=
      match st with ls_inv o => o | ls_lini o => o | ls_linr o _ => o end.

    Definition is_inv (st : LinState F) : bool := match st with ls_inv _ => true | _ => false end.

    Fixpoint ReadyP (pool : LinPool F) : Prop :=
      match pool with
      | [] => True
      | e :: post =>
          (is_inv (lin_state F e) = false -> invocation_ready (lin_tid F e) (op_of (lin_state F e)) post) /\
          ReadyP post
      end.

    Lemma ready_at (pre post : LinPool F) x :
      ReadyP (pre ++ x :: post) -> is_inv (lin_state F x) = false ->
      invocation_ready (lin_tid F x) (op_of (lin_state F x)) post.
    Proof.
      induction pre as [| a pre IH]; cbn; intros [H1 H2] Hx; [exact (H1 Hx) | exact (IH H2 Hx)].
    Qed.

    Lemma ready_update (pre post : LinPool F) x x' :
      ReadyP (pre ++ x :: post) ->
      (forall t op, older_entry_allows_invocation t op x -> older_entry_allows_invocation t op x') ->
      (is_inv (lin_state F x') = false -> invocation_ready (lin_tid F x') (op_of (lin_state F x')) post) ->
      ReadyP (pre ++ x' :: post).
    Proof.
      intros H Hm Hx. induction pre as [| a pre IH]; cbn in H |- *.
      - split; [exact Hx | exact (proj2 H)].
      - destruct H as [H1 H2]. split; [| exact (IH H2)].
        intros Ha. specialize (H1 Ha). unfold invocation_ready in H1 |- *.
        apply Forall_app in H1 as [Hp Hq]. inversion Hq as [| ? ? Hxx Hpost]; subst.
        apply Forall_app. split; [exact Hp |]. constructor; [exact (Hm _ _ Hxx) | exact Hpost].
    Qed.

    Lemma ready_remove (pre post : LinPool F) x :
      ReadyP (pre ++ x :: post) -> ReadyP (pre ++ post).
    Proof.
      intros H. induction pre as [| a pre IH]; cbn in H |- *.
      - exact (proj2 H).
      - destruct H as [H1 H2]. split; [| exact (IH H2)].
        intros Ha. specialize (H1 Ha). unfold invocation_ready in H1 |- *.
        apply Forall_app in H1 as [Hp Hq]. inversion Hq as [| ? ? Hxx Hpost]; subst.
        apply Forall_app. split; [exact Hp | exact Hpost].
    Qed.

    Lemma allows_lini t op k o : older_entry_allows_invocation t op (make_lin_entry (F := F) k (ls_lini o)).
    Proof. right. exact I. Qed.

    Lemma allows_linr t op k o r : older_entry_allows_invocation t op (make_lin_entry (F := F) k (ls_linr o r)).
    Proof. right. exact I. Qed.

    Lemma nodup_mid_pre (pre post : LinPool F) x :
      NoDup (lin_domain (pre ++ x :: post)) -> ~ In (lin_key x) (lin_domain pre).
    Proof.
      rewrite lin_domain_app. cbn. intros H Hin. apply NoDup_remove_2 in H. apply H. apply in_or_app. left. exact Hin.
    Qed.

    Lemma nodup_mid_other (pre post : LinPool F) x y :
      NoDup (lin_domain (pre ++ x :: post)) -> In y (pre ++ post) -> lin_key y <> lin_key x.
    Proof.
      rewrite lin_domain_app. cbn. intros H Hy Hk. apply NoDup_remove_2 in H. apply H.
      rewrite <- Hk. apply in_or_app. apply in_app_or in Hy as [Hy | Hy]; [left | right];
        unfold lin_domain; apply in_map; exact Hy.
    Qed.

    Lemma map_mid_eq {X : Type} (f g : LinEntry F -> X) (pre post : LinPool F) x y :
      f x = g y -> (forall e, In e pre -> f e = g e) -> (forall e, In e post -> f e = g e) ->
      map f (pre ++ x :: post) = map g (pre ++ y :: post).
    Proof.
      intros Hxy Hpre Hpost. rewrite !map_app. cbn. rewrite Hxy.
      rewrite (map_ext_in f g pre Hpre), (map_ext_in f g post Hpost). reflexivity.
    Qed.
  End PoolLemmas.

  (** ** Part 1: no set refinement from [POQueueRD] into [VFQ] *)

  Section NoPref.
    Context {A : Type} (v : A).

    Local Abbreviation F := (FQ A).
    Local Abbreviation VF1 := (POQueueRD A).
    Local Abbreviation VF2 := (VFQ A).

    Local Abbreviation k0 := ((1%positive, 0) : CallKey F).
    Local Abbreviation k1 := ((1%positive, 1) : CallKey F).
    Local Abbreviation k2 := ((1%positive, 2) : CallKey F).

    Definition nb_e1 : ThreadEvent F := Build_ThreadEvent 1%positive (@InvEv F 0 deq).
    Definition nb_e2 : ThreadEvent F := Build_ThreadEvent 1%positive (@InvEv F 2 (enq v)).
    Definition nb_e3 : ThreadEvent F := Build_ThreadEvent 1%positive (@ResEv F 2 (enq v) tt).
    Definition nb_e4 : ThreadEvent F := Build_ThreadEvent 1%positive (@InvEv F 1 deq).
    Definition nb_e5 : ThreadEvent F := Build_ThreadEvent 1%positive (@ResEv F 0 deq v).

    Definition nb_s0 : POQueueState := @empty_poqueue_state A.
    Definition nb_s1 : POQueueState := poq_start_enq 1%positive v nb_s0.
    Definition nb_s2 : POQueueState := poq_finish_enq 1%positive nb_s1.
    Definition nb_s3 : POQueueState := poq_mark_garbage 0 nb_s2.

    Definition nb_P0 : Poss VF1 := @PossOk F VF1 (POQReady nb_s0) [].
    Definition nb_P1 : Poss VF1 := @PossOk F VF1 (POQReady nb_s0) [make_lin_entry k0 (@ls_lini F deq)].
    Definition nb_P2 : Poss VF1 :=
      @PossOk F VF1 (POQReady nb_s2) [make_lin_entry k2 (@ls_linr F (enq v) tt); make_lin_entry k0 (@ls_lini F deq)].
    Definition nb_P3 : Poss VF1 := @PossOk F VF1 (POQReady nb_s2) [make_lin_entry k0 (@ls_lini F deq)].
    Definition nb_P4 : Poss VF1 :=
      @PossOk F VF1 (POQReady nb_s3) [make_lin_entry k1 (@ls_lini F deq); make_lin_entry k0 (@ls_linr F deq v)].
    Definition nb_P5 : Poss VF1 := @PossOk F VF1 (POQReady nb_s3) [make_lin_entry k1 (@ls_lini F deq)].

    Lemma nb_w1 : pweak VF1 (Some nb_e1) nb_P0 nb_P1.
    Proof.
      exists nb_P0, (@PossOk F VF1 (POQReady nb_s0) [make_lin_entry k0 (@ls_inv F deq)]).
      split; [apply rt_refl |]. split.
      - cbn. constructor. constructor. intros [].
      - apply rt_step. apply (ps_inv VF1 1%positive 0 deq).
        + constructor. constructor.
        + right. cbn. exists nb_s0. split; reflexivity.
    Qed.

    Lemma nb_w2 : pweak VF1 (Some nb_e2) nb_P1 nb_P2.
    Proof.
      exists nb_P1, (@PossOk F VF1 (POQReady nb_s0)
                       [make_lin_entry k2 (@ls_inv F (enq v)); make_lin_entry k0 (@ls_lini F deq)]).
      split; [apply rt_refl |]. split.
      - cbn. constructor. constructor. cbn. intros [H | []]. discriminate.
      - eapply rt_trans; apply rt_step.
        + apply (ps_inv VF1 1%positive 2 (enq v) (POQReady nb_s0) (POQReady nb_s1)).
          * constructor. constructor; [right; exact I | constructor].
          * left. cbn. exists nb_s0. split; [reflexivity |]. split; reflexivity.
        + apply (ps_ret VF1 1%positive 2 (enq v) tt (POQReady nb_s1) (POQReady nb_s2)).
          * constructor.
          * left. cbn. exists nb_s1, 0. split; [reflexivity |]. split; reflexivity.
    Qed.

    Lemma nb_w3 : pweak VF1 (Some nb_e3) nb_P2 nb_P3.
    Proof.
      exists nb_P2, nb_P3. split; [apply rt_refl |]. split; [| apply rt_refl].
      cbn. constructor. constructor.
    Qed.

    Lemma nb_s2_pending a : TMap.find a (poq_pending nb_s2) = None.
    Proof.
      cbn. destruct a; reflexivity.
    Qed.

    Lemma nb_w4 : pweak VF1 (Some nb_e4) nb_P3 nb_P4.
    Proof.
      exists nb_P3, (@PossOk F VF1 (POQReady nb_s2)
                       [make_lin_entry k1 (@ls_inv F deq); make_lin_entry k0 (@ls_lini F deq)]).
      split; [apply rt_refl |]. split.
      - cbn. constructor. constructor. cbn. intros [H | []]. discriminate.
      - eapply rt_trans; apply rt_step.
        + apply (ps_inv VF1 1%positive 1 deq (POQReady nb_s2) (POQAtomic nb_s2 1%positive)).
          * constructor. constructor; [right; exact I | constructor].
          * left. cbn. exists nb_s2. split; reflexivity.
        + apply (ps_ret VF1 1%positive 0 deq v (POQAtomic nb_s2 1%positive) (POQReady nb_s3)).
          * apply lin_update_next; [cbn; discriminate |]. constructor.
          * left. cbn. exists nb_s2, 0. split; [reflexivity |]. split; [| split; [| split; reflexivity]].
            -- split.
               ++ split; [cbn; unfold vertex_update; cbn; discriminate | cbn; intros []].
               ++ intros m [[] | [_ [Hv _]]]. destruct (Hv eq_refl).
            -- split; [cbn; unfold vertex_update; cbn; discriminate |].
               intros (a & Ha). rewrite nb_s2_pending in Ha. discriminate.
    Qed.

    Lemma nb_w5 : pweak VF1 (Some nb_e5) nb_P4 nb_P5.
    Proof.
      exists nb_P4, nb_P5. split; [apply rt_refl |]. split; [| apply rt_refl].
      cbn. constructor. apply lin_remove_next; [cbn; discriminate |]. constructor.
    Qed.

    (** The invariant of the matching [VF2] possibilities: the entry of
        [k0] is the oldest one; it is either at [@ls_inv F deq] over the empty
        queue or at [@ls_lini F deq], and no record has key [k0]. *)
    Definition nbJ (p : Poss VF2) : Prop :=
      exists (q : list A) (recs : list (Op F)) (pre : LinPool F) (X : LinState F),
        p = @PossOk F VF2 (q, recs) (pre ++ [make_lin_entry k0 X]) /\
        ~ In k0 (lin_domain pre) /\ (forall e, In e pre -> lin_tid F e = 1%positive) /\
        (forall x, In x recs -> op_key x <> k0) /\
        ((X = @ls_inv F deq /\ q = []) \/ X = @ls_lini F deq).

    Lemma tid_domain (pre pre' : LinPool F) :
      lin_domain pre' = lin_domain pre -> (forall e, In e pre -> lin_tid F e = 1%positive) ->
      forall e, In e pre' -> lin_tid F e = 1%positive.
    Proof.
      intros Hd Ht e He.
      assert (Hk : In (lin_key e) (lin_domain pre)) by (rewrite <- Hd; apply in_map; exact He).
      apply in_domain_iff in Hk as (e' & He' & Hk). rewrite <- (Ht e' He').
      apply (f_equal fst) in Hk. exact (eq_sym Hk).
    Qed.

    Lemma k0_neq_h h X : h <> 0 -> lin_key (make_lin_entry k0 X) <> ((1%positive, h) : CallKey F).
    Proof. intros Hh H. cbn in H. injection H as H. apply Hh. symmetry. exact H. Qed.

    Lemma k0_neq_t t h X : t <> 1%positive -> lin_key (make_lin_entry k0 X) <> ((t, h) : CallKey F).
    Proof. intros Ht H. cbn in H. injection H as H _. apply Ht. symmetry. exact H. Qed.

    Lemma nbJ_step p p' : poss_step VF2 p p' -> nbJ p -> nbJ p'.
    Proof.
      intros (owner & Hst) (q & recs & pre & X & -> & Hk0 & Htid & Hrec & HX).
      inversion Hst as [t h op st st' pool pool' Hlin Hlts | t h op ret st st' pool pool' Hlin Hlts
                       | t h op st pool Hlin Herr | t h op ret st pool Hlin Herr]; subst.
      - (* an abstract invocation *)
        destruct (Pos.eq_dec t 1%positive) as [-> | Ht]; [destruct (Nat.eq_dec h 0) as [-> | Hh] |].
        + destruct (liu_last _ _ _ _ _ _ Hlin eq_refl Hk0) as [He0 ->].
          apply make_lin_entry_inj in He0 as [_ ->].
          destruct HX as [[HX ->] | HX]; [| discriminate].
          injection HX as ->.
          destruct Hlts as [Hlts | Hlts]; cbn in Hlts.
          * destruct Hlts as (r & st'' & Hd & _). discriminate Hd.
          * destruct Hlts as [_ ->]. exists [], recs, pre, (@ls_lini F deq).
            split; [reflexivity |]. split; [exact Hk0 |]. split; [exact Htid |]. split; [exact Hrec | right; reflexivity].
        + destruct (liu_not_last _ _ _ _ _ _ Hlin (k0_neq_h h X Hh)) as (pre' & -> & Hd & Ha & _).
          destruct HX as [[-> ->] | ->].
          * destruct Ha as [Ha | Ha]; [exfalso; apply Ha; reflexivity | cbn in Ha; destruct op; contradiction].
          * destruct Hlts as [Hlts | Hlts]; cbn in Hlts.
            -- destruct Hlts as (r & q' & _ & ->). exists q', (@Build_Op F (1%positive, h) op r :: recs), pre', (@ls_lini F deq).
               split; [reflexivity |]. split; [rewrite Hd; exact Hk0 |].
               split; [exact (tid_domain _ _ Hd Htid) |]. split; [| right; reflexivity].
               intros x [<- | Hx]; [cbn; congruence | exact (Hrec x Hx)].
            -- destruct Hlts as [_ ->]. exists q, recs, pre', (@ls_lini F deq).
               split; [reflexivity |]. split; [rewrite Hd; exact Hk0 |].
               split; [exact (tid_domain _ _ Hd Htid) |]. split; [exact Hrec | right; reflexivity].
        + destruct (liu_not_last _ _ _ _ _ _ Hlin (k0_neq_t t h X Ht)) as (pre' & -> & Hd & Ha & Hin).
          exfalso. apply in_domain_iff in Hin as (e & He & Hke). apply Ht.
          rewrite <- (Htid e He). apply (f_equal fst) in Hke. exact (eq_sym Hke).
      - (* an abstract response *)
        destruct (Pos.eq_dec t 1%positive) as [-> | Ht]; [destruct (Nat.eq_dec h 0) as [-> | Hh] |].
        + destruct (lu_last _ _ _ _ _ _ Hlin eq_refl Hk0) as [He0 _].
          destruct Hlts as [Hlts | Hlts]; cbn in Hlts; [| contradiction].
          destruct Hlts as (P1 & P2 & HP & _).
          exfalso. apply (Hrec (@Build_Op F k0 op ret)); [| reflexivity].
          rewrite HP. apply in_or_app. right. left. reflexivity.
        + destruct (lu_not_last _ _ _ _ _ _ Hlin (k0_neq_h h X Hh)) as (pre' & -> & Hd).
          destruct Hlts as [Hlts | Hlts]; cbn in Hlts; [| contradiction].
          destruct Hlts as (P1 & P2 & HP & ->). exists q, (P1 ++ P2), pre', X.
          split; [reflexivity |]. split; [rewrite Hd; exact Hk0 |].
          split; [exact (tid_domain _ _ Hd Htid) |]. split; [| exact HX].
          intros x Hx. apply Hrec. rewrite HP. apply in_app_or in Hx. apply in_or_app.
          destruct Hx as [Hx | Hx]; [left; exact Hx | right; right; exact Hx].
        + destruct (lu_not_last _ _ _ _ _ _ Hlin (k0_neq_t t h X Ht)) as (pre' & -> & Hd).
          destruct Hlts as [Hlts | Hlts]; cbn in Hlts; [| contradiction].
          destruct Hlts as (P1 & P2 & HP & ->). exists q, (P1 ++ P2), pre', X.
          split; [reflexivity |]. split; [rewrite Hd; exact Hk0 |].
          split; [exact (tid_domain _ _ Hd Htid) |]. split; [| exact HX].
          intros x Hx. apply Hrec. rewrite HP. apply in_app_or in Hx. apply in_or_app.
          destruct Hx as [Hx | Hx]; [left; exact Hx | right; right; exact Hx].
      - destruct Herr.
      - destruct Herr.
    Qed.

    Lemma nbJ_steps p p' : poss_steps VF2 p p' -> nbJ p -> nbJ p'.
    Proof.
      intros H. induction H as [p p' H | p | p p' p'' _ IH1 _ IH2]; intros HJ.
      - exact (nbJ_step p p' H HJ).
      - exact HJ.
      - exact (IH2 (IH1 HJ)).
    Qed.

    Lemma nbJ_e1 p : pweak VF2 (Some nb_e1) (@PossOk F VF2 ([], []) []) p -> nbJ p.
    Proof.
      intros (pa & pb & H1 & H2 & H3). apply poss_steps_empty in H1. subst pa.
      apply (nbJ_steps pb p H3). cbn in H2. inversion H2; subst.
      inversion Hinsert; subst. exists [], [], [], (@ls_inv F deq).
      split; [reflexivity |]. split; [intros [] |]. split; [intros e [] |]. split; [intros x [] |].
      left. split; reflexivity.
    Qed.

    Lemma nbJ_invoke h op p p' : h <> 0 -> poss_overlay VF2 (Build_ThreadEvent 1%positive (@InvEv F h op)) p p' ->
      nbJ p -> nbJ p'.
    Proof.
      intros Hh Hov (q & recs & pre & X & -> & Hk0 & Htid & Hrec & HX). cbn in Hov.
      inversion Hov; subst. inversion Hinsert; subst.
      exists q, recs, (make_lin_entry ((1%positive, h) : CallKey F) (ls_inv op) :: pre), X.
      split; [reflexivity |]. split.
      - cbn. intros [H | H]; [injection H as H; apply Hh; exact H | exact (Hk0 H)].
      - split; [intros e [<- | He]; [reflexivity | exact (Htid e He)] |]. split; [exact Hrec | exact HX].
    Qed.

    Lemma nbJ_return h op r p p' : h <> 0 ->
      poss_overlay VF2 (Build_ThreadEvent 1%positive (@ResEv F h op r)) p p' -> nbJ p -> nbJ p'.
    Proof.
      intros Hh Hov (q & recs & pre & X & -> & Hk0 & Htid & Hrec & HX). cbn in Hov.
      inversion Hov; subst.
      destruct (lr_not_last _ _ _ _ _ Hremove (k0_neq_h h X Hh)) as (pre' & -> & Hs).
      exists q, recs, pre', X. split; [reflexivity |]. split.
      - intros Hin. apply in_domain_iff in Hin as (e & He & Hke). apply Hk0. apply in_domain_iff.
        exists e. split; [exact (Hs e He) | exact Hke].
      - split; [intros e He; exact (Htid e (Hs e He)) |]. split; [exact Hrec | exact HX].
    Qed.

    Lemma nbJ_weak_invoke h op p p' : h <> 0 ->
      pweak VF2 (Some (Build_ThreadEvent 1%positive (@InvEv F h op))) p p' -> nbJ p -> nbJ p'.
    Proof.
      intros Hh (pa & pb & H1 & H2 & H3) HJ.
      exact (nbJ_steps _ _ H3 (nbJ_invoke h op pa pb Hh H2 (nbJ_steps _ _ H1 HJ))).
    Qed.

    Lemma nbJ_weak_return h op r p p' : h <> 0 ->
      pweak VF2 (Some (Build_ThreadEvent 1%positive (@ResEv F h op r))) p p' -> nbJ p -> nbJ p'.
    Proof.
      intros Hh (pa & pb & H1 & H2 & H3) HJ.
      exact (nbJ_steps _ _ H3 (nbJ_return h op r pa pb Hh H2 (nbJ_steps _ _ H1 HJ))).
    Qed.

    Lemma nbJ_e5 p p' : nbJ p -> ~ pweak VF2 (Some nb_e5) p p'.
    Proof.
      intros HJ (pa & pb & H1 & H2 & _). apply (nbJ_steps _ _ H1) in HJ.
      destruct HJ as (q & recs & pre & X & -> & Hk0 & _ & _ & HX). cbn in H2.
      inversion H2; subst. apply lin_remove_source in Hremove. unfold lin_lookup in Hremove.
      apply in_app_or in Hremove as [Hin | [Heq | []]].
      - apply Hk0. apply in_domain_iff. exists (make_lin_entry k0 (@ls_linr F deq v)).
        split; [exact Hin | reflexivity].
      - apply make_lin_entry_inj in Heq as [_ Heq]. destruct HX as [[HX _] | HX]; rewrite HX in Heq; discriminate.
    Qed.

    (** No set refinement from [POQueueRD] into [VFQ] starts from the
        initial possibility. *)
    Theorem poqrd_no_pref (R : Poss VF1 -> PSet VF2 -> Prop) (D0 : PSet VF2) :
      R (@PossOk F VF1 poqr_init []) D0 -> (forall p, D0 p -> p = @PossOk F VF2 ([], []) []) ->
      ~ PRefSet VF1 VF2 R.
    Proof.
      intros H0 Hinit HR.
      assert (Hok : forall c pool, @is_ok F VF1 (PossOk c pool)) by (intros; do 2 eexists; reflexivity).
      destruct (pref_weak VF1 VF2 R HR (Some nb_e1) _ _ _ H0 nb_w1 (Hok _ _)) as (D1 & H1 & B1).
      destruct (pref_weak VF1 VF2 R HR (Some nb_e2) _ _ _ H1 nb_w2 (Hok _ _)) as (D2 & H2 & B2).
      destruct (pref_weak VF1 VF2 R HR (Some nb_e3) _ _ _ H2 nb_w3 (Hok _ _)) as (D3 & H3 & B3).
      destruct (pref_weak VF1 VF2 R HR (Some nb_e4) _ _ _ H3 nb_w4 (Hok _ _)) as (D4 & H4 & B4).
      destruct (pref_weak VF1 VF2 R HR (Some nb_e5) _ _ _ H4 nb_w5 (Hok _ _)) as (D5 & H5 & B5).
      destruct (HR _ _ H5) as ((p5 & Hp5) & _).
      destruct (B5 _ Hp5) as (p4 & Hp4 & W5).
      destruct (B4 _ Hp4) as (p3 & Hp3 & W4).
      destruct (B3 _ Hp3) as (p2 & Hp2 & W3).
      destruct (B2 _ Hp2) as (p1 & Hp1 & W2).
      destruct (B1 _ Hp1) as (p0 & Hp0 & W1).
      rewrite (Hinit _ Hp0) in W1.
      apply (nbJ_e5 p4 p5); [| exact W5].
      apply (nbJ_weak_invoke 1 deq p3 p4 ltac:(discriminate) W4).
      apply (nbJ_weak_return 2 (enq v) tt p2 p3 ltac:(discriminate) W3).
      apply (nbJ_weak_invoke 2 (enq v) p1 p2 ltac:(discriminate) W2).
      exact (nbJ_e1 p1 W1).
    Qed.

    (** The witness trace is a realizer trace of [POQueueRD A] from
        [poqr_init] ([nb_poqrd_ptraces]) and not a realizer trace of
        [VFQ A] from the empty queue ([nb_vfq_no_ptraces]). *)
    Lemma nb_poqrd_ptraces : PTraces VF1 poqr_init [nb_e1; nb_e2; nb_e3; nb_e4; nb_e5].
    Proof.
      exists nb_P5. split; [| do 2 eexists; reflexivity].
      apply (pweaks_cons VF1 _ _ _ _ _ nb_w1). apply (pweaks_cons VF1 _ _ _ _ _ nb_w2).
      apply (pweaks_cons VF1 _ _ _ _ _ nb_w3). apply (pweaks_cons VF1 _ _ _ _ _ nb_w4).
      apply (pweaks_cons VF1 _ _ _ _ _ nb_w5). apply pweaks_nil. apply rt_refl.
    Qed.

    Lemma nb_vfq_no_ptraces : ~ PTraces VF2 ([], []) [nb_e1; nb_e2; nb_e3; nb_e4; nb_e5].
    Proof.
      intros (p5 & Hw & _).
      apply pweaks_cons_inv in Hw as (p1 & W1 & Hw). apply pweaks_cons_inv in Hw as (p2 & W2 & Hw).
      apply pweaks_cons_inv in Hw as (p3 & W3 & Hw). apply pweaks_cons_inv in Hw as (p4 & W4 & Hw).
      apply pweaks_cons_inv in Hw as (p5' & W5 & _).
      apply (nbJ_e5 p4 p5'); [| exact W5].
      apply (nbJ_weak_invoke 1 deq p3 p4 ltac:(discriminate) W4).
      apply (nbJ_weak_return 2 (enq v) tt p2 p3 ltac:(discriminate) W3).
      apply (nbJ_weak_invoke 2 (enq v) p1 p2 ltac:(discriminate) W2).
      exact (nbJ_e1 p1 W1).
    Qed.

    Corollary nb_ei_no_ptraces :
      ~ PTraces (RelaxedHoareSpec.EI (δQ A)) ([], []) [nb_e1; nb_e2; nb_e3; nb_e4; nb_e5].
    Proof. intros H. exact (nb_vfq_no_ptraces (ptraces_ei_eia (δQ A) (fun o => o = @deq A) ([], []) _ H)). Qed.
  End NoPref.

  (** ** Part 2: the key-aware presentation [POQueueRDK] *)

  Section KeyAware.
    Context {A : Type}.

    Local Abbreviation F := (FQ A).

    Variant KControl : Type :=
    | KReady (s : @POQueueState A)
    | KAtomic (s : @POQueueState A) (k : CallKey F).

    Definition kpayload (c : KControl) : @POQueueState A :=
      match c with KReady s => s | KAtomic s _ => s end.

    Definition kakey (c : KControl) : option (CallKey F) :=
      match c with KReady _ => None | KAtomic _ k => Some k end.

    Definition poqk_step (ev : ThreadEvent F) (c c' : KControl) : Prop :=
      match te_ev _ ev with
      | InvEv h o =>
          match o with
          | enq v => exists s, c = KReady s /\ TMap.find (te_tid _ ev) (poq_pending s) = None /\
                               c' = KReady (poq_start_enq (te_tid _ ev) v s)
          | deq => exists s, c = KReady s /\ (c' = KAtomic s (te_tid _ ev, h) \/ c' = KReady s)
          end
      | ResEv h o r =>
          match o as o0 return Sig.ar o0 -> Prop with
          | enq v => fun _ =>
              exists s n, c = KReady s /\ TMap.find (te_tid _ ev) (poq_pending s) = Some n /\
                          c' = KReady (poq_finish_enq (te_tid _ ev) s)
          | deq => fun r =>
              exists s n, c = KAtomic s (te_tid _ ev, h) /\ poq_minimal s n /\ poq_complete s n /\
                          poq_vertices s n = Some r /\ c' = KReady (poq_mark_garbage n s)
          end r
      end.

    Definition POQueueRDK : LTS F :=
      {| State := KControl; Step := poqk_step; Error := fun _ _ => False |}.

    Definition poqk_init : State POQueueRDK := KReady empty_poqueue_state.

    (** Forgetting the handle of the atomic dequeue maps [POQueueRDK] into
        [POQueueRD]. *)
    Definition kerase (c : KControl) : POQueueControl A :=
      match c with KReady s => POQReady s | KAtomic s k => POQAtomic s (fst k) end.

    Lemma poqk_step_erase ev c c' : poqk_step ev c c' -> poqrd_step ev (kerase c) (kerase c').
    Proof.
      destruct ev as [t [h o | h o r]]; destruct o as [v |]; cbn.
      - intros (s & -> & Hidle & ->). left. cbn. exists s. auto.
      - intros (s & -> & [-> | ->]).
        + left. cbn. exists s. auto.
        + right. cbn. exists s. auto.
      - intros (s & n & -> & Hp & ->). left. cbn. exists s, n. auto.
      - intros (s & n & -> & Hmin & Hc & Hv & ->). left. cbn. exists s, n. auto.
    Qed.

    Lemma poqk_path_erase c T c' :
      vf_path POQueueRDK c T c' -> vf_path (POQueueRD A) (kerase c) T (kerase c').
    Proof.
      induction 1 as [c | c ev c1 evs c2 Hs Hp IH]; [constructor |].
      econstructor; [exact (poqk_step_erase ev c c1 Hs) | exact IH].
    Qed.

    Theorem poqrdk_sound : ViewLHL.sound_pres (νQ A) POQueueRDK poqk_init.
    Proof.
      intros T c Hp Hwf Hc. exact (POQueueRD.poqrd_sound T (kerase c) (poqk_path_erase _ _ _ Hp) Hwf Hc).
    Qed.

    (** *** Orders compatible with the edges *)

    Fixpoint ecompat (Ed : Edges) (N : list VertexId) : Prop :=
      match N with
      | [] => True
      | n :: N' => (forall m, In m N' -> ~ Ed n m) /\ ecompat Ed N'
      end.

    Definition topo (s : @POQueueState A) (Y : VertexSet) (N : list VertexId) : Prop :=
      NoDup N /\ ecompat (poq_edges s) N /\ forall n, In n N <-> Y n.

    Definition values_of (s : @POQueueState A) (N : list VertexId) (q : list A) : Prop :=
      Forall2 (fun n v => poq_vertices s n = Some v) N q.

    Lemma ecompat_mono (E1 E2 : Edges) N :
      (forall x y, E1 x y -> E2 x y) -> ecompat E2 N -> ecompat E1 N.
    Proof.
      intros Hsub. induction N as [| n N IH]; cbn; [trivial |].
      intros [Hh Ht]. split; [| exact (IH Ht)]. intros m Hin HE. exact (Hh m Hin (Hsub _ _ HE)).
    Qed.

    Lemma ecompat_app_inv_r Ed N1 N2 : ecompat Ed (N1 ++ N2) -> ecompat Ed N2.
    Proof. induction N1 as [| n N1 IH]; cbn; intros H; [exact H | exact (IH (proj2 H))]. Qed.

    Lemma ecompat_app_inv_l Ed N1 N2 : ecompat Ed (N1 ++ N2) -> ecompat Ed N1.
    Proof.
      induction N1 as [| n N1 IH]; cbn; intros H; [trivial |].
      destruct H as [Hh Ht]. split; [| exact (IH Ht)]. intros m Hin. apply Hh. apply in_or_app. left. exact Hin.
    Qed.

    Lemma ecompat_app_after Ed N1 n N2 : ecompat Ed (N1 ++ n :: N2) -> forall m, In m N2 -> ~ Ed n m.
    Proof. intros H. apply ecompat_app_inv_r in H. exact (proj1 H). Qed.

    Lemma ecompat_app_cross Ed N1 N2 : ecompat Ed (N1 ++ N2) -> forall x y, In x N1 -> In y N2 -> ~ Ed x y.
    Proof.
      induction N1 as [| n N1 IH]; cbn; intros H x y Hx Hy; [destruct Hx |].
      destruct H as [Hh Ht]. destruct Hx as [<- | Hx].
      - apply Hh. apply in_or_app. right. exact Hy.
      - exact (IH Ht x y Hx Hy).
    Qed.

    Lemma ecompat_snoc Ed N m : ecompat Ed N -> (forall x, In x N -> ~ Ed x m) -> ecompat Ed (N ++ [m]).
    Proof.
      induction N as [| n N IH]; cbn; intros H Hm; [split; [intros _ [] | trivial] |].
      destruct H as [Hh Ht]. split.
      - intros y Hy. apply in_app_or in Hy as [Hy | [<- | []]]; [exact (Hh y Hy) | exact (Hm n (or_introl eq_refl))].
      - apply IH; [exact Ht | intros x Hx; exact (Hm x (or_intror Hx))].
    Qed.

    Lemma select_sublist (Keep : VertexId -> Prop) Ed order :
      NoDup order -> ecompat Ed order ->
      exists N, NoDup N /\ ecompat Ed N /\ forall n, In n N <-> (In n order /\ Keep n).
    Proof.
      induction order as [| h order IH]; intros Hnd Hc.
      - exists []. split; [constructor |]. split; [exact I |]. intros n; cbn; tauto.
      - apply NoDup_cons_iff in Hnd as [Hni Hnd']. destruct Hc as [Hh Hc'].
        destruct (IH Hnd' Hc') as (N & HN & HcN & Hm).
        destruct (classic (Keep h)) as [Hk | Hk].
        + exists (h :: N). split; [| split].
          * constructor; [intros Hin; apply Hm in Hin as [Hin _]; contradiction | exact HN].
          * split; [| exact HcN]. intros m Hin. apply Hm in Hin as [Hin _]. exact (Hh m Hin).
          * intros n. cbn. rewrite Hm. split; [intros [-> | [Hin Hk']]; tauto | intros [[-> | Hin] Hk']; tauto].
        + exists N. split; [exact HN |]. split; [exact HcN |].
          intros n. cbn. rewrite Hm. split; [tauto |]. intros [[-> | Hin] Hk']; [contradiction | tauto].
    Qed.

    Lemma seq_ecompat (s : @POQueueState A) : poq_wf s -> ecompat (poq_edges s) (seq O (poq_next s)).
    Proof.
      intros Hwf.
      assert (Hgen : forall k start, ecompat (poq_edges s) (seq start k)).
      { induction k as [| k IH]; intros start; cbn; [trivial |].
        split; [| apply IH]. intros m Hin He. apply in_seq in Hin.
        pose proof (wf_edge_lt s Hwf start m He). lia. }
      apply Hgen.
    Qed.

    Lemma topo_exists (s : @POQueueState A) (Y : VertexSet) :
      poq_wf s -> (forall n, Y n -> poq_is_vertex s n) -> exists N, topo s Y N.
    Proof.
      intros Hwf Hsub.
      destruct (select_sublist Y (poq_edges s) (seq O (poq_next s)) (seq_NoDup _ _) (seq_ecompat s Hwf))
        as (N & HN & Hc & Hm).
      exists N. split; [exact HN |]. split; [exact Hc |].
      intros n. rewrite Hm. split; [intros [_ Hk]; exact Hk |].
      intros Hk. split; [| exact Hk]. apply in_seq. pose proof (poq_vertex_lt s n Hwf (Hsub n Hk)). lia.
    Qed.

    Lemma values_exist (s : @POQueueState A) N :
      (forall n, In n N -> poq_is_vertex s n) -> exists q, values_of s N q.
    Proof.
      induction N as [| n N IH]; intros Hv; [exists []; constructor |].
      destruct (IH (fun m Hm => Hv m (or_intror Hm))) as (q & Hq).
      destruct (poq_vertex_some s n (Hv n (or_introl eq_refl))) as (x & Hx).
      exists (x :: q). constructor; assumption.
    Qed.

    Lemma values_of_fun (s : @POQueueState A) N q q' : values_of s N q -> values_of s N q' -> q = q'.
    Proof.
      intros H. revert q'. induction H as [| n x N q Hx H IH]; intros q' H'; inversion H'; subst; [reflexivity |].
      f_equal; [congruence | exact (IH _ H4)].
    Qed.

    Lemma values_of_same (s s' : @POQueueState A) N q :
      (forall n, In n N -> poq_vertices s n = poq_vertices s' n) -> values_of s N q -> values_of s' N q.
    Proof.
      intros Hs H. induction H as [| n x N q Hx H IH]; constructor.
      - rewrite <- Hs; [exact Hx | left; reflexivity].
      - apply IH. intros m Hm. apply Hs. right. exact Hm.
    Qed.

    Lemma values_of_app (s : @POQueueState A) N1 N2 q1 q2 :
      values_of s N1 q1 -> values_of s N2 q2 -> values_of s (N1 ++ N2) (q1 ++ q2).
    Proof. intros H1 H2. apply Forall2_app; assumption. Qed.

    (** *** The phases of the [VFQ] pool *)

    Definition key_eqb (k k' : CallKey F) : bool := Pos.eqb (fst k) (fst k') && Nat.eqb (snd k) (snd k').

    Lemma key_eqb_true k k' : key_eqb k k' = true <-> k = k'.
    Proof.
      destruct k as [t h], k' as [t' h']. unfold key_eqb. cbn. rewrite andb_true_iff, Pos.eqb_eq, Nat.eqb_eq.
      split; [intros [-> ->]; reflexivity | intros H; injection H as -> ->; auto].
    Qed.

    Lemma key_eqb_refl k : key_eqb k k = true.
    Proof. apply key_eqb_true. reflexivity. Qed.

    (** The pending vertex of thread [t] is omitted by [Om]. *)
    Definition omitted_b (s : @POQueueState A) (Om : VertexId -> bool) (t : tid) : bool :=
      match TMap.find t (poq_pending s) with Some m => Om m | None => false end.

    Definition is_ak (ak : option (CallKey F)) (k : CallKey F) : bool :=
      match ak with Some k' => key_eqb k' k | None => false end.

    Definition st2 (s : @POQueueState A) (Om : VertexId -> bool) (ak : option (CallKey F))
        (k : CallKey F) (st : LinState F) : LinState F :=
      match st with
      | ls_lini o =>
          match o with
          | enq v => if omitted_b s Om (fst k) then @ls_inv F (enq v) else @ls_lini F (enq v)
          | deq => if is_ak ak k then @ls_inv F deq else @ls_lini F deq
          end
      | ls_inv o => ls_inv o
      | ls_linr o r => ls_linr o r
      end.

    Definition ph2 (s : @POQueueState A) (Om : VertexId -> bool) (ak : option (CallKey F))
        (e : LinEntry F) : LinEntry F :=
      Build_LinEntry (lin_tid F e) (lin_handle F e) (st2 s Om ak (lin_key e) (lin_state F e)).

    Lemma ph2_key s Om ak e : lin_key (ph2 s Om ak e) = lin_key e.
    Proof. destruct e; reflexivity. Qed.

    Lemma ph2_tid s Om ak e : lin_tid F (ph2 s Om ak e) = lin_tid F e.
    Proof. destruct e; reflexivity. Qed.

    Lemma ph2_inv s Om ak k o : ph2 s Om ak (make_lin_entry k (ls_inv o)) = make_lin_entry k (ls_inv o).
    Proof. destruct k; reflexivity. Qed.

    Lemma ph2_linr s Om ak k o r : ph2 s Om ak (make_lin_entry k (ls_linr o r)) = make_lin_entry k (ls_linr o r).
    Proof. destruct k; reflexivity. Qed.

    Lemma ph2_lini_enq s Om ak k v :
      ph2 s Om ak (make_lin_entry k (@ls_lini F (enq v))) =
      make_lin_entry k (if omitted_b s Om (fst k) then @ls_inv F (enq v) else @ls_lini F (enq v)).
    Proof. destruct k; reflexivity. Qed.

    Lemma ph2_lini_deq s Om ak k :
      ph2 s Om ak (make_lin_entry k (@ls_lini F deq)) =
      make_lin_entry k (if is_ak ak k then @ls_inv F deq else @ls_lini F deq).
    Proof. destruct k; reflexivity. Qed.

    Lemma ph2_agree s Om ak s' Om' ak' e :
      (forall v, lin_state F e = @ls_lini F (enq v) -> omitted_b s Om (lin_tid F e) = omitted_b s' Om' (lin_tid F e)) ->
      (lin_state F e = @ls_lini F deq -> is_ak ak (lin_key e) = is_ak ak' (lin_key e)) ->
      ph2 s Om ak e = ph2 s' Om' ak' e.
    Proof.
      destruct e as [t h st]. destruct st as [o | o | o r]; intros H1 H2; try reflexivity.
      destruct o as [v |]; unfold ph2; cbn in H1, H2 |- *.
      - rewrite (H1 v eq_refl). reflexivity.
      - rewrite (H2 eq_refl). reflexivity.
    Qed.

    (** *** The records of the linearized pending enqueues *)

    Fixpoint owner_rec (s : @POQueueState A) (m : VertexId) (pool : LinPool F) : option (Op F) :=
      match pool with
      | [] => None
      | e :: pool' =>
          match lin_state F e with
          | ls_lini o =>
              match o with
              | enq v =>
                  match TMap.find (lin_tid F e) (poq_pending s) with
                  | Some m' => if Nat.eqb m m' then Some (@Build_Op F (lin_key e) (enq v) tt)
                               else owner_rec s m pool'
                  | None => owner_rec s m pool'
                  end
              | deq => owner_rec s m pool'
              end
          | _ => owner_rec s m pool'
          end
      end.

    Definition rec_list (s : @POQueueState A) (pool : LinPool F) (m : VertexId) : list (Op F) :=
      match owner_rec s m pool with Some r => [r] | None => [] end.

    (** Newest first: the record of the latest linearized enqueue is the head. *)
    Definition recs_fn (s : @POQueueState A) (pool : LinPool F) (N : list VertexId) : list (Op F) :=
      rev (flat_map (rec_list s pool) N).

    Definition OwnRec (s : @POQueueState A) (pool : LinPool F) (m : VertexId) (r : Op F) : Prop :=
      exists t h v, In (make_lin_entry (t, h) (@ls_lini F (enq v))) pool /\
        TMap.find t (poq_pending s) = Some m /\ r = @Build_Op F (t, h) (enq v) tt.

    Lemma owner_rec_some s m pool r : owner_rec s m pool = Some r -> OwnRec s pool m r.
    Proof.
      induction pool as [| e pool IH]; cbn; [discriminate |].
      destruct e as [t h st]; cbn.
      assert (Hlift : owner_rec s m pool = Some r -> OwnRec s (Build_LinEntry t h st :: pool) m r).
      { intros H. destruct (IH H) as (t' & h' & v & Hin & Hf & ->). exists t', h', v.
        split; [right; exact Hin | split; [exact Hf | reflexivity]]. }
      destruct st as [o | o | o r0]; try exact Hlift.
      destruct o as [v |]; [| exact Hlift].
      destruct (TMap.find t (poq_pending s)) as [m' |] eqn:Hf; [| exact Hlift].
      destruct (Nat.eqb m m') eqn:Hm; [| exact Hlift].
      intros H. injection H as <-. apply Nat.eqb_eq in Hm. subst m'.
      exists t, h, v. split; [left; reflexivity | split; [exact Hf | reflexivity]].
    Qed.

    Lemma owner_rec_none s m pool : owner_rec s m pool = None -> forall r, ~ OwnRec s pool m r.
    Proof.
      induction pool as [| e pool IH]; intros H r (t & h & v & Hin & Hf & ->); [destruct Hin |].
      destruct Hin as [-> | Hin].
      - cbn in H. rewrite Hf, Nat.eqb_refl in H. discriminate.
      - assert (H' : owner_rec s m pool = None).
        { destruct e as [t' h' st]; cbn in H.
          destruct st as [o | o | o r0]; try exact H. destruct o as [v' |]; [| exact H].
          destruct (TMap.find t' (poq_pending s)) as [m' |]; [| exact H].
          destruct (Nat.eqb m m'); [discriminate | exact H]. }
        apply (IH H' (@Build_Op F (t, h) (enq v) tt)). exists t, h, v.
        split; [exact Hin | split; [exact Hf | reflexivity]].
    Qed.

    (** *** The invariant of the key-aware possibilities *)

    Record KWf (c : KControl) (pool : LinPool F) : Prop := {
      kw_poq : poq_wf (kpayload c);
      kw_nodup : lin_pool_well_formed pool;
      kw_enq : forall t (h : handle F) (v : A), In (make_lin_entry (t, h) (@ls_lini F (enq v))) pool ->
                 exists n, TMap.find t (poq_pending (kpayload c)) = Some n /\ poq_vertices (kpayload c) n = Some v;
      kw_pend : forall t n, TMap.find t (poq_pending (kpayload c)) = Some n ->
                 exists (h : handle F) (v : A), In (make_lin_entry (t, h) (@ls_lini F (enq v))) pool;
      kw_uniq : forall t (h h' : handle F) (v v' : A), In (make_lin_entry (t, h) (@ls_lini F (enq v))) pool ->
                 In (make_lin_entry (t, h') (@ls_lini F (enq v'))) pool -> h = h';
      kw_atom : forall s k, c = KAtomic s k -> In (make_lin_entry k (@ls_lini F deq)) pool;
      kw_ready : ReadyP pool;
    }.

    Lemma OwnRec_unique c pool m r r' :
      KWf c pool -> OwnRec (kpayload c) pool m r -> OwnRec (kpayload c) pool m r' -> r = r'.
    Proof.
      intros Hw (t & h & v & Hin & Hf & ->) (t' & h' & v' & Hin' & Hf' & ->).
      pose proof (wf_pending_unique _ (kw_poq _ _ Hw) t t' m Hf Hf') as <-.
      pose proof (kw_uniq _ _ Hw t h h' v v' Hin Hin') as <-.
      pose proof (nodup_same_key pool _ _ (kw_nodup _ _ Hw) Hin Hin' eq_refl) as He.
      apply make_lin_entry_inj in He as [_ He]. injection He as ->. reflexivity.
    Qed.

    Lemma owner_rec_ext c pool c' pool' m :
      KWf c pool -> KWf c' pool' ->
      (forall r, OwnRec (kpayload c) pool m r <-> OwnRec (kpayload c') pool' m r) ->
      owner_rec (kpayload c) m pool = owner_rec (kpayload c') m pool'.
    Proof.
      intros Hw Hw' Hiff.
      destruct (owner_rec (kpayload c) m pool) as [r |] eqn:H1, (owner_rec (kpayload c') m pool') as [r' |] eqn:H2.
      - apply owner_rec_some in H1, H2. apply Hiff in H1. f_equal. exact (OwnRec_unique c' pool' m r r' Hw' H1 H2).
      - apply owner_rec_some in H1. apply Hiff in H1. destruct (owner_rec_none _ _ _ H2 r H1).
      - apply owner_rec_some in H2. apply Hiff in H2. destruct (owner_rec_none _ _ _ H1 r' H2).
      - reflexivity.
    Qed.

    Lemma recs_fn_ext s pool s' pool' N :
      (forall m, In m N -> owner_rec s m pool = owner_rec s' m pool') -> recs_fn s pool N = recs_fn s' pool' N.
    Proof.
      intros H. unfold recs_fn. f_equal. induction N as [| m N IH]; cbn; [reflexivity |].
      unfold rec_list at 1 3. rewrite (H m (or_introl eq_refl)). f_equal. apply IH. intros x Hx. apply H. right. exact Hx.
    Qed.

    Lemma recs_fn_app s pool N1 N2 : recs_fn s pool (N1 ++ N2) = recs_fn s pool N2 ++ recs_fn s pool N1.
    Proof. unfold recs_fn. rewrite flat_map_app, rev_app_distr. reflexivity. Qed.

    Lemma recs_fn_one s pool m : recs_fn s pool [m] = rec_list s pool m.
    Proof. unfold recs_fn, rec_list. cbn. destruct (owner_rec s m pool); reflexivity. Qed.

    Lemma owner_of_pending c pool t m :
      KWf c pool -> TMap.find t (poq_pending (kpayload c)) = Some m ->
      exists h v, In (make_lin_entry (t, h) (@ls_lini F (enq v))) pool /\ poq_vertices (kpayload c) m = Some v /\
        owner_rec (kpayload c) m pool = Some (@Build_Op F (t, h) (enq v) tt).
    Proof.
      intros Hw Hf. destruct (kw_pend _ _ Hw t m Hf) as (h & v & Hin).
      destruct (kw_enq _ _ Hw t h v Hin) as (m' & Hf' & Hv). rewrite Hf in Hf'. injection Hf' as <-.
      exists h, v. split; [exact Hin |]. split; [exact Hv |].
      destruct (owner_rec (kpayload c) m pool) as [r |] eqn:Ho.
      - apply owner_rec_some in Ho. f_equal. apply (OwnRec_unique c pool m r _ Hw Ho).
        exists t, h, v. auto.
      - exfalso. apply (owner_rec_none _ _ _ Ho (@Build_Op F (t, h) (enq v) tt)). exists t, h, v. auto.
    Qed.

    Lemma owner_of_nonpending s pool m : ~ poq_pending_vertex s m -> owner_rec s m pool = None.
    Proof.
      intros Hn. destruct (owner_rec s m pool) as [r |] eqn:Ho; [| reflexivity].
      apply owner_rec_some in Ho as (t & h & v & _ & Hf & _). exfalso. apply Hn. exists t. exact Hf.
    Qed.
  End KeyAware.

  (** ** Part 3: the speculative linearization of [POQueueRDK] into sets of [VFQ] possibilities *)

  Section Refinement.
    Context {A : Type}.

    Local Abbreviation F := (FQ A).
    Local Abbreviation VF1 := (@POQueueRDK A).
    Local Abbreviation VF2 := (VFQ A).

    Definition LinForm (c : @KControl A) (pool : LinPool F) (Om : VertexId -> bool) (N : list VertexId)
        (p2 : Poss VF2) : Prop :=
      (forall m, Om m = true -> poq_pending_vertex (kpayload c) m) /\
      topo (kpayload c) (fun m => poq_live (kpayload c) m /\ Om m = false) N /\
      exists q, values_of (kpayload c) N q /\
        p2 = @PossOk F VF2 (q, recs_fn (kpayload c) pool N) (map (ph2 (kpayload c) Om (kakey c)) pool).

    Definition Lin (p1 : Poss VF1) (p2 : Poss VF2) : Prop :=
      match p1 with
      | PossOk c pool => exists Om N, LinForm c pool Om N p2
      | PossError => False
      end.

    Definition Rlin (p1 : Poss VF1) (D : PSet VF2) : Prop :=
      match p1 with
      | PossOk c pool => KWf c pool /\ forall p2, D p2 <-> Lin p1 p2
      | PossError => False
      end.

    (** *** Nonemptiness *)

    Lemma linform_exists (c : @KControl A) pool Om N :
      KWf c pool -> (forall m, Om m = true -> poq_pending_vertex (kpayload c) m) ->
      topo (kpayload c) (fun m => poq_live (kpayload c) m /\ Om m = false) N ->
      exists p2, LinForm c pool Om N p2.
    Proof.
      intros Hw HOm Ht. destruct (values_exist (kpayload c) N) as (q & Hq).
      { intros n Hn. destruct Ht as (_ & _ & Hm). apply Hm in Hn as ((Hv & _) & _). exact Hv. }
      eexists. split; [exact HOm |]. split; [exact Ht |]. exists q. split; [exact Hq | reflexivity].
    Qed.

    Lemma lin_nonempty (c : @KControl A) pool : KWf c pool -> exists p2, Lin (@PossOk F VF1 c pool) p2.
    Proof.
      intros Hw.
      destruct (topo_exists (kpayload c) (fun m => poq_live (kpayload c) m /\ (fun _ : VertexId => false) m = false)
                  (kw_poq _ _ Hw)) as (N & HN).
      { intros n ((Hv & _) & _). exact Hv. }
      destruct (linform_exists c pool (fun _ => false) N Hw ltac:(intros m Hm; discriminate) HN) as (p2 & Hp2).
      exists p2, (fun _ => false), N. exact Hp2.
    Qed.

    (** *** Facts about [ph2] *)

    Lemma domain_map_ph2 s Om ak (pool : LinPool F) : lin_domain (map (ph2 s Om ak) pool) = lin_domain pool.
    Proof. unfold lin_domain. rewrite map_map. apply map_ext. intros e. apply ph2_key. Qed.

    Lemma allows_ph2 t (op : Sig.op (RelaxedSig.effect F)) (s : @POQueueState A) (Om : VertexId -> bool)
        (ak : option (CallKey F)) (e : LinEntry F) :
      older_entry_allows_invocation t op e ->
      (lin_tid F e = t -> forall v : A, lin_state F e = @ls_lini F (enq v) -> omitted_b s Om t = true ->
         RelaxedSig.semi_independent F (enq v) op) ->
      (lin_tid F e = t -> lin_state F e = @ls_lini F deq -> is_ak ak (lin_key e) = false) ->
      older_entry_allows_invocation t op (ph2 s Om ak e).
    Proof.
      destruct e as [t0 h0 st]. intros H H1 H2. unfold older_entry_allows_invocation in *. cbn in *.
      destruct (Pos.eq_dec t0 t) as [-> | Hne]; [| left; exact Hne].
      right. destruct st as [o | o | o r]; cbn in *.
      - destruct H as [H | H]; [congruence | exact H].
      - destruct o as [v |].
        + destruct (omitted_b s Om t) eqn:Ho; cbn; [exact (H1 eq_refl v eq_refl eq_refl) | exact I].
        + rewrite (H2 eq_refl eq_refl). cbn. exact I.
      - exact I.
    Qed.

    (** *** Preservation of [KWf] *)

    Lemma kwf_enq_inv (s : @POQueueState A) (pool pool' : LinPool F) (t : tid) (h : handle F) (v : A) :
      KWf (KReady s) pool -> TMap.find t (poq_pending s) = None ->
      lin_invoke_update t h (@enq A v) pool pool' -> KWf (KReady (poq_start_enq t v s)) pool'.
    Proof.
      intros Hw Hidle Hu. pose proof (lin_invoke_update_well_formed _ _ _ _ _ Hu (kw_nodup _ _ Hw)) as Hnd'.
      destruct (liu_split _ _ _ _ _ Hu) as (pre & post & -> & -> & Hn & Hr).
      pose proof (kw_poq _ _ Hw) as Hwf. cbn in Hwf.
      assert (Hold : forall t0 (h0 : handle F) v0, In (make_lin_entry (t0, h0) (@ls_lini F (enq v0))) (pre ++ post) ->
                exists n0, TMap.find t0 (poq_pending s) = Some n0 /\ poq_vertices s n0 = Some v0 /\ t0 <> t).
      { intros t0 h0 v0 Hin. destruct (kw_enq _ _ Hw t0 h0 v0 (proj2 (in_mid _ _ _ _) (or_intror Hin))) as (n0 & Hf & Hv).
        exists n0. split; [exact Hf |]. split; [exact Hv |]. intros ->. cbn in Hf. congruence. }
      constructor; cbn [kpayload].
      - exact (poq_start_enq_wf t v s Hwf Hidle).
      - exact Hnd'.
      - intros t0 h0 v0 Hin. apply in_mid in Hin as [Heq | Hin].
        + apply make_lin_entry_inj in Heq as [Hk Hs]. injection Hk as -> ->. injection Hs as ->.
          exists (poq_next s). split; [apply TMap.gss | exact (poq_start_enq_vertex_new t v s)].
        + destruct (Hold t0 h0 v0 Hin) as (n0 & Hf & Hv & Hne). exists n0.
          split; [unfold poq_start_enq; cbn [poq_pending]; rewrite TMap.gso by exact Hne; exact Hf |].
          rewrite poq_start_enq_vertices; [exact Hv |].
          intros ->. apply (poq_next_not_vertex s Hwf). apply (wf_pending_vertex s Hwf). exists t0. exact Hf.
      - intros t0 n0 Hf. unfold poq_start_enq in Hf; cbn [poq_pending] in Hf.
        apply find_add_inv in Hf as [[-> ->] | [Hne Hf]].
        + exists h, v. apply in_mid. left. reflexivity.
        + destruct (kw_pend _ _ Hw t0 n0 Hf) as (h0 & v0 & Hin). exists h0, v0.
          apply in_mid in Hin as [Heq | Hin]; [apply make_lin_entry_inj in Heq as [_ Heq]; discriminate |].
          apply in_mid. right. exact Hin.
      - intros t0 h1 h2 v1 v2 Hin1 Hin2. apply in_mid in Hin1 as [Heq1 | Hin1]; apply in_mid in Hin2 as [Heq2 | Hin2].
        + apply make_lin_entry_inj in Heq1 as [Hk1 _]. apply make_lin_entry_inj in Heq2 as [Hk2 _].
          apply (f_equal snd) in Hk1, Hk2. cbn in Hk1, Hk2. congruence.
        + apply make_lin_entry_inj in Heq1 as [Hk1 _]. injection Hk1 as -> ->.
          destruct (Hold t h2 v2 Hin2) as (_ & _ & _ & Hne). contradiction.
        + apply make_lin_entry_inj in Heq2 as [Hk2 _]. injection Hk2 as -> ->.
          destruct (Hold t h1 v1 Hin1) as (_ & _ & _ & Hne). contradiction.
        + exact (kw_uniq _ _ Hw t0 h1 h2 v1 v2 (proj2 (in_mid _ _ _ _) (or_intror Hin1))
                   (proj2 (in_mid _ _ _ _) (or_intror Hin2))).
      - intros s0 k Hk. discriminate.
      - apply (ready_update pre post _ _ (kw_ready _ _ Hw)).
        + intros t0 op0 _. apply allows_lini.
        + intros _. exact Hr.
    Qed.

    Lemma kwf_enq_res (s : @POQueueState A) (pool pool' : LinPool F) (t : tid) (h : handle F) (v : A) n :
      KWf (KReady s) pool -> TMap.find t (poq_pending s) = Some n ->
      lin_update (t, h) (@ls_lini F (enq v)) (@ls_linr F (enq v) tt) pool pool' ->
      KWf (KReady (poq_finish_enq t s)) pool'.
    Proof.
      intros Hw Hf Hu. pose proof (lin_update_well_formed _ _ _ _ _ Hu (kw_nodup _ _ Hw)) as Hnd'.
      pose proof (kw_nodup _ _ Hw) as Hnd.
      destruct (lu_split _ _ _ _ _ Hu) as (pre & post & -> & -> & Hn).
      pose proof (kw_poq _ _ Hw) as Hwf. cbn in Hwf.
      (* the other entries of the pool are not lini-enqueues of [t] *)
      assert (Hnt : forall t0 (h0 : handle F) v0, In (make_lin_entry (t0, h0) (@ls_lini F (enq v0))) (pre ++ post) -> t0 <> t).
      { intros t0 h0 v0 Hin ->.
        pose proof (kw_uniq _ _ Hw t h0 h v0 v (proj2 (in_mid _ _ _ _) (or_intror Hin))
                      (proj2 (in_mid _ _ _ _) (or_introl eq_refl))) as ->.
        exact (nodup_mid_other pre post _ _ Hnd Hin eq_refl). }
      constructor; cbn [kpayload].
      - exact (poq_finish_enq_wf t s Hwf).
      - exact Hnd'.
      - intros t0 h0 v0 Hin. apply in_mid in Hin as [Heq | Hin]; [apply make_lin_entry_inj in Heq as [_ Heq]; discriminate |].
        destruct (kw_enq _ _ Hw t0 h0 v0 (proj2 (in_mid _ _ _ _) (or_intror Hin))) as (n0 & Hf0 & Hv0).
        exists n0. unfold poq_finish_enq; cbn [poq_pending poq_vertices].
        rewrite TMap.gro by exact (Hnt _ _ _ Hin). split; [exact Hf0 | exact Hv0].
      - intros t0 n0 Hf0. unfold poq_finish_enq in Hf0; cbn [poq_pending] in Hf0.
        apply find_remove_inv in Hf0 as [Hne Hf0].
        destruct (kw_pend _ _ Hw t0 n0 Hf0) as (h0 & v0 & Hin). exists h0, v0.
        apply in_mid in Hin as [Heq | Hin].
        + apply make_lin_entry_inj in Heq as [Hk _]. apply (f_equal fst) in Hk. cbn in Hk. contradiction.
        + apply in_mid. right. exact Hin.
      - intros t0 h1 h2 v1 v2 Hin1 Hin2.
        apply in_mid in Hin1 as [Heq | Hin1]; [apply make_lin_entry_inj in Heq as [_ Heq]; discriminate |].
        apply in_mid in Hin2 as [Heq | Hin2]; [apply make_lin_entry_inj in Heq as [_ Heq]; discriminate |].
        exact (kw_uniq _ _ Hw t0 h1 h2 v1 v2 (proj2 (in_mid _ _ _ _) (or_intror Hin1))
                 (proj2 (in_mid _ _ _ _) (or_intror Hin2))).
      - intros s0 k Hk. discriminate.
      - apply (ready_update pre post _ _ (kw_ready _ _ Hw)).
        + intros t0 op0 _. apply allows_linr.
        + intros _. exact (ready_at pre post _ (kw_ready _ _ Hw) eq_refl).
    Qed.

    Lemma kwf_deq_upd (s : @POQueueState A) (pool pool' : LinPool F) (t : tid) (h : handle F) (c' : @KControl A) :
      KWf (KReady s) pool -> lin_invoke_update t h (@deq A) pool pool' ->
      (c' = KReady s \/ c' = KAtomic s (t, h)) -> KWf c' pool'.
    Proof.
      intros Hw Hu Hc. pose proof (lin_invoke_update_well_formed _ _ _ _ _ Hu (kw_nodup _ _ Hw)) as Hnd'.
      destruct (liu_split _ _ _ _ _ Hu) as (pre & post & -> & -> & Hn & Hr).
      assert (Hp : kpayload c' = s) by (destruct Hc as [-> | ->]; reflexivity).
      constructor; rewrite ?Hp.
      - exact (kw_poq _ _ Hw).
      - exact Hnd'.
      - intros t0 h0 v0 Hin. apply in_mid in Hin as [Heq | Hin]; [apply make_lin_entry_inj in Heq as [_ Heq]; discriminate |].
        exact (kw_enq _ _ Hw t0 h0 v0 (proj2 (in_mid _ _ _ _) (or_intror Hin))).
      - intros t0 n0 Hf0. destruct (kw_pend _ _ Hw t0 n0 Hf0) as (h0 & v0 & Hin). exists h0, v0.
        apply in_mid in Hin as [Heq | Hin]; [apply make_lin_entry_inj in Heq as [_ Heq]; discriminate |].
        apply in_mid. right. exact Hin.
      - intros t0 h1 h2 v1 v2 Hin1 Hin2.
        apply in_mid in Hin1 as [Heq | Hin1]; [apply make_lin_entry_inj in Heq as [_ Heq]; discriminate |].
        apply in_mid in Hin2 as [Heq | Hin2]; [apply make_lin_entry_inj in Heq as [_ Heq]; discriminate |].
        exact (kw_uniq _ _ Hw t0 h1 h2 v1 v2 (proj2 (in_mid _ _ _ _) (or_intror Hin1))
                 (proj2 (in_mid _ _ _ _) (or_intror Hin2))).
      - intros s0 k Hk. destruct Hc as [-> | ->]; [discriminate |]. injection Hk as _ <-.
        apply in_mid. left. reflexivity.
      - apply (ready_update pre post _ _ (kw_ready _ _ Hw)).
        + intros t0 op0 _. apply allows_lini.
        + intros _. exact Hr.
    Qed.

    Lemma kwf_deq_res (s : @POQueueState A) (pool pool' : LinPool F) (t : tid) (h : handle F) (r : A) n :
      KWf (KAtomic s (t, h)) pool -> poq_complete s n ->
      lin_update (t, h) (@ls_lini F deq) (@ls_linr F deq r) pool pool' ->
      KWf (KReady (poq_mark_garbage n s)) pool'.
    Proof.
      intros Hw Hc Hu. pose proof (lin_update_well_formed _ _ _ _ _ Hu (kw_nodup _ _ Hw)) as Hnd'.
      destruct (lu_split _ _ _ _ _ Hu) as (pre & post & -> & -> & Hn).
      constructor; cbn [kpayload].
      - exact (poq_mark_garbage_wf n s (kw_poq _ _ Hw) Hc).
      - exact Hnd'.
      - intros t0 h0 v0 Hin. apply in_mid in Hin as [Heq | Hin]; [apply make_lin_entry_inj in Heq as [_ Heq]; discriminate |].
        exact (kw_enq _ _ Hw t0 h0 v0 (proj2 (in_mid _ _ _ _) (or_intror Hin))).
      - intros t0 n0 Hf0. destruct (kw_pend _ _ Hw t0 n0 Hf0) as (h0 & v0 & Hin). exists h0, v0.
        apply in_mid in Hin as [Heq | Hin]; [apply make_lin_entry_inj in Heq as [_ Heq]; discriminate |].
        apply in_mid. right. exact Hin.
      - intros t0 h1 h2 v1 v2 Hin1 Hin2.
        apply in_mid in Hin1 as [Heq | Hin1]; [apply make_lin_entry_inj in Heq as [_ Heq]; discriminate |].
        apply in_mid in Hin2 as [Heq | Hin2]; [apply make_lin_entry_inj in Heq as [_ Heq]; discriminate |].
        exact (kw_uniq _ _ Hw t0 h1 h2 v1 v2 (proj2 (in_mid _ _ _ _) (or_intror Hin1))
                 (proj2 (in_mid _ _ _ _) (or_intror Hin2))).
      - intros s0 k Hk. discriminate.
      - apply (ready_update pre post _ _ (kw_ready _ _ Hw)).
        + intros t0 op0 _. apply allows_linr.
        + intros _. exact (ready_at pre post _ (kw_ready _ _ Hw) eq_refl).
    Qed.

    Lemma kwf_invoke (c : @KControl A) (pool pool' : LinPool F) (t : tid) (h : handle F)
        (op : Sig.op (RelaxedSig.effect F)) :
      KWf c pool -> lin_insert (t, h) (ls_inv op) pool pool' -> KWf c pool'.
    Proof.
      intros Hw Hi. pose proof (lin_insert_well_formed _ _ _ _ Hi (kw_nodup _ _ Hw)) as Hnd'.
      inversion Hi as [pool0 Hfresh]; subst.
      constructor.
      - exact (kw_poq _ _ Hw).
      - exact Hnd'.
      - intros t0 h0 v0 [Heq | Hin]; [apply make_lin_entry_inj in Heq as [_ Heq]; discriminate |].
        exact (kw_enq _ _ Hw t0 h0 v0 Hin).
      - intros t0 n0 Hf0. destruct (kw_pend _ _ Hw t0 n0 Hf0) as (h0 & v0 & Hin). exists h0, v0. right. exact Hin.
      - intros t0 h1 h2 v1 v2 [Heq | Hin1]; [apply make_lin_entry_inj in Heq as [_ Heq]; discriminate |].
        intros [Heq | Hin2]; [apply make_lin_entry_inj in Heq as [_ Heq]; discriminate |].
        exact (kw_uniq _ _ Hw t0 h1 h2 v1 v2 Hin1 Hin2).
      - intros s0 k Hk. right. exact (kw_atom _ _ Hw s0 k Hk).
      - cbn. split; [intros H; discriminate H | exact (kw_ready _ _ Hw)].
    Qed.

    Lemma kwf_return (c : @KControl A) (pool pool' : LinPool F) (t : tid) (h : handle F)
        (op : Sig.op (RelaxedSig.effect F)) (r : Sig.ar op) :
      KWf c pool -> lin_remove (t, h) (ls_linr op r) pool pool' -> KWf c pool'.
    Proof.
      intros Hw Hr. pose proof (lin_remove_well_formed _ _ _ _ Hr (kw_nodup _ _ Hw)) as Hnd'.
      destruct (lr_split _ _ _ _ Hr) as (pre & post & -> & -> & Hn).
      assert (Hsub : forall x, In x (pre ++ post) -> In x (pre ++ make_lin_entry (t, h) (ls_linr op r) :: post)).
      { intros x Hx. apply in_mid. right. exact Hx. }
      assert (Hback : forall k st, In (make_lin_entry k st) (pre ++ make_lin_entry (t, h) (ls_linr op r) :: post) ->
                        (forall o r0, st <> ls_linr o r0) -> In (make_lin_entry k st) (pre ++ post)).
      { intros k st Hin Hst. apply in_mid in Hin as [Heq | Hin]; [| exact Hin].
        apply make_lin_entry_inj in Heq as [_ Heq]. destruct (Hst _ _ Heq). }
      constructor.
      - exact (kw_poq _ _ Hw).
      - exact Hnd'.
      - intros t0 h0 v0 Hin. exact (kw_enq _ _ Hw t0 h0 v0 (Hsub _ Hin)).
      - intros t0 n0 Hf0. destruct (kw_pend _ _ Hw t0 n0 Hf0) as (h0 & v0 & Hin). exists h0, v0.
        apply Hback; [exact Hin | discriminate].
      - intros t0 h1 h2 v1 v2 Hin1 Hin2. exact (kw_uniq _ _ Hw t0 h1 h2 v1 v2 (Hsub _ Hin1) (Hsub _ Hin2)).
      - intros s0 k Hk. apply Hback; [exact (kw_atom _ _ Hw s0 k Hk) | discriminate].
      - exact (ready_remove pre post _ (kw_ready _ _ Hw)).
    Qed.

    (** *** Helpers *)

    Definition inb (m : VertexId) (L : list VertexId) : bool := existsb (Nat.eqb m) L.

    Lemma inb_iff m L : inb m L = true <-> In m L.
    Proof.
      unfold inb. rewrite existsb_exists. split.
      - intros (x & Hx & He). apply Nat.eqb_eq in He. subst. exact Hx.
      - intros Hm. exists m. split; [exact Hm | apply Nat.eqb_refl].
    Qed.

    Lemma inb_false m L : inb m L = false <-> ~ In m L.
    Proof.
      split.
      - intros H Hin. apply inb_iff in Hin. congruence.
      - intros H. destruct (inb m L) eqn:E; [apply inb_iff in E; contradiction | reflexivity].
    Qed.

    Lemma nodup_app_disj {X : Type} (l1 l2 : list X) x : NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
    Proof.
      induction l1 as [| a l1 IH]; cbn; intros Hnd H1 H2; [destruct H1 |].
      inversion Hnd as [| ? ? Hna Hnd']; subst. destruct H1 as [<- | H1].
      - apply Hna. apply in_or_app. right. exact H2.
      - exact (IH Hnd' H1 H2).
    Qed.

    Lemma values_of_cons_inv (s : @POQueueState A) n N q :
      values_of s (n :: N) q -> exists v q', q = v :: q' /\ poq_vertices s n = Some v /\ values_of s N q'.
    Proof.
      intros H. unfold values_of in H. inversion H; subst.
      eexists _, _. split; [reflexivity |]. split; assumption.
    Qed.

    Lemma values_of_app_inv (s : @POQueueState A) N1 N2 q :
      values_of s (N1 ++ N2) q -> exists q1 q2, q = q1 ++ q2 /\ values_of s N1 q1 /\ values_of s N2 q2.
    Proof.
      intros H. unfold values_of in H. apply Forall2_app_inv_l in H as (q1 & q2 & H1 & H2 & ->).
      exists q1, q2. auto.
    Qed.

    Lemma owner_rec_skip (s : @POQueueState A) m (pre post : LinPool F) x :
      (forall v, lin_state F x <> @ls_lini F (enq v)) ->
      owner_rec s m (pre ++ x :: post) = owner_rec s m (pre ++ post).
    Proof.
      intros Hx. induction pre as [| e pre IH]; cbn.
      - destruct x as [tx hx stx]; cbn in Hx |- *.
        destruct stx as [o | o | o r]; try reflexivity.
        destruct o as [v |]; [destruct (Hx v eq_refl) | reflexivity].
      - rewrite IH. reflexivity.
    Qed.

    Lemma owner_rec_pending (s s' : @POQueueState A) m (pool : LinPool F) :
      poq_pending s = poq_pending s' -> owner_rec s m pool = owner_rec s' m pool.
    Proof.
      intros H. induction pool as [| e pool IH]; cbn; [reflexivity |]. rewrite H, IH. reflexivity.
    Qed.

    Lemma owner_rec_of (c : @KControl A) (pool : LinPool F) t (h : handle F) (v : A) m :
      KWf c pool -> In (make_lin_entry (t, h) (@ls_lini F (enq v))) pool ->
      TMap.find t (poq_pending (kpayload c)) = Some m ->
      owner_rec (kpayload c) m pool = Some (@Build_Op F (t, h) (enq v) tt).
    Proof.
      intros Hw Hin Hf. destruct (owner_of_pending c pool t m Hw Hf) as (h0 & v0 & Hin0 & _ & Ho).
      pose proof (kw_uniq _ _ Hw t h0 h v0 v Hin0 Hin) as ->.
      pose proof (nodup_same_key pool _ _ (kw_nodup _ _ Hw) Hin0 Hin eq_refl) as He.
      apply make_lin_entry_inj in He as [_ He]. injection He as ->. exact Ho.
    Qed.

    Lemma is_ak_other (pre post : LinPool F) k st e :
      NoDup (lin_domain (pre ++ make_lin_entry k st :: post)) -> In e (pre ++ post) ->
      is_ak (Some k) (lin_key e) = false.
    Proof.
      intros Hnd He. unfold is_ak. destruct (key_eqb k (lin_key e)) eqn:E; [| reflexivity].
      apply key_eqb_true in E. exfalso. apply (nodup_mid_other pre post _ e Hnd He).
      rewrite make_lin_entry_key. symmetry. exact E.
    Qed.

    (** In a well-formed pool, the lini-enqueue of thread [t] is unique. *)
    Lemma enq_other_tid (c : @KControl A) (pre post : LinPool F) t (h : handle F) (v : A) e (v0 : A) :
      KWf c (pre ++ make_lin_entry (t, h) (@ls_lini F (enq v)) :: post) -> In e (pre ++ post) ->
      lin_state F e = @ls_lini F (enq v0) -> lin_tid F e <> t.
    Proof.
      intros Hw He Hs Ht. destruct e as [te he se]. cbn in Hs, Ht. subst te se.
      assert (Hin : In (make_lin_entry (t, he) (@ls_lini F (enq v0)))
                      (pre ++ make_lin_entry (t, h) (@ls_lini F (enq v)) :: post))
        by (apply in_mid; right; exact He).
      pose proof (kw_uniq _ _ Hw t he h v0 v Hin (proj2 (in_mid _ _ _ _) (or_introl eq_refl))) as ->.
      exact (nodup_mid_other pre post _ _ (kw_nodup _ _ Hw) He eq_refl).
    Qed.

    Lemma omitted_other (s : @POQueueState A) (Om1 Om2 : VertexId -> bool) t m t0 :
      poq_wf s -> TMap.find t (poq_pending s) = Some m -> t0 <> t ->
      (forall x, x <> m -> Om1 x = Om2 x) -> omitted_b s Om1 t0 = omitted_b s Om2 t0.
    Proof.
      intros Hwf Hf Hne HOm. unfold omitted_b.
      destruct (TMap.find t0 (poq_pending s)) as [m0 |] eqn:Hf0; [| reflexivity].
      apply HOm. intros ->. apply Hne. exact (wf_pending_unique s Hwf t0 t m Hf0 Hf).
    Qed.

    Lemma ready_ph2 (s : @POQueueState A) Om ak t (op : Sig.op (RelaxedSig.effect F)) (post : LinPool F) :
      invocation_ready t op post ->
      (forall e (v : A), In e post -> lin_tid F e = t -> lin_state F e = @ls_lini F (enq v) ->
         omitted_b s Om t = true -> RelaxedSig.semi_independent F (enq v) op) ->
      (forall e, In e post -> lin_tid F e = t -> lin_state F e = @ls_lini F deq -> is_ak ak (lin_key e) = false) ->
      Forall (fun e => older_entry_allows_invocation t op (ph2 s Om ak e)) post.
    Proof.
      intros Hr H1 H2. unfold invocation_ready in Hr. rewrite Forall_forall in Hr |- *. intros e He.
      apply allows_ph2; [exact (Hr e He) | intros Ht v Hs; exact (H1 e v He Ht Hs) | intros Ht Hs; exact (H2 e He Ht Hs)].
    Qed.

    Lemma vf2_inv_step t (h : handle F) (o : Sig.op (RelaxedSig.effect F)) (r : Sig.ar o) q q' recs :
      δQ A q o r q' ->
      RelaxedLTSSpec.Step VF2 (Build_ThreadEvent t (InvEv h o)) (q, recs) (q', @Build_Op F (t, h) o r :: recs).
    Proof. intros Hd. left. cbn. exists r, q'. split; [exact Hd | reflexivity]. Qed.

    Lemma vf2_abandon t (h : handle F) q recs :
      RelaxedLTSSpec.Step VF2 (Build_ThreadEvent t (@InvEv F h deq)) (q, recs) (q, recs).
    Proof. right. cbn. split; reflexivity. Qed.

    Lemma vf2_ret_step t (h : handle F) (o : Sig.op (RelaxedSig.effect F)) (r : Sig.ar o) q P1 P2 :
      RelaxedLTSSpec.Step VF2 (Build_ThreadEvent t (ResEv h o r)) (q, P1 ++ @Build_Op F (t, h) o r :: P2) (q, P1 ++ P2).
    Proof. left. cbn. exists P1, P2. split; reflexivity. Qed.

    (** *** Linearizing pending enqueues *)

    Lemma lin_one (s : @POQueueState A) (pool : LinPool F) (Om1 Om2 : VertexId -> bool) m qa recsa :
      KWf (KReady s) pool -> poq_pending_vertex s m -> Om1 m = true ->
      (forall x, Om2 x = if Nat.eqb x m then false else Om1 x) ->
      exists v r, poq_vertices s m = Some v /\ owner_rec s m pool = Some r /\
        poss_step VF2 (@PossOk F VF2 (qa, recsa) (map (ph2 s Om1 None) pool))
                      (@PossOk F VF2 (qa ++ [v], r :: recsa) (map (ph2 s Om2 None) pool)).
    Proof.
      intros Hw (t & Hf) HOm1 HOm2.
      pose proof (kw_poq _ _ Hw) as Hwf. cbn [kpayload] in Hwf.
      destruct (owner_of_pending (KReady s) pool t m Hw Hf) as (h & v & Hin & Hv & Ho).
      exists v, (@Build_Op F (t, h) (enq v) tt). split; [exact Hv |]. split; [exact Ho |].
      apply in_split in Hin as (pre & post & Hpool).
      assert (Hw' : KWf (KReady s) (pre ++ make_lin_entry (t, h) (@ls_lini F (enq v)) :: post))
        by (rewrite <- Hpool; exact Hw).
      pose proof (kw_ready _ _ Hw') as Hrd. pose proof (kw_nodup _ _ Hw') as Hnd.
      rewrite Hpool.
      assert (Hagree : forall e, In e (pre ++ post) -> ph2 s Om1 None e = ph2 s Om2 None e).
      { intros e He. apply ph2_agree; [| intros _; reflexivity].
        intros v0 Hs. apply (omitted_other s Om1 Om2 t m _ Hwf Hf).
        - exact (enq_other_tid _ pre post t h v e v0 Hw' He Hs).
        - intros x Hx. rewrite HOm2. apply Nat.eqb_neq in Hx. rewrite Hx. reflexivity. }
      apply (ps_inv VF2 t h (enq v)).
      - apply liu_map.
        + apply ph2_key.
        + exact (nodup_mid_pre pre post _ Hnd).
        + rewrite ph2_lini_enq. cbn [fst]. unfold omitted_b. rewrite Hf, HOm1. reflexivity.
        + rewrite ph2_lini_enq. cbn [fst]. unfold omitted_b. rewrite Hf, HOm2, Nat.eqb_refl. reflexivity.
        + intros e He. apply Hagree. apply in_or_app. left. exact He.
        + intros e He. apply Hagree. apply in_or_app. right. exact He.
        + apply ready_ph2.
          * exact (ready_at pre post _ Hrd eq_refl).
          * intros e v0 He Ht Hs. exfalso. refine (enq_other_tid _ pre post t h v e v0 Hw' _ Hs Ht).
            apply in_or_app. right. exact He.
          * intros; reflexivity.
      - apply vf2_inv_step. reflexivity.
    Qed.

    Lemma lin_all (s : @POQueueState A) (pool : LinPool F) L :
      KWf (KReady s) pool -> NoDup L -> (forall m, In m L -> poq_pending_vertex s m) ->
      forall (Om1 Om2 : VertexId -> bool) qa recsa qL,
      (forall m, In m L -> Om1 m = true) ->
      (forall x, Om2 x = if inb x L then false else Om1 x) ->
      values_of s L qL ->
      poss_steps VF2 (@PossOk F VF2 (qa, recsa) (map (ph2 s Om1 None) pool))
                     (@PossOk F VF2 (qa ++ qL, recs_fn s pool L ++ recsa) (map (ph2 s Om2 None) pool)).
    Proof.
      intros Hw. induction L as [| m L IH]; intros Hnd Hp Om1 Om2 qa recsa qL H1 H2 Hq.
      - unfold values_of in Hq. inversion Hq; subst. rewrite app_nil_r.
        assert (Hmap : map (ph2 s Om1 None) pool = map (ph2 s Om2 None) pool).
        { apply map_ext. intros e. apply ph2_agree; [| intros; reflexivity].
          intros v _. unfold omitted_b. destruct (TMap.find (lin_tid F e) (poq_pending s)); [| reflexivity].
          rewrite H2. reflexivity. }
        rewrite Hmap. apply rt_refl.
      - apply NoDup_cons_iff in Hnd as [Hni Hnd].
        destruct (values_of_cons_inv s m L qL Hq) as (v & qL' & -> & Hv & HqL').
        destruct (lin_one s pool Om1 (fun x => if Nat.eqb x m then false else Om1 x) m qa recsa Hw
                    (Hp m (or_introl eq_refl)) (H1 m (or_introl eq_refl)) (fun x => eq_refl))
          as (v' & r & Hv' & Ho & Hstep).
        rewrite Hv in Hv'. injection Hv' as <-.
        eapply rt_trans; [apply rt_step; exact Hstep |].
        replace (qa ++ v :: qL') with ((qa ++ [v]) ++ qL') by (rewrite <- app_assoc; reflexivity).
        replace (recs_fn s pool (m :: L) ++ recsa) with (recs_fn s pool L ++ r :: recsa).
        + apply IH; [exact Hnd | intros x Hx; exact (Hp x (or_intror Hx)) | | | exact HqL'].
          * intros x Hx. destruct (Nat.eqb x m) eqn:E.
            -- apply Nat.eqb_eq in E. subst. contradiction.
            -- exact (H1 x (or_intror Hx)).
          * intros x. rewrite H2. unfold inb. cbn [existsb].
            destruct (Nat.eqb x m); cbn; [destruct (existsb (Nat.eqb x) L); reflexivity | reflexivity].
        + change (m :: L) with ([m] ++ L). rewrite recs_fn_app, recs_fn_one. unfold rec_list. rewrite Ho.
          rewrite <- app_assoc. reflexivity.
    Qed.

    (** Every vertex ordered after the new vertex of an [enq-inv] is pending. *)
    Lemma after_new_pending (s : @POQueueState A) t (v : A) N1 N2 :
      poq_wf s -> TMap.find t (poq_pending s) = None ->
      NoDup (N1 ++ poq_next s :: N2) ->
      ecompat (poq_edges (poq_start_enq t v s)) (N1 ++ poq_next s :: N2) ->
      (forall m, In m (N1 ++ poq_next s :: N2) -> poq_live (poq_start_enq t v s) m) ->
      forall m, In m N2 -> poq_pending_vertex s m.
    Proof.
      intros Hwf Hidle Hnd Hc Hl m Hm.
      apply NNPP. intros Hnp.
      assert (Hmn : m <> poq_next s).
      { intros ->. apply NoDup_remove_2 in Hnd. apply Hnd. apply in_or_app. right. exact Hm. }
      assert (Hlive : poq_live s m).
      { specialize (Hl m (in_or_app _ _ _ (or_intror (in_cons _ _ _ Hm)))).
        apply (poq_start_enq_live t v s m Hwf) in Hl as [Heq | Hl]; [contradiction | exact Hl]. }
      apply (ecompat_app_after _ N1 (poq_next s) N2 Hc m Hm).
      apply poq_start_enq_edges. right. split; [reflexivity |]. split; [exact (proj1 Hlive) | exact Hnp].
    Qed.

    Lemma owner_rec_enq_inv (s : @POQueueState A) (pool pool' : LinPool F) t (h : handle F) (v : A) m :
      KWf (KReady s) pool -> TMap.find t (poq_pending s) = None ->
      lin_invoke_update t h (@enq A v) pool pool' -> m <> poq_next s ->
      owner_rec s m pool = owner_rec (poq_start_enq t v s) m pool'.
    Proof.
      intros Hw Hidle Hu Hm.
      pose proof (kwf_enq_inv s pool pool' t h v Hw Hidle Hu) as Hw'.
      apply (owner_rec_ext (KReady s) pool (KReady (poq_start_enq t v s)) pool' m Hw Hw').
      destruct (liu_split _ _ _ _ _ Hu) as (pre & post & -> & -> & _ & _).
      intros r. cbn [kpayload]. unfold OwnRec. split.
      - intros (t0 & h0 & v0 & Hin & Hf & ->). exists t0, h0, v0.
        apply in_mid in Hin as [Heq | Hin]; [apply make_lin_entry_inj in Heq as [_ Heq]; discriminate |].
        split; [apply in_mid; right; exact Hin |]. split; [| reflexivity].
        unfold poq_start_enq; cbn [poq_pending]. rewrite TMap.gso; [exact Hf |]. intros ->. congruence.
      - intros (t0 & h0 & v0 & Hin & Hf & ->). exists t0, h0, v0.
        unfold poq_start_enq in Hf; cbn [poq_pending] in Hf.
        apply find_add_inv in Hf as [[_ Heq] | [Hne Hf]]; [congruence |].
        apply in_mid in Hin as [Heq | Hin].
        + apply make_lin_entry_inj in Heq as [Hk _]. apply (f_equal fst) in Hk. cbn in Hk. contradiction.
        + split; [apply in_mid; right; exact Hin | split; [exact Hf | reflexivity]].
    Qed.

    Lemma owner_rec_enq_res (s : @POQueueState A) (pool pool' : LinPool F) t (h : handle F) (v : A) n m :
      KWf (KReady s) pool -> TMap.find t (poq_pending s) = Some n ->
      lin_update (t, h) (@ls_lini F (enq v)) (@ls_linr F (enq v) tt) pool pool' -> m <> n ->
      owner_rec s m pool = owner_rec (poq_finish_enq t s) m pool'.
    Proof.
      intros Hw Hf Hu Hm.
      pose proof (kwf_enq_res s pool pool' t h v n Hw Hf Hu) as Hw'.
      apply (owner_rec_ext (KReady s) pool (KReady (poq_finish_enq t s)) pool' m Hw Hw').
      destruct (lu_split _ _ _ _ _ Hu) as (pre & post & -> & -> & _).
      intros r. cbn [kpayload]. unfold OwnRec. split.
      - intros (t0 & h0 & v0 & Hin & Hf0 & ->). exists t0, h0, v0.
        assert (Ht0 : t0 <> t) by (intros ->; congruence).
        apply in_mid in Hin as [Heq | Hin].
        + apply make_lin_entry_inj in Heq as [Hk _]. apply (f_equal fst) in Hk. cbn in Hk. contradiction.
        + split; [apply in_mid; right; exact Hin |]. split; [| reflexivity].
          unfold poq_finish_enq; cbn [poq_pending]. rewrite TMap.gro; [exact Hf0 | exact Ht0].
      - intros (t0 & h0 & v0 & Hin & Hf0 & ->). exists t0, h0, v0.
        unfold poq_finish_enq in Hf0; cbn [poq_pending] in Hf0. apply find_remove_inv in Hf0 as [Hne Hf0].
        apply in_mid in Hin as [Heq | Hin]; [apply make_lin_entry_inj in Heq as [_ Heq]; discriminate |].
        split; [apply in_mid; right; exact Hin | split; [exact Hf0 | reflexivity]].
    Qed.

    Lemma agree_enq_inv (s : @POQueueState A) t (h : handle F) (v : A) (pre post : LinPool F) e
        (Om Om2 : VertexId -> bool) ak :
      KWf (KReady s) (pre ++ make_lin_entry (t, h) (@ls_inv F (enq v)) :: post) ->
      TMap.find t (poq_pending s) = None ->
      (forall m, poq_is_vertex s m -> Om m = Om2 m) ->
      In e (pre ++ post) ->
      ph2 s Om ak e = ph2 (poq_start_enq t v s) Om2 ak e.
    Proof.
      intros Hw Hidle HOm He. apply ph2_agree; [| intros _; reflexivity].
      intros v0 Hs. destruct e as [t0 h0 st0]. cbn in Hs. subst st0. cbn [lin_tid].
      destruct (kw_enq _ _ Hw t0 h0 v0 (proj2 (in_mid _ _ _ _) (or_intror He))) as (m0 & Hf0 & Hv0).
      cbn [kpayload] in Hf0, Hv0.
      assert (Ht0 : t0 <> t) by (intros ->; congruence).
      unfold omitted_b, poq_start_enq. cbn [poq_pending]. rewrite TMap.gso by exact Ht0. rewrite Hf0.
      apply HOm. unfold poq_is_vertex. rewrite Hv0. discriminate.
    Qed.

    Lemma agree_enq_res (s : @POQueueState A) (pre post : LinPool F) t (h : handle F) (v : A) e Om ak :
      KWf (KReady s) (pre ++ make_lin_entry (t, h) (@ls_lini F (enq v)) :: post) ->
      In e (pre ++ post) -> ph2 s Om ak e = ph2 (poq_finish_enq t s) Om ak e.
    Proof.
      intros Hw He. apply ph2_agree; [| intros _; reflexivity].
      intros v0 Hs. pose proof (enq_other_tid _ pre post t h v e v0 Hw He Hs) as Ht.
      unfold omitted_b, poq_finish_enq. cbn [poq_pending]. rewrite TMap.gro by exact Ht. reflexivity.
    Qed.

    (** *** Backward matching, one case per step of [POQueueRDK] *)

    (** [deq-inv] into the atomic state: the [VFQ] dequeue stays in phase
        [ls_inv] until the response. *)
    Lemma back_deq_atomic (s : @POQueueState A) (pool pool' : LinPool F) t (h : handle F) p2' :
      KWf (KReady s) pool -> lin_invoke_update t h (@deq A) pool pool' ->
      Lin (@PossOk F VF1 (KAtomic s (t, h)) pool') p2' -> Lin (@PossOk F VF1 (KReady s) pool) p2'.
    Proof.
      intros Hw Hu (Om & N & HOm & Ht & q & Hq & ->). exists Om, N.
      split; [exact HOm |]. split; [exact Ht |]. exists q. split; [exact Hq |]. cbn [kpayload kakey] in *.
      pose proof (kw_nodup _ _ (kwf_deq_upd s pool pool' t h (KAtomic s (t, h)) Hw Hu (or_intror eq_refl))) as Hnd'.
      destruct (liu_split _ _ _ _ _ Hu) as (pre & post & -> & -> & Hn & _).
      assert (Hrec : recs_fn s (pre ++ make_lin_entry (t, h) (@ls_inv F deq) :: post) N =
                     recs_fn s (pre ++ make_lin_entry (t, h) (@ls_lini F deq) :: post) N).
      { apply recs_fn_ext. intros m _. rewrite !owner_rec_skip by (intros v0; discriminate). reflexivity. }
      assert (Hmap : map (ph2 s Om None) (pre ++ make_lin_entry (t, h) (@ls_inv F deq) :: post) =
                     map (ph2 s Om (Some (t, h))) (pre ++ make_lin_entry (t, h) (@ls_lini F deq) :: post)).
      { apply map_mid_eq.
        - rewrite ph2_inv, ph2_lini_deq. unfold is_ak. rewrite key_eqb_refl. reflexivity.
        - intros e He. apply ph2_agree; [intros; reflexivity |]. intros _.
          exact (eq_sym (is_ak_other pre post _ _ e Hnd' (in_or_app _ _ _ (or_introl He)))).
        - intros e He. apply ph2_agree; [intros; reflexivity |]. intros _.
          exact (eq_sym (is_ak_other pre post _ _ e Hnd' (in_or_app _ _ _ (or_intror He)))). }
      rewrite Hrec, Hmap. reflexivity.
    Qed.

    (** [deq-inv] of a dead dequeue: the [VFQ] dequeue is abandoned. *)
    Lemma back_deq_dead (s : @POQueueState A) (pool pool' : LinPool F) t (h : handle F) p2' :
      KWf (KReady s) pool -> lin_invoke_update t h (@deq A) pool pool' ->
      Lin (@PossOk F VF1 (KReady s) pool') p2' ->
      exists p2, Lin (@PossOk F VF1 (KReady s) pool) p2 /\ poss_step VF2 p2 p2'.
    Proof.
      intros Hw Hu (Om & N & HOm & Ht & q & Hq & ->). cbn [kpayload kakey] in *.
      destruct (liu_split _ _ _ _ _ Hu) as (pre & post & Hpool & Hpool' & Hn & Hr).
      exists (@PossOk F VF2 (q, recs_fn s pool N) (map (ph2 s Om None) pool)). split.
      - exists Om, N. split; [exact HOm |]. split; [exact Ht |]. exists q. split; [exact Hq | reflexivity].
      - assert (Erec : recs_fn s pool N = recs_fn s pool' N).
        { apply recs_fn_ext. intros m _. rewrite Hpool, Hpool', !owner_rec_skip by (intros v0; discriminate).
          reflexivity. }
        rewrite Erec. apply (ps_inv VF2 t h deq).
        + rewrite Hpool, Hpool'. apply liu_map.
          * apply ph2_key.
          * exact Hn.
          * rewrite ph2_inv. reflexivity.
          * rewrite ph2_lini_deq. reflexivity.
          * intros; reflexivity.
          * intros; reflexivity.
          * apply ready_ph2; [exact Hr | intros; exact I | intros; reflexivity].
        + apply vf2_abandon.
    Qed.

    (** [enq-inv]: the new enqueue and the pending enqueues ordered after
        it are linearized together. *)
    Lemma back_enq_inv (s : @POQueueState A) (pool pool' : LinPool F) t (h : handle F) (v : A) p2' :
      KWf (KReady s) pool -> TMap.find t (poq_pending s) = None ->
      lin_invoke_update t h (@enq A v) pool pool' ->
      Lin (@PossOk F VF1 (KReady (poq_start_enq t v s)) pool') p2' ->
      exists p2, Lin (@PossOk F VF1 (KReady s) pool) p2 /\ poss_steps VF2 p2 p2'.
    Proof.
      intros Hw Hidle Hu (Om' & N' & HOm' & (HndN & HcN & HmN) & q' & Hq' & ->).
      cbn [kpayload kakey] in *.
      pose proof (kwf_enq_inv s pool pool' t h v Hw Hidle Hu) as Hw'.
      pose proof (kw_poq _ _ Hw) as Hwf. cbn [kpayload] in Hwf.
      assert (Hpt' : TMap.find t (poq_pending (poq_start_enq t v s)) = Some (poq_next s)) by apply TMap.gss.
      assert (Hnv : ~ poq_is_vertex s (poq_next s)) by exact (poq_next_not_vertex s Hwf).
      assert (Hvert : forall m, m <> poq_next s -> poq_vertices (poq_start_enq t v s) m = poq_vertices s m)
        by (intros m Hm; apply poq_start_enq_vertices; exact Hm).
      assert (Hown : forall m, m <> poq_next s -> owner_rec s m pool = owner_rec (poq_start_enq t v s) m pool')
        by (intros m Hm; exact (owner_rec_enq_inv s pool pool' t h v m Hw Hidle Hu Hm)).
      assert (Hpend' : forall m, poq_pending_vertex (poq_start_enq t v s) m <-> m = poq_next s \/ poq_pending_vertex s m)
        by (intros m; apply poq_start_enq_pending_vertex; exact Hidle).
      assert (Hlive' : forall m, poq_live (poq_start_enq t v s) m <-> m = poq_next s \/ poq_live s m)
        by (intros m; apply poq_start_enq_live; exact Hwf).
      assert (Hin' : In (make_lin_entry (t, h) (@ls_lini F (enq v))) pool').
      { destruct (liu_split _ _ _ _ _ Hu) as (pre & post & _ & -> & _ & _). apply in_mid. left. reflexivity. }
      destruct (liu_split _ _ _ _ _ Hu) as (pre & post & Hpool & Hpool' & Hn & Hr).
      assert (Hwp : KWf (KReady s) (pre ++ make_lin_entry (t, h) (@ls_inv F (enq v)) :: post))
        by (rewrite <- Hpool; exact Hw).
      destruct (Om' (poq_next s)) eqn:Hon.
      - (* the new enqueue is not linearized yet *)
        set (Om := fun m => Om' m && negb (Nat.eqb m (poq_next s))).
        assert (HOmv : forall m, poq_is_vertex s m -> Om m = Om' m).
        { intros m Hm. unfold Om. assert (Hmn : m <> poq_next s) by (intros ->; contradiction).
          apply Nat.eqb_neq in Hmn. rewrite Hmn. apply andb_true_r. }
        exists (@PossOk F VF2 (q', recs_fn s pool N') (map (ph2 s Om None) pool)). split.
        + exists Om, N'. split; [| split; [| exists q'; split; [| reflexivity]]].
          * intros m Hm. unfold Om in Hm. apply andb_true_iff in Hm as [Hm1 Hm2].
            apply negb_true_iff, Nat.eqb_neq in Hm2.
            apply HOm' in Hm1. apply Hpend' in Hm1 as [Heq | Hm1]; [contradiction | exact Hm1].
          * split; [exact HndN |]. split; [exact (ecompat_mono _ _ N' (fun x y Hxy => or_introl Hxy) HcN) |].
            intros m. rewrite HmN, Hlive'. split.
            -- intros [[-> | Hl] Hf]; [congruence |]. split; [exact Hl |]. rewrite (HOmv m (proj1 Hl)). exact Hf.
            -- intros [Hl Hf]. split; [right; exact Hl |]. rewrite <- (HOmv m (proj1 Hl)). exact Hf.
          * apply (values_of_same (poq_start_enq t v s) s); [| exact Hq'].
            intros m Hm. apply Hvert. intros ->. apply HmN in Hm as [_ Hm]. congruence.
        + assert (Hrec : recs_fn s pool N' = recs_fn (poq_start_enq t v s) pool' N').
          { apply recs_fn_ext. intros m Hm. apply Hown. intros ->. apply HmN in Hm as [_ Hm]. congruence. }
          assert (Hmap : map (ph2 s Om None) pool = map (ph2 (poq_start_enq t v s) Om' None) pool').
          { rewrite Hpool, Hpool'. apply map_mid_eq.
            - rewrite ph2_inv, ph2_lini_enq. cbn [fst]. unfold omitted_b. rewrite Hpt', Hon. reflexivity.
            - intros e He. exact (agree_enq_inv s t h v pre post e Om Om' None Hwp Hidle HOmv (in_or_app _ _ _ (or_introl He))).
            - intros e He. exact (agree_enq_inv s t h v pre post e Om Om' None Hwp Hidle HOmv (in_or_app _ _ _ (or_intror He))). }
          rewrite Hrec, Hmap. apply rt_refl.
      - (* the new enqueue is linearized, after the vertices of [N1] *)
        assert (HnN : In (poq_next s) N').
        { apply HmN. split; [apply Hlive'; left; reflexivity | exact Hon]. }
        apply in_split in HnN as (N1 & N2 & HN'). subst N'.
        assert (HN2p : forall m, In m N2 -> poq_pending_vertex s m).
        { apply (after_new_pending s t v N1 N2 Hwf Hidle HndN HcN). intros m Hm. apply HmN in Hm as [Hm _]. exact Hm. }
        assert (Hnd12 : NoDup (N1 ++ N2)) by exact (NoDup_remove_1 _ _ _ HndN).
        assert (HnN12 : ~ In (poq_next s) (N1 ++ N2)) by exact (NoDup_remove_2 _ _ _ HndN).
        assert (HnN1 : ~ In (poq_next s) N1) by (intros H; apply HnN12; apply in_or_app; left; exact H).
        assert (HnN2 : ~ In (poq_next s) N2) by (intros H; apply HnN12; apply in_or_app; right; exact H).
        destruct (values_of_app_inv _ N1 (poq_next s :: N2) q' Hq') as (q1 & q2' & -> & Hq1 & Hq2').
        destruct (values_of_cons_inv _ _ _ _ Hq2') as (vn & q2 & -> & Hvn & Hq2).
        rewrite (poq_start_enq_vertex_new t v s) in Hvn. injection Hvn as <-.
        set (Om := fun m => Om' m || inb m N2).
        assert (HOmn : Om (poq_next s) = false).
        { unfold Om. rewrite Hon. cbn. apply inb_false. exact HnN2. }
        exists (@PossOk F VF2 (q1, recs_fn s pool N1) (map (ph2 s Om None) pool)). split.
        + exists Om, N1. split; [| split; [| exists q1; split; [| reflexivity]]].
          * intros m Hm. unfold Om in Hm. apply orb_true_iff in Hm as [Hm | Hm].
            -- pose proof (HOm' m Hm) as Hp. apply Hpend' in Hp as [Heq | Hp]; [| exact Hp].
               subst m. congruence.
            -- apply inb_iff in Hm. exact (HN2p m Hm).
          * split; [exact (NoDup_app_remove_r _ _ Hnd12) |]. split.
            -- apply ecompat_app_inv_l in HcN. exact (ecompat_mono _ _ N1 (fun x y Hxy => or_introl Hxy) HcN).
            -- intros m. split.
               ++ intros Hm. assert (Hm' : In m (N1 ++ poq_next s :: N2)) by (apply in_or_app; left; exact Hm).
                  apply HmN in Hm' as [Hl Hf].
                  apply Hlive' in Hl as [Heq | Hl]; [subst m; contradiction |]. split; [exact Hl |].
                  unfold Om. rewrite Hf. cbn. apply inb_false. intros Hm2. exact (nodup_app_disj N1 N2 m Hnd12 Hm Hm2).
               ++ intros [Hl Hf]. unfold Om in Hf. apply orb_false_iff in Hf as [Hf1 Hf2]. apply inb_false in Hf2.
                  assert (Hm' : In m (N1 ++ poq_next s :: N2))
                    by (apply HmN; split; [apply Hlive'; right; exact Hl | exact Hf1]).
                  apply in_app_or in Hm' as [Hm' | [Heq | Hm']]; [exact Hm' | | contradiction].
                  subst m. exfalso. exact (Hnv (proj1 Hl)).
          * apply (values_of_same (poq_start_enq t v s) s); [| exact Hq1].
            intros m Hm. apply Hvert. intros ->. contradiction.
        + (* step 1: the enqueue of [t]; step 2: the pending enqueues of [N2] *)
          assert (Hstep1 : poss_step VF2 (@PossOk F VF2 (q1, recs_fn s pool N1) (map (ph2 s Om None) pool))
                             (@PossOk F VF2 (q1 ++ [v], @Build_Op F (t, h) (enq v) tt :: recs_fn s pool N1)
                                (map (ph2 (poq_start_enq t v s) Om None) pool'))).
          { apply (ps_inv VF2 t h (enq v)).
            - rewrite Hpool, Hpool'. apply liu_map.
              + apply ph2_key.
              + exact Hn.
              + rewrite ph2_inv. reflexivity.
              + rewrite ph2_lini_enq. cbn [fst]. unfold omitted_b. rewrite Hpt', HOmn. reflexivity.
              + intros e He. exact (agree_enq_inv s t h v pre post e Om Om None Hwp Hidle (fun _ _ => eq_refl)
                                      (in_or_app _ _ _ (or_introl He))).
              + intros e He. exact (agree_enq_inv s t h v pre post e Om Om None Hwp Hidle (fun _ _ => eq_refl)
                                      (in_or_app _ _ _ (or_intror He))).
              + apply ready_ph2; [exact Hr | | intros; reflexivity].
                intros e v0 He Ht Hs. exfalso.
                assert (Hin : In (make_lin_entry (t, lin_handle F e) (@ls_lini F (enq v0)))
                                (pre ++ make_lin_entry (t, h) (@ls_inv F (enq v)) :: post)).
                { apply in_mid. right. apply in_or_app. right. rewrite <- Ht, <- Hs. destruct e; exact He. }
                destruct (kw_enq _ _ Hwp t _ v0 Hin) as (m0 & Hf0 & _). cbn [kpayload] in Hf0. congruence.
            - apply vf2_inv_step. reflexivity. }
          eapply rt_trans; [apply rt_step; exact Hstep1 |].
          replace (q1 ++ v :: q2) with ((q1 ++ [v]) ++ q2) by (rewrite <- app_assoc; reflexivity).
          replace (recs_fn (poq_start_enq t v s) pool' (N1 ++ poq_next s :: N2)) with
            (recs_fn (poq_start_enq t v s) pool' N2 ++ @Build_Op F (t, h) (enq v) tt :: recs_fn s pool N1).
          * apply lin_all.
            -- exact Hw'.
            -- exact (NoDup_app_remove_l _ _ Hnd12).
            -- intros m Hm. apply Hpend'. right. exact (HN2p m Hm).
            -- intros m Hm. unfold Om. apply orb_true_iff. right. apply inb_iff. exact Hm.
            -- intros x. destruct (inb x N2) eqn:E.
               ++ apply inb_iff in E. destruct (Om' x) eqn:Ex; [| reflexivity].
                  assert (Hx : In x (N1 ++ poq_next s :: N2)) by (apply in_or_app; right; right; exact E).
                  apply HmN in Hx as [_ Hx]. congruence.
               ++ unfold Om. rewrite E. symmetry. apply orb_false_r.
            -- exact Hq2.
          * rewrite recs_fn_app. change (poq_next s :: N2) with ([poq_next s] ++ N2).
            rewrite recs_fn_app, recs_fn_one. unfold rec_list.
            pose proof (owner_rec_of (KReady (poq_start_enq t v s)) pool' t h v (poq_next s) Hw' Hin' Hpt') as Ho.
            cbn [kpayload] in Ho. rewrite Ho.
            rewrite <- app_assoc. cbn [app]. f_equal. f_equal.
            apply recs_fn_ext. intros m Hm. apply Hown. intros ->. contradiction.
    Qed.

    (** [enq-ret]: the response of a linearized enqueue. *)
    Lemma back_enq_res (s : @POQueueState A) (pool pool' : LinPool F) t (h : handle F) (v : A) n p2' :
      KWf (KReady s) pool -> TMap.find t (poq_pending s) = Some n ->
      lin_update (t, h) (@ls_lini F (enq v)) (@ls_linr F (enq v) tt) pool pool' ->
      Lin (@PossOk F VF1 (KReady (poq_finish_enq t s)) pool') p2' ->
      exists p2, Lin (@PossOk F VF1 (KReady s) pool) p2 /\ poss_step VF2 p2 p2'.
    Proof.
      intros Hw Hf Hu (Om' & N' & HOm' & (HndN & HcN & HmN) & q' & Hq' & ->).
      cbn [kpayload kakey] in *.
      pose proof (kw_poq _ _ Hw) as Hwf. cbn [kpayload] in Hwf.
      destruct (lu_split _ _ _ _ _ Hu) as (pre & post & Hpool & Hpool' & Hn).
      assert (Hin : In (make_lin_entry (t, h) (@ls_lini F (enq v))) pool) by (rewrite Hpool; apply in_mid; left; reflexivity).
      assert (Hwp : KWf (KReady s) (pre ++ make_lin_entry (t, h) (@ls_lini F (enq v)) :: post))
        by (rewrite <- Hpool; exact Hw).
      assert (Hpn : poq_pending_vertex s n) by (exists t; exact Hf).
      assert (Hnp' : ~ poq_pending_vertex (poq_finish_enq t s) n).
      { intros Hp. apply (poq_finish_enq_pending_vertex_iff t s n n Hwf Hf) in Hp as [_ Hp]. apply Hp. reflexivity. }
      assert (Hon : Om' n = false).
      { destruct (Om' n) eqn:E; [| reflexivity]. apply HOm' in E. contradiction. }
      assert (HnN : In n N').
      { apply HmN. split; [| exact Hon]. exact (poq_pending_live s n Hwf Hpn). }
      apply in_split in HnN as (Na & Nb & HN'). subst N'.
      assert (HnN12 : ~ In n (Na ++ Nb)) by exact (NoDup_remove_2 _ _ _ HndN).
      exists (@PossOk F VF2 (q', recs_fn s pool (Na ++ n :: Nb)) (map (ph2 s Om' None) pool)). split.
      - exists Om', (Na ++ n :: Nb). split; [| split; [| exists q'; split; [| reflexivity]]].
        + intros m Hm. apply HOm' in Hm. exact (poq_finish_enq_pending_vertex t s m Hm).
        + split; [exact HndN |]. split; [exact HcN |]. intros m. rewrite HmN. reflexivity.
        + exact Hq'.
      - assert (E1 : recs_fn s pool (Na ++ n :: Nb) =
                     recs_fn s pool Nb ++ @Build_Op F (t, h) (enq v) tt :: recs_fn s pool Na).
        { rewrite recs_fn_app. change (n :: Nb) with ([n] ++ Nb). rewrite recs_fn_app, recs_fn_one. unfold rec_list.
          pose proof (owner_rec_of (KReady s) pool t h v n Hw Hin Hf) as Ho. cbn [kpayload] in Ho.
          rewrite Ho. rewrite <- app_assoc. reflexivity. }
        assert (E2 : recs_fn (poq_finish_enq t s) pool' (Na ++ n :: Nb) = recs_fn s pool Nb ++ recs_fn s pool Na).
        { rewrite recs_fn_app. change (n :: Nb) with ([n] ++ Nb). rewrite recs_fn_app, recs_fn_one. unfold rec_list.
          rewrite (owner_of_nonpending _ pool' n Hnp'). rewrite app_nil_r.
          f_equal; symmetry; apply recs_fn_ext; intros m Hm;
            apply (owner_rec_enq_res s pool pool' t h v n m Hw Hf Hu); intros ->; apply HnN12; apply in_or_app; auto. }
        rewrite E1, E2. apply (ps_ret VF2 t h (enq v) tt).
        + rewrite Hpool, Hpool'. apply lu_map.
          * apply ph2_key.
          * exact Hn.
          * rewrite ph2_lini_enq. cbn [fst]. unfold omitted_b. rewrite Hf, Hon. reflexivity.
          * rewrite ph2_linr. reflexivity.
          * intros e He. exact (agree_enq_res s pre post t h v e Om' None Hwp (in_or_app _ _ _ (or_introl He))).
          * intros e He. exact (agree_enq_res s pre post t h v e Om' None Hwp (in_or_app _ _ _ (or_intror He))).
        + apply vf2_ret_step.
    Qed.

    (** [deq-res]: the dequeue is invoked and answered at once. *)
    Lemma back_deq_res (s : @POQueueState A) (pool pool' : LinPool F) t (h : handle F) (r : A) n p2' :
      KWf (KAtomic s (t, h)) pool -> poq_minimal s n -> poq_complete s n -> poq_vertices s n = Some r ->
      lin_update (t, h) (@ls_lini F deq) (@ls_linr F deq r) pool pool' ->
      Lin (@PossOk F VF1 (KReady (poq_mark_garbage n s)) pool') p2' ->
      exists p2, Lin (@PossOk F VF1 (KAtomic s (t, h)) pool) p2 /\ poss_steps VF2 p2 p2'.
    Proof.
      intros Hw Hmin Hc Hr Hu (Om' & N' & HOm' & (HndN & HcN & HmN) & q' & Hq' & ->).
      cbn [kpayload kakey] in *.
      destruct (lu_split _ _ _ _ _ Hu) as (pre & post & Hpool & Hpool' & Hn).
      pose proof (kw_nodup _ _ Hw) as Hnd. rewrite Hpool in Hnd.
      pose proof (kw_ready _ _ Hw) as Hrd. rewrite Hpool in Hrd.
      assert (HnN : ~ In n N').
      { intros Hm. apply HmN in Hm as [Hl _]. apply poq_mark_garbage_live in Hl as [_ Hl]. apply Hl. reflexivity. }
      assert (Hon : Om' n = false).
      { destruct (Om' n) eqn:E; [| reflexivity]. apply HOm' in E. exfalso. exact (proj2 Hc E). }
      exists (@PossOk F VF2 (r :: q', recs_fn s pool (n :: N')) (map (ph2 s Om' (Some (t, h))) pool)). split.
      - exists Om', (n :: N'). split; [| split; [| exists (r :: q'); split; [| reflexivity]]].
        + exact HOm'.
        + split; [constructor; assumption |]. split.
          * cbn [ecompat]. split; [| exact HcN]. intros m Hm He. apply (proj2 Hmin m He).
            apply HmN in Hm as [Hl _]. apply poq_mark_garbage_live in Hl as [Hl _]. exact Hl.
          * intros m. split.
            -- intros [<- | Hm]; [split; [exact (proj1 Hmin) | exact Hon] |].
               apply HmN in Hm as [Hl Hf]. apply poq_mark_garbage_live in Hl as [Hl _]. split; assumption.
            -- intros [Hl Hf]. destruct (Nat.eq_dec m n) as [-> | Hne]; [left; reflexivity |]. right.
               apply HmN. split; [apply poq_mark_garbage_live; split; assumption | exact Hf].
        + unfold values_of. constructor; [exact Hr | exact Hq'].
      - assert (Erec : recs_fn s pool (n :: N') = recs_fn (poq_mark_garbage n s) pool' N').
        { change (n :: N') with ([n] ++ N'). rewrite recs_fn_app, recs_fn_one. unfold rec_list.
          rewrite (owner_of_nonpending s pool n (proj2 Hc)). rewrite app_nil_r.
          apply recs_fn_ext. intros m _. rewrite (owner_rec_pending s (poq_mark_garbage n s) m pool eq_refl).
          rewrite Hpool, Hpool', !owner_rec_skip by (intros v0; discriminate). reflexivity. }
        rewrite <- Erec.
        eapply rt_trans; apply rt_step.
        + apply (ps_inv VF2 t h deq _ (q', @Build_Op F (t, h) deq r :: recs_fn s pool (n :: N')) _
                   (map (ph2 s Om' None) pool)).
          * rewrite Hpool. apply liu_map.
            -- apply ph2_key.
            -- exact Hn.
            -- rewrite ph2_lini_deq. unfold is_ak. rewrite key_eqb_refl. reflexivity.
            -- rewrite ph2_lini_deq. reflexivity.
            -- intros e He. apply ph2_agree; [intros; reflexivity |]. intros _.
               exact (is_ak_other pre post _ _ e Hnd (in_or_app _ _ _ (or_introl He))).
            -- intros e He. apply ph2_agree; [intros; reflexivity |]. intros _.
               exact (is_ak_other pre post _ _ e Hnd (in_or_app _ _ _ (or_intror He))).
            -- apply ready_ph2.
               ++ exact (ready_at pre post _ Hrd eq_refl).
               ++ intros; exact I.
               ++ intros e He _ _. exact (is_ak_other pre post _ _ e Hnd (in_or_app _ _ _ (or_intror He))).
          * apply vf2_inv_step. reflexivity.
        + apply (ps_ret VF2 t h deq r).
          * rewrite Hpool, Hpool'. apply lu_map.
            -- apply ph2_key.
            -- exact Hn.
            -- rewrite ph2_lini_deq. reflexivity.
            -- rewrite ph2_linr. reflexivity.
            -- intros; reflexivity.
            -- intros; reflexivity.
          * exact (vf2_ret_step t h deq r q' [] _).
    Qed.

    (** Overlay invocation and return. *)
    Lemma back_invoke (c : @KControl A) (pool pool' : LinPool F) t (h : handle F)
        (op : Sig.op (RelaxedSig.effect F)) p2' :
      lin_insert (t, h) (ls_inv op) pool pool' ->
      Lin (@PossOk F VF1 c pool') p2' ->
      exists p2, Lin (@PossOk F VF1 c pool) p2 /\ poss_invoke VF2 t h op p2 p2'.
    Proof.
      intros Hi (Om & N & HOm & Ht & q & Hq & ->).
      inversion Hi as [pool0 Hfresh]; subst.
      exists (@PossOk F VF2 (q, recs_fn (kpayload c) pool N) (map (ph2 (kpayload c) Om (kakey c)) pool)). split.
      - exists Om, N. split; [exact HOm |]. split; [exact Ht |]. exists q. split; [exact Hq | reflexivity].
      - cbn [map]. rewrite ph2_inv.
        replace (recs_fn (kpayload c) (make_lin_entry (t, h) (ls_inv op) :: pool) N) with (recs_fn (kpayload c) pool N)
          by (apply recs_fn_ext; intros; reflexivity).
        constructor. constructor. unfold lin_fresh. rewrite domain_map_ph2. exact Hfresh.
    Qed.

    Lemma back_return (c : @KControl A) (pool pool' : LinPool F) t (h : handle F)
        (op : Sig.op (RelaxedSig.effect F)) (r : Sig.ar op) p2' :
      lin_remove (t, h) (ls_linr op r) pool pool' ->
      Lin (@PossOk F VF1 c pool') p2' ->
      exists p2, Lin (@PossOk F VF1 c pool) p2 /\ poss_return VF2 t h op r p2 p2'.
    Proof.
      intros Hr (Om & N & HOm & Ht & q & Hq & ->).
      destruct (lr_split _ _ _ _ Hr) as (pre & post & -> & -> & Hn).
      exists (@PossOk F VF2 (q, recs_fn (kpayload c) (pre ++ make_lin_entry (t, h) (ls_linr op r) :: post) N)
                (map (ph2 (kpayload c) Om (kakey c)) (pre ++ make_lin_entry (t, h) (ls_linr op r) :: post))). split.
      - exists Om, N. split; [exact HOm |]. split; [exact Ht |]. exists q. split; [exact Hq | reflexivity].
      - replace (recs_fn (kpayload c) (pre ++ make_lin_entry (t, h) (ls_linr op r) :: post) N)
          with (recs_fn (kpayload c) (pre ++ post) N)
          by (apply recs_fn_ext; intros m _; symmetry; apply owner_rec_skip; intros v0; discriminate).
        constructor. rewrite !map_app. cbn [map]. rewrite ph2_linr. apply lr_build.
        rewrite domain_map_ph2. exact Hn.
    Qed.

    (** *** The set refinement *)

    Theorem poqrdk_pref : PRefSet VF1 VF2 Rlin.
    Proof.
      intros p1 D HR. destruct p1 as [c pool |]; [| destruct HR]. destruct HR as [Hw HD].
      split; [| split; [| split]].
      - destruct (lin_nonempty c pool Hw) as (p2 & Hp2). exists p2. apply HD. exact Hp2.
      - intros p2 Hp2. apply HD in Hp2 as (Om & N & _ & _ & q & _ & ->). do 2 eexists. reflexivity.
      - intros p1' Hst Hok. destruct Hst as [owner Hat].
        inversion Hat as [t h op st st' pl pl' Hlin Hlts E1 E2 E3 | t h op ret st st' pl pl' Hlin Hlts E1 E2 E3
                         | t h op st pl Hlin Herr E1 E2 E3 | t h op ret st pl Hlin Herr E1 E2 E3]; subst.
        + exists (Lin (@PossOk F VF1 st' pl')).
          destruct op as [v |]; cbn in Hlts.
          * destruct Hlts as (s & -> & Hidle & ->).
            split; [split; [exact (kwf_enq_inv s pool pl' t h v Hw Hidle Hlin) | intros; reflexivity] |].
            intros p2' Hp2'. destruct (back_enq_inv s pool pl' t h v p2' Hw Hidle Hlin Hp2') as (p2 & Hp2 & Hs).
            exists p2. split; [apply HD; exact Hp2 | exact Hs].
          * destruct Hlts as (s & -> & [-> | ->]).
            -- split; [split; [exact (kwf_deq_upd s pool pl' t h _ Hw Hlin (or_intror eq_refl)) | intros; reflexivity] |].
               intros p2' Hp2'. exists p2'. split; [apply HD; exact (back_deq_atomic s pool pl' t h p2' Hw Hlin Hp2') |].
               apply rt_refl.
            -- split; [split; [exact (kwf_deq_upd s pool pl' t h _ Hw Hlin (or_introl eq_refl)) | intros; reflexivity] |].
               intros p2' Hp2'. destruct (back_deq_dead s pool pl' t h p2' Hw Hlin Hp2') as (p2 & Hp2 & Hs).
               exists p2. split; [apply HD; exact Hp2 | apply rt_step; exact Hs].
        + exists (Lin (@PossOk F VF1 st' pl')).
          destruct op as [v |]; cbn in Hlts.
          * destruct Hlts as (s & n & -> & Hf & ->). destruct ret.
            split; [split; [exact (kwf_enq_res s pool pl' t h v n Hw Hf Hlin) | intros; reflexivity] |].
            intros p2' Hp2'. destruct (back_enq_res s pool pl' t h v n p2' Hw Hf Hlin Hp2') as (p2 & Hp2 & Hs).
            exists p2. split; [apply HD; exact Hp2 | apply rt_step; exact Hs].
          * destruct Hlts as (s & n & -> & Hmin & Hc & Hv & ->).
            split; [split; [exact (kwf_deq_res s pool pl' t h ret n Hw Hc Hlin) | intros; reflexivity] |].
            intros p2' Hp2'. destruct (back_deq_res s pool pl' t h ret n p2' Hw Hmin Hc Hv Hlin Hp2') as (p2 & Hp2 & Hs).
            exists p2. split; [apply HD; exact Hp2 | exact Hs].
        + destruct Hok as (? & ? & Hok). discriminate.
        + destruct Hok as (? & ? & Hok). discriminate.
      - intros e p1' Hov. destruct e as [t [h op | h op r]]; cbn in Hov.
        + inversion Hov as [st pl pl' Hins E1 E2]; subst.
          exists (Lin (@PossOk F VF1 c pl')).
          split; [split; [exact (kwf_invoke c pool pl' t h op Hw Hins) | intros; reflexivity] |].
          intros p2' Hp2'. destruct (back_invoke c pool pl' t h op p2' Hins Hp2') as (p2 & Hp2 & Hi).
          exists p2. split; [apply HD; exact Hp2 |]. exists p2, p2'. split; [apply rt_refl |]. split; [exact Hi | apply rt_refl].
        + inversion Hov as [st pl pl' Hrem E1 E2]; subst.
          exists (Lin (@PossOk F VF1 c pl')).
          split; [split; [exact (kwf_return c pool pl' t h op r Hw Hrem) | intros; reflexivity] |].
          intros p2' Hp2'. destruct (back_return c pool pl' t h op r p2' Hrem Hp2') as (p2 & Hp2 & Hi).
          exists p2. split; [apply HD; exact Hp2 |]. exists p2, p2'. split; [apply rt_refl |]. split; [exact Hi | apply rt_refl].
    Qed.

    Lemma poqrdk_pref_init : Rlin (@PossOk F VF1 poqk_init []) (fun p => p = @PossOk F VF2 ([], []) []).
    Proof.
      split.
      - constructor; cbn [kpayload poqk_init].
        + exact empty_poqueue_state_wf.
        + apply NoDup_nil.
        + intros t h v [].
        + intros t n Hf. assert (E : TMap.find t (TMap.empty VertexId) = None) by apply TMap.gempty.
          change (TMap.find t (poq_pending empty_poqueue_state)) with (TMap.find t (TMap.empty VertexId)) in Hf.
          congruence.
        + intros t h h' v v' [].
        + intros s k Hk. discriminate.
        + exact I.
      - intros p2. split.
        + intros ->. exists (fun _ => false), []. split; [intros m Hm; discriminate |]. split.
          * split; [apply NoDup_nil |]. split; [exact I |]. intros n. split; [intros [] |].
            intros [[Hv _] _]. exfalso. apply Hv. reflexivity.
          * exists []. split; [constructor | reflexivity].
        + intros (Om & N & HOm & (HndN & HcN & HmN) & q & Hq & ->).
          destruct N as [| n N].
          * unfold values_of in Hq. inversion Hq; subst. reflexivity.
          * exfalso. destruct (proj1 (HmN n) (or_introl eq_refl)) as [[Hv _] _]. apply Hv. reflexivity.
    Qed.

    (** *** Consequences for every module simulated by [POQueueRDK] *)

    Corollary poqrdk_complin {E : RelaxedSig.t} (VE : LTS E) (M : RelaxedModuleImpl E F)
        (S1 : @TaggedModuleConfig E F VE -> Poss VF1 -> Prop) (σ0 : State VE) :
      GSimRel VE VF1 M S1 -> S1 (initial_tagged_module VE σ0) (@PossOk F VF1 poqk_init []) ->
      RCompLin M VE σ0 VF2 ([], []).
    Proof.
      intros HS H1.
      exact (gsim_refine_complin_eia VE VF1 M (δQ A) (fun o => o = deq) Rlin S1 σ0 poqk_init [] _
               HS poqrdk_pref H1 poqrdk_pref_init (fun p Hp => Hp)).
    Qed.

    Theorem poqrdk_rel_lin {E : RelaxedSig.t} (VE : LTS E) (M : RelaxedModuleImpl E F)
        (S1 : @TaggedModuleConfig E F VE -> Poss VF1 -> Prop) (σ0 : State VE) :
      GSimRel VE VF1 M S1 -> S1 (initial_tagged_module VE σ0) (@PossOk F VF1 poqk_init []) ->
      forall s, MTraces VE M σ0 s -> PrefixView.complete s ->
        rel_lin (@PrefixView.sel F) s (RelaxedSig.semi_independent F) (νQ A).
    Proof.
      intros HS H1.
      exact (gsim_refine_rel_lin_eia VE VF1 M (δQ A) (fun o => o = deq) Rlin S1 σ0 poqk_init [] _
               HS poqrdk_pref H1 poqrdk_pref_init (fun p Hp => Hp)).
    Qed.
  End Refinement.

  (** ** Part 3b: why a set, and why abandoned dequeues *)

  (** *** No refinement into single possibilities

      Two enqueues [enq a] (thread 1) and [enq b] (thread 2) overlap and
      both return; then a dequeue may return either value in [POQueueRDK].
      A [VFQ] possibility in which both enqueues have returned has both
      values in its queue, in one order, and its dequeue returns the head.
      So no refinement whose sets have at most one element exists. *)

  Lemma step_nil_pool {F : RelaxedSig.t} (VF : LTS F) (v : State VF) p : ~ poss_step VF (@PossOk F VF v []) p.
  Proof.
    intros [o Ho]. inversion Ho; subst.
    - inversion Hlin.
    - inversion Hlin.
    - inversion Hlin.
    - destruct Hlin.
  Qed.

  Section NoSingleton.
    Context {A : Type} (a b : A) (Hab : a <> b).

    Local Abbreviation F := (FQ A).
    Local Abbreviation VF1 := (@POQueueRDK A).
    Local Abbreviation VF2 := (VFQ A).

    Local Abbreviation k1 := ((1%positive, 0) : CallKey F).
    Local Abbreviation k2 := ((2%positive, 0) : CallKey F).
    Local Abbreviation k3 := ((3%positive, 0) : CallKey F).

    Definition ns_e1 : ThreadEvent F := Build_ThreadEvent 1%positive (@InvEv F 0 (enq a)).
    Definition ns_e2 : ThreadEvent F := Build_ThreadEvent 2%positive (@InvEv F 0 (enq b)).
    Definition ns_e3 : ThreadEvent F := Build_ThreadEvent 1%positive (@ResEv F 0 (enq a) tt).
    Definition ns_e4 : ThreadEvent F := Build_ThreadEvent 2%positive (@ResEv F 0 (enq b) tt).
    Definition ns_e5 : ThreadEvent F := Build_ThreadEvent 3%positive (@InvEv F 0 deq).
    Definition ns_e6 (x : A) : ThreadEvent F := Build_ThreadEvent 3%positive (@ResEv F 0 deq x).

    Definition ns_s0 : @POQueueState A := empty_poqueue_state.
    Definition ns_s1 : @POQueueState A := poq_start_enq 1%positive a ns_s0.
    Definition ns_s2 : @POQueueState A := poq_start_enq 2%positive b ns_s1.
    Definition ns_s3 : @POQueueState A := poq_finish_enq 1%positive ns_s2.
    Definition ns_s4 : @POQueueState A := poq_finish_enq 2%positive ns_s3.

    Definition ns_P0 : Poss VF1 := @PossOk F VF1 (KReady ns_s0) [].
    Definition ns_P1 : Poss VF1 := @PossOk F VF1 (KReady ns_s1) [make_lin_entry k1 (@ls_lini F (enq a))].
    Definition ns_P2 : Poss VF1 :=
      @PossOk F VF1 (KReady ns_s2) [make_lin_entry k2 (@ls_lini F (enq b)); make_lin_entry k1 (@ls_lini F (enq a))].
    Definition ns_P3 : Poss VF1 := @PossOk F VF1 (KReady ns_s3) [make_lin_entry k2 (@ls_lini F (enq b))].
    Definition ns_P4 : Poss VF1 := @PossOk F VF1 (KReady ns_s4) [].
    Definition ns_P5 (n : VertexId) (x : A) : Poss VF1 :=
      @PossOk F VF1 (KReady (poq_mark_garbage n ns_s4)) [make_lin_entry k3 (@ls_linr F deq x)].
    Definition ns_P6 (n : VertexId) : Poss VF1 := @PossOk F VF1 (KReady (poq_mark_garbage n ns_s4)) [].

    Lemma ns_w1 : pweak VF1 (Some ns_e1) ns_P0 ns_P1.
    Proof.
      exists ns_P0, (@PossOk F VF1 (KReady ns_s0) [make_lin_entry k1 (@ls_inv F (enq a))]).
      split; [apply rt_refl |]. split.
      - cbn. constructor. constructor. intros [].
      - apply rt_step. apply (ps_inv VF1 1%positive 0 (enq a)).
        + constructor. constructor.
        + cbn. exists ns_s0. split; [reflexivity |]. split; reflexivity.
    Qed.

    Lemma ns_w2 : pweak VF1 (Some ns_e2) ns_P1 ns_P2.
    Proof.
      exists ns_P1, (@PossOk F VF1 (KReady ns_s1)
                       [make_lin_entry k2 (@ls_inv F (enq b)); make_lin_entry k1 (@ls_lini F (enq a))]).
      split; [apply rt_refl |]. split.
      - cbn. constructor. constructor. cbn. intros [H | []]. discriminate.
      - apply rt_step. apply (ps_inv VF1 2%positive 0 (enq b)).
        + constructor. constructor; [left; cbn; discriminate | constructor].
        + cbn. exists ns_s1. split; [reflexivity |]. split; reflexivity.
    Qed.

    Lemma ns_w3 : pweak VF1 (Some ns_e3) ns_P2 ns_P3.
    Proof.
      exists (@PossOk F VF1 (KReady ns_s3)
                [make_lin_entry k2 (@ls_lini F (enq b)); make_lin_entry k1 (@ls_linr F (enq a) tt)]), ns_P3.
      split; [| split; [| apply rt_refl]].
      - apply rt_step. apply (ps_ret VF1 1%positive 0 (enq a) tt).
        + apply lin_update_next; [cbn; discriminate |]. constructor.
        + cbn. exists ns_s2, 0. split; [reflexivity |]. split; reflexivity.
      - cbn. constructor. apply lin_remove_next; [cbn; discriminate |]. constructor.
    Qed.

    Lemma ns_w4 : pweak VF1 (Some ns_e4) ns_P3 ns_P4.
    Proof.
      exists (@PossOk F VF1 (KReady ns_s4) [make_lin_entry k2 (@ls_linr F (enq b) tt)]), ns_P4.
      split; [| split; [| apply rt_refl]].
      - apply rt_step. apply (ps_ret VF1 2%positive 0 (enq b) tt).
        + constructor.
        + cbn. exists ns_s3, 1. split; [reflexivity |]. split; reflexivity.
      - cbn. constructor. constructor.
    Qed.

    Lemma ns_s4_pending t : TMap.find t (poq_pending ns_s4) = None.
    Proof.
      unfold ns_s4, ns_s3, poq_finish_enq. cbn [poq_pending].
      destruct (Pos.eq_dec t 2%positive) as [-> | H2]; [apply TMap.grs |].
      rewrite TMap.gro by exact H2.
      destruct (Pos.eq_dec t 1%positive) as [-> | H1]; [apply TMap.grs |].
      rewrite TMap.gro by exact H1. unfold ns_s2, ns_s1, poq_start_enq. cbn [poq_pending].
      rewrite TMap.gso by exact H2. rewrite TMap.gso by exact H1. apply TMap.gempty.
    Qed.

    Lemma ns_s4_no_edges n m : ~ poq_edges ns_s4 n m.
    Proof.
      cbn. intros [[[] | [_ [Hv _]]] | [_ [Hv Hnp]]].
      - apply Hv. reflexivity.
      - unfold poq_is_vertex in Hv. cbn in Hv. unfold vertex_update in Hv.
        destruct (Nat.eq_dec 0 m) as [<- | Hm]; [| apply Hv; reflexivity].
        apply Hnp. exists 1%positive. cbn. reflexivity.
    Qed.

    Lemma ns_w5 n x :
      poq_vertices ns_s4 n = Some x -> pweak VF1 (Some ns_e5) ns_P4 (ns_P5 n x).
    Proof.
      intros Hx.
      exists ns_P4, (@PossOk F VF1 (KReady ns_s4) [make_lin_entry k3 (@ls_inv F deq)]).
      split; [apply rt_refl |]. split.
      - cbn. constructor. constructor. intros [].
      - eapply rt_trans; apply rt_step.
        + apply (ps_inv VF1 3%positive 0 deq (KReady ns_s4) (KAtomic ns_s4 k3)).
          * constructor. constructor.
          * cbn. exists ns_s4. split; [reflexivity | left; reflexivity].
        + apply (ps_ret VF1 3%positive 0 deq x (KAtomic ns_s4 k3) (KReady (poq_mark_garbage n ns_s4))).
          * constructor.
          * cbn. exists ns_s4, n. split; [reflexivity |].
            assert (Hv : poq_is_vertex ns_s4 n) by (unfold poq_is_vertex; rewrite Hx; discriminate).
            split; [| split; [| split; [exact Hx | reflexivity]]].
            -- split; [split; [exact Hv | intros []] |]. intros m Hm. exfalso. exact (ns_s4_no_edges n m Hm).
            -- split; [exact Hv |]. intros (t & Ht). rewrite ns_s4_pending in Ht. discriminate.
    Qed.

    Lemma ns_w6 n x : pweak VF1 (Some (ns_e6 x)) (ns_P5 n x) (ns_P6 n).
    Proof.
      exists (ns_P5 n x), (ns_P6 n). split; [apply rt_refl |]. split; [| apply rt_refl].
      cbn. constructor. constructor.
    Qed.

    (** *** The matching [VFQ] possibilities *)

    Lemma ns_step_nil (v : State VF2) p : ~ poss_step VF2 (@PossOk F VF2 v []) p.
    Proof. exact (step_nil_pool VF2 v p). Qed.

    Lemma ns_steps_nil (v : State VF2) p : poss_steps VF2 (@PossOk F VF2 v []) p -> p = @PossOk F VF2 v [].
    Proof.
      intros H. apply clos_rt_rt1n in H. destruct H as [| p1 p2 H1 _]; [reflexivity |].
      exfalso. exact (ns_step_nil v p1 H1).
    Qed.

    (** The pool has [n] entries, and neither a record nor an entry has
        the key [k3]. *)
    Definition NSn (n : nat) (p : Poss VF2) : Prop :=
      exists (q : list A) (recs : list (Op F)) (pool : LinPool F),
        p = @PossOk F VF2 (q, recs) pool /\ length pool = n /\
        (forall x, In x recs -> op_key x <> k3) /\ (forall e, In e pool -> lin_key e <> k3).

    Lemma NSn_step n p p' : poss_step VF2 p p' -> NSn n p -> NSn n p'.
    Proof.
      intros [o Ho] (q & recs & pool & -> & Hl & Hr & Hp). revert Hl.
      inversion Ho as [t h op st st' pl pl' Hlin Hlts | t h op ret st st' pl pl' Hlin Hlts
                      | t h op st pl Hlin Herr | t h op ret st pl Hlin Herr]; subst; intros Hl.
      - destruct (liu_split _ _ _ _ _ Hlin) as (pre & post & -> & -> & _ & _).
        assert (Hk : ((t, h) : CallKey F) <> k3).
        { intros E. apply (Hp (make_lin_entry (t, h) (ls_inv op))); [apply in_mid; left; reflexivity |].
          rewrite make_lin_entry_key. exact E. }
        assert (Hp' : forall e, In e (pre ++ make_lin_entry (t, h) (ls_lini op) :: post) -> lin_key e <> k3).
        { intros e He. apply in_mid in He as [-> | He]; [rewrite make_lin_entry_key; exact Hk |].
          apply Hp. apply in_mid. right. exact He. }
        assert (Hl' : length (pre ++ make_lin_entry (t, h) (ls_lini op) :: post) = n).
        { rewrite length_app in Hl |- *. exact Hl. }
        destruct Hlts as [Hlts | Hlts]; cbn in Hlts.
        + destruct Hlts as (r & q' & _ & ->).
          exists q', (@Build_Op F (t, h) op r :: recs), (pre ++ make_lin_entry (t, h) (ls_lini op) :: post).
          split; [reflexivity |]. split; [exact Hl' |].
          split; [| exact Hp']. intros x [<- | Hx]; [exact Hk | exact (Hr x Hx)].
        + destruct Hlts as [_ ->]. exists q, recs, (pre ++ make_lin_entry (t, h) (ls_lini op) :: post).
          split; [reflexivity |]. split; [exact Hl' |].
          split; [exact Hr | exact Hp'].
      - destruct (lu_split _ _ _ _ _ Hlin) as (pre & post & -> & -> & _).
        assert (Hp' : forall e, In e (pre ++ make_lin_entry (t, h) (ls_linr op ret) :: post) -> lin_key e <> k3).
        { intros e He. apply in_mid in He as [-> | He].
          - rewrite make_lin_entry_key. intros E. apply (Hp (make_lin_entry (t, h) (ls_lini op)));
              [apply in_mid; left; reflexivity | rewrite make_lin_entry_key; exact E].
          - apply Hp. apply in_mid. right. exact He. }
        assert (Hl' : length (pre ++ make_lin_entry (t, h) (ls_linr op ret) :: post) = n).
        { rewrite length_app in Hl |- *. exact Hl. }
        destruct Hlts as [Hlts | Hlts]; cbn in Hlts; [| contradiction].
        destruct Hlts as (P1 & P2 & HP & ->). cbn in HP.
        exists q, (P1 ++ P2), (pre ++ make_lin_entry (t, h) (ls_linr op ret) :: post).
        split; [reflexivity |]. split; [exact Hl' |]. split; [| exact Hp'].
        intros x Hx. apply Hr. rewrite HP. apply in_app_or in Hx as [Hx | Hx]; apply in_or_app; [left | right; right]; exact Hx.
      - destruct Herr.
      - destruct Herr.
    Qed.

    Lemma NSn_steps n p p' : poss_steps VF2 p p' -> NSn n p -> NSn n p'.
    Proof.
      intros H. induction H as [p p' H | p | p p1 p' _ IH1 _ IH2]; intros HJ.
      - exact (NSn_step n p p' H HJ).
      - exact HJ.
      - exact (IH2 (IH1 HJ)).
    Qed.

    Lemma NSn_weak_inv n t h op p p' : ((t, h) : CallKey F) <> k3 ->
      pweak VF2 (Some (Build_ThreadEvent t (@InvEv F h op))) p p' -> NSn n p -> NSn (S n) p'.
    Proof.
      intros Hk (pa & pb & H1 & H2 & H3) HJ. apply (NSn_steps _ _ _ H3).
      destruct (NSn_steps _ _ _ H1 HJ) as (q & recs & pool & -> & Hl & Hr & Hp). revert Hl.
      cbn in H2. inversion H2; subst. inversion Hinsert; subst. intros Hl.
      exists q, recs, (make_lin_entry (t, h) (ls_inv op) :: pool). split; [reflexivity |]. split; [cbn; rewrite Hl; reflexivity |]. split; [exact Hr |].
      intros e [<- | He]; [rewrite make_lin_entry_key; exact Hk | exact (Hp e He)].
    Qed.

    Lemma NSn_weak_ret n t h op r p p' :
      pweak VF2 (Some (Build_ThreadEvent t (@ResEv F h op r))) p p' -> NSn (S n) p -> NSn n p'.
    Proof.
      intros (pa & pb & H1 & H2 & H3) HJ. apply (NSn_steps _ _ _ H3).
      destruct (NSn_steps _ _ _ H1 HJ) as (q & recs & pool & -> & Hl & Hr & Hp). revert Hl.
      cbn in H2. inversion H2; subst. intros Hl.
      destruct (lr_split _ _ _ _ Hremove) as (pre & post & -> & -> & _).
      exists q, recs, (pre ++ post). split; [reflexivity |]. split.
      - rewrite length_app in Hl |- *. cbn in Hl. lia.
      - split; [exact Hr |]. intros e He. apply Hp. apply in_mid. right. exact He.
    Qed.

    (** *** The dequeue [k3] returns the head of the queue *)

    Definition op_deq_ret (x : Op F) : option A :=
      match op_op x as o return Sig.ar o -> option A with
      | deq => fun r => Some r
      | enq _ => fun _ => None
      end (op_ret x).

    Definition ls_deq_ret (st : LinState F) : option A :=
      match st with
      | ls_linr o r =>
          match o as o0 return Sig.ar o0 -> option A with
          | deq => fun r => Some r
          | enq _ => fun _ => None
          end r
      | _ => None
      end.

    Lemma single_mid {X : Type} (pre post : list X) x y : pre ++ x :: post = [y] -> pre = [] /\ x = y /\ post = [].
    Proof.
      destruct pre as [| z pre]; cbn; intros H.
      - injection H as -> ->. auto.
      - injection H as _ H. destruct pre; discriminate.
    Qed.

    Definition DJ (q : list A) (recs : list (Op F)) (p : Poss VF2) : Prop :=
      p = @PossOk F VF2 (q, recs) [make_lin_entry k3 (@ls_inv F deq)] \/
      (exists r q', q = r :: q' /\ p = @PossOk F VF2 (q', @Build_Op F k3 deq r :: recs) [make_lin_entry k3 (@ls_lini F deq)]) \/
      p = @PossOk F VF2 (q, recs) [make_lin_entry k3 (@ls_lini F deq)] \/
      (exists r q', q = r :: q' /\ p = @PossOk F VF2 (q', recs) [make_lin_entry k3 (@ls_linr F deq r)]).

    Lemma no_k3_mid (recs P1 P2 : list (Op F)) (r : A) :
      (forall y, In y recs -> op_key y <> k3) -> recs = P1 ++ @Build_Op F k3 deq r :: P2 -> False.
    Proof.
      intros Hr ->. apply (Hr (@Build_Op F k3 deq r)); [apply in_or_app; right; left; reflexivity | reflexivity].
    Qed.

    Lemma DJ_step q recs p p' : (forall y, In y recs -> op_key y <> k3) ->
      poss_step VF2 p p' -> DJ q recs p -> DJ q recs p'.
    Proof.
      intros Hr [o Ho] HJ.
      inversion Ho as [t h op st st' pl pl' Hlin Hlts | t h op ret st st' pl pl' Hlin Hlts
                      | t h op st pl Hlin Herr | t h op ret st pl Hlin Herr]; subst; [| | destruct Herr | destruct Herr].
      - destruct (liu_split _ _ _ _ _ Hlin) as (pre & post & HP & -> & _ & _).
        destruct HJ as [HJ | [(r & q' & -> & HJ) | [HJ | (r & q' & -> & HJ)]]]; injection HJ as -> HP';
          rewrite HP' in HP; symmetry in HP; apply single_mid in HP as (-> & Hx & ->);
          apply make_lin_entry_inj in Hx as [Hk Hx]; try discriminate.
        injection Hx as ->. rewrite Hk. cbn.
        destruct Hlts as [Hlts | Hlts]; cbn in Hlts.
        + destruct Hlts as (r & q' & Hd & ->). cbn in Hd. subst q. right. left.
          exists r, q'. split; [reflexivity |]. rewrite <- Hk. reflexivity.
        + destruct Hlts as [_ ->]. right. right. left. reflexivity.
      - destruct (lu_split _ _ _ _ _ Hlin) as (pre & post & HP & -> & _).
        destruct HJ as [HJ | [(r & q' & -> & HJ) | [HJ | (r & q' & -> & HJ)]]]; injection HJ as -> HP';
          rewrite HP' in HP; symmetry in HP; apply single_mid in HP as (-> & Hx & ->);
          apply make_lin_entry_inj in Hx as [Hk Hx]; try discriminate.
        + injection Hx as ->. injection Hk as -> ->.
          destruct Hlts as [Hlts | Hlts]; cbn in Hlts; [| contradiction].
          destruct Hlts as (P1 & P2 & HP & ->). cbn in HP.
          destruct P1 as [| y P1]; cbn in HP.
          * pose proof (f_equal (fun l => match l with x :: _ => op_deq_ret x | [] => None end) HP) as Hy.
            cbn in Hy. injection Hy as ->.
            pose proof (f_equal (@tl _) HP) as Ht. cbn in Ht. subst P2.
            right. right. right. exists ret, q'. split; reflexivity.
          * injection HP as _ HP. exfalso. exact (no_k3_mid recs P1 P2 ret Hr HP).
        + injection Hx as ->. injection Hk as -> ->.
          destruct Hlts as [Hlts | Hlts]; cbn in Hlts; [| contradiction].
          destruct Hlts as (P1 & P2 & HP & ->). cbn in HP.
          exfalso. exact (no_k3_mid recs P1 P2 ret Hr HP).
    Qed.

    Lemma DJ_steps q recs p p' : (forall y, In y recs -> op_key y <> k3) ->
      poss_steps VF2 p p' -> DJ q recs p -> DJ q recs p'.
    Proof.
      intros Hr H. induction H as [p p' H | p | p p1 p' _ IH1 _ IH2]; intros HJ.
      - exact (DJ_step q recs p p' Hr H HJ).
      - exact HJ.
      - exact (IH2 (IH1 HJ)).
    Qed.

    Lemma ns_deq_head q recs p5 p6 x :
      (forall y, In y recs -> op_key y <> k3) ->
      pweak VF2 (Some ns_e5) (@PossOk F VF2 (q, recs) []) p5 ->
      pweak VF2 (Some (ns_e6 x)) p5 p6 ->
      exists q', q = x :: q'.
    Proof.
      intros Hr (pa & pb & H1 & H2 & H3) (pc & pd & H4 & H5 & _).
      apply ns_steps_nil in H1. subst pa. cbn in H2. inversion H2; subst. inversion Hinsert; subst.
      assert (HJ : DJ q recs pc).
      { apply (DJ_steps q recs _ _ Hr (rt_trans _ _ _ _ _ H3 H4)). left. reflexivity. }
      cbn in H5. inversion H5; subst. apply lin_remove_source in Hremove. unfold lin_lookup in Hremove.
      destruct HJ as [HJ | [(r & q' & -> & HJ) | [HJ | (r & q' & -> & HJ)]]]; injection HJ as _ ->;
        destruct Hremove as [Hx | []]; apply make_lin_entry_inj in Hx as [_ Hx]; try discriminate.
      apply (f_equal ls_deq_ret) in Hx. cbn in Hx. injection Hx as ->. exists q'. reflexivity.
    Qed.

    (** *** No refinement into singletons *)

    Theorem poqrdk_no_singleton (R : Poss VF1 -> PSet VF2 -> Prop) (D0 : PSet VF2) :
      R (@PossOk F VF1 poqk_init []) D0 -> (forall p, D0 p -> p = @PossOk F VF2 ([], []) []) ->
      (forall p1 D p2 p2', R p1 D -> D p2 -> D p2' -> p2 = p2') ->
      ~ PRefSet VF1 VF2 R.
    Proof.
      intros H0 Hinit Hsing HR.
      assert (Hok : forall c pool, @is_ok F VF1 (PossOk c pool)) by (intros; do 2 eexists; reflexivity).
      destruct (pref_weak VF1 VF2 R HR (Some ns_e1) _ _ _ H0 ns_w1 (Hok _ _)) as (D1 & H1 & B1).
      destruct (pref_weak VF1 VF2 R HR (Some ns_e2) _ _ _ H1 ns_w2 (Hok _ _)) as (D2 & H2 & B2).
      destruct (pref_weak VF1 VF2 R HR (Some ns_e3) _ _ _ H2 ns_w3 (Hok _ _)) as (D3 & H3 & B3).
      destruct (pref_weak VF1 VF2 R HR (Some ns_e4) _ _ _ H3 ns_w4 (Hok _ _)) as (D4 & H4 & B4).
      assert (Hva : poq_vertices ns_s4 0 = Some a) by reflexivity.
      assert (Hvb : poq_vertices ns_s4 1 = Some b) by reflexivity.
      destruct (pref_weak VF1 VF2 R HR (Some ns_e5) _ _ _ H4 (ns_w5 0 a Hva) (Hok _ _)) as (D5a & H5a & B5a).
      destruct (pref_weak VF1 VF2 R HR (Some (ns_e6 a)) _ _ _ H5a (ns_w6 0 a) (Hok _ _)) as (D6a & H6a & B6a).
      destruct (pref_weak VF1 VF2 R HR (Some ns_e5) _ _ _ H4 (ns_w5 1 b Hvb) (Hok _ _)) as (D5b & H5b & B5b).
      destruct (pref_weak VF1 VF2 R HR (Some (ns_e6 b)) _ _ _ H5b (ns_w6 1 b) (Hok _ _)) as (D6b & H6b & B6b).
      destruct (HR _ _ H6a) as ((p6a & Hp6a) & _).
      destruct (B6a _ Hp6a) as (p5a & Hp5a & W6a). destruct (B5a _ Hp5a) as (qa & Hqa & W5a).
      destruct (HR _ _ H6b) as ((p6b & Hp6b) & _).
      destruct (B6b _ Hp6b) as (p5b & Hp5b & W6b). destruct (B5b _ Hp5b) as (qb & Hqb & W5b).
      pose proof (Hsing _ _ _ _ H4 Hqa Hqb) as <-.
      destruct (B4 _ Hqa) as (p3 & Hp3 & W4).
      destruct (B3 _ Hp3) as (p2 & Hp2 & W3).
      destruct (B2 _ Hp2) as (p1 & Hp1 & W2).
      destruct (B1 _ Hp1) as (p0 & Hp0 & W1).
      rewrite (Hinit _ Hp0) in W1.
      assert (HN : NSn 0 qa).
      { apply (NSn_weak_ret 0 2%positive 0 (enq b) tt p3 qa W4).
        apply (NSn_weak_ret 1 1%positive 0 (enq a) tt p2 p3 W3).
        apply (NSn_weak_inv 1 2%positive 0 (enq b) p1 p2 ltac:(discriminate) W2).
        apply (NSn_weak_inv 0 1%positive 0 (enq a) _ p1 ltac:(discriminate) W1).
        exists [], [], []. split; [reflexivity |]. split; [reflexivity |]. split; intros ? []. }
      destruct HN as (q & recs & pool & -> & Hl & Hr & _).
      destruct pool; [| discriminate].
      destruct (ns_deq_head q recs p5a p6a a Hr W5a W6a) as (qa' & ->).
      destruct (ns_deq_head (a :: qa') recs p5b p6b b Hr W5b W6b) as (qb' & Hq).
      injection Hq as Hq _. exact (Hab Hq).
    Qed.
  End NoSingleton.

  (** *** The abandonment step is needed

      Thread 1 invokes a dequeue that [POQueueRDK] abandons
      ([poqrd_dead]), then enqueues [v] and returns.  In [EI δQ] the
      dequeue stays at [ls_inv deq] over the empty queue, and the
      enqueue of the same thread cannot pass it ([(deq, enq)] is not
      semi-independent), so the enqueue never returns. *)

  Section NoEI.
    Context {A : Type} (v : A).

    Local Abbreviation F := (FQ A).
    Local Abbreviation VF1 := (@POQueueRDK A).
    Local Abbreviation VF3 := (RelaxedHoareSpec.EI (δQ A)).

    Local Abbreviation k0 := ((1%positive, 0) : CallKey F).
    Local Abbreviation k1 := ((1%positive, 1) : CallKey F).

    Definition ne_e1 : ThreadEvent F := Build_ThreadEvent 1%positive (@InvEv F 0 deq).
    Definition ne_e2 : ThreadEvent F := Build_ThreadEvent 1%positive (@InvEv F 1 (enq v)).
    Definition ne_e3 : ThreadEvent F := Build_ThreadEvent 1%positive (@ResEv F 1 (enq v) tt).

    Definition ne_s1 : @POQueueState A := poq_start_enq 1%positive v empty_poqueue_state.
    Definition ne_s2 : @POQueueState A := poq_finish_enq 1%positive ne_s1.

    Definition ne_P0 : Poss VF1 := @PossOk F VF1 poqk_init [].
    Definition ne_P1 : Poss VF1 := @PossOk F VF1 poqk_init [make_lin_entry k0 (@ls_lini F deq)].
    Definition ne_P2 : Poss VF1 :=
      @PossOk F VF1 (KReady ne_s1) [make_lin_entry k1 (@ls_lini F (enq v)); make_lin_entry k0 (@ls_lini F deq)].
    Definition ne_P3 : Poss VF1 := @PossOk F VF1 (KReady ne_s2) [make_lin_entry k0 (@ls_lini F deq)].

    Lemma ne_w1 : pweak VF1 (Some ne_e1) ne_P0 ne_P1.
    Proof.
      exists ne_P0, (@PossOk F VF1 poqk_init [make_lin_entry k0 (@ls_inv F deq)]).
      split; [apply rt_refl |]. split.
      - cbn. constructor. constructor. intros [].
      - apply rt_step. apply (ps_inv VF1 1%positive 0 deq).
        + constructor. constructor.
        + cbn. exists empty_poqueue_state. split; [reflexivity | right; reflexivity].
    Qed.

    Lemma ne_w2 : pweak VF1 (Some ne_e2) ne_P1 ne_P2.
    Proof.
      exists ne_P1, (@PossOk F VF1 poqk_init [make_lin_entry k1 (@ls_inv F (enq v)); make_lin_entry k0 (@ls_lini F deq)]).
      split; [apply rt_refl |]. split.
      - cbn. constructor. constructor. cbn. intros [H | []]. discriminate.
      - apply rt_step. apply (ps_inv VF1 1%positive 1 (enq v)).
        + constructor. constructor; [right; exact I | constructor].
        + cbn. exists empty_poqueue_state. split; [reflexivity |]. split; reflexivity.
    Qed.

    Lemma ne_w3 : pweak VF1 (Some ne_e3) ne_P2 ne_P3.
    Proof.
      exists (@PossOk F VF1 (KReady ne_s2) [make_lin_entry k1 (@ls_linr F (enq v) tt); make_lin_entry k0 (@ls_lini F deq)]), ne_P3.
      split; [| split; [| apply rt_refl]].
      - apply rt_step. apply (ps_ret VF1 1%positive 1 (enq v) tt).
        + constructor.
        + cbn. exists ne_s1, 0. split; [reflexivity |]. split; reflexivity.
      - cbn. constructor. constructor.
    Qed.

    Lemma mid_last {X : Type} (pre' post pre : list X) x y :
      pre' ++ x :: post = pre ++ [y] -> (post = [] /\ x = y) \/ In y post.
    Proof.
      revert pre. induction pre' as [| z pre' IH]; intros pre H; cbn in H.
      - destruct pre as [| w pre]; cbn in H.
        + injection H as -> ->. left. auto.
        + injection H as -> H. right. rewrite H. apply in_or_app. right. left. reflexivity.
      - destruct pre as [| w pre]; cbn in H.
        + injection H as -> H. destruct pre'; discriminate.
        + injection H as -> H. exact (IH pre H).
    Qed.

    (** The entry of [k0] is the oldest one, at [ls_inv deq], over the
        empty queue; every younger entry is an invocation of thread [1] at
        [ls_inv]. *)
    Definition EJ (p : Poss VF3) : Prop :=
      exists (recs : list (Op F)) (pre : LinPool F),
        p = @PossOk F VF3 ([], recs) (pre ++ [make_lin_entry k0 (@ls_inv F deq)]) /\
        (forall e, In e pre -> lin_tid F e = 1%positive /\ is_inv (lin_state F e) = true).

    Lemma EJ_stuck p p' : EJ p -> ~ poss_step VF3 p p'.
    Proof.
      intros (recs & pre & -> & Hpre) [o Ho].
      inversion Ho as [t h op st st' pl pl' Hlin Hlts | t h op ret st st' pl pl' Hlin Hlts
                      | t h op st pl Hlin Herr | t h op ret st pl Hlin Herr]; subst; [| | destruct Herr | destruct Herr].
      - destruct (liu_split _ _ _ _ _ Hlin) as (pre' & post & HP & _ & _ & Hready).
        symmetry in HP. destruct (mid_last _ _ _ _ _ HP) as [[-> Hx] | Hin].
        + apply make_lin_entry_inj in Hx as [_ Hx]. injection Hx as ->.
          destruct Hlts as (r & st'' & Hd & _). cbn in Hd. discriminate.
        + unfold invocation_ready in Hready. rewrite Forall_forall in Hready.
          destruct (Hready _ Hin) as [Ht | Hsi].
          * assert (Hx : In (make_lin_entry (t, h) (ls_inv op)) (pre ++ [make_lin_entry k0 (@ls_inv F deq)])).
            { rewrite <- HP. apply in_or_app. right. left. reflexivity. }
            apply in_app_or in Hx as [Hx | [Hx | []]].
            -- apply Ht. cbn. symmetry. exact (proj1 (Hpre _ Hx)).
            -- apply make_lin_entry_inj in Hx as [Hk _]. apply Ht. cbn. injection Hk as Ht1 _. exact Ht1.
          * cbn in Hsi. destruct op; exact Hsi.
      - destruct (lu_split _ _ _ _ _ Hlin) as (pre' & post & HP & _ & _).
        assert (Hx : In (make_lin_entry (t, h) (ls_lini op)) (pre ++ [make_lin_entry k0 (@ls_inv F deq)])).
        { rewrite HP. apply in_or_app. right. left. reflexivity. }
        apply in_app_or in Hx as [Hx | [Hx | []]].
        + destruct (Hpre _ Hx) as [_ Hi]. discriminate Hi.
        + apply make_lin_entry_inj in Hx as [_ Hx]. discriminate Hx.
    Qed.

    Lemma EJ_steps p p' : poss_steps VF3 p p' -> EJ p -> p' = p.
    Proof.
      intros H HJ. apply clos_rt_rt1n in H. destruct H as [| p1 p2 H1 _]; [reflexivity |].
      exfalso. exact (EJ_stuck _ _ HJ H1).
    Qed.

    Theorem poqrdk_no_pref_ei (R : Poss VF1 -> PSet VF3 -> Prop) (D0 : PSet VF3) :
      R (@PossOk F VF1 poqk_init []) D0 -> (forall p, D0 p -> p = @PossOk F VF3 ([], []) []) ->
      ~ PRefSet VF1 VF3 R.
    Proof.
      intros H0 Hinit HR.
      assert (Hok : forall c pool, @is_ok F VF1 (PossOk c pool)) by (intros; do 2 eexists; reflexivity).
      destruct (pref_weak VF1 VF3 R HR (Some ne_e1) _ _ _ H0 ne_w1 (Hok _ _)) as (D1 & H1 & B1).
      destruct (pref_weak VF1 VF3 R HR (Some ne_e2) _ _ _ H1 ne_w2 (Hok _ _)) as (D2 & H2 & B2).
      destruct (pref_weak VF1 VF3 R HR (Some ne_e3) _ _ _ H2 ne_w3 (Hok _ _)) as (D3 & H3 & B3).
      destruct (HR _ _ H3) as ((p3 & Hp3) & _).
      destruct (B3 _ Hp3) as (p2 & Hp2 & (pa & pb & W31 & W32 & _)).
      destruct (B2 _ Hp2) as (p1 & Hp1 & (pc & pd & W21 & W22 & W23)).
      destruct (B1 _ Hp1) as (p0 & Hp0 & (pe & pf & W11 & W12 & W13)).
      rewrite (Hinit _ Hp0) in W11.
      apply clos_rt_rt1n in W11. destruct W11 as [| x y Hxy _]; [| exact (step_nil_pool VF3 _ _ Hxy)].
      cbn in W12. inversion W12 as [st0 pl0 pl0' Hins1]; subst. inversion Hins1; subst.
      assert (HJ1 : EJ p1).
      { rewrite (EJ_steps _ _ W13); [| exists [], []; split; [reflexivity | intros e []]].
        exists [], []. split; [reflexivity | intros e []]. }
      rewrite (EJ_steps _ _ W21 HJ1) in W22.
      destruct HJ1 as (recs & pre & -> & Hpre).
      cbn in W22. inversion W22 as [st1 pl1 pl1' Hins2]; subst. inversion Hins2; subst.
      assert (HJ2 : EJ p2).
      { rewrite (EJ_steps _ _ W23); [| exists recs, (make_lin_entry k1 (@ls_inv F (enq v)) :: pre); split; [reflexivity |]].
        - exists recs, (make_lin_entry k1 (@ls_inv F (enq v)) :: pre). split; [reflexivity |].
          intros e [<- | He]; [split; reflexivity | exact (Hpre e He)].
        - intros e [<- | He]; [split; reflexivity | exact (Hpre e He)]. }
      rewrite (EJ_steps _ _ W31 HJ2) in W32.
      destruct HJ2 as (recs' & pre' & -> & Hpre').
      cbn in W32. inversion W32; subst. apply lin_remove_source in Hremove. unfold lin_lookup in Hremove.
      apply in_app_or in Hremove as [Hx | [Hx | []]].
      - destruct (Hpre' _ Hx) as [_ Hi]. discriminate Hi.
      - apply make_lin_entry_inj in Hx as [Hk _]. discriminate Hk.
    Qed.

    (** *** The realizer traces of [VFQ] and of [EI δQ] on the witness

        The trace [[ne_e1; ne_e2; ne_e3]] (thread 1 invokes a dequeue,
        then enqueues [v], and the enqueue returns) is a realizer trace of
        [VFQ A] from the empty queue: the dequeue is abandoned, and the
        enqueue takes its abstract invocation and response
        ([ne_vfq_ptraces]).  It is not a realizer trace of [EI (δQ A)]
        from the empty queue ([ne_ei_no_ptraces]). *)

    Lemma ne_vfq_ptraces : PTraces (VFQ A) ([], []) [ne_e1; ne_e2; ne_e3].
    Proof.
      exists (@PossOk F (VFQ A) ([v], []) [make_lin_entry k0 (@ls_lini F deq)]).
      split; [| do 2 eexists; reflexivity].
      econstructor.
      { exists (@PossOk F (VFQ A) ([], []) []), (@PossOk F (VFQ A) ([], []) [make_lin_entry k0 (@ls_inv F deq)]).
        split; [apply rt_refl |]. split.
        - cbn. constructor. constructor. intros [].
        - apply rt_step. apply (poss_abandon (δQ A) (fun o => o = deq) 1%positive 0 deq); [reflexivity |].
          constructor. constructor. }
      econstructor.
      { exists (@PossOk F (VFQ A) ([], []) [make_lin_entry k0 (@ls_lini F deq)]),
               (@PossOk F (VFQ A) ([], []) [make_lin_entry k1 (@ls_inv F (enq v)); make_lin_entry k0 (@ls_lini F deq)]).
        split; [apply rt_refl |]. split.
        - cbn. constructor. constructor. cbn. intros [H | []]. discriminate.
        - apply rt_step.
          apply (ps_inv (VFQ A) 1%positive 1 (enq v)) with (state' := ([v], [@Build_Op F k1 (enq v) tt])).
          + constructor. constructor; [right; exact I | constructor].
          + left. cbn. exists tt, [v]. split; reflexivity. }
      econstructor.
      { exists (@PossOk F (VFQ A) ([v], []) [make_lin_entry k1 (@ls_linr F (enq v) tt); make_lin_entry k0 (@ls_lini F deq)]),
               (@PossOk F (VFQ A) ([v], []) [make_lin_entry k0 (@ls_lini F deq)]).
        split; [| split; [| apply rt_refl]].
        - apply rt_step. apply (ps_ret (VFQ A) 1%positive 1 (enq v) tt).
          + constructor.
          + left. cbn. exists [], []. split; reflexivity.
        - cbn. constructor. constructor. }
      constructor. apply rt_refl.
    Qed.

    Lemma ne_ei_no_ptraces : ~ PTraces VF3 ([], []) [ne_e1; ne_e2; ne_e3].
    Proof.
      intros (p3 & Hw & _).
      apply pweaks_cons_inv in Hw as (p1 & (pe & pf & W11 & W12 & W13) & Hw).
      apply pweaks_cons_inv in Hw as (p2 & (pc & pd & W21 & W22 & W23) & Hw).
      apply pweaks_cons_inv in Hw as (p3' & (pa & pb & W31 & W32 & _) & _).
      apply clos_rt_rt1n in W11. destruct W11 as [| x y Hxy _]; [| exact (step_nil_pool VF3 _ _ Hxy)].
      cbn in W12. inversion W12 as [st0 pl0 pl0' Hins1]; subst. inversion Hins1; subst.
      assert (HJ1 : EJ p1).
      { rewrite (EJ_steps _ _ W13); [| exists [], []; split; [reflexivity | intros e []]].
        exists [], []. split; [reflexivity | intros e []]. }
      rewrite (EJ_steps _ _ W21 HJ1) in W22.
      destruct HJ1 as (recs & pre & -> & Hpre).
      cbn in W22. inversion W22 as [st1 pl1 pl1' Hins2]; subst. inversion Hins2; subst.
      assert (HJ2 : EJ p2).
      { rewrite (EJ_steps _ _ W23); [| exists recs, (make_lin_entry k1 (@ls_inv F (enq v)) :: pre); split; [reflexivity |]].
        - exists recs, (make_lin_entry k1 (@ls_inv F (enq v)) :: pre). split; [reflexivity |].
          intros e [<- | He]; [split; reflexivity | exact (Hpre e He)].
        - intros e [<- | He]; [split; reflexivity | exact (Hpre e He)]. }
      rewrite (EJ_steps _ _ W31 HJ2) in W32.
      destruct HJ2 as (recs' & pre' & -> & Hpre').
      cbn in W32. inversion W32; subst. apply lin_remove_source in Hremove. unfold lin_lookup in Hremove.
      apply in_app_or in Hremove as [Hx | [Hx | []]].
      - destruct (Hpre' _ Hx) as [_ Hi]. discriminate Hi.
      - apply make_lin_entry_inj in Hx as [Hk _]. discriminate Hk.
    Qed.
  End NoEI.

  (** ** Part 4: runs of guarantee steps of [POQueueRD] lift to [POQueueRDK]

      [ksteps_lift]: a run of [POQueueRD] steps from a [POQReady] state to
      a [POQReady] state that keeps every key other than [k] in its phase
      consists of steps at [k] ([RelaxedGSimSetRefine.step_at_shape],
      [RelaxedGSimSetRefine.steps_rank]), and it lifts to a run of
      [POQueueRDK]. *)

  Section KLift.
    Context {A : Type}.
    Local Abbreviation F := (FQ A).

    Lemma kstep_at_lift (k : CallKey F) (ck : @KControl A) (P : LinPool F) (c1 : POQueueControl A) (P1 : LinPool F) :
      poss_step_at (POQueueRD A) k (@PossOk F (POQueueRD A) (kerase ck) P) (@PossOk F (POQueueRD A) c1 P1) ->
      (forall s j, ck = KAtomic s j -> j = k) ->
      exists ck1 : @KControl A, kerase ck1 = c1 /\ (forall s j, ck1 = KAtomic s j -> j = k) /\
        poss_step_at POQueueRDK k (@PossOk F POQueueRDK ck P) (@PossOk F POQueueRDK ck1 P1).
    Proof.
      intros H Hak.
      inversion H as [t h op st st' pool pool' Hlin Hlts E1 E2 E3 | t h op ret st st' pool pool' Hlin Hlts E1 E2 E3 | |]; subst.
      - destruct op as [v |]; destruct Hlts as [Hlts | Hlts]; cbn in Hlts.
        + destruct Hlts as (s & Hc & Hidle & ->). destruct ck as [s0 | s0 j]; cbn in Hc; [| discriminate].
          injection Hc as ->. exists (KReady (poq_start_enq t v s)). split; [reflexivity |].
          split; [intros ? ? Hd; discriminate |]. eapply psa_inv; [exact Hlin |]. cbn. exists s. auto.
        + contradiction.
        + destruct Hlts as (s & Hc & ->). destruct ck as [s0 | s0 j]; cbn in Hc; [| discriminate].
          injection Hc as ->. exists (KAtomic s (t, h)). split; [reflexivity |].
          split; [intros ? ? Hd; injection Hd as _ <-; reflexivity |].
          eapply psa_inv; [exact Hlin |]. cbn. exists s. split; [reflexivity | left; reflexivity].
        + destruct Hlts as (s & Hc & ->). destruct ck as [s0 | s0 j]; cbn in Hc; [| discriminate].
          injection Hc as ->. exists (KReady s). split; [reflexivity |].
          split; [intros ? ? Hd; discriminate |].
          eapply psa_inv; [exact Hlin |]. cbn. exists s. split; [reflexivity | right; reflexivity].
      - destruct op as [v |]; destruct Hlts as [Hlts | Hlts]; cbn in Hlts.
        + destruct Hlts as (s & n & Hc & Hf & ->). destruct ck as [s0 | s0 j]; cbn in Hc; [| discriminate].
          injection Hc as ->. exists (KReady (poq_finish_enq t s)). split; [reflexivity |].
          split; [intros ? ? Hd; discriminate |]. eapply psa_ret; [exact Hlin |]. cbn. exists s, n. auto.
        + contradiction.
        + destruct Hlts as (s & n & Hc & Hmin & Hcp & Hv & ->). destruct ck as [s0 | s0 j]; cbn in Hc; [discriminate |].
          injection Hc as -> Hj. rewrite (Hak s j eq_refl).
          exists (KReady (poq_mark_garbage n s)). split; [reflexivity |].
          split; [intros ? ? Hd; discriminate |]. eapply psa_ret; [rewrite <- (Hak s j eq_refl) in *; exact Hlin |].
          cbn. exists s, n. auto.
        + contradiction.
    Qed.

    Lemma ckey_dec (j k : CallKey F) : j = k \/ j <> k.
    Proof.
      destruct j as [tj hj], k as [tk hk].
      destruct (Pos.eq_dec tj tk) as [<- | Ht]; [destruct (Nat.eq_dec hj hk) as [<- | Hh] |];
        [left; reflexivity | right; congruence | right; congruence].
    Qed.

    (** A run of [POQueueRD] steps that leaves every key other than [k]
        in its phase consists of steps at [k]; it lifts to [POQueueRDK]. *)
    Lemma ksteps_lift (k : CallKey F) (p p' : Poss (POQueueRD A)) :
      poss_steps (POQueueRD A) p p' ->
      forall (ck : @KControl A) (P : LinPool F) (st' : @POQueueState A) (P' : LinPool F),
        p = @PossOk F (POQueueRD A) (kerase ck) P -> p' = @PossOk F (POQueueRD A) (POQReady st') P' ->
        lin_pool_well_formed P -> (forall s j, ck = KAtomic s j -> j = k) ->
        (forall k' ls, k' <> k -> lin_lookup k' ls P -> lin_lookup k' ls P') ->
        poss_steps POQueueRDK (@PossOk F POQueueRDK ck P) (@PossOk F POQueueRDK (KReady st') P').
    Proof.
      intros Hs. apply clos_rt_rt1n in Hs.
      induction Hs as [p | p p1 p' [j Hj] Hs IH]; intros ck P st' P' -> Hp' Hwf Hak Hfr.
      - injection Hp' as Hc ->. destruct ck as [s0 | s0 j]; cbn in Hc; [injection Hc as ->; apply rt_refl | discriminate].
      - destruct p1 as [c1 P1 |].
        2: { apply clos_rt1n_rt in Hs. apply poss_steps_from_error in Hs. subst. discriminate. }
        assert (Hwf1 : lin_pool_well_formed P1).
        { apply (poss_step_ok_well_formed (POQueueRD A) (kerase ck) P c1 P1); [exists j; exact Hj | exact Hwf]. }
        apply clos_rt1n_rt in Hs.
        assert (Hwf' : lin_pool_well_formed P').
        { subst p'. exact (poss_steps_ok_well_formed (POQueueRD A) c1 P1 _ P' Hs Hwf1). }
        destruct (step_at_shape _ _ _ _ _ _ Hj) as (pre & post & b & a & HP & HP1 & Hn & Hlt).
        assert (Hjk : j = k).
        { destruct (ckey_dec j k) as [Hjk | Hne]; [exact Hjk | exfalso].
          assert (Hb : lin_lookup j b P') by (apply Hfr; [exact Hne | rewrite HP; apply in_mid; left; reflexivity]).
          destruct (steps_rank _ _ _ Hs c1 P1 _ P' eq_refl Hp' j a ltac:(rewrite HP1; apply in_mid; left; reflexivity))
            as (a' & Ha' & Hle).
          pose proof (nodup_same_key P' _ _ Hwf' Hb Ha' ltac:(rewrite !make_lin_entry_key; reflexivity)) as He.
          apply make_lin_entry_inj in He as [_ ->]. lia. }
        subst j.
        destruct (kstep_at_lift k ck P c1 P1 Hj Hak) as (ck1 & <- & Hak1 & Hk1).
        eapply rt_trans; [apply rt_step; exists k; exact Hk1 |].
        apply (IH ck1 P1 st' P' eq_refl Hp' Hwf1 Hak1).
        intros k' ls Hne Hl. apply Hfr; [exact Hne |].
        rewrite HP1 in Hl. rewrite HP. unfold lin_lookup in Hl |- *.
        apply in_mid in Hl as [Heq | Hl].
        + apply make_lin_entry_inj in Heq as [Heq _]. contradiction.
        + apply in_mid. right. exact Hl.
    Qed.
  End KLift.

  (** ** Part 5: the set simulation of the weak Herlihy-Wing queue

      The guarantee [WHWQInv.Gq k] keeps the pool entry of every key
      other than [k] in its phase ([KFrame]), and the invariant [Iq] keeps
      the partial-order state in [POQReady] with a duplicate-free pool.  So
      the runs of [POQueueRD] steps of [WHWQDeq.whw_rlhl2] consist of steps at the key [k]
      ([ksteps_lift]), and they lift to [POQueueRDK] ([whw_glift]). *)

  Section WHW.
    Import RelaxedHoareBase RelaxedHoareGSim RelaxedHoareCompLinSpec WHWQProg WHWQInv WHWQDeq.
    Local Abbreviation FP := (FQ positive).
    Local Abbreviation VE := (EIhl (E := ERC) δRC).
    Local Abbreviation VFD := (POQueueRD positive).
    Local Abbreviation VFK := (@POQueueRDK positive).

    Lemma whw_glift : GLift (VE := VE) (VF := VFD) (VF' := VFK) kerase Iq Gq.
    Proof.
      intros k [[σ ps] γ] σ' p1 γ' HI _ HG Hps.
      destruct HG as (_ & st & P & st' & P' & Hp & Hp1 & Hfr & _ & _).
      destruct HI as (st0 & P0 & Hp0 & _ & Hc).
      cbn in Hp, Hp1, Hp0, Hps. subst p1. rewrite Hp in Hp0. injection Hp0 as Est EP. subst st0 P0.
      destruct ps as [ck P2 |]; cbn in Hp; [| discriminate].
      injection Hp as Hck HP2. subst P2.
      exists (@PossOk FP VFK (KReady st') P'). split; [reflexivity |].
      apply (ksteps_lift k _ _ Hps ck P st' P'); [reflexivity | reflexivity | exact (iq_wf _ _ _ _ Hc) | |].
      - intros s j ->. discriminate.
      - intros k' ls Hne Hl. exact (proj1 (Hfr k' Hne) ls Hl).
    Qed.

    (** The RLHL proof of [WHWQDeq.whw_rlhl2], read over [POQueueRDK]. *)
    Definition IqK : Assn VE VFK := tI (VE := VE) (VF := VFD) (VF' := VFK) (@kerase positive) Iq.
    Definition RqK (k : CallKey FP) : PRel VE VFK := tR (VE := VE) (VF := VFD) (VF' := VFK) (@kerase positive) Rq k.
    Definition GqK (k : CallKey FP) : PRel VE VFK := tG (VE := VE) (VF := VFD) (VF' := VFK) (@kerase positive) Gq k.

    Theorem whw_rlhl2_k : RLHL2Hyps (VE := VE) (VF := VFK) IqK RqK GqK Mwhw ((mem0, []), []) poqk_init.
    Proof. exact (rlhl2_transfer (VE := VE) (VF := VFD) (VF' := VFK) (@kerase positive) Iq Rq Gq Mwhw ((mem0, []), []) poqk_init whw_glift whw_rlhl2). Qed.

    (** The global simulation of [WHWQDeq.whw_rlhl2] over [POQueueRDK]. *)
    Lemma whw_rsim_k :
      GSimRel VE VFK Mwhw (RSim IqK RqK GqK) /\
      RSim IqK RqK GqK (initial_tagged_module VE ((mem0, []), [])) (@PossOk FP VFK poqk_init []).
    Proof. exact (rlhl_rsim IqK RqK GqK Mwhw ((mem0, []), []) poqk_init whw_rlhl2_k). Qed.

    (** The set simulation: a configuration related by [RSim] to a
        [POQueueRDK] possibility [p1] is related to the set [Lin p1] of
        [VFQ] possibilities. *)
    Definition SW : @TaggedModuleConfig ERC FP VE -> PSet (VFQ positive) -> Prop :=
      fun c D => exists p1, RSim IqK RqK GqK c p1 /\ Rlin p1 D.

    (** [SW] is a set simulation of the weak Herlihy-Wing queue over
        [EIhl δRC], by sets of possibilities of [VFQ positive], and it
        relates the initial configuration to the singleton of the empty
        queue.  [WHWQSet] derives the end-to-end results from it. *)
    Theorem whw_sw_gsimset :
      GSimSetRel VE (VFQ positive) Mwhw SW /\
      SW (initial_tagged_module VE ((mem0, []), [])) (fun p => p = @PossOk FP (VFQ positive) ([], []) []).
    Proof.
      split.
      - exact (gsim_refine_gsimset VFK (VFQ positive) Rlin VE Mwhw _ (proj1 whw_rsim_k) poqrdk_pref).
      - exists (@PossOk FP VFK poqk_init []). split; [exact (proj2 whw_rsim_k) | exact poqrdk_pref_init].
    Qed.
  End WHW.
End POQueueRLin.
