(** * Relaxed linearizability, the realizer and the copy-cat of an effect-at-invocation specification

    This file relates relaxed linearizability of traces
    ([RelaxedTraceLin.rel_lin]) to the realizer traces
    [RelaxedGSimSet.PTraces] and to the copy-cat traces
    [RelaxedHoareCompLin.RTraces] of the effect-at-invocation
    specification LTS [RelaxedHoareSpec.EI δ].  On complete, well-formed
    traces the three sets coincide: the realizer traces of [EI δ] from
    [(s0, [])], its copy-cat traces from [(s0, [])], and the traces that
    are relaxed-linearizable to [seq_legal δ s0].  At the module level,
    the possibility-set simulation [RelaxedGSimSet.GSimSetRel] over
    [EI δ] is complete for every module whose overlay traces are
    [ViewLHL.rl_prefix] traces (prefixes of complete, well-formed,
    relaxed-linearizable traces); for a total [δ], a set simulation
    exists exactly for these modules.  Throughout, the semi-independence
    relation is the one of the overlay signature, as in
    [RelaxedPossibility.invocation_ready].

    ** Relaxed-linearizable traces are realizer traces

    [rel_lin_ptraces_ei]: for every relaxed signature [F], sequential
    specification [δ] (a relation), initial state [s0] and complete,
    well-formed trace [s] that is relaxed-linearizable to
    [seq_legal δ s0], [s] is a realizer trace of [EI δ] from [(s0, [])].
    The proof fixes a witness [W] with a [δ]-run and builds the
    possibility run along [s], event by event ([realize]):
    - an overlay invocation inserts its call in phase [ls_inv];
    - at the overlay response of a call [o], the run first linearizes, in
      the order of [W], every operation of [W] up to [o] that it has not
      linearized before: an abstract invocation (the [δ]-step of the
      witness run) followed at once by the abstract response, so the
      pending records of [EI δ] stay empty; then the overlay response
      removes [o] from the pool.
    Every operation linearized at the response of [o] is invoked before
    it ([w_inv_before_res], from the real-time edges of [rhb]).  An older
    call of the same thread that is still in phase [ls_inv] comes later in
    [W], so its operation is semi-independent of the linearized one, in
    the direction (older, younger) that
    [RelaxedPossibility.invocation_ready] checks ([w_ready], from the
    program-order edges of [rhb]).  The invariant [GInv] records the
    linearized prefix of [W], the [δ]-state at its end, and the pool: one
    entry per pending call, newest first.  [rel_lin_ptraces_ei_wf] states
    [rel_lin_ptraces_ei] for every well-formed trace; completeness
    follows from well-formedness and [rel_lin] ([rel_lin_complete]).

    ** Realizer traces are relaxed-linearizable

    - [ptraces_rel_lin]: for every [VF], [v0] and [nu], if every complete,
      well-formed path of [VF] from [v0] is relaxed-linearizable to [nu],
      then so is every complete, well-formed realizer trace of [VF] from
      [v0].  The proof follows the possibility run with the invariant
      [RelaxedGSim.RInv] ([pweaks_rinv]) and concludes with
      [RelaxedGSim.transfer], as [RelaxedGSimSet.gsimset_rel_lin] does for
      module executions.
    - [ptraces_ei_iff_rel_lin]: on complete, well-formed traces, the
      realizer traces of [EI δ] from [(s0, [])] are exactly the traces
      that are relaxed-linearizable to [seq_legal δ s0]
      ([ptraces_rel_lin] with [RelaxedHoareSpec.ei_hvf], and
      [rel_lin_ptraces_ei]).

    ** Copy-cat traces

    - [ptraces_rtraces_complete]: for every [VF] and [v0], every complete,
      well-formed realizer trace of [VF] from [v0] is a copy-cat trace
      over [VF] from [v0].  The run that [pweaks_rinv] builds is reified
      into an execution of the copy-cat [RelaxedHoareCompLin.idF]
      ([RelaxedHoareCompLin.rinv_reify]).
    - [rel_lin_rtraces_ei], [rtraces_ei_iff_rel_lin]: on complete,
      well-formed traces, the copy-cat traces of [EI δ] from [(s0, [])]
      are exactly the traces that are relaxed-linearizable to
      [seq_legal δ s0] ([rel_lin_ptraces_ei] with
      [ptraces_rtraces_complete]; [RelaxedHoareCompLinSpec.cc_rel_lin]
      for the converse).  For complete traces and the effect-at-invocation
      presentation [EI δ] of [seq_legal δ s0], these are the two
      directions of Thm. thm:copycat-char of the paper.
    - [ptraces_ei_iff_rtraces]: on complete, well-formed traces, the
      realizer traces and the copy-cat traces of [EI δ] from [(s0, [])]
      coincide.  The inclusion of the copy-cat traces in the realizer
      traces holds for every trace ([RelaxedGSimSet.ccsim_rtraces] with
      [RelaxedGSimSet.ei_ccsim]).

    ** Prefixes and modules

    - [ptraces_prefix]: the realizer traces of every [VF] are closed
      under prefixes.
    - [rl_prefix_ptraces_ei]: every prefix of a complete, well-formed,
      relaxed-linearizable trace ([ViewLHL.rl_prefix (seq_legal δ s0)],
      complete or not) is a realizer trace of [EI δ] from [(s0, [])].
    - [mtraces_wf]: every overlay trace of every module [M] over every
      underlay [VE] from every [σ0] is well formed.  The invariant [CWF]
      relates the call pool of the tagged module semantics to the overlay
      trace: the pool holds one entry per invoked call, without duplicate
      keys ([tagged_invoke] checks [call_fresh] against it;
      [tagged_return] turns the [ActiveCall] entry of the returning call
      into a [DeadCall] entry with the same key), and every active entry
      is invoked and has not returned.
    - [gsimset_ei_of_rl_prefix]: for every underlay [VE], module [M] and
      initial state [σ0] such that every overlay trace of [M]
      ([MTraces VE M σ0], complete or not) is an [rl_prefix] trace, a set
      simulation [GSimSetRel VE (EI δ) M] relates the initial
      configuration to [{PossOk (s0, []) []}]
      ([RelaxedGSimSet.gsimset_iff_rlinp]).  The possibility-set
      simulation over [EI δ] is thus complete for every module whose
      overlay traces are [ViewLHL.rl_prefix] traces: each such module has
      one from [{PossOk (s0, []) []}].
    - [rcomplin_ei_of_rl_prefix]: under the same hypothesis, copy-cat
      inclusion [RCompLin M VE σ0 (EI δ) (s0, [])]
      ([RelaxedGSimSet.gsimset_iff_complin_ei]).
    - [gsimset_ei_of_completable]: the conclusion of
      [gsimset_ei_of_rl_prefix] for a module whose overlay traces are well
      formed, each extends to a complete overlay trace of the module, and
      every complete overlay trace is relaxed-linearizable.
      [gsimset_ei_of_completable'] has the same conclusion from the last
      two premises: the first holds for every module ([mtraces_wf]).

    ** Exactness for total specifications

    For a total [δ] ([forall st o, exists r st', δ st o r st']):
    - [ptraces_ei_rl_prefix], [ptraces_ei_iff_rl_prefix]: the well-formed
      realizer traces of [EI δ] from [(s0, [])] are exactly the
      [rl_prefix] traces.  Along a well-formed trace [u], the realizer
      run keeps the invariant [PI] ([pweaks_pi]): the pool holds the
      pending calls of [u], each with the operation of its invocation,
      and the [EI δ] state holds a pending operation for every call in
      phase [ls_lini].  [pi_finish] completes the run from the oldest
      pending call to the newest: a call in phase [ls_inv] is linearized
      (a [δ]-step exists by totality, and [invocation_ready] holds because
      the older calls have left the pool), a call in phase [ls_lini] takes
      its abstract response, and the call returns.  The completed trace
      is a complete, well-formed realizer trace, hence relaxed-linearizable
      ([ptraces_rel_lin]).
    - [rl_prefix_rtraces_ei] (for every [δ]) and
      [rtraces_ei_iff_rl_prefix]: the copy-cat traces of [EI δ] from
      [(s0, [])], complete or not, are exactly the [rl_prefix] traces.
    - [gsimset_ei_iff_rl_prefix], [rcomplin_ei_iff_rl_prefix]: for every
      [VE], [M] and [σ0], a set simulation [GSimSetRel VE (EI δ) M] from
      [{PossOk (s0, []) []}] exists, equivalently
      [RCompLin M VE σ0 (EI δ) (s0, [])] holds, iff every overlay trace of
      [M] is an [rl_prefix] trace ([mtraces_wf] and
      [ptraces_ei_rl_prefix] from left to right, [gsimset_ei_of_rl_prefix]
      from right to left).

    ** K / S

    - K ([Print Assumptions]): [rel_lin_complete], [ptraces_prefix],
      [mtraces_wf], [pweaks_pi] and [pi_finish] are closed;
      [rel_lin_ptraces_ei], [rel_lin_ptraces_ei_wf],
      [rl_prefix_ptraces_ei], [gsimset_ei_of_rl_prefix],
      [rcomplin_ei_of_rl_prefix], [gsimset_ei_of_completable] and
      [gsimset_ei_of_completable'] use [Classical_Prop.classic];
      [ptraces_rel_lin] and [ptraces_ei_rl_prefix] use
      [Eqdep.Eq_rect_eq.eq_rect_eq]; [ptraces_ei_iff_rel_lin],
      [ptraces_rtraces_complete], [rel_lin_rtraces_ei],
      [rtraces_ei_iff_rel_lin], [ptraces_ei_iff_rtraces],
      [ptraces_ei_iff_rl_prefix], [rl_prefix_rtraces_ei],
      [rtraces_ei_iff_rl_prefix], [gsimset_ei_iff_rl_prefix] and
      [rcomplin_ei_iff_rl_prefix] use both.  This file applies [classic]
      at one place, [w_ready] (through [NNPP]), which turns the absence of
      a program-order edge into semi-independence; [lin_one], [realize]
      and [rel_lin_ptraces_ei] depend on it through [w_ready].  The other
      uses of [classic] come from the lemmas the file applies:
      [RelaxedHoareCompLin.rinv_reify] (in [ptraces_rtraces_complete]),
      [RelaxedGSimSet.ei_ccsim] and [RelaxedGSimSet.gsimset_iff_complin_ei]
      (in [rcomplin_ei_of_rl_prefix], [ptraces_ei_iff_rtraces],
      [rtraces_ei_iff_rl_prefix] and [rcomplin_ei_iff_rl_prefix]), and
      [RelaxedHoareCompLinSpec.cc_rel_lin] and
      [RelaxedHoareCompLinSpec.cc_trace_wf] (in [rtraces_ei_iff_rel_lin]
      and [rtraces_ei_iff_rl_prefix]).  [eq_rect_eq] comes from
      [PrefixView.res_ret] (in [pweaks_rinv]) and [RelaxedGSim.transfer]
      (in [ptraces_rel_lin]).
    - S: generic in the relaxed signature, the sequential specification
      [δ], the initial states, the underlay [VE] and the module [M].
      [rel_lin_ptraces_ei], [ptraces_rel_lin], [ptraces_ei_iff_rel_lin],
      [ptraces_rtraces_complete], [rel_lin_rtraces_ei],
      [rtraces_ei_iff_rel_lin] and [ptraces_ei_iff_rtraces] are about
      complete, well-formed traces; the prefix, module and total-[δ]
      results cover every trace, complete or not.  The module-level
      completeness theorems [gsimset_ei_of_rl_prefix] and
      [rcomplin_ei_of_rl_prefix] are for modules whose overlay traces are
      [ViewLHL.rl_prefix] traces; for a total [δ] the premise is also
      necessary ([gsimset_ei_iff_rl_prefix], [rcomplin_ei_iff_rl_prefix]). *)

Require Import Stdlib.Lists.List.
Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.PArith.PArith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Sorting.Sorted.
Require Import Stdlib.Logic.Classical_Prop.
Require Import Stdlib.Relations.Relation_Definitions.
Require Import Stdlib.Relations.Relation_Operators.

Require Import models.EffectSignatures.
Require Import models.RelaxedSignature.
Require Import models.LinCCAL.
Require Import models.simlin.RelaxedLTS.
Require Import models.simlin.RelaxedLang.
Require Import models.simlin.RelaxedPossibility.
Require Import models.simlin.RelaxedModuleSemantics.
Require Import models.simlin.RelaxedTraceLin.
Require Import models.view.PrefixView.
Require Import models.view.ViewPossibility.
Require Import models.view.ViewLHL.
Require Import models.simlin.RelaxedGSim.
Require Import models.simlin.RelaxedHoareSpec.
Require Import models.simlin.RelaxedHoareCompLin.
Require Import models.simlin.RelaxedHoareCompLinSpec.
Require Import models.simlin.RelaxedGSimSet.
Require Import models.simlin.RelaxedGSimSetRefine.

Import ListNotations.

Module RelaxedGSimSetRelLin.
  Import LinCCALBase RelaxedSig RelaxedLTSSpec RelaxedTraceLin.
  Import ViewPossibility RelaxedPossibility RelaxedModuleSemantics.
  Import RelaxedGSim RelaxedHoareCompLin RelaxedGSimSet.

  (** ** List facts *)

  Lemma firstn_snoc_nth {A : Type} (l : list A) n x :
    nth_error l n = Some x -> firstn (S n) l = firstn n l ++ [x].
  Proof.
    revert n. induction l as [| y l IH]; intros [| n] H; cbn in H; try discriminate.
    - injection H as ->. reflexivity.
    - change (y :: firstn (S n) l = (y :: firstn n l) ++ [x]). rewrite (IH n H). reflexivity.
  Qed.

  Lemma skipn_nth {A : Type} (l : list A) n x :
    nth_error l n = Some x -> skipn n l = x :: skipn (S n) l.
  Proof.
    revert n. induction l as [| y l IH]; intros [| n] H; cbn in H; try discriminate.
    - injection H as ->. reflexivity.
    - change (skipn n l = x :: skipn (S n) l). exact (IH n H).
  Qed.

  Lemma before_of_idx {A : Type} (l : list A) i j a b :
    i < j -> nth_error l i = Some a -> nth_error l j = Some b -> before l a b.
  Proof.
    intros Hij Ha Hb. exists (firstn i l), (skipn (S i) l). split.
    - rewrite <- (skipn_nth l i a Ha). symmetry. apply firstn_skipn.
    - apply (nth_error_In _ (j - S i)). rewrite nth_error_skipn.
      replace (S i + (j - S i)) with j by lia. exact Hb.
  Qed.

  Lemma before_split {A : Type} (l : list A) n a b :
    nth_error l n = Some a -> In b l -> ~ In b (firstn n l) -> b <> a -> before l a b.
  Proof.
    intros Ha Hb Hnf Hne. exists (firstn n l), (skipn (S n) l). split.
    - rewrite <- (skipn_nth l n a Ha). symmetry. apply firstn_skipn.
    - rewrite <- (firstn_skipn n l) in Hb. apply in_app_or in Hb as [Hb | Hb]; [contradiction |].
      rewrite (skipn_nth l n a Ha) in Hb. destruct Hb as [Hb | Hb]; [congruence | exact Hb].
  Qed.

  Lemma ss_mid {A : Type} (R : A -> A -> Prop) (pre post : list A) x :
    StronglySorted R (pre ++ x :: post) -> Forall (R x) post.
  Proof.
    induction pre as [| y pre IH]; cbn; intros H; apply StronglySorted_inv in H as [H1 H2];
      [exact H2 | exact (IH H1)].
  Qed.

  Lemma ss_remove {A : Type} (R : A -> A -> Prop) (pre post : list A) x :
    StronglySorted R (pre ++ x :: post) -> StronglySorted R (pre ++ post).
  Proof.
    induction pre as [| y pre IH]; cbn; intros H; apply StronglySorted_inv in H as [H1 H2]; [exact H1 |].
    constructor; [exact (IH H1) |]. rewrite Forall_forall in H2 |- *. intros z Hz. apply H2.
    apply in_app_or in Hz as [Hz | Hz]; apply in_or_app; [left | right; right]; exact Hz.
  Qed.

  Lemma ss_replace {A : Type} (R : A -> A -> Prop) (pre post : list A) x y :
    (forall z, R x z -> R y z) -> (forall z, R z x -> R z y) ->
    StronglySorted R (pre ++ x :: post) -> StronglySorted R (pre ++ y :: post).
  Proof.
    intros Hl Hr. induction pre as [| z pre IH]; cbn; intros H; apply StronglySorted_inv in H as [H1 H2].
    - constructor; [exact H1 |]. rewrite Forall_forall in H2 |- *. intros w Hw. exact (Hl w (H2 w Hw)).
    - constructor; [exact (IH H1) |]. rewrite Forall_forall in H2 |- *. intros w Hw.
      apply in_app_or in Hw as [Hw | [<- | Hw]].
      + apply H2. apply in_or_app. left. exact Hw.
      + apply Hr. apply H2. apply in_or_app. right. left. reflexivity.
      + apply H2. apply in_or_app. right. right. exact Hw.
  Qed.

  Lemma domain_mid {F : RelaxedSig.t} (pre post : LinPool F) e :
    lin_domain (pre ++ e :: post) = lin_domain pre ++ lin_key e :: lin_domain post.
  Proof. unfold lin_domain. rewrite map_app. reflexivity. Qed.

  Lemma key_make {F : RelaxedSig.t} (k : CallKey F) st : lin_key (make_lin_entry k st) = k.
  Proof. destruct k; reflexivity. Qed.

  (** ** Pool updates around a given entry

      The converses of [RelaxedGSim.liu_split], [lu_split] and
      [lr_split]: each update is built from the decomposition of the pool
      around the entry it changes. *)

  Section PoolBuild.
    Context {F : RelaxedSig.t}.

    Lemma liu_build t h m (pre post : LinPool F) :
      ~ In (t, h) (lin_domain pre) -> invocation_ready t m post ->
      lin_invoke_update t h m (pre ++ make_lin_entry (t, h) (ls_inv m) :: post)
                              (pre ++ make_lin_entry (t, h) (ls_lini m) :: post).
    Proof.
      induction pre as [| e pre IH]; intros Hn Hr; cbn.
      - constructor. exact Hr.
      - constructor; [intros Heq; apply Hn; left; exact Heq |].
        apply IH; [intros H; apply Hn; right; exact H | exact Hr].
    Qed.

    Lemma lu_build k b a (pre post : LinPool F) :
      ~ In k (lin_domain pre) ->
      lin_update k b a (pre ++ make_lin_entry k b :: post) (pre ++ make_lin_entry k a :: post).
    Proof.
      induction pre as [| e pre IH]; intros Hn; cbn.
      - constructor.
      - constructor; [intros Heq; apply Hn; left; exact Heq |].
        apply IH. intros H; apply Hn; right; exact H.
    Qed.

    Lemma lr_build k st (pre post : LinPool F) :
      ~ In k (lin_domain pre) -> lin_remove k st (pre ++ make_lin_entry k st :: post) (pre ++ post).
    Proof.
      induction pre as [| e pre IH]; intros Hn; cbn.
      - constructor.
      - constructor; [intros Heq; apply Hn; left; exact Heq |].
        apply IH. intros H; apply Hn; right; exact H.
    Qed.
  End PoolBuild.

  (** ** Events at an index of a trace *)

  Section Index.
    Context {F : RelaxedSig.t} (s : list (ThreadEvent F)).

    Abbreviation inv := (inv_at (@PrefixView.sel F) s).
    Abbreviation res := (res_at (@PrefixView.sel F) s).

    Lemma inv_at_nth i t h m :
      nth_error s i = Some (Build_ThreadEvent t (InvEv h m)) -> inv i (t, h) m.
    Proof. intros H. exists (Build_ThreadEvent t (InvEv h m)). split; [exact H | reflexivity]. Qed.

    Lemma res_at_nth j t h m (r : Sig.ar m) :
      nth_error s j = Some (Build_ThreadEvent t (ResEv h m r)) -> res j (t, h) m r.
    Proof. intros H. exists (Build_ThreadEvent t (ResEv h m r)). split; [exact H | reflexivity]. Qed.

    Lemma inv_res_ne i j k m k' m' (r : Sig.ar m') : inv i k m -> res j k' m' r -> i <> j.
    Proof.
      intros (x & Hx & Hs) (y & Hy & Hs') ->. rewrite Hx in Hy. injection Hy as <-.
      unfold PrefixView.sel in *. rewrite Hs in Hs'. discriminate Hs'.
    Qed.

    (** The operation record of a response, without inverting the
        dependent pair of the operation and its result. *)
    Definition res_op (ev : ThreadEvent F) : option (Op F) :=
      match te_ev F ev with
      | ResEv h o r => Some (Build_Op (te_tid F ev, h) o r)
      | InvEv _ _ => None
      end.

    Lemma res_same j k m (r : Sig.ar m) k' m' (r' : Sig.ar m') :
      res j k m r -> res j k' m' r' -> Build_Op k m r = Build_Op k' m' r'.
    Proof.
      intros (x & Hx & Hs) (y & Hy & Hs'). rewrite Hx in Hy. injection Hy as <-.
      unfold PrefixView.sel in *. rewrite Hs in Hs'.
      apply (f_equal (fun oe => match oe with Some e => res_op e | None => None end)) in Hs'.
      cbn in Hs'. destruct k, k'. exact (RelaxedHoareSpec.some_eq _ _ Hs').
    Qed.
  End Index.

  (** ** The realizer run of a relaxed-linearizable trace

      Fixed: a well-formed trace [s], a witness [W] of its relaxed
      linearizability to [seq_legal δ s0], and a [δ]-run of [W] from [s0]
      to [sf]. *)

  Section Realize.
    Context {F : RelaxedSig.t} {St : Type}.
    Context (δ : St -> forall o : Sig.op (RelaxedSig.effect F), Sig.ar o -> St -> Prop) (s0 : St).
    Context (s : list (ThreadEvent F)) (W : list (Op F)) (sf : St).
    Context (Hwf : PrefixView.wf s).
    Context (HW : rel_lin_witness (@PrefixView.sel F) s (semi_independent F) (RelaxedHoareSpec.seq_legal δ s0) W).
    Context (Hrun : RelaxedHoareSpec.seq_run δ s0 W sf).

    Abbreviation inv := (inv_at (@PrefixView.sel F) s).
    Abbreviation res := (res_at (@PrefixView.sel F) s).
    Abbreviation V := (RelaxedHoareSpec.EI δ).
    Abbreviation POk sm pool := (@PossOk F V (sm, []) pool).

    (** *** Facts about the witness [W] of [s] *)

    Lemma w_nd : NoDup (map op_key W). Proof. exact (proj1 (proj2 HW)). Qed.
    Lemma w_occ o : In o W -> occurs (@PrefixView.sel F) s o. Proof. exact (proj1 (proj2 (proj2 HW)) o). Qed.
    Lemma w_cov i k m : inv i k m -> exists o, In o W /\ op_key o = k.
    Proof. exact (proj1 (proj2 (proj2 (proj2 HW))) i k m). Qed.
    Lemma w_ord o o' : In o W -> In o' W -> rhb (@PrefixView.sel F) s (semi_independent F) o o' -> before W o o'.
    Proof. exact (proj2 (proj2 (proj2 (proj2 HW))) o o'). Qed.

    Lemma w_eq o o' : In o W -> In o' W -> op_key o = op_key o' -> o = o'.
    Proof. exact (RelaxedHoareSpec.nodup_key_eq W o o' w_nd). Qed.

    Lemma w_idx i j x y : nth_error W i = Some x -> nth_error W j = Some y -> op_key x = op_key y -> i = j.
    Proof.
      intros Hi Hj Hk. apply (proj1 (NoDup_nth_error (map op_key W)) w_nd).
      - rewrite length_map. apply nth_error_Some. congruence.
      - rewrite !nth_error_map, Hi, Hj. cbn. rewrite Hk. reflexivity.
    Qed.

    Lemma w_firstn_idx n i x : nth_error W i = Some x -> In x (firstn n W) -> i < n.
    Proof.
      intros Hi Hx. destruct (In_nth_error _ _ Hx) as (j & Hj).
      apply PrefixView.nth_firstn in Hj as [Hjn Hj].
      pose proof (w_idx _ _ _ _ Hi Hj eq_refl). lia.
    Qed.

    Lemma before_idx (a b : Op F) :
      before W a b -> exists i j, i < j /\ nth_error W i = Some a /\ nth_error W j = Some b.
    Proof.
      intros (l1 & l2 & Heq & Hb). destruct (In_nth_error _ _ Hb) as (n & Hn).
      exists (length l1), (length l1 + S n). rewrite Heq. split; [lia |]. split.
      - rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
      - rewrite nth_error_app2 by lia. replace (length l1 + S n - length l1) with (S n) by lia. exact Hn.
    Qed.

    Lemma w_before_asym a b : before W a b -> before W b a -> False.
    Proof.
      intros Hab Hba.
      destruct (before_idx _ _ Hab) as (i & j & Hij & Hi & Hj).
      destruct (before_idx _ _ Hba) as (j' & i' & Hji & Hj' & Hi').
      pose proof (w_idx _ _ _ _ Hi Hi' eq_refl) as <-.
      pose proof (w_idx _ _ _ _ Hj Hj' eq_refl) as <-. lia.
    Qed.

    Lemma w_inv o : In o W -> exists i, inv i (op_key o) (op_op o).
    Proof. intros Ho. exact (proj1 (w_occ o Ho)). Qed.

    Lemma w_op o i m : In o W -> inv i (op_key o) m -> op_op o = m.
    Proof.
      intros Ho Hi. destruct (w_inv o Ho) as (i' & Hi').
      exact (inv_op_unique s _ _ _ _ _ Hwf Hi' Hi).
    Qed.

    (** The crossing check of [invocation_ready], in the direction
        (older, younger). *)
    Lemma w_ready o o' i i' :
      In o W -> In o' W -> inv i (op_key o) (op_op o) -> inv i' (op_key o') (op_op o') -> i < i' ->
      fst (op_key o) = fst (op_key o') -> before W o' o -> semi_independent F (op_op o) (op_op o').
    Proof.
      intros Ho Ho' Hi Hi' Hlt Ht Hb. apply NNPP. intros Hn.
      assert (Hr : rhb (@PrefixView.sel F) s (semi_independent F) o o')
        by (right; split; [exact Ht | exists i, i'; auto]).
      exact (w_before_asym _ _ (w_ord o o' Ho Ho' Hr) Hb).
    Qed.

    (** Real time: a call at or before [o] in [W] is invoked before [o]
        responds. *)
    Lemma w_inv_before_res o1 o i j :
      In o1 W -> In o W -> (o1 = o \/ before W o1 o) ->
      inv i (op_key o1) (op_op o1) -> res j (op_key o) (op_op o) (op_ret o) -> i < j.
    Proof.
      intros Ho1 Ho Hb Hi Hj. pose proof Hwf as (Hw1 & _ & Hw3).
      destruct (Nat.lt_ge_cases i j) as [H | H]; [exact H | exfalso].
      destruct Hb as [-> | Hb].
      - destruct (Hw3 _ _ _ _ Hj) as (i' & Hi'j & Hi'). pose proof (Hw1 _ _ _ _ _ Hi Hi') as ->. lia.
      - assert (Hne : i <> j) by exact (inv_res_ne s _ _ _ _ _ _ _ Hi Hj).
        assert (Hr : rhb (@PrefixView.sel F) s (semi_independent F) o o1)
          by (left; exists j, i; split; [exact Hj |]; split; [exact Hi | lia]).
        exact (w_before_asym _ _ Hb (w_ord o o1 Ho Ho1 Hr)).
    Qed.

    (** *** The invariant of the realizer run

        After the first [N] events of [s], the first [n] operations of
        [W] are linearized; the specification state is [(sm, [])], where
        [sm] ends the [δ]-run of [firstn n W]; the pool holds one entry per
        call invoked and not returned among the first [N] events, in phase
        [ls_inv] if the call is not linearized and in phase [ls_linr] (with
        the result of [W]) if it is, newest first. *)

    Definition older (e e' : LinEntry F) : Prop :=
      forall i i' m m', inv i (lin_key e) m -> inv i' (lin_key e') m' -> i' < i.

    Record GInv (N n : nat) (sm : St) (pool : LinPool F) : Prop := {
      g_len : n <= length W;
      g_run1 : RelaxedHoareSpec.seq_run δ s0 (firstn n W) sm;
      g_run2 : RelaxedHoareSpec.seq_run δ sm (skipn n W) sf;
      g_linv : forall o, In o (firstn n W) -> exists i, i < N /\ inv i (op_key o) (op_op o);
      g_lres : forall j k m (r : Sig.ar m), j < N -> res j k m r -> exists o, In o (firstn n W) /\ op_key o = k;
      g_nd : NoDup (lin_domain pool);
      g_ent : forall e, In e pool ->
        (exists i k m, e = make_lin_entry k (ls_inv m) /\ i < N /\ inv i k m /\
           forall o, In o (firstn n W) -> op_key o <> k) \/
        (exists o, In o (firstn n W) /\ e = make_lin_entry (op_key o) (ls_linr (op_op o) (op_ret o)));
      g_pend : forall e, In e pool -> forall j m (r : Sig.ar m), j < N -> ~ res j (lin_key e) m r;
      g_cov : forall i k m, i < N -> inv i k m ->
        (forall j m' (r' : Sig.ar m'), j < N -> ~ res j k m' r') -> In k (lin_domain pool);
      g_ord : StronglySorted older pool
    }.

    Lemma g_init : GInv 0 0 s0 [].
    Proof.
      constructor; cbn.
      - lia.
      - constructor.
      - exact Hrun.
      - intros o [].
      - intros j k m r Hj. lia.
      - constructor.
      - intros e [].
      - intros e [].
      - intros i k m Hi. lia.
      - constructor.
    Qed.

    Lemma g_entry_inv N n sm pool e :
      GInv N n sm pool -> In e pool -> exists i m, i < N /\ inv i (lin_key e) m.
    Proof.
      intros HG He. destruct (g_ent _ _ _ _ HG e He) as [(i & k & m & -> & Hi & Hinv & _) | (o & Ho & ->)].
      - exists i, m. rewrite key_make. auto.
      - destruct (g_linv _ _ _ _ HG o Ho) as (i & Hi & Hinv). exists i, (op_op o). rewrite key_make. auto.
    Qed.

    (** *** Linearizing the next operation of the witness *)

    Lemma lin_one N n sm pool t' h' m' (r' : Sig.ar m') :
      GInv N n sm pool -> nth_error W n = Some (Build_Op (t', h') m' r') ->
      (exists i, i < N /\ inv i (t', h') m') ->
      (forall j m (r : Sig.ar m), j < N -> ~ res j (t', h') m r) ->
      exists sm' pool', GInv N (S n) sm' pool' /\ poss_steps V (POk sm pool) (POk sm' pool').
    Proof.
      intros HG Hn (i' & Hi'N & Hi') Hnr.
      set (o' := Build_Op (t', h') m' r') in *.
      assert (HoW : In o' W) by exact (nth_error_In _ _ Hn).
      assert (Hno : ~ In o' (firstn n W)) by (intros H; pose proof (w_firstn_idx _ _ _ Hn H); lia).
      pose proof (g_cov _ _ _ _ HG _ _ _ Hi'N Hi' Hnr) as Hdom.
      apply in_map_iff in Hdom as (e & Hke & He).
      destruct (g_ent _ _ _ _ HG e He) as [(i2 & k2 & m2 & -> & Hi2N & Hi2 & Hnot) | (o2 & Ho2 & ->)].
      2: { exfalso. rewrite key_make in Hke. apply Hno.
           rewrite <- (w_eq o2 o' (PrefixView.In_firstn _ _ _ Ho2) HoW Hke). exact Ho2. }
      rewrite key_make in Hke. subst k2.
      pose proof (w_op o' i2 m2 HoW Hi2) as Hm2. cbn in Hm2. subst m2.
      destruct (in_split _ _ He) as (pre & post & Hpool).
      pose proof (g_nd _ _ _ _ HG) as Hnd. rewrite Hpool, domain_mid, key_make in Hnd.
      assert (Hpre : ~ In (t', h') (lin_domain pre))
        by (intros H; apply (NoDup_remove_2 _ _ _ Hnd); apply in_or_app; left; exact H).
      assert (Hpost : ~ In (t', h') (lin_domain post))
        by (intros H; apply (NoDup_remove_2 _ _ _ Hnd); apply in_or_app; right; exact H).
      (* every older entry of the same thread still in phase [ls_inv] lets [o'] overtake it *)
      assert (Hready : invocation_ready t' m' post).
      { unfold invocation_ready. rewrite Forall_forall. intros e2 He2.
        assert (He2p : In e2 pool) by (rewrite Hpool; apply in_or_app; right; right; exact He2).
        unfold older_entry_allows_invocation.
        destruct (g_ent _ _ _ _ HG e2 He2p) as [(i3 & k3 & m3 & -> & Hi3N & Hi3 & Hnot3) | (o3 & Ho3 & ->)].
        2: { right. exact I. }
        destruct (Pos.eq_dec (lin_tid F (make_lin_entry k3 (ls_inv m3))) t') as [Ht | Ht]; [right | left; exact Ht].
        cbn. cbn in Ht.
        destruct (w_cov _ _ _ Hi3) as (o3 & Ho3 & Hk3). subst k3.
        pose proof (w_op o3 i3 m3 Ho3 Hi3) as Hm3. subst m3.
        assert (Hlt : i3 < i').
        { pose proof (g_ord _ _ _ _ HG) as Hss. rewrite Hpool in Hss.
          pose proof (ss_mid _ _ _ _ Hss) as Hall. rewrite Forall_forall in Hall.
          apply (Hall _ He2 i' i3 m' (op_op o3)); rewrite key_make; assumption. }
        assert (Hne : o3 <> o').
        { intros Heq. apply Hpost. change (t', h') with (op_key o'). rewrite <- Heq. apply in_map_iff.
          exists (make_lin_entry (op_key o3) (ls_inv (op_op o3))). split; [apply key_make | exact He2]. }
        assert (Hnf : ~ In o3 (firstn n W)) by (intros H; exact (Hnot3 o3 H eq_refl)).
        pose proof (before_split W n o' o3 Hn Ho3 Hnf Hne) as Hb.
        exact (w_ready o3 o' i3 i' Ho3 HoW Hi3 Hi' Hlt Ht Hb). }
      (* the [δ]-step of [o'] *)
      pose proof (g_run2 _ _ _ _ HG) as Hr2. rewrite (skipn_nth W n _ Hn) in Hr2.
      inversion Hr2 as [| sa oa s1 Wa sb Hd Hr3 Hsa Hoa Hsb]. cbn in Hd.
      set (pool1 := pre ++ make_lin_entry (t', h') (ls_lini m') :: post).
      set (pool2 := pre ++ make_lin_entry (t', h') (ls_linr m' r') :: post).
      exists s1, pool2. split.
      2: { apply rt_trans with (y := @PossOk F V (s1, [o']) pool1).
           - apply rt_step. rewrite Hpool. apply (ps_inv V t' h' m').
             + apply liu_build; assumption.
             + cbn. exists r', s1. split; [exact Hd | reflexivity].
           - apply rt_step. apply (ps_ret V t' h' m' r').
             + apply lu_build. exact Hpre.
             + cbn. exists [], []. split; reflexivity. }
      assert (Hdom2 : lin_domain pool2 = lin_domain pool)
        by (unfold pool2; rewrite Hpool, !domain_mid, !key_make; reflexivity).
      assert (Hfs : firstn (S n) W = firstn n W ++ [o']) by exact (firstn_snoc_nth W n _ Hn).
      assert (Hin2 : forall e3, In e3 pool2 ->
                e3 = make_lin_entry (t', h') (ls_linr m' r') \/ (In e3 pool /\ lin_key e3 <> (t', h'))).
      { intros e3 He3. unfold pool2 in He3. apply in_app_or in He3 as [He3 | [<- | He3]].
        - right. split; [rewrite Hpool; apply in_or_app; left; exact He3 |].
          intros Hk. apply Hpre. rewrite <- Hk. apply in_map. exact He3.
        - left. reflexivity.
        - right. split; [rewrite Hpool; apply in_or_app; right; right; exact He3 |].
          intros Hk. apply Hpost. rewrite <- Hk. apply in_map. exact He3. }
      constructor.
      - assert (n < length W) by (apply nth_error_Some; congruence). lia.
      - rewrite Hfs. exact (RelaxedHoareSpec.seq_run_snoc δ s0 (firstn n W) sm o' s1 (g_run1 _ _ _ _ HG) Hd).
      - exact Hr3.
      - intros o Ho. rewrite Hfs in Ho. apply in_app_or in Ho as [Ho | [<- | []]].
        + exact (g_linv _ _ _ _ HG o Ho).
        + exists i'. split; assumption.
      - intros j k m r Hj Hres. destruct (g_lres _ _ _ _ HG _ _ _ _ Hj Hres) as (o & Ho & Hk).
        exists o. split; [rewrite Hfs; apply in_or_app; left; exact Ho | exact Hk].
      - rewrite Hdom2. exact (g_nd _ _ _ _ HG).
      - intros e3 He3. destruct (Hin2 e3 He3) as [-> | (He3p & Hk3)].
        + right. exists o'. split; [rewrite Hfs; apply in_or_app; right; left; reflexivity | reflexivity].
        + destruct (g_ent _ _ _ _ HG e3 He3p) as [(i3 & k3 & m3 & -> & Hi3N & Hi3 & Hnot3) | (o3 & Ho3 & ->)].
          * left. exists i3, k3, m3. split; [reflexivity |]. split; [exact Hi3N |]. split; [exact Hi3 |].
            intros o Ho. rewrite Hfs in Ho. apply in_app_or in Ho as [Ho | [<- | []]]; [exact (Hnot3 o Ho) |].
            rewrite key_make in Hk3. cbn. intros Heq. apply Hk3. symmetry. exact Heq.
          * right. exists o3. split; [rewrite Hfs; apply in_or_app; left; exact Ho3 | reflexivity].
      - intros e3 He3 j m r Hj. destruct (Hin2 e3 He3) as [-> | (He3p & _)].
        + rewrite key_make. exact (Hnr j m r Hj).
        + exact (g_pend _ _ _ _ HG e3 He3p j m r Hj).
      - intros i k m Hi Hinv Hnores. rewrite Hdom2. exact (g_cov _ _ _ _ HG i k m Hi Hinv Hnores).
      - unfold pool2. pose proof (g_ord _ _ _ _ HG) as Hss. rewrite Hpool in Hss.
        refine (ss_replace _ _ _ _ _ _ _ Hss); intros z Hz; exact Hz.
    Qed.

    Lemma lin_upto N : forall d n sm pool,
      GInv N n sm pool -> n + d <= length W ->
      (forall m o, n <= m -> m < n + d -> nth_error W m = Some o ->
         (exists i, i < N /\ inv i (op_key o) (op_op o)) /\
         (forall j m' (r : Sig.ar m'), j < N -> ~ res j (op_key o) m' r)) ->
      exists sm' pool', GInv N (n + d) sm' pool' /\ poss_steps V (POk sm pool) (POk sm' pool').
    Proof.
      induction d as [| d IH]; intros n sm pool HG Hle Hc.
      - exists sm, pool. rewrite Nat.add_0_r. split; [exact HG | apply rt_refl].
      - destruct (nth_error W n) as [o |] eqn:Hn; [| apply nth_error_None in Hn; lia].
        destruct (Hc n o ltac:(lia) ltac:(lia) Hn) as [Hi Hnr].
        destruct o as [[t' h'] m' r'].
        destruct (lin_one N n sm pool t' h' m' r' HG Hn Hi Hnr) as (sm1 & pool1 & HG1 & Hs1).
        assert (Hc1 : forall m o, S n <= m -> m < S n + d -> nth_error W m = Some o ->
                  (exists i, i < N /\ inv i (op_key o) (op_op o)) /\
                  (forall j m' (r : Sig.ar m'), j < N -> ~ res j (op_key o) m' r))
          by (intros m o Hm1 Hm2 Hm; apply (Hc m o); [lia | lia | exact Hm]).
        destruct (IH (S n) sm1 pool1 HG1 ltac:(lia) Hc1) as (sm2 & pool2 & HG2 & Hs2).
        exists sm2, pool2. split; [replace (n + S d) with (S n + d) by lia; exact HG2 |].
        eapply rt_trans; [exact Hs1 | exact Hs2].
    Qed.

    (** *** The two kinds of overlay events *)

    Lemma step_inv N n sm pool t h m :
      GInv N n sm pool -> nth_error s N = Some (Build_ThreadEvent t (InvEv h m)) ->
      lin_fresh (t, h) pool /\ GInv (S N) n sm (make_lin_entry (t, h) (ls_inv m) :: pool).
    Proof.
      intros HG Hn. pose proof (inv_at_nth s N t h m Hn) as HiN.
      pose proof Hwf as (Hw1 & Hw2 & Hw3).
      assert (Hnew : forall i m0, i < N -> ~ inv i (t, h) m0).
      { intros i m0 Hi Hinv. pose proof (Hw1 _ _ _ _ _ Hinv HiN). lia. }
      assert (Hfresh : lin_fresh (t, h) pool).
      { intros Hin. apply in_map_iff in Hin as (e & Hk & He).
        destruct (g_entry_inv _ _ _ _ _ HG He) as (i & m0 & Hi & Hinv). rewrite Hk in Hinv.
        exact (Hnew _ _ Hi Hinv). }
      split; [exact Hfresh |].
      assert (HresN : forall j k m1 (r : Sig.ar m1), j < S N -> res j k m1 r -> j < N).
      { intros j k m1 r Hj Hres. destruct (Nat.eq_dec j N) as [-> | Hne]; [| lia].
        exfalso. exact (inv_res_ne s _ _ _ _ _ _ _ HiN Hres eq_refl). }
      constructor.
      - exact (g_len _ _ _ _ HG).
      - exact (g_run1 _ _ _ _ HG).
      - exact (g_run2 _ _ _ _ HG).
      - intros o Ho. destruct (g_linv _ _ _ _ HG o Ho) as (i & Hi & Hinv). exists i. split; [lia | exact Hinv].
      - intros j k m1 r Hj Hres. exact (g_lres _ _ _ _ HG j k m1 r (HresN _ _ _ _ Hj Hres) Hres).
      - unfold lin_domain. cbn. constructor; [exact Hfresh | exact (g_nd _ _ _ _ HG)].
      - intros e He. destruct He as [<- | He].
        + left. exists N, (t, h), m. split; [reflexivity |]. split; [lia |]. split; [exact HiN |].
          intros o Ho Hk. destruct (g_linv _ _ _ _ HG o Ho) as (i & Hi & Hinv). rewrite Hk in Hinv.
          exact (Hnew _ _ Hi Hinv).
        + destruct (g_ent _ _ _ _ HG e He) as [(i & k & m0 & -> & Hi & Hinv & Hnot) | Hr]; [left | right; exact Hr].
          exists i, k, m0. split; [reflexivity |]. split; [lia |]. auto.
      - intros e He j m1 r Hj Hres. pose proof (HresN _ _ _ _ Hj Hres) as HjN. destruct He as [<- | He].
        + rewrite key_make in Hres. destruct (Hw3 _ _ _ _ Hres) as (i & Hij & Hinv). exact (Hnew i m1 ltac:(lia) Hinv).
        + exact (g_pend _ _ _ _ HG e He j m1 r HjN Hres).
      - intros i k m1 Hi Hinv Hnores. destruct (Nat.eq_dec i N) as [-> | Hne].
        + destruct (PrefixView.inv_det s N k (t, h) m1 m Hinv HiN) as [-> _]. unfold lin_domain. cbn. left. reflexivity.
        + right. apply (g_cov _ _ _ _ HG i k m1 ltac:(lia) Hinv). intros j m' r' Hj. apply Hnores. lia.
      - constructor; [exact (g_ord _ _ _ _ HG) |]. rewrite Forall_forall. intros e He i i' m1 m2 Hi Hi'.
        rewrite key_make in Hi. pose proof (Hw1 _ _ _ _ _ Hi HiN) as ->.
        destruct (g_entry_inv _ _ _ _ _ HG He) as (i0 & m0 & Hi0 & Hinv0).
        pose proof (Hw1 _ _ _ _ _ Hi' Hinv0) as ->. exact Hi0.
    Qed.

    Lemma step_res N n sm pool t h m (r : Sig.ar m) :
      GInv N n sm pool -> nth_error s N = Some (Build_ThreadEvent t (ResEv h m r)) ->
      exists n' sm' pool' pool'', poss_steps V (POk sm pool) (POk sm' pool') /\
        lin_remove (t, h) (ls_linr m r) pool' pool'' /\ GInv (S N) n' sm' pool''.
    Proof.
      intros HG Hn. pose proof (res_at_nth s N t h m r Hn) as HjN.
      pose proof Hwf as (Hw1 & Hw2 & Hw3).
      destruct (Hw3 _ _ _ _ HjN) as (i0 & Hi0N & Hi0).
      destruct (w_cov _ _ _ Hi0) as (o & HoW & Hko).
      destruct (w_occ o HoW) as [_ (j & Hj)].
      rewrite Hko in Hj. pose proof (Hw2 _ _ _ _ _ _ _ Hj HjN) as ->.
      pose proof (res_same s _ _ _ _ _ _ _ Hj HjN) as Heo.
      assert (Ho : o = Build_Op (t, h) m r) by (rewrite <- Heo, <- Hko; destruct o; reflexivity).
      subst o. clear Hko Heo Hj.
      destruct (In_nth_error _ _ HoW) as (mo & Hmo).
      (* linearize the witness up to and including the returning call *)
      assert (Hext : exists n' sm' pool', mo < n' /\ GInv N n' sm' pool' /\ poss_steps V (POk sm pool) (POk sm' pool')).
      { destruct (Nat.lt_ge_cases mo n) as [Hlt | Hge].
        - exists n, sm, pool. split; [exact Hlt |]. split; [exact HG | apply rt_refl].
        - assert (Hle : n + (S mo - n) <= length W) by (assert (mo < length W) by (apply nth_error_Some; congruence); lia).
          assert (Hc : forall m1 o1, n <= m1 -> m1 < n + (S mo - n) -> nth_error W m1 = Some o1 ->
                    (exists i, i < N /\ inv i (op_key o1) (op_op o1)) /\
                    (forall j m' (r' : Sig.ar m'), j < N -> ~ res j (op_key o1) m' r')).
          { intros m1 o1 Hm1 Hm2 Hm1W. assert (Ho1W : In o1 W) by exact (nth_error_In _ _ Hm1W). split.
            - destruct (w_inv o1 Ho1W) as (i1 & Hi1). exists i1. split; [| exact Hi1].
              apply (w_inv_before_res o1 (Build_Op (t, h) m r) i1 N Ho1W HoW); [| exact Hi1 | exact HjN].
              destruct (Nat.eq_dec m1 mo) as [-> | Hne].
              + left. rewrite Hmo in Hm1W. injection Hm1W as <-. reflexivity.
              + right. exact (before_of_idx W m1 mo _ _ ltac:(lia) Hm1W Hmo).
            - intros j m2 r2 Hj Hres. destruct (g_lres _ _ _ _ HG _ _ _ _ Hj Hres) as (o2 & Ho2 & Hk2).
              pose proof (w_eq o2 o1 (PrefixView.In_firstn _ _ _ Ho2) Ho1W Hk2) as ->.
              pose proof (w_firstn_idx _ _ _ Hm1W Ho2). lia. }
          destruct (lin_upto N (S mo - n) n sm pool HG Hle Hc) as (sm' & pool' & HG' & Hs).
          exists (n + (S mo - n)), sm', pool'. split; [lia |]. split; assumption. }
      destruct Hext as (n' & sm' & pool' & Hmo' & HG' & Hs).
      assert (HoF : In (Build_Op (t, h) m r) (firstn n' W))
        by (apply (nth_error_In _ mo); apply PrefixView.nth_firstn; auto).
      assert (Hnr0 : forall j m1 (r1 : Sig.ar m1), j < N -> ~ res j (t, h) m1 r1).
      { intros j m1 r1 Hj Hres. pose proof (Hw2 _ _ _ _ _ _ _ Hres HjN). lia. }
      pose proof (g_cov _ _ _ _ HG' _ _ _ Hi0N Hi0 Hnr0) as Hdom.
      apply in_map_iff in Hdom as (e & Hke & He).
      destruct (g_ent _ _ _ _ HG' e He) as [(i2 & k2 & m2 & -> & _ & _ & Hnot) | (o2 & Ho2 & ->)].
      { exfalso. rewrite key_make in Hke. exact (Hnot _ HoF (eq_sym Hke)). }
      rewrite key_make in Hke.
      pose proof (w_eq o2 (Build_Op (t, h) m r) (PrefixView.In_firstn _ _ _ Ho2) HoW Hke) as ->.
      cbn [op_key op_op op_ret] in He.
      destruct (in_split _ _ He) as (pre & post & Hpool).
      pose proof (g_nd _ _ _ _ HG') as Hnd. rewrite Hpool, domain_mid, key_make in Hnd.
      assert (Hpre : ~ In (t, h) (lin_domain pre))
        by (intros H; apply (NoDup_remove_2 _ _ _ Hnd); apply in_or_app; left; exact H).
      exists n', sm', pool', (pre ++ post). split; [exact Hs |]. split; [rewrite Hpool; apply lr_build; exact Hpre |].
      assert (Hin2 : forall e3, In e3 (pre ++ post) -> In e3 pool' /\ lin_key e3 <> (t, h)).
      { intros e3 He3. split.
        - rewrite Hpool. apply in_app_or in He3 as [He3 | He3]; apply in_or_app; [left | right; right]; exact He3.
        - intros Hk. apply (NoDup_remove_2 _ _ _ Hnd). rewrite <- Hk. unfold lin_domain. rewrite <- map_app.
          apply in_map. exact He3. }
      constructor.
      - exact (g_len _ _ _ _ HG').
      - exact (g_run1 _ _ _ _ HG').
      - exact (g_run2 _ _ _ _ HG').
      - intros o1 Ho1. destruct (g_linv _ _ _ _ HG' o1 Ho1) as (i & Hi & Hinv). exists i. split; [lia | exact Hinv].
      - intros j k m1 r1 Hj Hres. destruct (Nat.eq_dec j N) as [-> | Hne].
        + destruct (PrefixView.res_det s N k (t, h) m1 m r1 r Hres HjN) as [-> _].
          exists (Build_Op (t, h) m r). split; [exact HoF | reflexivity].
        + exact (g_lres _ _ _ _ HG' j k m1 r1 ltac:(lia) Hres).
      - unfold lin_domain. rewrite map_app. exact (NoDup_remove_1 _ _ _ Hnd).
      - intros e3 He3. destruct (Hin2 e3 He3) as [He3p _].
        destruct (g_ent _ _ _ _ HG' e3 He3p) as [(i3 & k3 & m3 & -> & Hi3 & Hinv3 & Hnot3) | Hr]; [left | right; exact Hr].
        exists i3, k3, m3. split; [reflexivity |]. split; [lia |]. auto.
      - intros e3 He3 j m1 r1 Hj Hres. destruct (Hin2 e3 He3) as [He3p Hk3].
        destruct (Nat.eq_dec j N) as [-> | Hne].
        + destruct (PrefixView.res_det s N (lin_key e3) (t, h) m1 m r1 r Hres HjN) as [Hk _]. exact (Hk3 Hk).
        + exact (g_pend _ _ _ _ HG' e3 He3p j m1 r1 ltac:(lia) Hres).
      - intros i k m1 Hi Hinv Hnores.
        assert (HiN : i < N).
        { destruct (Nat.eq_dec i N) as [-> | Hne]; [exfalso; exact (inv_res_ne s _ _ _ _ _ _ _ Hinv HjN eq_refl) | lia]. }
        assert (Hk : k <> (t, h)) by (intros ->; exact (Hnores N m r ltac:(lia) HjN)).
        assert (Hnores' : forall j m' (r' : Sig.ar m'), j < N -> ~ res j k m' r')
          by (intros j m' r' Hj; apply Hnores; lia).
        pose proof (g_cov _ _ _ _ HG' i k m1 HiN Hinv Hnores') as Hd.
        rewrite Hpool, domain_mid, key_make in Hd. unfold lin_domain. rewrite map_app.
        apply in_app_or in Hd as [Hd | [Hd | Hd]];
          [apply in_or_app; left; exact Hd | congruence | apply in_or_app; right; exact Hd].
      - pose proof (g_ord _ _ _ _ HG') as Hss. rewrite Hpool in Hss. exact (ss_remove _ _ _ _ Hss).
    Qed.

    (** *** The realizer run along [s] *)

    Lemma realize N : N <= length s ->
      exists n sm pool, GInv N n sm pool /\ pweaks V (POk s0 []) (firstn N s) (POk sm pool).
    Proof.
      induction N as [| N IH]; intros HN.
      - exists 0, s0, []. split; [exact g_init | constructor; apply rt_refl].
      - destruct (IH ltac:(lia)) as (n & sm & pool & HG & Hp).
        destruct (nth_error s N) as [ev |] eqn:Hn; [| apply nth_error_None in Hn; lia].
        rewrite (firstn_snoc_nth s N ev Hn).
        destruct ev as [t [h m | h m r]].
        + destruct (step_inv N n sm pool t h m HG Hn) as [Hfr HG'].
          exists n, sm, (make_lin_entry (t, h) (ls_inv m) :: pool). split; [exact HG' |].
          apply (pweaks_snoc V _ _ _ _ _ Hp).
          exists (POk sm pool), (POk sm (make_lin_entry (t, h) (ls_inv m) :: pool)).
          split; [apply rt_refl |]. split; [| apply rt_refl].
          hnf. cbn. constructor. constructor. exact Hfr.
        + destruct (step_res N n sm pool t h m r HG Hn) as (n' & sm' & pool' & pool'' & Hs & Hrm & HG').
          exists n', sm', pool''. split; [exact HG' |].
          apply (pweaks_snoc V _ _ _ _ _ Hp). exists (POk sm' pool'), (POk sm' pool'').
          split; [exact Hs |]. split; [| apply rt_refl].
          hnf. cbn. constructor. exact Hrm.
    Qed.

    Theorem realize_ptraces : PTraces V (s0, []) s.
    Proof.
      destruct (realize (length s) (le_n _)) as (n & sm & pool & _ & Hp).
      rewrite firstn_all in Hp. exists (POk sm pool). split; [exact Hp | exists (sm, []), pool; reflexivity].
    Qed.
  End Realize.

  (** ** [rel_lin_ptraces_ei]: relaxed-linearizable traces are realizer traces of [EI δ] *)

  Theorem rel_lin_ptraces_ei_wf {F : RelaxedSig.t} {St : Type}
      (δ : St -> forall o : Sig.op (RelaxedSig.effect F), Sig.ar o -> St -> Prop) (s0 : St)
      (s : list (ThreadEvent F)) :
    PrefixView.wf s ->
    rel_lin (@PrefixView.sel F) s (RelaxedSig.semi_independent F) (RelaxedHoareSpec.seq_legal δ s0) ->
    PTraces (RelaxedHoareSpec.EI δ) (s0, []) s.
  Proof.
    intros Hwf (W & HW). pose proof HW as ((sf & Hrun) & _).
    exact (realize_ptraces δ s0 s W sf Hwf HW Hrun).
  Qed.

  Theorem rel_lin_ptraces_ei {F : RelaxedSig.t} {St : Type}
      (δ : St -> forall o : Sig.op (RelaxedSig.effect F), Sig.ar o -> St -> Prop) (s0 : St)
      (s : list (ThreadEvent F)) :
    PrefixView.wf s -> PrefixView.complete s ->
    rel_lin (@PrefixView.sel F) s (RelaxedSig.semi_independent F) (RelaxedHoareSpec.seq_legal δ s0) ->
    PTraces (RelaxedHoareSpec.EI δ) (s0, []) s.
  Proof. intros Hwf _ Hr. exact (rel_lin_ptraces_ei_wf δ s0 s Hwf Hr). Qed.

  (** A well-formed relaxed-linearizable trace is complete: every invoked
      call is in the witness, and every operation of the witness occurs
      with its response. *)
  Lemma rel_lin_complete {F : RelaxedSig.t} (indep : relation (Sig.op (RelaxedSig.effect F)))
      (nu : list (Op F) -> Prop) (s : list (ThreadEvent F)) :
    PrefixView.wf s -> rel_lin (@PrefixView.sel F) s indep nu -> PrefixView.complete s.
  Proof.
    intros Hwf (W & _ & _ & Hocc & Hcov & _) i k m Hi.
    destruct (Hcov i k m Hi) as (o & Ho & <-).
    destruct (Hocc o Ho) as [(i' & Hi') (j & Hj)].
    pose proof (inv_op_unique s _ _ _ _ _ Hwf Hi' Hi) as Hm.
    destruct o as [ko mo ro]. cbn in *. subst mo. exists j, ro. exact Hj.
  Qed.

  (** ** Realizer traces are prefix-closed *)

  Lemma ptraces_prefix {F : RelaxedSig.t} (VF : LTS F) (v0 : State VF) s s' :
    PTraces VF v0 (s ++ s') -> PTraces VF v0 s.
  Proof.
    revert s'. induction s' as [| e s' IH] using rev_ind; intros H.
    - rewrite app_nil_r in H. exact H.
    - apply IH. destruct H as (p & Hp). rewrite app_assoc in Hp.
      apply (preach_snoc VF) in Hp as (_ & q & Hq & _). exists q. exact Hq.
  Qed.

  (** ** Prefixes of relaxed-linearizable traces *)

  Corollary rl_prefix_ptraces_ei {F : RelaxedSig.t} {St : Type}
      (δ : St -> forall o : Sig.op (RelaxedSig.effect F), Sig.ar o -> St -> Prop) (s0 : St)
      (u : list (ThreadEvent F)) :
    ViewLHL.rl_prefix (RelaxedHoareSpec.seq_legal δ s0) u -> PTraces (RelaxedHoareSpec.EI δ) (s0, []) u.
  Proof.
    intros (w & Hwf & Hc & Hr). apply (ptraces_prefix _ _ u w).
    exact (rel_lin_ptraces_ei δ s0 (u ++ w) Hwf Hc Hr).
  Qed.

  (** ** The overlay traces of every module are well formed

      The call pool of the tagged module semantics keeps an entry for
      every invoked call: [tagged_invoke] checks [call_fresh] against it,
      [tagged_return] turns an [ActiveCall] into a [DeadCall] and keeps the
      key.  [CWF] records this against the overlay trace. *)

  Section ModuleWF.
    Context {E F : RelaxedSig.t} (VE : LTS E) (M : RelaxedModuleImpl E F).

    Abbreviation inv L := (inv_at (@PrefixView.sel F) L).
    Abbreviation res L := (res_at (@PrefixView.sel F) L).

    Record CWF (s : list (ThreadEvent F)) (calls : CallPool F) : Prop := {
      cw_nd : call_pool_well_formed calls;
      cw_in : forall i k m, inv s i k m -> In k (map call_key calls);
      cw_act : forall t h op (ret : Sig.ar op), In (Build_CallEntry t h (ActiveCall op ret)) calls ->
        (exists i, inv s i (t, h) op) /\ (forall j m' (r' : Sig.ar m'), ~ res s j (t, h) m' r');
      cw_wf : PrefixView.wf s
    }.

    (** The operation of an active call, without inverting the dependent
        pair of the operation and its committed result. *)
    Definition cell_op (c : CallEntry F) : option (Sig.op (RelaxedSig.effect F)) :=
      match ce_cell F c with
      | ActiveCall o _ => Some o
      | DeadCall => None
      end.

    Lemma cwf_init : CWF [] [].
    Proof.
      assert (Hi : forall i k m, ~ inv [] i k m) by (intros i k m (x & Hx & _); destruct i; discriminate).
      assert (Hr : forall j k m (r : Sig.ar m), ~ res [] j k m r) by (intros j k m r (x & Hx & _); destruct j; discriminate).
      constructor.
      - constructor.
      - intros i k m H. destruct (Hi _ _ _ H).
      - intros t h op ret [].
      - split; [| split].
        + intros i j k op op' H. destruct (Hi _ _ _ H).
        + intros i j k op op' r r' H. destruct (Hr _ _ _ _ H).
        + intros j k op r H. destruct (Hr _ _ _ _ H).
    Qed.

    Lemma cwf_step s c ev c' :
      CWF s (tm_calls c) -> module_step_tagged VE M ev c c' -> CWF (s ++ overlay_events [ev]) (tm_calls c').
    Proof.
      intros HC Hst.
      destruct Hst as [t h op q calls queue used trace ret Hfresh Hmeth Hft
                      | cand q q' calls queue queue' used Hsel Hlts
                      | t h op ret q calls calls' queue used Hfin Hdone]; cbn [tm_calls] in HC |- *.
      - (* an overlay invocation *)
        rewrite ov_one_o.
        assert (Hnoc : forall i m', ~ inv s i (t, h) m')
          by (intros i m' Hi; exact (Hfresh (cw_in _ _ HC _ _ _ Hi))).
        assert (Hnor : forall j m' (r' : Sig.ar m'), ~ res s j (t, h) m' r').
        { intros j m' r' Hj. destruct (proj2 (proj2 (cw_wf _ _ HC)) _ _ _ _ Hj) as (i & _ & Hi).
          exact (Hnoc _ _ Hi). }
        assert (Hres : forall j k m (r : Sig.ar m),
                  res (s ++ [Build_ThreadEvent t (InvEv h op)]) j k m r -> res s j k m r).
        { intros j k m r Hj. apply res_snoc in Hj as [Hj | (_ & Hx)]; [exact Hj |].
          exfalso. exact (inv_not_res (t, h) _ _ _ _ Hx). }
        constructor.
        + constructor; [exact Hfresh | exact (cw_nd _ _ HC)].
        + intros i k m Hi. apply inv_snoc in Hi as [Hi | (_ & Hx)].
          * right. exact (cw_in _ _ HC _ _ _ Hi).
          * left. apply (inv_ev_inj (t, h) k) in Hx as [<- _]. reflexivity.
        + intros t' h' op' ret' [Heq | Hin].
          * pose proof (f_equal call_key Heq) as Hk. cbn in Hk. injection Hk as <- <-.
            pose proof (f_equal cell_op Heq) as Ho. cbn in Ho. injection Ho as <-.
            split; [exists (length s); exact (inv_snoc_new s (t, h) op) |].
            intros j m' r' Hj. exact (Hnor _ _ _ (Hres _ _ _ _ Hj)).
          * destruct (cw_act _ _ HC _ _ _ _ Hin) as ((i & Hi) & Hn).
            split; [exists i; exact (inv_app_l _ _ _ _ _ Hi) |].
            intros j m' r' Hj. exact (Hn _ _ _ (Hres _ _ _ _ Hj)).
        + exact (wf_snoc_inv s (t, h) op (cw_wf _ _ HC) Hnoc).
      - (* an underlay event *)
        rewrite ov_one_u, app_nil_r. exact HC.
      - (* an overlay return *)
        rewrite ov_one_o.
        destruct (cw_act _ _ HC _ _ _ _ (finish_src _ _ _ _ _ _ Hfin)) as ((i0 & Hi0) & Hnor).
        assert (Hcwf' : call_pool_well_formed calls')
          by exact (finish_call_well_formed _ _ _ _ _ _ Hfin (cw_nd _ _ HC)).
        assert (Hinv : forall i k m, inv (s ++ [Build_ThreadEvent t (ResEv h op ret)]) i k m -> inv s i k m).
        { intros i k m Hi. apply inv_snoc in Hi as [Hi | (_ & Hx)]; [exact Hi |].
          exfalso. exact (inv_not_res k (t, h) _ _ _ (eq_sym Hx)). }
        constructor.
        + exact Hcwf'.
        + intros i k m Hi. rewrite <- (finish_call_keys _ _ _ _ _ _ Hfin).
          exact (cw_in _ _ HC _ _ _ (Hinv _ _ _ Hi)).
        + intros t' h' op' ret' Hin.
          destruct (finish_back _ _ _ _ _ _ _ Hfin Hin) as [Hin' | Heq]; [| discriminate].
          destruct (cw_act _ _ HC _ _ _ _ Hin') as ((i & Hi) & Hn).
          split; [exists i; exact (inv_app_l _ _ _ _ _ Hi) |].
          intros j m' r' Hj. apply res_snoc in Hj as [Hj | (_ & Hx)]; [exact (Hn _ _ _ Hj) |].
          pose proof (res_ev_inj (t, h) (t', h') _ _ _ _ Hx) as [Hk _]. injection Hk as <- <-.
          pose proof (NoDup_key_eq call_key _ _ _ Hcwf' Hin (finish_tgt _ _ _ _ _ _ Hfin) eq_refl) as Hc.
          discriminate.
        + exact (wf_snoc_res s (t, h) op ret (cw_wf _ _ HC) (ex_intro _ i0 Hi0) Hnor).
    Qed.

    Lemma cwf_exec c evs c' :
      module_execution_tagged VE M c evs c' ->
      forall s, CWF s (tm_calls c) -> CWF (s ++ overlay_events evs) (tm_calls c').
    Proof.
      induction 1 as [c | c1 c2 c3 ev rest Hstep Hexec IH]; intros s HC.
      - assert (Hn : overlay_events (@nil (ModuleEvent E F)) = []) by reflexivity.
        rewrite Hn, app_nil_r. exact HC.
      - pose proof (IH _ (cwf_step _ _ _ _ HC Hstep)) as H.
        rewrite overlay_events_cons, app_assoc. exact H.
    Qed.

    (** Every overlay trace of every module over every underlay is well
        formed. *)
    Theorem mtraces_wf (σ0 : State VE) (s : list (ThreadEvent F)) : MTraces VE M σ0 s -> PrefixView.wf s.
    Proof.
      intros (evs & c & Hex & <-). exact (cw_wf _ _ (cwf_exec _ _ _ Hex [] cwf_init)).
    Qed.
  End ModuleWF.

  (** ** Completeness of the set simulation over [EI δ] *)

  Section Modules.
    Context {E F : RelaxedSig.t} {St : Type}.
    Context (VE : LTS E) (δ : St -> forall o : Sig.op (RelaxedSig.effect F), Sig.ar o -> St -> Prop) (s0 : St).
    Context (M : RelaxedModuleImpl E F) (σ0 : State VE).

    Theorem gsimset_ei_of_rl_prefix :
      (forall s, MTraces VE M σ0 s -> ViewLHL.rl_prefix (RelaxedHoareSpec.seq_legal δ s0) s) ->
      exists S, GSimSetRel VE (RelaxedHoareSpec.EI δ) M S /\
        S (initial_tagged_module VE σ0) (fun p => p = @PossOk F (RelaxedHoareSpec.EI δ) (s0, []) []).
    Proof.
      intros H. apply (proj2 (gsimset_iff_rlinp VE (RelaxedHoareSpec.EI δ) M σ0 (s0, []))).
      intros s Hs. exact (rl_prefix_ptraces_ei δ s0 s (H s Hs)).
    Qed.

    Corollary rcomplin_ei_of_rl_prefix :
      (forall s, MTraces VE M σ0 s -> ViewLHL.rl_prefix (RelaxedHoareSpec.seq_legal δ s0) s) ->
      RCompLin M VE σ0 (RelaxedHoareSpec.EI δ) (s0, []).
    Proof.
      intros H. apply (proj1 (gsimset_iff_complin_ei VE δ s0 M σ0)). exact (gsimset_ei_of_rl_prefix H).
    Qed.

    Corollary gsimset_ei_of_completable :
      (forall s, MTraces VE M σ0 s -> PrefixView.wf s) ->
      (forall s, MTraces VE M σ0 s -> exists s', MTraces VE M σ0 (s ++ s') /\ PrefixView.complete (s ++ s')) ->
      (forall s, MTraces VE M σ0 s -> PrefixView.complete s ->
         rel_lin (@PrefixView.sel F) s (RelaxedSig.semi_independent F) (RelaxedHoareSpec.seq_legal δ s0)) ->
      exists S, GSimSetRel VE (RelaxedHoareSpec.EI δ) M S /\
        S (initial_tagged_module VE σ0) (fun p => p = @PossOk F (RelaxedHoareSpec.EI δ) (s0, []) []).
    Proof.
      intros Hwf Hext Hrl. apply gsimset_ei_of_rl_prefix. intros s Hs.
      destruct (Hext s Hs) as (s' & Hs' & Hc). exists s'.
      split; [exact (Hwf _ Hs') |]. split; [exact Hc | exact (Hrl _ Hs' Hc)].
    Qed.

    (** [gsimset_ei_of_completable] without its well-formedness premise,
        which holds for every module ([mtraces_wf]). *)
    Corollary gsimset_ei_of_completable' :
      (forall s, MTraces VE M σ0 s -> exists s', MTraces VE M σ0 (s ++ s') /\ PrefixView.complete (s ++ s')) ->
      (forall s, MTraces VE M σ0 s -> PrefixView.complete s ->
         rel_lin (@PrefixView.sel F) s (RelaxedSig.semi_independent F) (RelaxedHoareSpec.seq_legal δ s0)) ->
      exists S, GSimSetRel VE (RelaxedHoareSpec.EI δ) M S /\
        S (initial_tagged_module VE σ0) (fun p => p = @PossOk F (RelaxedHoareSpec.EI δ) (s0, []) []).
    Proof. exact (gsimset_ei_of_completable (mtraces_wf VE M σ0)). Qed.
  End Modules.

  (** ** Realizer traces are relaxed-linearizable *)

  Section Sound.
    Context {F : RelaxedSig.t} (VF : LTS F) (v0 : State VF).

    Abbreviation inv L := (inv_at (@PrefixView.sel F) L).
    Abbreviation res L := (res_at (@PrefixView.sel F) L).

    (** An active call of the call pool responds in [T] with the result
        stored in the pool. *)
    Definition act_ok (T : list (ThreadEvent F)) (c : CallEntry F) : Prop :=
      match ce_cell F c with
      | ActiveCall m r => exists j, res T j (ce_tid F c, ce_handle F c) m r
      | DeadCall => True
      end.

    Lemma fc_build t h m (ret : Sig.ar m) (calls : CallPool F) :
      NoDup (map call_key calls) -> In (Build_CallEntry t h (ActiveCall m ret)) calls ->
      exists calls', finish_call t h m ret calls calls'.
    Proof.
      induction calls as [| c calls IH]; intros Hnd Hin; [destruct Hin |].
      cbn in Hnd. apply NoDup_cons_iff in Hnd as [Hc Hnd].
      destruct Hin as [-> | Hin].
      - eexists. apply finish_here.
      - destruct (IH Hnd Hin) as (calls' & Hf). destruct c as [t' h' cell].
        exists (Build_CallEntry t' h' cell :: calls'). apply finish_next; [| exact Hf].
        intros Heq. apply Hc. change (In (t', h') (map call_key calls)). rewrite Heq.
        change (t, h) with (call_key (Build_CallEntry t h (ActiveCall m ret))). apply in_map. exact Hin.
    Qed.

    Lemma pweaks_rinv p s p' :
      pweaks VF p s p' -> is_ok p' ->
      forall run calls v pool, p = PossOk v pool -> RInv VF v0 run calls v pool ->
        PrefixView.wf (conc run ++ s) -> PrefixView.complete (conc run ++ s) ->
        (forall c, In c calls -> act_ok (conc run ++ s) c) ->
        exists run' calls' v' pool', p' = PossOk v' pool' /\ RInv VF v0 run' calls' v' pool' /\
          conc run' = conc run ++ s.
    Proof.
      induction 1 as [p p' Hs | p e p1 s p' Hw Hr IH]; intros Hok run calls v pool -> HI Hwf Hc Hact.
      - destruct (rinv_steps VF v0 _ _ _ _ _ HI Hs Hok) as (run' & v' & pool' & -> & HI' & Hcr).
        exists run', calls, v', pool'. split; [reflexivity |]. split; [exact HI' |].
        rewrite Hcr, app_nil_r. reflexivity.
      - destruct Hw as (q1 & q2 & H1 & H2 & H3).
        pose proof (poss_overlay_ok VF _ _ _ H2) as Hok1.
        destruct (rinv_steps VF v0 _ _ _ _ _ HI H1 Hok1) as (run1 & v1 & pool1 & -> & HI1 & Hc1).
        pose proof (RelaxedGSimSetRefine.pweaks_ok_src VF _ _ _ Hr Hok) as Hokp1.
        rewrite <- Hc1 in Hwf, Hc, Hact.
        assert (Hwf1 := ri_lwf _ _ _ _ _ _ HI1).
        assert (Happ : forall x, (conc run1 ++ [x]) ++ s = conc run1 ++ x :: s)
          by (intros x; rewrite <- app_assoc; reflexivity).
        destruct e as [t [h m | h m ret]]; unfold poss_overlay in H2; cbn in H2.
        + (* an overlay invocation *)
          inversion H2 as [st pl pl' Hins]; subst. inversion Hins as [pl0 Hfr]; subst.
          assert (HiN : inv (conc run1 ++ Build_ThreadEvent t (InvEv h m) :: s) (length (conc run1)) (t, h) m).
          { eexists. split; [| reflexivity]. rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity. }
          assert (Hold : forall i m', ~ inv (conc run1) i (t, h) m').
          { intros i m' Hi. pose proof (RelaxedHoareSpec.inv_lt _ _ _ _ Hi) as Hlt.
            pose proof (proj1 Hwf _ _ _ _ _ (RelaxedHoareSpec.inv_app_l _ _ _ _ _ Hi) HiN). lia. }
          assert (Hcf : call_fresh (t, h) calls).
          { intros Hin. apply in_map_iff in Hin as ([t' h' cell] & Hk & Hin). cbn in Hk. injection Hk as -> ->.
            destruct cell as [m' r' |].
            - destruct (ri_cact _ _ _ _ _ _ HI1 _ _ _ _ Hin) as ((i & Hi) & _). exact (Hold _ _ Hi).
            - destruct (ri_cdead _ _ _ _ _ _ HI1 _ _ Hin) as (j & m' & r' & Hj).
              destruct (proj2 (proj2 Hwf1) _ _ _ _ Hj) as (i & _ & Hi). exact (Hold _ _ Hi). }
          destruct (Hc _ _ _ HiN) as (j & r & Hj).
          pose proof (rinv_cinv VF v0 run1 calls v1 pool1 t h m r HI1 Hcf Hfr) as HI2.
          destruct (rinv_steps VF v0 _ _ _ _ _ HI2 H3 Hokp1) as (run2 & v2 & pool2 & -> & HI3 & Hc2).
          assert (Hc2' : conc run2 = conc run1 ++ [Build_ThreadEvent t (InvEv h m)])
            by (rewrite Hc2, conc_app; reflexivity).
          destruct (IH Hok run2 _ v2 pool2 eq_refl HI3) as (run' & calls' & v' & pool' & -> & HI' & Hcr).
          * rewrite Hc2', Happ. exact Hwf.
          * rewrite Hc2', Happ. exact Hc.
          * rewrite Hc2', Happ. intros c [<- | Hin]; [exists j; exact Hj | exact (Hact c Hin)].
          * exists run', calls', v', pool'. split; [reflexivity |]. split; [exact HI' |].
            rewrite Hcr, Hc2', Happ, Hc1. reflexivity.
        + (* an overlay response *)
          inversion H2 as [st pl pl' Hrem]; subst.
          set (T := conc run1 ++ Build_ThreadEvent t (ResEv h m ret) :: s) in *.
          assert (HjN : res T (length (conc run1)) (t, h) m ret).
          { eexists. split; [| reflexivity]. unfold T. rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity. }
          destruct (proj2 (proj2 Hwf) _ _ _ _ HjN) as (i & HiN & Hi).
          pose proof (RelaxedHoareSpec.inv_app_lt _ _ _ _ _ HiN Hi) as Hi1.
          pose proof (ri_cin _ _ _ _ _ _ HI1 _ _ _ Hi1) as Hin.
          apply in_map_iff in Hin as ([t' h' cell] & Hk & Hin). cbn in Hk. injection Hk as -> ->.
          destruct cell as [m' r' |].
          2: { exfalso. destruct (ri_cdead _ _ _ _ _ _ HI1 _ _ Hin) as (j & m' & r' & Hj).
               pose proof (RelaxedHoareSpec.res_lt _ _ _ _ _ Hj) as Hlt.
               pose proof (proj1 (proj2 Hwf) _ _ _ _ _ _ _ (RelaxedHoareSpec.res_app_l _ _ _ _ _ _ Hj) HjN). lia. }
          destruct (ri_cact _ _ _ _ _ _ HI1 _ _ _ _ Hin) as ((i' & Hi') & _).
          pose proof (inv_op_unique _ _ _ _ _ _ Hwf1 Hi' Hi1) as ->.
          destruct (Hact _ Hin) as (j & Hj). cbn in Hj.
          pose proof (proj1 (proj2 Hwf) _ _ _ _ _ _ _ Hj HjN) as ->.
          pose proof (PrefixView.res_ret _ _ _ _ _ _ Hj HjN) as ->.
          destruct (fc_build t h m ret calls (ri_cwf _ _ _ _ _ _ HI1) Hin) as (calls' & Hfin).
          pose proof (rinv_cret VF v0 run1 calls calls' v1 pool1 pl' t h m ret HI1 Hfin Hrem) as HI2.
          destruct (rinv_steps VF v0 _ _ _ _ _ HI2 H3 Hokp1) as (run2 & v2 & pool2 & -> & HI3 & Hc2).
          assert (Hc2' : conc run2 = conc run1 ++ [Build_ThreadEvent t (ResEv h m ret)])
            by (rewrite Hc2, conc_app; reflexivity).
          destruct (IH Hok run2 calls' v2 pool2 eq_refl HI3) as (run' & calls'' & v' & pool' & -> & HI' & Hcr).
          * rewrite Hc2', Happ. exact Hwf.
          * rewrite Hc2', Happ. exact Hc.
          * rewrite Hc2', Happ. intros c Hc'. destruct (finish_back _ _ _ _ _ _ _ Hfin Hc') as [H | ->]; [exact (Hact c H) | exact I].
          * exists run', calls'', v', pool'. split; [reflexivity |]. split; [exact HI' |].
            rewrite Hcr, Hc2', Happ, Hc1. reflexivity.
    Qed.

    (** Every complete, well-formed realizer trace of [VF] from [v0] is
        relaxed-linearizable to [nu] when every complete, well-formed path
        of [VF] from [v0] is. *)
    Theorem ptraces_rel_lin (nu : list (Op F) -> Prop) (s : list (ThreadEvent F)) :
      (forall T v, vf_path VF v0 T v -> PrefixView.wf T -> PrefixView.complete T ->
         rel_lin (@PrefixView.sel F) T (RelaxedSig.semi_independent F) nu) ->
      PTraces VF v0 s -> PrefixView.wf s -> PrefixView.complete s ->
      rel_lin (@PrefixView.sel F) s (RelaxedSig.semi_independent F) nu.
    Proof.
      intros HVF (p & Hw & Hok) Hwf Hc.
      destruct (pweaks_rinv _ _ _ Hw Hok [] [] v0 [] eq_refl (RInv_init VF v0) Hwf Hc ltac:(intros c []))
        as (run & calls & v & pool & _ & HI & Hcr).
      assert (Hcr' : conc run = s) by (rewrite Hcr; reflexivity).
      rewrite <- Hcr'. rewrite <- Hcr' in Hc.
      assert (Hwf' := ri_lwf _ _ _ _ _ _ HI).
      assert (Hawf : PrefixView.wf (abs run)).
      { split; [exact (ri_auinv _ _ _ _ _ _ HI) | split; [exact (ri_aures _ _ _ _ _ _ HI) | exact (ri_ares _ _ _ _ _ _ HI)]]. }
      assert (Hacomp : PrefixView.complete (abs run)).
      { intros a k m Ha. destruct (ri_ainv _ _ _ _ _ _ HI _ _ _ Ha) as (i & Hi).
        destruct (Hc _ _ _ Hi) as (j & r & Hj).
        destruct (ri_dead _ _ _ _ _ _ HI _ _ _ _ Hj) as (_ & b & Hb). exists b, r. exact Hb. }
      exact (transfer _ nu run (ri_valid _ _ _ _ _ _ HI) Hwf' Hc (ri_aures _ _ _ _ _ _ HI)
               (HVF _ _ (ri_path _ _ _ _ _ _ HI) Hawf Hacomp)).
    Qed.

    (** Every complete, well-formed realizer trace of [VF] from [v0] is a
        copy-cat trace over [VF] from [v0]: the run of [pweaks_rinv] is
        reified into an execution of the copy-cat
        ([RelaxedHoareCompLin.rinv_reify]). *)
    Theorem ptraces_rtraces_complete (s : list (ThreadEvent F)) :
      PTraces VF v0 s -> PrefixView.wf s -> PrefixView.complete s -> RTraces VF v0 s.
    Proof.
      intros (p & Hw & Hok) Hwf Hc.
      destruct (pweaks_rinv _ _ _ Hw Hok [] [] v0 [] eq_refl (RInv_init VF v0) Hwf Hc ltac:(intros c []))
        as (run & calls & v & pool & _ & HI & Hcr).
      destruct (rinv_reify VF v0 run _ _ _ HI) as (evs & cf & Hex & Hov).
      exists evs, cf. split; [exact Hex |]. rewrite Hov, Hcr. reflexivity.
    Qed.
  End Sound.

  (** ** The realizer traces of [EI δ] are the relaxed-linearizable traces *)

  Theorem ptraces_ei_iff_rel_lin {F : RelaxedSig.t} {St : Type}
      (δ : St -> forall o : Sig.op (RelaxedSig.effect F), Sig.ar o -> St -> Prop) (s0 : St)
      (s : list (ThreadEvent F)) :
    PrefixView.wf s -> PrefixView.complete s ->
    (PTraces (RelaxedHoareSpec.EI δ) (s0, []) s <->
     rel_lin (@PrefixView.sel F) s (RelaxedSig.semi_independent F) (RelaxedHoareSpec.seq_legal δ s0)).
  Proof.
    intros Hwf Hc. split.
    - intros Hp. exact (ptraces_rel_lin (RelaxedHoareSpec.EI δ) (s0, []) _ s (RelaxedHoareSpec.ei_hvf δ s0) Hp Hwf Hc).
    - intros Hr. exact (rel_lin_ptraces_ei δ s0 s Hwf Hc Hr).
  Qed.

  (** ** The copy-cat traces of [EI δ] are the relaxed-linearizable traces *)

  Corollary rel_lin_rtraces_ei {F : RelaxedSig.t} {St : Type}
      (δ : St -> forall o : Sig.op (RelaxedSig.effect F), Sig.ar o -> St -> Prop) (s0 : St)
      (s : list (ThreadEvent F)) :
    PrefixView.wf s -> PrefixView.complete s ->
    rel_lin (@PrefixView.sel F) s (RelaxedSig.semi_independent F) (RelaxedHoareSpec.seq_legal δ s0) ->
    RTraces (RelaxedHoareSpec.EI δ) (s0, []) s.
  Proof.
    intros Hwf Hc Hr. exact (ptraces_rtraces_complete _ _ s (rel_lin_ptraces_ei δ s0 s Hwf Hc Hr) Hwf Hc).
  Qed.

  Theorem rtraces_ei_iff_rel_lin {F : RelaxedSig.t} {St : Type}
      (δ : St -> forall o : Sig.op (RelaxedSig.effect F), Sig.ar o -> St -> Prop) (s0 : St)
      (s : list (ThreadEvent F)) :
    PrefixView.wf s -> PrefixView.complete s ->
    (RTraces (RelaxedHoareSpec.EI δ) (s0, []) s <->
     rel_lin (@PrefixView.sel F) s (RelaxedSig.semi_independent F) (RelaxedHoareSpec.seq_legal δ s0)).
  Proof.
    intros Hwf Hc. split.
    - intros Hr. exact (RelaxedHoareCompLinSpec.cc_rel_lin δ s0 s Hr Hc).
    - exact (rel_lin_rtraces_ei δ s0 s Hwf Hc).
  Qed.

  (** On complete, well-formed traces the realizer traces and the
      copy-cat traces of [EI δ] from [(s0, [])] coincide. *)
  Corollary ptraces_ei_iff_rtraces {F : RelaxedSig.t} {St : Type}
      (δ : St -> forall o : Sig.op (RelaxedSig.effect F), Sig.ar o -> St -> Prop) (s0 : St)
      (s : list (ThreadEvent F)) :
    PrefixView.wf s -> PrefixView.complete s ->
    (PTraces (RelaxedHoareSpec.EI δ) (s0, []) s <-> RTraces (RelaxedHoareSpec.EI δ) (s0, []) s).
  Proof.
    intros Hwf Hc. split.
    - intros Hp. exact (ptraces_rtraces_complete _ _ s Hp Hwf Hc).
    - exact (ccsim_rtraces _ _ (ei_ccsim δ s0) s).
  Qed.

  (** ** Exactness for total specifications

      For a total [δ] ([forall st o, exists r st', δ st o r st']), every
      well-formed realizer trace [u] of [EI δ] from [(s0, [])] is an
      [rl_prefix] trace.  The invariant [PI] of the realizer run along [u]
      says that the pool holds exactly the pending calls of [u], each with
      the operation of its invocation, and that the [EI δ] state records
      an operation for every call in phase [ls_lini].  The run is then
      completed from the oldest pending call to the newest ([pi_finish]):
      a call in phase [ls_inv] is linearized (a [δ]-step exists by
      totality, and [invocation_ready] holds because the older calls have
      left the pool), a call in phase [ls_lini] takes its abstract
      response, and the call returns.  The completed trace is a complete,
      well-formed realizer trace, hence relaxed-linearizable
      ([ptraces_rel_lin] with [RelaxedHoareSpec.ei_hvf]). *)

  Section Total.
    Context {F : RelaxedSig.t} {St : Type}.
    Context (δ : St -> forall o : Sig.op (RelaxedSig.effect F), Sig.ar o -> St -> Prop).

    Abbreviation inv L := (inv_at (@PrefixView.sel F) L).
    Abbreviation res L := (res_at (@PrefixView.sel F) L).
    Abbreviation V := (RelaxedHoareSpec.EI δ).
    Abbreviation POk v pool := (@PossOk F V v pool).

    Definition ls_op (st : LinState F) : Sig.op (RelaxedSig.effect F) :=
      match st with
      | ls_inv m => m
      | ls_lini m => m
      | ls_linr m _ => m
      end.

    Record PI (u : list (ThreadEvent F)) (v : State V) (pool : LinPool F) : Prop := {
      pi_nd : lin_pool_well_formed pool;
      pi_inv : forall e, In e pool -> exists i, inv u i (lin_key e) (ls_op (lin_state F e));
      pi_pend : forall e, In e pool -> forall j m (r : Sig.ar m), ~ res u j (lin_key e) m r;
      pi_cov : forall i k m, inv u i k m ->
        In k (lin_domain pool) \/ exists j m' (r' : Sig.ar m'), res u j k m' r';
      pi_lini : forall k m, lin_lookup k (ls_lini m) pool -> exists r, In (Build_Op k m r) (snd v)
    }.

    Lemma pi_init (s0 : St) : PI [] (s0, []) [].
    Proof.
      constructor.
      - constructor.
      - intros e [].
      - intros e [].
      - intros i k m (x & Hx & _). destruct i; discriminate.
      - intros k m [].
    Qed.

    (** *** Linearization steps *)

    Lemma pi_prun u v pool evs p'' :
      PI u v pool -> prun V (POk v pool) evs p'' -> exists v'' pool'', p'' = POk v'' pool'' /\ PI u v'' pool''.
    Proof.
      intros HP Hr. remember (POk v pool) as p eqn:Hp. revert v pool Hp HP.
      induction Hr as [p | t h op v v' pool pool' rest p'' Hlin Hlts Hr IH
                      | t h op ret v v' pool pool' rest p'' Hlin Hlts Hr IH]; intros v0 pool0 Hp HP.
      - subst p. exists v0, pool0. split; [reflexivity | exact HP].
      - injection Hp as <- <-. apply (IH v' pool' eq_refl).
        destruct (liu_split _ _ _ _ _ Hlin) as (pre & older & -> & -> & _).
        destruct v as [sm P]. destruct Hlts as (r & st' & Hd & ->).
        pose proof (pi_nd _ _ _ HP) as Hnd.
        assert (Hdom : lin_domain (pre ++ make_lin_entry (t, h) (ls_lini op) :: older) =
                       lin_domain (pre ++ make_lin_entry (t, h) (ls_inv op) :: older))
          by (rewrite !domain_mid, !key_make; reflexivity).
        assert (Hold : In (make_lin_entry (t, h) (ls_inv op)) (pre ++ make_lin_entry (t, h) (ls_inv op) :: older))
          by (apply in_or_app; right; left; reflexivity).
        constructor.
        + unfold lin_pool_well_formed. rewrite Hdom. exact Hnd.
        + intros x Hx. destruct (in_swap _ _ _ _ Hx) as [-> | Hx'].
          * exact (pi_inv _ _ _ HP _ Hold).
          * exact (pi_inv _ _ _ HP _ (in_unswap _ _ _ _ Hx')).
        + intros x Hx. destruct (in_swap _ _ _ _ Hx) as [-> | Hx'].
          * exact (pi_pend _ _ _ HP _ Hold).
          * exact (pi_pend _ _ _ HP _ (in_unswap _ _ _ _ Hx')).
        + intros i k m Hi. rewrite Hdom. exact (pi_cov _ _ _ HP i k m Hi).
        + intros k m Hk. destruct (in_swap _ _ _ _ Hk) as [Heq | Hk'].
          * apply make_entry_inj in Heq as [-> Hs]. injection Hs as ->. exists r. left. reflexivity.
          * destruct (pi_lini _ _ _ HP k m (in_unswap _ _ _ _ Hk')) as (r' & Hr').
            exists r'. right. exact Hr'.
      - injection Hp as <- <-. apply (IH v' pool' eq_refl).
        destruct (lu_split _ _ _ _ _ Hlin) as (pre & post & -> & ->).
        destruct v as [sm P]. destruct Hlts as (P1 & P2 & HP12 & ->). cbn in HP12. subst P.
        pose proof (pi_nd _ _ _ HP) as Hnd.
        assert (Hdom : lin_domain (pre ++ make_lin_entry (t, h) (ls_linr op ret) :: post) =
                       lin_domain (pre ++ make_lin_entry (t, h) (ls_lini op) :: post))
          by (rewrite !domain_mid, !key_make; reflexivity).
        assert (Hold : In (make_lin_entry (t, h) (ls_lini op)) (pre ++ make_lin_entry (t, h) (ls_lini op) :: post))
          by (apply in_or_app; right; left; reflexivity).
        constructor.
        + unfold lin_pool_well_formed. rewrite Hdom. exact Hnd.
        + intros x Hx. destruct (in_swap _ _ _ _ Hx) as [-> | Hx'].
          * exact (pi_inv _ _ _ HP _ Hold).
          * exact (pi_inv _ _ _ HP _ (in_unswap _ _ _ _ Hx')).
        + intros x Hx. destruct (in_swap _ _ _ _ Hx) as [-> | Hx'].
          * exact (pi_pend _ _ _ HP _ Hold).
          * exact (pi_pend _ _ _ HP _ (in_unswap _ _ _ _ Hx')).
        + intros i k m Hi. rewrite Hdom. exact (pi_cov _ _ _ HP i k m Hi).
        + intros k m Hk. destruct (in_swap _ _ _ _ Hk) as [Heq | Hk'].
          * apply make_entry_inj in Heq as [_ Hs]. discriminate.
          * pose proof (split_in _ _ _ _ Hnd Hk') as Hne. rewrite !key_make in Hne.
            destruct (pi_lini _ _ _ HP k m (in_unswap _ _ _ _ Hk')) as (r' & Hr').
            exists r'. cbn in Hr' |- *. apply in_app_or in Hr' as [Hr' | [Heq | Hr']].
            -- apply in_or_app. left. exact Hr'.
            -- exfalso. apply Hne. exact (f_equal op_key (eq_sym Heq)).
            -- apply in_or_app. right. exact Hr'.
    Qed.

    Lemma pi_steps u v pool p' :
      PI u v pool -> poss_steps V (POk v pool) p' -> is_ok p' -> exists v' pool', p' = POk v' pool' /\ PI u v' pool'.
    Proof.
      intros HP Hs (v1 & pool1 & ->).
      destruct (poss_steps_prun V _ _ Hs ltac:(discriminate)) as (evs & Hr).
      exact (pi_prun u v pool evs _ HP Hr).
    Qed.

    (** *** Overlay events *)

    Lemma pi_overlay u v pool e p2 :
      PI u v pool -> poss_overlay V e (POk v pool) p2 -> PrefixView.wf (u ++ [e]) ->
      exists pool', p2 = POk v pool' /\ PI (u ++ [e]) v pool'.
    Proof.
      intros HP Ho Hwf. destruct e as [t [h m | h m r]]; unfold poss_overlay in Ho; cbn in Ho.
      - (* an overlay invocation *)
        destruct (poss_invoke_ok_inv V _ _ _ _ _ _ Ho) as [Hfr ->].
        exists (make_lin_entry (t, h) (ls_inv m) :: pool). split; [reflexivity |].
        pose proof (inv_snoc_new u (t, h) m) as HiN.
        assert (Hnoc : forall i m', ~ inv u i (t, h) m').
        { intros i m' Hi. pose proof (inv_lt _ _ _ _ Hi) as Hlt.
          pose proof (proj1 Hwf _ _ _ _ _ (inv_app_l _ _ _ _ _ Hi) HiN). lia. }
        assert (Hnor : forall j m' (r' : Sig.ar m'), ~ res u j (t, h) m' r').
        { intros j m' r' Hj. destruct (proj2 (proj2 (RelaxedHoareSpec.wf_app_l u [_] Hwf)) _ _ _ _ Hj) as (i & _ & Hi).
          exact (Hnoc _ _ Hi). }
        assert (Hres : forall j k m1 (r1 : Sig.ar m1),
                  res (u ++ [Build_ThreadEvent t (InvEv h m)]) j k m1 r1 -> res u j k m1 r1).
        { intros j k m1 r1 Hj. apply res_snoc in Hj as [Hj | (_ & Hx)]; [exact Hj |].
          exfalso. exact (inv_not_res (t, h) _ _ _ _ Hx). }
        constructor.
        + unfold lin_pool_well_formed, lin_domain. cbn. constructor; [exact Hfr | exact (pi_nd _ _ _ HP)].
        + intros x [<- | Hx].
          * exists (length u). exact HiN.
          * destruct (pi_inv _ _ _ HP x Hx) as (i & Hi). exists i. exact (inv_app_l _ _ _ _ _ Hi).
        + intros x [<- | Hx] j m1 r1 Hj.
          * exact (Hnor _ _ _ (Hres _ _ _ _ Hj)).
          * exact (pi_pend _ _ _ HP x Hx j m1 r1 (Hres _ _ _ _ Hj)).
        + intros i k m1 Hi. apply inv_snoc in Hi as [Hi | (_ & Hx)].
          * destruct (pi_cov _ _ _ HP _ _ _ Hi) as [Hd | (j & m2 & r2 & Hj)].
            -- left. right. exact Hd.
            -- right. exists j, m2, r2. exact (res_app_l _ _ _ _ _ _ Hj).
          * apply (inv_ev_inj (t, h) k) in Hx as [<- _]. left. left. reflexivity.
        + intros k m1 [Heq | Hk].
          * apply make_entry_inj in Heq as [_ Hs]. discriminate.
          * exact (pi_lini _ _ _ HP k m1 Hk).
      - (* an overlay response *)
        destruct (poss_return_inv V _ _ _ _ _ _ Ho) as (v1 & pool1 & pool2 & Heq & -> & Hrem).
        injection Heq as <- <-.
        destruct (lr_split _ _ _ _ Hrem) as (pre & post & -> & ->).
        exists (pre ++ post). split; [reflexivity |].
        pose proof (pi_nd _ _ _ HP) as Hnd.
        assert (Hkey : forall x, In x (pre ++ post) -> lin_key x <> (t, h)).
        { intros x Hx. pose proof (split_in _ _ _ _ Hnd Hx) as Hne. rewrite key_make in Hne. exact Hne. }
        assert (Hinv : forall i k m1, inv (u ++ [Build_ThreadEvent t (ResEv h m r)]) i k m1 -> inv u i k m1).
        { intros i k m1 Hi. apply inv_snoc in Hi as [Hi | (_ & Hx)]; [exact Hi |].
          exfalso. exact (inv_not_res k (t, h) _ _ _ (eq_sym Hx)). }
        unfold lin_pool_well_formed in Hnd. rewrite domain_mid, key_make in Hnd.
        constructor.
        + unfold lin_pool_well_formed, lin_domain. rewrite map_app. exact (NoDup_remove_1 _ _ _ Hnd).
        + intros x Hx. destruct (pi_inv _ _ _ HP x (in_unswap _ _ _ _ Hx)) as (i & Hi).
          exists i. exact (inv_app_l _ _ _ _ _ Hi).
        + intros x Hx j m1 r1 Hj. apply res_snoc in Hj as [Hj | (_ & Hy)].
          * exact (pi_pend _ _ _ HP x (in_unswap _ _ _ _ Hx) j m1 r1 Hj).
          * apply (res_ev_inj (t, h) (lin_key x)) in Hy as [Hk _]. exact (Hkey x Hx (eq_sym Hk)).
        + intros i k m1 Hi. apply Hinv in Hi. destruct (pi_cov _ _ _ HP _ _ _ Hi) as [Hd | (j & m2 & r2 & Hj)].
          * rewrite domain_mid, key_make in Hd. apply in_app_or in Hd as [Hd | [<- | Hd]].
            -- left. unfold lin_domain. rewrite map_app. apply in_or_app. left. exact Hd.
            -- right. exists (length u), m, r. exact (res_snoc_new u (t, h) m r).
            -- left. unfold lin_domain. rewrite map_app. apply in_or_app. right. exact Hd.
          * right. exists j, m2, r2. exact (res_app_l _ _ _ _ _ _ Hj).
        + intros k m1 Hk. exact (pi_lini _ _ _ HP k m1 (in_unswap _ _ _ _ Hk)).
    Qed.

    (** *** The realizer run along a well-formed trace *)

    Lemma pweaks_pi p s p' :
      pweaks V p s p' -> is_ok p' ->
      forall u v pool, p = POk v pool -> PI u v pool -> PrefixView.wf (u ++ s) ->
        exists v' pool', p' = POk v' pool' /\ PI (u ++ s) v' pool'.
    Proof.
      induction 1 as [p p' Hs | p e p1 s p' Hw Hr IH]; intros Hok u v pool -> HP Hwf.
      - destruct (pi_steps _ _ _ _ HP Hs Hok) as (v' & pool' & -> & HP').
        exists v', pool'. rewrite app_nil_r. split; [reflexivity | exact HP'].
      - destruct Hw as (q1 & q2 & H1 & H2 & H3).
        pose proof (poss_overlay_ok V _ _ _ H2) as Hok1.
        destruct (pi_steps _ _ _ _ HP H1 Hok1) as (v1 & pool1 & -> & HP1).
        assert (Hwf1 : PrefixView.wf (u ++ [e])).
        { apply (RelaxedHoareSpec.wf_app_l _ s). rewrite <- app_assoc. exact Hwf. }
        destruct (pi_overlay _ _ _ _ _ HP1 H2 Hwf1) as (pool2 & -> & HP2).
        pose proof (RelaxedGSimSetRefine.pweaks_ok_src V _ _ _ Hr Hok) as Hokp1.
        destruct (pi_steps _ _ _ _ HP2 H3 Hokp1) as (v3 & pool3 & -> & HP3).
        destruct (IH Hok (u ++ [e]) v3 pool3 eq_refl HP3) as (v' & pool' & -> & HP').
        + rewrite <- app_assoc. exact Hwf.
        + exists v', pool'. split; [reflexivity |]. rewrite <- app_assoc in HP'. exact HP'.
    Qed.

    (** *** Completing the pending calls *)

    Context (Htot : forall st o, exists r st', δ st o r st').

    (** The oldest pending call is linearized if it is not, takes its
        abstract response if it has not, and returns. *)
    Lemma finish_one v pre t h st :
      ~ In (t, h) (lin_domain pre) ->
      (forall k m, lin_lookup k (ls_lini m) (pre ++ [make_lin_entry (t, h) st]) ->
         exists r, In (Build_Op k m r) (snd v)) ->
      exists (r : Sig.ar (ls_op st)) v',
        pweak V (Some (Build_ThreadEvent t (ResEv h (ls_op st) r))) (POk v (pre ++ [make_lin_entry (t, h) st])) (POk v' pre) /\
        (forall k m, lin_lookup k (ls_lini m) pre -> exists r', In (Build_Op k m r') (snd v')).
    Proof.
      intros Hpre Hlini. destruct v as [sm P].
      assert (Hrm : forall m (r : Sig.ar m),
                lin_remove (t, h) (ls_linr m r) (pre ++ [make_lin_entry (t, h) (ls_linr m r)]) pre).
      { intros m r. pose proof (lr_build (t, h) (ls_linr m r) pre [] Hpre) as H. rewrite app_nil_r in H. exact H. }
      destruct st as [m | m | m r0]; cbn [ls_op].
      - (* phase [ls_inv]: linearize, respond, return *)
        destruct (Htot sm m) as (r & st' & Hd).
        exists r, (st', P). split.
        + exists (POk (st', P) (pre ++ [make_lin_entry (t, h) (ls_linr m r)])), (POk (st', P) pre).
          split; [| split; [| apply rt_refl]].
          * apply rt_trans with (y := POk (st', Build_Op (t, h) m r :: P) (pre ++ [make_lin_entry (t, h) (ls_lini m)])).
            -- apply rt_step. apply (ps_inv V t h m).
               ++ apply liu_build; [exact Hpre | constructor].
               ++ cbn. exists r, st'. split; [exact Hd | reflexivity].
            -- apply rt_step. apply (ps_ret V t h m r).
               ++ apply lu_build. exact Hpre.
               ++ cbn. exists [], P. split; reflexivity.
          * hnf. cbn. constructor. exact (Hrm m r).
        + intros k m1 Hk. exact (Hlini k m1 (in_or_app _ _ _ (or_introl Hk))).
      - (* phase [ls_lini]: respond, return *)
        destruct (Hlini (t, h) m ltac:(apply in_or_app; right; left; reflexivity)) as (r & Hr).
        destruct (in_split _ _ Hr) as (P1 & P2 & HP). cbn in HP. subst P.
        exists r, (sm, P1 ++ P2). split.
        + exists (POk (sm, P1 ++ P2) (pre ++ [make_lin_entry (t, h) (ls_linr m r)])), (POk (sm, P1 ++ P2) pre).
          split; [| split; [| apply rt_refl]].
          * apply rt_step. apply (ps_ret V t h m r).
            -- apply lu_build. exact Hpre.
            -- cbn. exists P1, P2. split; reflexivity.
          * hnf. cbn. constructor. exact (Hrm m r).
        + intros k m1 Hk. destruct (Hlini k m1 (in_or_app _ _ _ (or_introl Hk))) as (r1 & Hr1).
          assert (Hne : k <> (t, h)).
          { intros ->. apply Hpre. unfold lin_domain. apply in_map_iff.
            exists (make_lin_entry (t, h) (ls_lini m1)). split; [apply key_make | exact Hk]. }
          exists r1. cbn in Hr1 |- *. apply in_app_or in Hr1 as [Hr1 | [Heq | Hr1]].
          * apply in_or_app. left. exact Hr1.
          * exfalso. apply Hne. exact (f_equal op_key (eq_sym Heq)).
          * apply in_or_app. right. exact Hr1.
      - (* phase [ls_linr]: return *)
        exists r0, (sm, P). split.
        + exists (POk (sm, P) (pre ++ [make_lin_entry (t, h) (ls_linr m r0)])), (POk (sm, P) pre).
          split; [apply rt_refl |]. split; [| apply rt_refl].
          hnf. cbn. constructor. exact (Hrm m r0).
        + intros k m1 Hk. exact (Hlini k m1 (in_or_app _ _ _ (or_introl Hk))).
    Qed.

    Lemma pi_finish p0 : forall n pool u v,
      length pool = n -> PrefixView.wf u -> PI u v pool -> pweaks V p0 u (POk v pool) ->
      exists w v', pweaks V p0 (u ++ w) (POk v' []) /\ PrefixView.wf (u ++ w) /\ PrefixView.complete (u ++ w).
    Proof.
      induction n as [| n IH]; intros pool u v Hlen Hwf HP Hw.
      - destruct pool; [| discriminate].
        exists [], v. rewrite app_nil_r. split; [exact Hw |]. split; [exact Hwf |].
        intros i k m Hi. destruct (pi_cov _ _ _ HP _ _ _ Hi) as [[] | (j & m' & r' & Hj)].
        pose proof (res_op_inv _ _ _ _ _ _ _ Hwf Hj Hi) as ->. exists j, r'. exact Hj.
      - destruct (exists_last (l := pool) ltac:(intros ->; discriminate Hlen)) as (pre & e & ->).
        rewrite length_app in Hlen. cbn in Hlen.
        destruct e as [t h st].
        change (Build_LinEntry t h st) with (make_lin_entry (t, h) st) in *.
        assert (He : In (make_lin_entry (t, h) st) (pre ++ [make_lin_entry (t, h) st]))
          by (apply in_or_app; right; left; reflexivity).
        destruct (pi_inv _ _ _ HP _ He) as (i0 & Hi0).
        pose proof (pi_pend _ _ _ HP _ He) as Hnor.
        rewrite key_make in Hi0, Hnor.
        pose proof (pi_nd _ _ _ HP) as Hnd. unfold lin_pool_well_formed in Hnd.
        rewrite domain_mid, key_make in Hnd.
        assert (Hpre : ~ In (t, h) (lin_domain pre)).
        { intros H. apply (NoDup_remove_2 _ _ _ Hnd). apply in_or_app. left. exact H. }
        destruct (finish_one v pre t h st Hpre (pi_lini _ _ _ HP)) as (r & v' & Hstep & Hlini').
        set (ev := Build_ThreadEvent t (ResEv h (ls_op st) r)).
        assert (Hwf' : PrefixView.wf (u ++ [ev])) by exact (wf_snoc_res u (t, h) (ls_op st) r Hwf (ex_intro _ i0 Hi0) Hnor).
        assert (HP' : PI (u ++ [ev]) v' pre).
        { constructor.
          - unfold lin_pool_well_formed. pose proof (NoDup_remove_1 _ _ _ Hnd) as H. rewrite app_nil_r in H. exact H.
          - intros x Hx. destruct (pi_inv _ _ _ HP x (in_or_app _ _ _ (or_introl Hx))) as (i & Hi).
            exists i. exact (inv_app_l _ _ _ _ _ Hi).
          - intros x Hx j m1 r1 Hj. apply res_snoc in Hj as [Hj | (_ & Hy)].
            + exact (pi_pend _ _ _ HP x (in_or_app _ _ _ (or_introl Hx)) j m1 r1 Hj).
            + apply (res_ev_inj (t, h) (lin_key x)) in Hy as [Hk _]. apply Hpre. rewrite Hk.
              apply in_map. exact Hx.
          - intros i k m1 Hi. apply inv_snoc in Hi as [Hi | (_ & Hx)].
            2: { exfalso. exact (inv_not_res k (t, h) _ _ _ (eq_sym Hx)). }
            destruct (pi_cov _ _ _ HP _ _ _ Hi) as [Hd | (j & m2 & r2 & Hj)].
            + rewrite domain_mid, key_make in Hd. apply in_app_or in Hd as [Hd | [<- | []]].
              * left. exact Hd.
              * right. exists (length u), (ls_op st), r. exact (res_snoc_new u (t, h) (ls_op st) r).
            + right. exists j, m2, r2. exact (res_app_l _ _ _ _ _ _ Hj).
          - exact Hlini'. }
        destruct (IH pre (u ++ [ev]) v' ltac:(lia) Hwf' HP' (pweaks_snoc V _ _ _ _ _ Hw Hstep))
          as (w & v'' & Hw' & Hwf'' & Hc'').
        exists (ev :: w), v''. rewrite <- app_assoc in Hw', Hwf'', Hc''. auto.
    Qed.
  End Total.

  (** For a total [δ], every well-formed realizer trace of [EI δ] from
      [(s0, [])] is a prefix of a complete, well-formed trace that is
      relaxed-linearizable to [seq_legal δ s0]. *)
  Theorem ptraces_ei_rl_prefix {F : RelaxedSig.t} {St : Type}
      (δ : St -> forall o : Sig.op (RelaxedSig.effect F), Sig.ar o -> St -> Prop)
      (Htot : forall st o, exists r st', δ st o r st') (s0 : St) (u : list (ThreadEvent F)) :
    PrefixView.wf u -> PTraces (RelaxedHoareSpec.EI δ) (s0, []) u ->
    ViewLHL.rl_prefix (RelaxedHoareSpec.seq_legal δ s0) u.
  Proof.
    intros Hwf (p & Hw & Hok).
    destruct (pweaks_pi δ _ _ _ Hw Hok [] (s0, []) [] eq_refl (pi_init δ s0) Hwf) as (v & pool & -> & HP).
    destruct (pi_finish δ Htot _ (length pool) pool u v eq_refl Hwf HP Hw) as (w & v' & Hw' & Hwf' & Hc').
    exists w. split; [exact Hwf' |]. split; [exact Hc' |].
    apply (ptraces_rel_lin (RelaxedHoareSpec.EI δ) (s0, []) _ (u ++ w) (RelaxedHoareSpec.ei_hvf δ s0));
      [| exact Hwf' | exact Hc'].
    exists (@PossOk F (RelaxedHoareSpec.EI δ) v' []). split; [exact Hw' | do 2 eexists; reflexivity].
  Qed.

  (** For a total [δ], the well-formed realizer traces of [EI δ] from
      [(s0, [])] are exactly the [rl_prefix] traces. *)
  Theorem ptraces_ei_iff_rl_prefix {F : RelaxedSig.t} {St : Type}
      (δ : St -> forall o : Sig.op (RelaxedSig.effect F), Sig.ar o -> St -> Prop)
      (Htot : forall st o, exists r st', δ st o r st') (s0 : St) (u : list (ThreadEvent F)) :
    PrefixView.wf u /\ PTraces (RelaxedHoareSpec.EI δ) (s0, []) u <->
    ViewLHL.rl_prefix (RelaxedHoareSpec.seq_legal δ s0) u.
  Proof.
    split.
    - intros [Hwf Hp]. exact (ptraces_ei_rl_prefix δ Htot s0 u Hwf Hp).
    - intros Hr. split; [| exact (rl_prefix_ptraces_ei δ s0 u Hr)].
      destruct Hr as (w & Hwf & _). exact (RelaxedHoareSpec.wf_app_l u w Hwf).
  Qed.

  (** Every [rl_prefix] trace is a copy-cat trace of [EI δ] from
      [(s0, [])]. *)
  Corollary rl_prefix_rtraces_ei {F : RelaxedSig.t} {St : Type}
      (δ : St -> forall o : Sig.op (RelaxedSig.effect F), Sig.ar o -> St -> Prop) (s0 : St)
      (u : list (ThreadEvent F)) :
    ViewLHL.rl_prefix (RelaxedHoareSpec.seq_legal δ s0) u -> RTraces (RelaxedHoareSpec.EI δ) (s0, []) u.
  Proof.
    intros (w & Hwf & Hc & Hr). exact (rtraces_prefix _ _ u w (rel_lin_rtraces_ei δ s0 (u ++ w) Hwf Hc Hr)).
  Qed.

  (** For a total [δ], the copy-cat traces of [EI δ] from [(s0, [])],
      complete or not, are exactly the [rl_prefix] traces. *)
  Theorem rtraces_ei_iff_rl_prefix {F : RelaxedSig.t} {St : Type}
      (δ : St -> forall o : Sig.op (RelaxedSig.effect F), Sig.ar o -> St -> Prop)
      (Htot : forall st o, exists r st', δ st o r st') (s0 : St) (u : list (ThreadEvent F)) :
    RTraces (RelaxedHoareSpec.EI δ) (s0, []) u <-> ViewLHL.rl_prefix (RelaxedHoareSpec.seq_legal δ s0) u.
  Proof.
    split.
    - intros Hr. apply (ptraces_ei_rl_prefix δ Htot s0 u (RelaxedHoareCompLinSpec.cc_trace_wf δ s0 u Hr)).
      exact (ccsim_rtraces _ _ (ei_ccsim δ s0) u Hr).
    - exact (rl_prefix_rtraces_ei δ s0 u).
  Qed.

  (** ** Exactness of the set simulation for total specifications *)

  Section ModulesTotal.
    Context {E F : RelaxedSig.t} {St : Type}.
    Context (VE : LTS E) (δ : St -> forall o : Sig.op (RelaxedSig.effect F), Sig.ar o -> St -> Prop) (s0 : St).
    Context (M : RelaxedModuleImpl E F) (σ0 : State VE).

    (** For a total [δ], a set simulation over [EI δ] from
        [{PossOk (s0, []) []}] exists iff every overlay trace of [M] is an
        [rl_prefix] trace. *)
    Theorem gsimset_ei_iff_rl_prefix (Htot : forall st o, exists r st', δ st o r st') :
      (exists S, GSimSetRel VE (RelaxedHoareSpec.EI δ) M S /\
         S (initial_tagged_module VE σ0) (fun p => p = @PossOk F (RelaxedHoareSpec.EI δ) (s0, []) [])) <->
      (forall s, MTraces VE M σ0 s -> ViewLHL.rl_prefix (RelaxedHoareSpec.seq_legal δ s0) s).
    Proof.
      split.
      - intros H s Hs. apply (ptraces_ei_rl_prefix δ Htot s0 s (mtraces_wf VE M σ0 s Hs)).
        exact (proj1 (gsimset_iff_rlinp VE (RelaxedHoareSpec.EI δ) M σ0 (s0, [])) H s Hs).
      - exact (gsimset_ei_of_rl_prefix VE δ s0 M σ0).
    Qed.

    (** The same for copy-cat inclusion. *)
    Corollary rcomplin_ei_iff_rl_prefix (Htot : forall st o, exists r st', δ st o r st') :
      RCompLin M VE σ0 (RelaxedHoareSpec.EI δ) (s0, []) <->
      (forall s, MTraces VE M σ0 s -> ViewLHL.rl_prefix (RelaxedHoareSpec.seq_legal δ s0) s).
    Proof.
      split.
      - intros H. apply (proj1 (gsimset_ei_iff_rl_prefix Htot)).
        exact (proj2 (gsimset_iff_complin_ei VE δ s0 M σ0) H).
      - exact (rcomplin_ei_of_rl_prefix VE δ s0 M σ0).
    Qed.
  End ModulesTotal.
End RelaxedGSimSetRelLin.
