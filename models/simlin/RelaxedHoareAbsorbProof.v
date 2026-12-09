(** * RLHL, part 11b: copy-cat absorption over every [CCClosed] underlay
      ([absorb]), relaxed vertical composition ([rcomplin_vcomp],
      [verimpl_vcomp]) and verified implementations over every underlay
      ([VerImpl])

    Purpose.  [RelaxedHoareAbsorb] proves the inclusion
    [MTraces VF M v0 ⊆ MTraces (ModLTS VF idF) M (initial_tagged_module VF v0)]
    for every underlay [VF] ([unabsorb]), and defines [CCClosed VF v0]:
    the paths of [VF] from [v0] are closed under [ccimg Rk], which renames
    the handle of every event along a key relation [Rk] (functional, and
    injective within a thread) and deletes some responses.  This file
    proves the converse inclusion for every [CCClosed] underlay and every
    module, hence the absorption equation; derives relaxed vertical
    composition over every [CCClosed] middle layer; and states the
    copy-cat judgement [VerImpl], which quantifies over every underlay
    implementation, with both rules of vertical composition.  No result
    here depends on [examples/]; [examples/Relaxed/RelaxedHoareAbsorbUse]
    instantiates them.

    ** Results

    - [absorb]: for every [VF] and [v0] with [CCClosed VF v0], every
      module [M] and every overlay trace [s], complete or not,
      [MTraces (ModLTS VF idF) M (initial_tagged_module VF v0) s ->
       MTraces VF M v0 s].
    - [absorb_iff]: with [RelaxedHoareAbsorb.unabsorb], the absorption
      equation [MTraces (ModLTS VF idF) M (initial_tagged_module VF v0) s
      <-> MTraces VF M v0 s], for every [CCClosed] [VF], every [M], [s].
    - [rcomplin_vcomp]: relaxed vertical composition over every
      [CCClosed] middle layer.  If [CCClosed VF v0],
      [RCompLin M VE σ0 VF v0] and [RCompLin N VF v0 VG w0], then
      [RCompLin N (ModLTS VE M) (initial_tagged_module VE σ0) VG w0]:
      [N] run over the module [M] over [VE] (the semantic layering
      [RelaxedHoareLayer.ModLTS]) copy-cat-refines [VG].  This is the
      fixed-underlay copy-cat analogue of the first rule of Prop.
      [prop:vertical-composition]: [N] is verified over the presentation
      [VF] itself, and [CCClosed VF v0] lets [N] run over every module
      that copy-cat-refines [VF].
    - [VerImpl M VE σ0 VF v0]: the copy-cat form of the judgement
      ⊨ M : ν_E → ν_F.  An underlay implementation of [VE] from [σ0] is
      an LTS [V] from [v] whose paths are copy-cat traces over [VE]
      ([LPaths V v ⊆ RTraces VE σ0]); [VerImpl] asks
      [RCompLin M V v VF v0] for every such [V] and [v].
      - [obs_refinement_cc]: Prop. [prop:obs-refinement] as the inclusion
        that its proof gives: over every underlay implementation [V] of
        [VE], [MTraces V M v ⊆ MTraces (ModLTS VE idF) M
        (initial_tagged_module VE σ0)].  [obs_refinement_absorb]: over a
        [CCClosed] [VE], [MTraces V M v ⊆ MTraces VE M σ0].
      - [rtraces_absorb]: cc;cc ⊆ cc over every [CCClosed] presentation
        ([absorb] at [M := idF]).  [rtraces_trans]: transitivity of
        copy-cat refinement into a [CCClosed] presentation, the copy-cat
        form of Lemma [lem:rlxlin-trans].
      - [cc_impl] and [cc_impl_largest]: [ModLTS VE idF], the copy-cat
        run over [VE], is the largest underlay implementation of [VE].
        Its paths from [initial_tagged_module VE σ0] are exactly
        [RTraces VE σ0] ([modlts_paths]), and [V] from [v] is an
        underlay implementation of [VE] iff
        [LPaths V v ⊆ LPaths (ModLTS VE idF) (initial_tagged_module VE σ0)].
        [ei_not_self_impl]: [EI SelfPaths.δ1] from [(tt, [])] is
        [CCClosed] and is not an underlay implementation of itself: its
        path [SelfPaths.u1] invokes the key [(1, 0)] twice and is not a
        copy-cat trace.
      - [verimpl_cc_iff] (every [VE]): [VerImpl M VE σ0 VF v0] iff
        [RCompLin M (ModLTS VE idF) (initial_tagged_module VE σ0) VF v0],
        the copy-cat form of ν_E;cc_E;⟦M⟧ ⊆ ν_F;cc_F.
      - [verimpl_rcomplin] (every [VE]), [rcomplin_verimpl] and
        [verimpl_iff] (every [CCClosed] [VE]): [VerImpl] coincides with
        [RCompLin] over the presentation [VE]; [rcomplin_verimpl] uses
        [CCClosed VE σ0] to replace [ModLTS VE idF] by [VE]
        ([obs_refinement_absorb]).  So a module verified over [VE] is
        verified over every underlay implementation of [VE]; with
        [RelaxedHoareAbsorb.ei_ccclosed], this holds for every
        effect-at-invocation presentation [EI δ] from [(s0, [])].
      - [rl_prefix_impl]: every LTS whose paths are
        [ViewLHL.rl_prefix (seq_legal δ s0)] traces (prefixes of
        complete, well-formed traces relaxed-linearizable to
        [seq_legal δ s0] under the semi-independence relation of the
        signature) is an underlay implementation of [EI δ] from
        [(s0, [])] ([RelaxedGSimSetRelLin.rl_prefix_rtraces_ei]).
      - [verimpl_layer]: [ModLTS V M], for a [VerImpl] module [M] from
        [VE] to [VF] over an underlay implementation [V] of [VE], is an
        underlay implementation of [VF].
      - [verimpl_vcomp]: the first rule of Prop.
        [prop:vertical-composition] in copy-cat form, with no closure
        hypothesis, and with the composite of [M] and [N] read as the
        semantic layering [ModLTS V M] ([RelaxedHoareLayer.ModLTS]).
        If [VerImpl M VE σ0 VF v0] and [VerImpl N VF v0 VG w0], then
        [RCompLin N (ModLTS V M) (initial_tagged_module V v) VG w0] for
        every underlay implementation [V] of [VE].
      - [verimpl_conseq]: the second rule, with ν'_E ⊑ ν_E and
        ν_F ⊑ ν'_F in copy-cat form ([LPaths VE' σ0' ⊆ RTraces VE σ0],
        [LPaths VF v0 ⊆ RTraces VF' v0']), for [CCClosed] [VE] and [VF'].
        [verimpl_mono]: the same rule with inclusions of copy-cat traces,
        for every [VE] and [VF'].
    - [CoreAbsorb VF v0 M] and [core_absorb_holds]: for every [VF], [v0]
      and [M], with no hypothesis, every overlay trace of [M] over
      [ModLTS VF idF] is the overlay trace of an execution of [M] over
      the chaos LTS [FreeLTS] whose underlay trace is a [ccimg Rk] image
      of a path of [VF] from [v0], along a key relation [Rk] that is
      functional and injective within a thread.  [absorb_of_core_at],
      [absorb_of_core] and [rcomplin_vcomp_core] derive absorption and
      vertical composition from [CoreAbsorb] and [CCClosed].
    - [blind_resloop_ccclosed]: every handle-blind LTS ([HandleBlind])
      whose response steps leave the state unchanged is [CCClosed] from
      every state.  Such an LTS may choose the result of a call at its
      response, so [CCClosed] covers specifications that are not
      effect-at-invocation (instance:
      [RelaxedHoareAbsorbUse.vf_ws_ccclosed], the weak write-snapshot
      specification).
    - The two clauses of [CCClosed].  [ccclosed_iff]: [CCClosed V v0] is
      the conjunction of [RenameClosed V v0] (closure under renaming
      along every key relation that is functional and injective within
      a thread) and [DelClosed V v0] (closure under deleting responses).
      Neither clause can be dropped:
      - [absorb_fails_vf1], [absorb_renallclosed_false] and
        [absorb_renameclosed_false]: [NeedsDeletion.VF1] is handle-blind
        and closed under every handle renaming ([RenAllClosed], which
        implies [RenameClosed]), and not [CCClosed]; the module
        [NeedsDeletion.M1] has the overlay trace [NeedsDeletion.s1] over
        [ModLTS VF1 idF] and not over [VF1].
      - [absorb_fails_vf0] and [absorb_delclosed_false]:
        [RelaxedHoareAbsorb.NeedsClosure.VF0] is [DelClosed]
        ([resloop_delclosed]) and not [CCClosed], and the module
        [NeedsClosure.M0] has the overlay trace [NeedsClosure.s0] over
        [ModLTS VF0 idF] and not over [VF0]
        ([RelaxedHoareAbsorb.absorb_needs_closure]).
      The two counterexamples use two features of the module semantics
      of [RelaxedLang]: [NeedsDeletion] uses complete local summaries (a
      summary is a complete run of the method body,
      [program_produces_tagged]), and [NeedsClosure] uses a program that
      reads a raw handle ([RelaxedLang.future_handle]).

    ** Proof of [absorb]

    The composite run is [M] over [ModLTS VF idF] (the copy-cat [idF]
    run over [VF]); the direct run is [M] over the chaos LTS
    [FreeLTS F].  The simulation [Simulation.sim] maps every step of the
    composite to zero or one step of the direct run:
    - an overlay step of [M] is copied ([m_invoke_step], [m_return_step]);
    - an underlay step of [M] to the copy-cat is invisible in the direct
      run ([cc_invoke_step], [cc_return_step]);
    - the copy-cat forwarding an invocation to [VF] becomes [M]'s queued
      invocation, emitted later than in the composite ([inner_inv]);
    - the copy-cat forwarding a response of [VF] becomes [M]'s queued
      response, emitted earlier than in the composite, when it carries
      the result that [M] committed for the call; otherwise the response
      is deleted ([inner_res]).
    The invariant [Simulation.Inv] tags every scheduled event of [M]
    with its presence in the composite queue and in the direct queue
    ([St]), and every copy-cat call with its stage ([Stage]).  The key
    relation [InL L] collects, for every forwarded call, the copy-cat's
    underlay key and [M]'s handle.  The underlay trace of the direct
    run is a [ccimg (InL L)] image of the [VF] path
    ([Simulation.core_absorb]), and [CCClosed] makes it a path of [VF];
    [RelaxedHoareLayer.mtraces_free] concludes.

    ** K / S / P / R

    - K ([Print Assumptions], Rocq 9.3.0): [absorb], [absorb_iff],
      [rcomplin_vcomp], [core_absorb_holds], [obs_refinement_absorb],
      [rtraces_absorb], [rtraces_trans], [rcomplin_verimpl],
      [verimpl_iff] and [verimpl_conseq] use [Classical_Prop.classic]
      (the case split of [Simulation.inner_res] on whether the forwarded
      result is the one [M] committed).  [ei_not_self_impl] uses
      [Classical_Prop.classic] (through
      [RelaxedHoareCompLinSpec.cc_trace_wf]); [rl_prefix_impl] uses
      [Classical_Prop.classic] and [Eqdep.Eq_rect_eq.eq_rect_eq]
      (through [RelaxedGSimSetRelLin.rl_prefix_rtraces_ei]).
      [absorb_of_core], [absorb_of_core_at], [rcomplin_vcomp_core],
      [cc_impl], [cc_impl_largest], [verimpl_cc_iff],
      [obs_refinement_cc], [verimpl_rcomplin], [verimpl_layer],
      [verimpl_vcomp], [verimpl_mono], [blind_resloop_ccclosed],
      [ccclosed_iff], [resloop_delclosed], [absorb_fails_vf1],
      [absorb_renallclosed_false], [absorb_renameclosed_false],
      [absorb_fails_vf0] and [absorb_delclosed_false] are closed under
      the global context.
    - S: [absorb] and [absorb_iff] hold for every [CCClosed] [VF], every
      module and every execution, complete or not; [rcomplin_vcomp] for
      every [VE], [VG], every [M], [N] and every [CCClosed] middle layer
      [VF].  [VerImpl] quantifies over every LTS [V], of every state
      type, and every [v] with [LPaths V v ⊆ RTraces VE σ0];
      [verimpl_cc_iff] holds for every [VE], [VF], [M], and
      [verimpl_vcomp] for every [VE], [VF], [VG], [M], [N].
      [absorb_renallclosed_false] and [absorb_delclosed_false] refute
      the statement of [absorb] under [RenAllClosed] and under
      [DelClosed], at the instances [NeedsDeletion] and
      [NeedsClosure].
    - P:
      - [absorb] at [VF := EI δ] from [(s0, [])] ([ei_ccclosed]) is the
        first inclusion in the proof of Thm. [thm:ei-absorb],
        ν;cc;⟦N⟧ ⊆ OT(N, EI(ν)), which holds without renaming; [absorb]
        states it with the path language of [EI(ν)] in place of ν.  The
        equation ν;cc;⟦M⟧ = ν;⟦M⟧ for every [CCClosed] presentation ν =
        [VF] ([absorb_iff]) generalizes this inclusion from [EI(ν)] to
        every [CCClosed] presentation.
      - The deletion clause [DelClosed] of [CCClosed] is closure under
        the del(·) of Def. [def:underlay-model]: del(Tr(VF)) ⊆ Tr(VF).
        [NeedsDeletion] is the Coq
        counterpart of Remark [rem:fsim-pending]; the paper's example
        uses an assertion and two threads, [NeedsDeletion] divergence
        and one thread.
      - [VerImpl] is the judgement ⊨ M : ν_E → ν_F in copy-cat form:
        an underlay implementation is an LTS whose paths are copy-cat
        traces over [VE], and the overlay traces are copy-cat traces
        over [VF].  [verimpl_cc_iff] identifies [VerImpl] with
        ν_E;cc_E;⟦M⟧ ⊆ ν_F;cc_F, for [VE] and [VF] presenting ν_E and
        ν_F.  For [VE := EI δ] from [(s0, [])], [rl_prefix_impl] covers
        every LTS whose paths are [ViewLHL.rl_prefix] traces of
        [seq_legal δ s0].
        [obs_refinement_cc] is Prop. [prop:obs-refinement] in inclusion
        form.
      - Prop. [prop:vertical-composition], first rule: [verimpl_vcomp],
        for every [VE], [VF], [VG], with the composite of [M] and [N]
        read as the semantic layering: from [VerImpl M VE σ0 VF v0] and
        [VerImpl N VF v0 VG w0] it concludes
        [RCompLin N (ModLTS V M) (initial_tagged_module V v) VG w0] for
        every underlay implementation [V] of [VE].  Second rule:
        [verimpl_conseq], for [CCClosed] [VE] and [VF'], with
        ν'_E ⊑ ν_E and ν_F ⊑ ν'_F stated as
        [LPaths VE' σ0' ⊆ RTraces VE σ0] and
        [LPaths VF v0 ⊆ RTraces VF' v0']; [verimpl_mono], for every [VE]
        and [VF'], with the two premises stated as inclusions of
        copy-cat traces.
      - [rcomplin_verimpl] with [ei_ccclosed] is the transfer from
        [EI(ν_E)] to every underlay implementation that Prop.
        [prop:rlhl-case-paper] applies to its case studies, with the
        underlay contract stated as copy-cat refinement of [EI(ν_E)];
        [RelaxedHoareAbsorbUse] states the four items of the
        proposition in this form.
    - R: vertical composition of relaxed copy-cat refinement over every
      [CCClosed] middle layer, including middle layers that choose
      results at the response ([blind_resloop_ccclosed]); a module
      verified over an effect-at-invocation presentation, composed with
      a client verified over its interface, over every underlay
      implementation ([rcomplin_verimpl], [verimpl_vcomp]).

    ** Scope

    - Every [CCClosed] underlay, every module, every execution, complete
      or not.  Partial correctness: [ModLTS] has [Error := False].
    - Underlay traces are compared as lists of [ThreadEvent]s. *)

Require Import Stdlib.Lists.List Stdlib.Arith.PeanoNat Stdlib.PArith.PArith Stdlib.micromega.Lia.
Require Import Stdlib.Logic.Classical_Prop.
Require Import models.EffectSignatures models.RelaxedSignature models.LinCCAL models.simlin.RelaxedLTS
  models.simlin.RelaxedLang models.simlin.RelaxedSemantics models.simlin.RelaxedModuleSemantics
  models.simlin.RelaxedGSim models.view.ViewLHL models.simlin.RelaxedHoareCompLin models.simlin.RelaxedHoareLayer
  models.simlin.RelaxedHoareAbsorb models.simlin.RelaxedHoareSpec models.simlin.RelaxedHoareCompLinSpec
  models.simlin.RelaxedGSimSetRelLin.
Import ListNotations.

Module RelaxedHoareAbsorbProof.

  (** ** List facts

      [bef l a b]: [a] occurs at an earlier position of [l] than [b].
      [proj f G]: the elements of a status-tagged list whose status
      satisfies [f]. *)

  Module ListFacts.
    (** [a] occurs at an earlier position than [b]. *)
    Definition bef {A : Type} (l : list A) (a b : A) : Prop :=
      exists i j, i < j /\ nth_error l i = Some a /\ nth_error l j = Some b.

    Lemma bef_app_r {A} (l l' : list A) a b : bef l a b -> bef (l ++ l') a b.
    Proof.
      intros (i & j & Hij & Hi & Hj). exists i, j. split; [exact Hij |].
      pose proof (nth_error_Some l j) as Hl. assert (j < length l) by (apply Hl; rewrite Hj; discriminate).
      rewrite !nth_error_app1 by lia. auto.
    Qed.

    Lemma bef_snoc {A} (l l' : list A) a b : In a l -> bef (l ++ b :: l') a b.
    Proof.
      intros Ha. apply In_nth_error in Ha as (i & Hi).
      assert (i < length l) by (apply nth_error_Some; rewrite Hi; discriminate).
      exists i, (length l). split; [exact H |]. split.
      - rewrite nth_error_app1 by exact H. exact Hi.
      - rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
    Qed.

    Lemma nth_remove {A} (pre post : list A) (y : A) i a :
      nth_error (pre ++ y :: post) i = Some a -> a <> y ->
      exists i', nth_error (pre ++ post) i' = Some a /\ (i < length pre -> i' = i) /\ (length pre < i -> i' = i - 1) /\ i <> length pre.
    Proof.
      intros Hi Hne. destruct (Nat.lt_total i (length pre)) as [Hlt | [Heq | Hgt]].
      - exists i. rewrite nth_error_app1 in Hi |- * by exact Hlt. repeat split; auto; lia.
      - subst i. rewrite nth_error_app2, Nat.sub_diag in Hi by lia. cbn in Hi. injection Hi as ->. contradiction.
      - exists (i - 1). rewrite nth_error_app2 in Hi |- * by lia.
        replace (i - length pre) with (S (i - 1 - length pre)) in Hi by lia. cbn in Hi.
        repeat split; auto; lia.
    Qed.

    Lemma bef_remove {A} (pre post : list A) y a b :
      bef (pre ++ y :: post) a b -> a <> y -> b <> y -> bef (pre ++ post) a b.
    Proof.
      intros (i & j & Hij & Hi & Hj) Ha Hb.
      destruct (nth_remove pre post y i a Hi Ha) as (i' & Hi' & H1 & H2 & H3).
      destruct (nth_remove pre post y j b Hj Hb) as (j' & Hj' & J1 & J2 & J3).
      exists i', j'. split; [| auto].
      destruct (Nat.lt_total i (length pre)) as [Hl | [He | Hg]]; [| contradiction |];
      destruct (Nat.lt_total j (length pre)) as [Kl | [Ke | Kg]]; try contradiction;
      try (rewrite (H1 Hl)); try (rewrite (H2 Hg)); try (rewrite (J1 Kl)); try (rewrite (J2 Kg)); lia.
    Qed.

    Lemma nodup_pos {A} (l : list A) i j x :
      NoDup l -> nth_error l i = Some x -> nth_error l j = Some x -> i = j.
    Proof.
      intros Hnd Hi Hj. apply (proj1 (NoDup_nth_error l) Hnd i j).
      - apply nth_error_Some. rewrite Hi. discriminate.
      - rewrite Hi, Hj. reflexivity.
    Qed.

    Lemma bef_in_pre {A} (pre post : list A) a b :
      NoDup (pre ++ b :: post) -> bef (pre ++ b :: post) a b -> In a pre.
    Proof.
      intros Hnd (i & j & Hij & Hi & Hj).
      assert (Hb : nth_error (pre ++ b :: post) (length pre) = Some b)
        by (rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity).
      pose proof (nodup_pos _ _ _ _ Hnd Hj Hb) as ->.
      rewrite nth_error_app1 in Hi by exact Hij. exact (nth_error_In _ _ Hi).
    Qed.

    Lemma bef_in_r {A} (l : list A) a b : bef l a b -> In b l.
    Proof. intros (i & j & _ & _ & Hj). exact (nth_error_In _ _ Hj). Qed.

    Lemma bef_in_l {A} (l : list A) a b : bef l a b -> In a l.
    Proof. intros (i & j & _ & Hi & _). exact (nth_error_In _ _ Hi). Qed.

    (** ** Status-tagged lists and their projections *)

    Definition proj {A S : Type} (f : S -> bool) (G : list (A * S)) : list A :=
      map fst (filter (fun p => f (snd p)) G).

    Lemma proj_app {A S} (f : S -> bool) (G1 G2 : list (A * S)) : proj f (G1 ++ G2) = proj f G1 ++ proj f G2.
    Proof. unfold proj. rewrite filter_app, map_app. reflexivity. Qed.

    Lemma proj_cons {A S} (f : S -> bool) x s (G : list (A * S)) :
      proj f ((x, s) :: G) = (if f s then [x] else []) ++ proj f G.
    Proof. unfold proj. cbn. destruct (f s); reflexivity. Qed.

    Lemma proj_split {A S} (f : S -> bool) (G : list (A * S)) pre x post :
      proj f G = pre ++ x :: post ->
      exists G1 s G2, G = G1 ++ (x, s) :: G2 /\ f s = true /\ proj f G1 = pre /\ proj f G2 = post.
    Proof.
      revert pre. induction G as [| [y s] G IH]; intros pre Hp.
      - destruct pre; discriminate.
      - rewrite proj_cons in Hp. destruct (f s) eqn:Hf; cbn in Hp.
        + destruct pre as [| z pre]; cbn in Hp; injection Hp as Hy Hp.
          * subst y. exists [], s, G. split; [reflexivity |]. split; [exact Hf |]. split; [reflexivity | exact Hp].
          * subst z. destruct (IH pre Hp) as (G1 & s' & G2 & -> & Hs & H1 & H2).
            exists ((y, s) :: G1), s', G2. split; [reflexivity |]. split; [exact Hs |].
            rewrite proj_cons, Hf. split; [cbn; rewrite H1; reflexivity | exact H2].
        + destruct (IH pre Hp) as (G1 & s' & G2 & -> & Hs & H1 & H2).
          exists ((y, s) :: G1), s', G2. split; [reflexivity |]. split; [exact Hs |].
          rewrite proj_cons, Hf. split; [exact H1 | exact H2].
    Qed.

    Lemma proj_in {A S} (f : S -> bool) (G : list (A * S)) e :
      In e (proj f G) -> exists i s, i < length G /\ nth_error G i = Some (e, s) /\ f s = true.
    Proof.
      unfold proj. intros Hin. apply in_map_iff in Hin as ([e' s] & He & Hin). cbn in He. subst e'.
      apply filter_In in Hin as (Hin & Hf). cbn in Hf.
      apply In_nth_error in Hin as (i & Hi). exists i, s. split; [| auto].
      apply nth_error_Some. rewrite Hi. discriminate.
    Qed.

    Lemma proj_mid {A S} (f : S -> bool) (G1 G2 : list (A * S)) x s :
      f s = true -> proj f (G1 ++ (x, s) :: G2) = proj f G1 ++ x :: proj f G2.
    Proof. intros Hf. rewrite proj_app, proj_cons, Hf. reflexivity. Qed.

    Lemma proj_mid_out {A S} (f : S -> bool) (G1 G2 : list (A * S)) x s :
      f s = false -> proj f (G1 ++ (x, s) :: G2) = proj f G1 ++ proj f G2.
    Proof. intros Hf. rewrite proj_app, proj_cons, Hf. reflexivity. Qed.

    Lemma proj_upd_same {A S} (f : S -> bool) (G1 G2 : list (A * S)) x s s' :
      f s = f s' -> proj f (G1 ++ (x, s') :: G2) = proj f (G1 ++ (x, s) :: G2).
    Proof. intros Hf. rewrite !proj_app, !proj_cons, Hf. reflexivity. Qed.

    Lemma proj_all {A S} (f : S -> bool) (l : list A) s :
      f s = true -> proj f (map (fun x => (x, s)) l) = l.
    Proof. intros Hf. induction l as [| x l IH]; [reflexivity |]. cbn [map]. rewrite proj_cons, Hf. cbn [app]. f_equal. exact IH. Qed.

    (** Updating one position. *)
    Lemma nth_upd_eq {A} (G1 G2 : list A) p : nth_error (G1 ++ p :: G2) (length G1) = Some p.
    Proof. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. Qed.

    Lemma nth_upd_ne {A} (G1 G2 : list A) p p' i :
      i <> length G1 -> nth_error (G1 ++ p' :: G2) i = nth_error (G1 ++ p :: G2) i.
    Proof.
      intros Hne. destruct (Nat.lt_total i (length G1)) as [Hlt | [He | Hgt]]; [| contradiction |].
      - rewrite !nth_error_app1 by exact Hlt. reflexivity.
      - rewrite !nth_error_app2 by lia. destruct (i - length G1) eqn:E; [lia | reflexivity].
    Qed.

    Lemma nth_upd_cases {A} (G1 G2 : list A) p p' i y :
      nth_error (G1 ++ p' :: G2) i = Some y ->
      (i = length G1 /\ y = p') \/ (i <> length G1 /\ nth_error (G1 ++ p :: G2) i = Some y).
    Proof.
      intros H. destruct (Nat.eq_dec i (length G1)) as [-> | Hne].
      - left. rewrite nth_upd_eq in H. injection H as <-. auto.
      - right. split; [exact Hne |]. rewrite <- (nth_upd_ne G1 G2 p p' i Hne). exact H.
    Qed.

    Lemma in_upd {A} (G1 G2 : list A) p p' y :
      In y (G1 ++ p' :: G2) -> y = p' \/ In y (G1 ++ p :: G2).
    Proof.
      intros H. apply in_app_or in H as [H | [H | H]].
      - right. apply in_or_app. left. exact H.
      - left. symmetry. exact H.
      - right. apply in_or_app. right. right. exact H.
    Qed.

    Lemma nodup_upd_key {A B} (f : A -> B) (C1 C2 : list A) a b y :
      NoDup (map f (C1 ++ a :: C2)) -> In y (C1 ++ b :: C2) -> f y = f a -> f b = f a -> y = b.
    Proof.
      intros Hnd Hy Hfy Hfb. rewrite map_app in Hnd. cbn in Hnd.
      apply NoDup_remove_2 in Hnd. apply in_app_or in Hy as [Hy | [Hy | Hy]].
      - exfalso. apply Hnd. apply in_or_app. left. rewrite <- Hfy. apply in_map. exact Hy.
      - symmetry. exact Hy.
      - exfalso. apply Hnd. apply in_or_app. right. rewrite <- Hfy. apply in_map. exact Hy.
    Qed.

    Lemma in_remove_ne {A} (pre post : list A) y a : In a (pre ++ y :: post) -> a <> y -> In a (pre ++ post).
    Proof.
      intros H Hne. apply in_app_or in H as [H | [H | H]]; apply in_or_app; auto.
      exfalso. apply Hne. symmetry. exact H.
    Qed.

    Lemma map_fst_upd {A S} (G1 G2 : list (A * S)) x s s' :
      map fst (G1 ++ (x, s') :: G2) = map fst (G1 ++ (x, s) :: G2).
    Proof. rewrite !map_app. reflexivity. Qed.

    Lemma nodup_status {A S} (G : list (A * S)) x s1 s2 :
      NoDup (map fst G) -> In (x, s1) G -> In (x, s2) G -> s1 = s2.
    Proof.
      induction G as [| [y s] G IH]; intros Hnd H1 H2; [destruct H1 |].
      cbn in Hnd. inversion Hnd as [| ? ? Hy Hnd']; subst.
      destruct H1 as [H1 | H1], H2 as [H2 | H2].
      - injection H1; intros; subst. injection H2; intros; subst. reflexivity.
      - injection H1; intros; subst. exfalso. apply Hy. apply (in_map fst _ _ H2).
      - injection H2; intros; subst. exfalso. apply Hy. apply (in_map fst _ _ H1).
      - exact (IH Hnd' H1 H2).
    Qed.

    Lemma nodup_status_pos {A S} (G : list (A * S)) i j x s1 s2 :
      NoDup (map fst G) -> nth_error G i = Some (x, s1) -> nth_error G j = Some (x, s2) -> i = j.
    Proof.
      intros Hnd Hi Hj. apply (nodup_pos (map fst G) i j x Hnd).
      - rewrite nth_error_map, Hi. reflexivity.
      - rewrite nth_error_map, Hj. reflexivity.
    Qed.

    Lemma nodup_map_in_eq {A B} (f : A -> B) (l : list A) a b :
      NoDup (map f l) -> In a l -> In b l -> f a = f b -> a = b.
    Proof.
      induction l as [| y l IH]; intros Hnd Ha Hb Hf; [destruct Ha |].
      cbn in Hnd. inversion Hnd as [| ? ? Hy Hnd']; subst.
      destruct Ha as [<- | Ha], Hb as [<- | Hb].
      - reflexivity.
      - exfalso. apply Hy. rewrite Hf. apply in_map. exact Hb.
      - exfalso. apply Hy. rewrite <- Hf. apply in_map. exact Ha.
      - exact (IH Hnd' Ha Hb Hf).
    Qed.
  End ListFacts.

  Import LinCCALBase RelaxedSig RelaxedLTSSpec RelaxedLang RelaxedSemantics RelaxedModuleSemantics RelaxedGSim.
  Import RelaxedHoareCompLin RelaxedHoareLayer RelaxedHoareAbsorb.

  (** ** The simulation

      The composite is [M] run over [ModLTS VF idF] (the copy-cat [cc]
      run over [VF]).  The direct run [D] is [M] run over the chaos LTS.
      Each [VF] event of the copy-cat becomes zero or one underlay step of
      [D]: a forwarded invocation is [M]'s queued invocation (emitted
      later than in the composite); a forwarded response is [M]'s queued
      response (emitted earlier) when it carries [M]'s committed result,
      and is deleted otherwise.  [M]'s overlay steps are copied; [M]'s
      underlay steps to [cc] are invisible in [D].  The underlay trace of
      [D] is a [ccimg] image of the [VF] path ([core_absorb]). *)

  Module Simulation.
    Import ListFacts.


    (** *** Definitions and invariant *)

    (** Status of one scheduled event of [M]: queued in the composite
        ([C]) and/or in the direct run ([D]). *)
    Inductive St := Both | OnlyD | OnlyC | Nei.
    Definition inC (s : St) : bool := match s with Both | OnlyC => true | _ => false end.
    Definition inD (s : St) : bool := match s with Both | OnlyD => true | _ => false end.

    (** Stage of one copy-cat call: S0 nothing forwarded, S1 invocation
        forwarded, S2 response forwarded, SD returned. *)
    Inductive Stage := S0 | S1 | S2 | SD.

    Section Defs.
      Context {F G : RelaxedSig.t}.

      Abbreviation TSE := (TaggedScheduledEvent F G).

      Definition ev (x : TSE) : ThreadEvent F := untag (ts_event x).
      Definition sameT (x y : TSE) : Prop := te_tid F (ev x) = te_tid F (ev y).
      Definition isInvE (e : ThreadEvent F) : Prop := match te_ev F e with InvEv _ _ => True | _ => False end.

      Record Rec := mkRec {
        r_t : tid; r_hM : handle F; r_hc : handle F;
        r_op : Sig.op (RelaxedSig.effect F); r_ret : Sig.ar r_op }.

      Definition rkM (r : Rec) : CallKey F := (r_t r, r_hM r).
      Definition rkC (r : Rec) : CallKey F := (r_t r, r_hc r).
      Definition ccI (r : Rec) : TaggedScheduledEvent F F :=
        Build_TaggedScheduledEvent (rkM r) (cc_inv_ev (r_t r) (r_hc r) (r_op r)).
      Definition ccR (r : Rec) : TaggedScheduledEvent F F :=
        Build_TaggedScheduledEvent (rkM r) (cc_res_ev (r_t r) (r_hc r) (r_op r) (r_ret r)).
      Definition invE (r : Rec) : ThreadEvent F := Build_ThreadEvent (r_t r) (@InvEv F (r_hM r) (r_op r)).
      Definition resE (r : Rec) : ThreadEvent F := Build_ThreadEvent (r_t r) (@ResEv F (r_hM r) (r_op r) (r_ret r)).
      Definition entry_of (p : Rec * Stage) : CallEntry F :=
        Build_CallEntry (r_t (fst p)) (r_hM (fst p))
          (match snd p with SD => DeadCall | _ => ActiveCall (r_op (fst p)) (r_ret (fst p)) end).

      Lemma invE_key r1 r2 : invE r1 = invE r2 -> rkM r1 = rkM r2.
      Proof. intros H. apply (f_equal te_key) in H. exact H. Qed.

      Lemma invE_key' r t h o : invE r = Build_ThreadEvent t (@InvEv F h o) -> rkM r = (t, h).
      Proof. intros H. apply (f_equal te_key) in H. exact H. Qed.

      Lemma resE_key r e t h o (x : Sig.ar o) : resE r = e -> e = Build_ThreadEvent t (@ResEv F h o x) -> rkM r = (t, h).
      Proof. intros H1 H2. rewrite H2 in H1. apply (f_equal te_key) in H1. exact H1. Qed.

      Lemma ccI_ne_ccR r1 r2 : ccI r1 <> ccR r2.
      Proof. intros H. apply (f_equal (fun z => te_ev F (untag (ts_event z)))) in H. discriminate H. Qed.

      Lemma ccI_owner r1 r2 : ccI r1 = ccI r2 -> rkM r1 = rkM r2.
      Proof. intros H. exact (f_equal ts_owner H). Qed.

      Lemma ccR_owner r1 r2 : ccR r1 = ccR r2 -> rkM r1 = rkM r2.
      Proof. intros H. exact (f_equal ts_owner H). Qed.

      (** ** The invariant *)

      Record EvInv (Gx : list TSE) (P : CallPool G) (U : list (CallKey F)) : Prop := {
        ev_nodup : NoDup Gx;
        ev_owner : forall x, In x Gx -> In (ts_owner x) (map call_key P);
        ev_iused : forall x t h o, In x Gx -> ev x = Build_ThreadEvent t (@InvEv F h o) -> In (t, h) U;
        ev_rused : forall x t h o (rr : Sig.ar o), In x Gx -> ev x = Build_ThreadEvent t (@ResEv F h o rr) -> In (t, h) U;
        ev_iuniq : forall x1 x2 t h o1 o2, In x1 Gx -> In x2 Gx ->
            ev x1 = Build_ThreadEvent t (@InvEv F h o1) -> ev x2 = Build_ThreadEvent t (@InvEv F h o2) -> x1 = x2;
        ev_runiq : forall x1 x2 t h o1 (r1 : Sig.ar o1) o2 (r2 : Sig.ar o2), In x1 Gx -> In x2 Gx ->
            ev x1 = Build_ThreadEvent t (@ResEv F h o1 r1) -> ev x2 = Build_ThreadEvent t (@ResEv F h o2 r2) -> x1 = x2;
        ev_answer : forall x t h o, In x Gx -> ev x = Build_ThreadEvent t (@InvEv F h o) ->
            exists y (rr : Sig.ar o), In y Gx /\ ev y = Build_ThreadEvent t (@ResEv F h o rr) /\ ts_owner y = ts_owner x;
      }.

      Record StInv (Gh : list (TSE * St)) (CL : list (Rec * Stage)) (L : list (CallKey F * handle F))
          (Qcc : TaggedQueue F F) : Prop := {
        st_kind : forall x s, In (x, s) Gh -> (s = OnlyD -> isInvE (ev x)) /\ (s = OnlyC -> is_res (ev x));
        st_IC : forall i j x' s' x s, i < j -> nth_error Gh i = Some (x', s') -> nth_error Gh j = Some (x, s) ->
            sameT x' x -> must_precede (ts_event x') (ts_event x) -> inC s = false -> inC s' = false;
        st_IO : forall i j e x re rx, i < j -> nth_error Gh i = Some (e, OnlyD) -> nth_error Gh j = Some (x, OnlyD) ->
            sameT e x -> must_precede (ts_event e) (ts_event x) ->
            In re (map fst CL) -> In rx (map fst CL) -> ev e = invE re -> ev x = invE rx ->
            bef Qcc (ccI re) (ccI rx);
        st_inv_both : forall x t h o, In (x, Both) Gh -> ev x = Build_ThreadEvent t (@InvEv F h o) ->
            forall r st, In (r, st) CL -> rkM r <> (t, h);
        st_inv_d : forall x, In (x, OnlyD) Gh -> exists r, In (r, S0) CL /\ invE r = ev x;
        st_inv_n : forall x t h o, In (x, Nei) Gh -> ev x = Build_ThreadEvent t (@InvEv F h o) ->
            exists r st, In (r, st) CL /\ invE r = ev x /\ st <> S0 /\ In (rkC r, r_hM r) L;
        st_res_both : forall x t h o (rr : Sig.ar o), In (x, Both) Gh -> ev x = Build_ThreadEvent t (@ResEv F h o rr) ->
            forall r st, In (r, st) CL -> rkM r = (t, h) -> st = S0 \/ st = S1 \/ (st = S2 /\ resE r <> ev x);
        st_res_c : forall x, In (x, OnlyC) Gh -> exists r, In (r, S2) CL /\ resE r = ev x;
        st_res_n : forall x t h o (rr : Sig.ar o), In (x, Nei) Gh -> ev x = Build_ThreadEvent t (@ResEv F h o rr) ->
            exists r, In (r, SD) CL /\ rkM r = (t, h);
        st_rec : forall r st, In (r, st) CL -> exists x s, In (x, s) Gh /\ ev x = invE r;
      }.

      Context (VF : LTS F) (v0 : State VF) (M : RelaxedModuleImpl F G).

      Abbreviation CC := (@TaggedModuleConfig F F VF).

      Record CCInv (CL : list (Rec * Stage)) (L : list (CallKey F * handle F)) (q : CC) : Prop := {
        cc_pool : tm_calls q = map entry_of CL;
        cc_keys : NoDup (map (fun p => rkM (fst p)) CL);
        cc_queue : forall z, In z (tm_queue q) -> exists r st, In (r, st) CL /\
            ((z = ccI r /\ st = S0) \/ (z = ccR r /\ (st = S0 \/ st = S1)));
        cc_s0 : forall r, In (r, S0) CL -> bef (tm_queue q) (ccI r) (ccR r);
        cc_s1 : forall r, In (r, S1) CL -> In (ccR r) (tm_queue q);
        cc_nodup : NoDup (tm_queue q);
        cc_used : forall r st, In (r, st) CL -> In (rkC r) (tm_used_underlay q);
        cc_ckeys : forall r1 st1 r2 st2, In (r1, st1) CL -> In (r2, st2) CL -> rkC r1 = rkC r2 -> rkM r1 = rkM r2;
        cc_Lback : forall k h, In (k, h) L -> exists r st, In (r, st) CL /\ k = rkC r /\ h = r_hM r /\ st <> S0;
      }.


      Record Inv (Gh : list (TSE * St)) (CL : list (Rec * Stage)) (L : list (CallKey F * handle F))
          (u : list (ThreadEvent F)) (q : CC) (P : CallPool G) (QC QD : TaggedQueue F G) (U : list (CallKey F)) : Prop := {
        i_ev : EvInv (map fst Gh) P U;
        i_st : StInv Gh CL L (tm_queue q);
        i_cc : CCInv CL L q;
        i_QC : QC = proj inC Gh;
        i_QD : QD = proj inD Gh;
        i_path : vf_path VF v0 u (tm_lts_state q);
      }.

      Definition InL (L : list (CallKey F * handle F)) : CallKey F -> handle F -> Prop := fun k h => In (k, h) L.

      Definition Dcfg (P : CallPool G) (QD : TaggedQueue F G) (U : list (CallKey F)) : @TaggedModuleConfig F G (FreeLTS F) :=
        Build_TaggedModuleConfig (tt : State (FreeLTS F)) P QD U.

      Definition Hist (L : list (CallKey F * handle F)) (u : list (ThreadEvent F)) (sC : list (ThreadEvent G))
          (P : CallPool G) (QD : TaggedQueue F G) (U : list (CallKey F)) : Prop :=
        exists devs, module_execution_tagged (FreeLTS F) M (initial_tagged_module (FreeLTS F) tt) devs (Dcfg P QD U) /\
          overlay_events devs = sC /\ ccimg (InL L) u (ViewLHL.underlay_events devs).

      (** ** Small facts *)

      Lemma ccimg_mono (R1 R2 : CallKey F -> handle F -> Prop) u u' :
        (forall k h, R1 k h -> R2 k h) -> ccimg R1 u u' -> ccimg R2 u u'.
      Proof.
        intros Hr. induction 1 as [| e h u u' Hk Hc IH | e u u' Hres Hc IH].
        - constructor.
        - apply ccimg_keep; [apply Hr; exact Hk | exact IH].
        - apply ccimg_drop; [exact Hres | exact IH].
      Qed.

      Lemma underlay_snoc (devs : list (ModuleEvent F G)) e :
        ViewLHL.underlay_events (devs ++ [UnderlayEvent e]) = ViewLHL.underlay_events devs ++ [e].
      Proof. unfold ViewLHL.underlay_events. rewrite flat_map_app. reflexivity. Qed.

      Lemma underlay_snoc_over (devs : list (ModuleEvent F G)) e :
        ViewLHL.underlay_events (devs ++ [OverlayEvent e]) = ViewLHL.underlay_events devs.
      Proof. unfold ViewLHL.underlay_events. rewrite flat_map_app. cbn. apply app_nil_r. Qed.

      Lemma overlay_snoc_under (devs : list (ModuleEvent F G)) e :
        overlay_events (devs ++ [UnderlayEvent e]) = overlay_events devs.
      Proof. rewrite overlay_events_app. cbn. apply app_nil_r. Qed.

      Lemma hist_over L u sC P QD U P' QD' U' e :
        Hist L u sC P QD U -> module_step_tagged (FreeLTS F) M (OverlayEvent e) (Dcfg P QD U) (Dcfg P' QD' U') ->
        Hist L u (sC ++ [e]) P' QD' U'.
      Proof.
        intros (devs & Hex & Hov & Hc) Hs. exists (devs ++ [OverlayEvent e]). split; [exact (exec_snoc _ _ _ _ _ _ _ Hex Hs) |].
        split; [rewrite overlay_events_app, Hov; reflexivity |]. rewrite underlay_snoc_over. exact Hc.
      Qed.

      Lemma hist_keep (L L' : list (CallKey F * handle F)) u sC P QD QD' U x (e : ThreadEvent F) (h : handle F) :
        Hist L u sC P QD U -> select_frontier_tagged x QD QD' -> (forall k h', In (k, h') L -> In (k, h') L') ->
        In (te_key e, h) L' -> untag (ts_event x) = rehandle h e ->
        Hist L' (u ++ [e]) sC P QD' U.
      Proof.
        intros (devs & Hex & Hov & Hc) Hsel Hinc Hk Hx.
        assert (Hs : module_step_tagged (FreeLTS F) M (UnderlayEvent (untag (ts_event x))) (Dcfg P QD U) (Dcfg P QD' U)).
        { apply (tagged_underlay (FreeLTS F) M x tt tt P QD QD' U Hsel Logic.I). }
        exists (devs ++ [UnderlayEvent (untag (ts_event x))]). split; [exact (exec_snoc _ _ _ _ _ _ _ Hex Hs) |].
        split; [rewrite overlay_snoc_under; exact Hov |]. rewrite underlay_snoc, Hx.
        apply ccimg_snoc_keep; [| exact Hk]. exact (ccimg_mono _ _ _ _ Hinc Hc).
      Qed.

      Lemma hist_drop L u sC P QD U e : Hist L u sC P QD U -> is_res e -> Hist L (u ++ [e]) sC P QD U.
      Proof.
        intros (devs & Hex & Hov & Hc) Hr. exists devs. split; [exact Hex |]. split; [exact Hov |].
        apply ccimg_snoc_drop; assumption.
      Qed.

      Lemma rec_same (CL : list (Rec * Stage)) r1 st1 r2 st2 :
        NoDup (map (fun p => rkM (fst p)) CL) -> In (r1, st1) CL -> In (r2, st2) CL -> rkM r1 = rkM r2 -> r1 = r2 /\ st1 = st2.
      Proof.
        intros Hnd H1 H2 Hk. pose proof (nodup_map_in_eq (fun p => rkM (fst p)) CL _ _ Hnd H1 H2 Hk) as H.
        injection H; intros; subst; auto.
      Qed.

      Lemma in_fst {A B} (l : list (A * B)) a b : In (a, b) l -> In a (map fst l).
      Proof. intros H. exact (in_map fst _ _ H). Qed.

      Lemma in_fst_inv {A B} (l : list (A * B)) a : In a (map fst l) -> exists b, In (a, b) l.
      Proof. intros H. apply in_map_iff in H as ([a' b] & Ha & H). cbn in Ha. subst. exists b. exact H. Qed.

      Lemma mp_inv_inv (a b : TaggedEvent F) t1 h1 o1 t2 h2 o2 :
        must_precede a b -> untag a = Build_ThreadEvent t1 (@InvEv F h1 o1) -> untag b = Build_ThreadEvent t2 (@InvEv F h2 o2) ->
        ~ semi_independent F o1 o2.
      Proof. unfold must_precede. intros H Ha Hb. rewrite Ha, Hb in H. exact H. Qed.

      Lemma mp_to_res (a b : TaggedEvent F) t h o (x : Sig.ar o) :
        must_precede a b -> untag b = Build_ThreadEvent t (@ResEv F h o x) ->
        exists o', te_ev F (untag a) = @InvEv F h o'.
      Proof.
        unfold must_precede. intros H Hb. rewrite Hb in H. cbn in H.
        destruct (te_ev F (untag a)) as [h' o' | h' o' r']; [| destruct H]. subst h'. exists o'. reflexivity.
      Qed.

      Lemma ev_inv_shape (e : ThreadEvent F) h o : te_ev F e = @InvEv F h o -> e = Build_ThreadEvent (te_tid F e) (@InvEv F h o).
      Proof. destruct e as [t ev0]. cbn. intros ->. reflexivity. Qed.

      Lemma cross_same_thread (a b : TaggedEvent F) :
        (te_tid F (untag a) = te_tid F (untag b) -> ~ must_precede a b) -> tagged_can_cross a b.
      Proof.
        intros H. destruct (Pos.eq_dec (te_tid F (untag a)) (te_tid F (untag b))) as [Heq | Hne].
        - right. split; [exact Heq | exact (H Heq)].
        - left. exact Hne.
      Qed.

      (** ** Initial state *)

      Lemma inv_init : Inv [] [] [] [] (initial_tagged_module VF v0) [] [] [] [].
      Proof.
        constructor.
        - constructor; cbn; try (intros; contradiction); constructor.
        - constructor; cbn; intros; try contradiction;
            match goal with H : nth_error [] ?i = Some _ |- _ => destruct i; discriminate end.
        - constructor; cbn; try (intros; contradiction); try reflexivity; constructor.
        - reflexivity.
        - reflexivity.
        - constructor.
      Qed.

      Lemma hist_init : Hist [] [] [] [] [] [].
      Proof. exists []. split; [constructor |]. split; [reflexivity | constructor]. Qed.

    End Defs.
    Arguments cc_pool {F VF CL L q} _.
    Arguments cc_keys {F VF CL L q} _.
    Arguments cc_queue {F VF CL L q} _ _ _.
    Arguments cc_s0 {F VF CL L q} _ _ _.
    Arguments cc_s1 {F VF CL L q} _ _ _.
    Arguments cc_nodup {F VF CL L q} _.
    Arguments cc_used {F VF CL L q} _ _ _ _.
    Arguments cc_ckeys {F VF CL L q} _ _ _ _ _ _ _ _.
    Arguments cc_Lback {F VF CL L q} _ _ _ _.

    (** *** Overlay steps of [M] *)

    Section MSteps.
      Context {F G : RelaxedSig.t} (VF : LTS F) (v0 : State VF) (M : RelaxedModuleImpl F G).

      Abbreviation TSE := (TaggedScheduledEvent F G).

      Lemma trace_nodup (l : list (ThreadEvent F)) :
        NoDup (invocation_keys l) -> NoDup (response_keys l) -> NoDup l.
      Proof.
        rewrite invocation_keys_flat. unfold response_keys.
        induction l as [| e l IH]; intros Hi Hr; [constructor |].
        cbn in Hi, Hr. constructor.
        - intros Hin. destruct e as [t [h o | h o r]]; cbn in Hi, Hr.
          + inversion Hi as [| ? ? Hn _]; subst. apply Hn. apply in_flat_map.
            exists (Build_ThreadEvent t (InvEv h o)). split; [exact Hin | left; reflexivity].
          + inversion Hr as [| ? ? Hn _]; subst. apply Hn. apply in_flat_map.
            exists (Build_ThreadEvent t (ResEv h o r)). split; [exact Hin | left; reflexivity].
        - apply IH; [exact (NoDup_app_remove_l _ _ Hi) | exact (NoDup_app_remove_l _ _ Hr)].
      Qed.

      Lemma inv_same_key (l : list (ThreadEvent F)) e1 e2 t h o1 o2 :
        NoDup (invocation_keys l) -> In e1 l -> In e2 l ->
        e1 = Build_ThreadEvent t (@InvEv F h o1) -> e2 = Build_ThreadEvent t (@InvEv F h o2) -> e1 = e2.
      Proof.
        intros Hnd H1 H2 He1 He2. rewrite invocation_keys_flat in Hnd.
        apply In_nth_error in H1 as (j1 & H1). apply In_nth_error in H2 as (j2 & H2).
        assert (j1 = j2) as <-.
        { apply (nodup_flat_map_pos ikey l j1 j2 e1 e2 (t, h) Hnd H1 H2); subst; left; reflexivity. }
        rewrite H1 in H2. injection H2. auto.
      Qed.

      Lemma sched_in (k : CallKey G) (tr : list (TaggedEvent F)) x :
        In x (schedule_trace_tagged k tr) -> ts_owner x = k /\ In (ev x) (map untag tr).
      Proof.
        unfold schedule_trace_tagged. intros Hin. apply in_map_iff in Hin as (m & <- & Hm).
        split; [reflexivity |]. exact (in_map untag tr m Hm).
      Qed.

      Lemma sched_of_ev (k : CallKey G) (tr : list (TaggedEvent F)) e :
        In e (map untag tr) -> exists x, In x (schedule_trace_tagged k tr) /\ ev x = e /\ ts_owner x = k.
      Proof.
        intros Hin. apply in_map_iff in Hin as (m & <- & Hm).
        exists (Build_TaggedScheduledEvent k m). split; [apply in_map; exact Hm | split; reflexivity].
      Qed.

      Lemma map_ev_sched (k : CallKey G) (tr : list (TaggedEvent F)) :
        map ev (schedule_trace_tagged k tr) = map untag tr.
      Proof. unfold schedule_trace_tagged. rewrite map_map. reflexivity. Qed.

      Lemma nth_app_both (Gh : list (TSE * St)) (S : list TSE) j x s :
        nth_error (Gh ++ map (fun y => (y, Both)) S) j = Some (x, s) ->
        (j < length Gh /\ nth_error Gh j = Some (x, s)) \/ (length Gh <= j /\ s = Both /\ In x S).
      Proof.
        intros H. destruct (Nat.lt_ge_cases j (length Gh)) as [Hl | Hg].
        - left. rewrite nth_error_app1 in H by exact Hl. auto.
        - right. rewrite nth_error_app2 in H by exact Hg. rewrite nth_error_map in H.
          destruct (nth_error S (j - length Gh)) eqn:E; [| discriminate]. cbn in H. injection H as <- <-.
          split; [exact Hg | split; [reflexivity | exact (nth_error_In _ _ E)]].
      Qed.

      Lemma in_app_both (Gh : list (TSE * St)) (S : list TSE) x s :
        In (x, s) (Gh ++ map (fun y => (y, Both)) S) -> In (x, s) Gh \/ (s = Both /\ In x S).
      Proof.
        intros H. apply in_app_or in H as [H | H]; [left; exact H | right].
        apply in_map_iff in H as (y & Hy & Hin). injection Hy as -> ->. auto.
      Qed.

      Lemma trace_tid t p (tr : list (TaggedEvent F)) (r : Sig.ar p) e :
        program_produces_tagged t (M p t) tr r -> In e (map untag tr) -> te_tid F e = t.
      Proof.
        intros Hp Hin. pose proof (program_produces_tagged_trace_tid _ _ _ _ Hp) as Hf.
        apply in_map_iff in Hin as (m & <- & Hm). rewrite Forall_forall in Hf. exact (Hf m Hm).
      Qed.

      Lemma map_fst_both (S : list TSE) : map fst (map (fun y => (y, Both)) S) = S.
      Proof. rewrite map_map. apply map_id. Qed.

      (** ** [M]'s overlay invocation *)

      Lemma m_invoke_step Gh CL L u (q : @TaggedModuleConfig F F VF) P QC QD U sC t h op trace ret :
        Inv VF v0 Gh CL L u q P QC QD U -> Hist M L u sC P QD U ->
        call_fresh (t, h) P -> program_produces_tagged t (M op t) trace ret -> trace_fresh U (map untag trace) ->
        Inv VF v0 (Gh ++ map (fun y => (y, Both)) (schedule_trace_tagged (t, h) trace)) CL L u q
          (Build_CallEntry t h (ActiveCall op ret) :: P)
          (QC ++ schedule_trace_tagged (t, h) trace) (QD ++ schedule_trace_tagged (t, h) trace)
          (U ++ invocation_keys (map untag trace)) /\
        Hist M L u (sC ++ [Build_ThreadEvent t (@InvEv G h op)]) (Build_CallEntry t h (ActiveCall op ret) :: P)
          (QD ++ schedule_trace_tagged (t, h) trace) (U ++ invocation_keys (map untag trace)).
      Proof.
        intros [Hev Hst Hcc HQC HQD Hpath] Hh Hcf Hprod Hfr.
        pose proof Hfr as [Hfnd Hfu].
        set (S := schedule_trace_tagged (t, h) trace).
        set (K := invocation_keys (map untag trace)).
        pose proof (produced_rkeys_nodup t _ _ _ Hprod) as Hrnd.
        assert (HndE : NoDup (map ev S)) by (unfold S; rewrite map_ev_sched; apply trace_nodup; assumption).
        assert (HndS : NoDup S) by exact (NoDup_map_inv ev _ HndE).
        assert (HiK : forall x t' h' o, In x S -> ev x = Build_ThreadEvent t' (@InvEv F h' o) -> In (t', h') K).
        { intros x t' h' o Hx He. destruct (sched_in _ _ _ Hx) as (_ & Hin). rewrite He in Hin. exact (in_ikeys _ _ _ _ Hin). }
        assert (HrK : forall x t' h' o (rr : Sig.ar o), In x S -> ev x = Build_ThreadEvent t' (@ResEv F h' o rr) -> In (t', h') K).
        { intros x t' h' o rr Hx He. destruct (sched_in _ _ _ Hx) as (_ & Hin). rewrite He in Hin.
          pose proof (trace_tid _ _ _ _ _ Hprod Hin) as Ht. cbn in Ht. subst t'.
          apply In_nth_error in Hin as (j & Hj).
          destruct (produced_res_invoked t _ _ _ j h' o rr Hprod Hj) as (i & _ & Hi).
          exact (in_ikeys _ _ _ _ (nth_error_In _ _ Hi)). }
        assert (HUK : forall k, In k U -> In k K -> False) by (intros k H1 H2; exact (Hfu k H2 H1)).
        assert (HrecU : forall r st, In (r, st) CL -> In (rkM r) U).
        { intros r st Hr. destruct (st_rec _ _ _ _ Hst r st Hr) as (x0 & s0 & Hx0 & He0).
          exact (ev_iused _ _ _ Hev x0 _ _ _ (in_fst _ _ _ Hx0) He0). }
        split.
        - constructor.
          + rewrite map_app, map_fst_both. constructor.
            * apply NoDup_app; [exact (ev_nodup _ _ _ Hev) | exact HndS |].
              intros x H1 H2. destruct (sched_in _ _ _ H2) as (Ho & _). apply Hcf. rewrite <- Ho.
              exact (ev_owner _ _ _ Hev x H1).
            * intros x Hx. apply in_app_or in Hx as [Hx | Hx].
              -- right. exact (ev_owner _ _ _ Hev x Hx).
              -- left. destruct (sched_in _ _ _ Hx) as (Ho & _). rewrite Ho. reflexivity.
            * intros x t' h' o Hx He. apply in_or_app. apply in_app_or in Hx as [Hx | Hx].
              -- left. exact (ev_iused _ _ _ Hev x _ _ _ Hx He).
              -- right. exact (HiK x _ _ _ Hx He).
            * intros x t' h' o rr Hx He. apply in_or_app. apply in_app_or in Hx as [Hx | Hx].
              -- left. exact (ev_rused _ _ _ Hev x _ _ _ _ Hx He).
              -- right. exact (HrK x _ _ _ _ Hx He).
            * intros x1 x2 t' h' o1 o2 H1 H2 He1 He2.
              apply in_app_or in H1 as [H1 | H1]; apply in_app_or in H2 as [H2 | H2].
              -- exact (ev_iuniq _ _ _ Hev x1 x2 _ _ _ _ H1 H2 He1 He2).
              -- exfalso. exact (HUK _ (ev_iused _ _ _ Hev x1 _ _ _ H1 He1) (HiK x2 _ _ _ H2 He2)).
              -- exfalso. exact (HUK _ (ev_iused _ _ _ Hev x2 _ _ _ H2 He2) (HiK x1 _ _ _ H1 He1)).
              -- apply (nodup_map_in_eq ev S _ _ HndE H1 H2).
                 destruct (sched_in _ _ _ H1) as (_ & Hi1). destruct (sched_in _ _ _ H2) as (_ & Hi2).
                 exact (inv_same_key _ _ _ _ _ _ _ Hfnd Hi1 Hi2 He1 He2).
            * intros x1 x2 t' h' o1 r1 o2 r2 H1 H2 He1 He2.
              apply in_app_or in H1 as [H1 | H1]; apply in_app_or in H2 as [H2 | H2].
              -- exact (ev_runiq _ _ _ Hev x1 x2 _ _ _ _ _ _ H1 H2 He1 He2).
              -- exfalso. exact (HUK _ (ev_rused _ _ _ Hev x1 _ _ _ _ H1 He1) (HrK x2 _ _ _ _ H2 He2)).
              -- exfalso. exact (HUK _ (ev_rused _ _ _ Hev x2 _ _ _ _ H2 He2) (HrK x1 _ _ _ _ H1 He1)).
              -- apply (nodup_map_in_eq ev S _ _ HndE H1 H2).
                 destruct (sched_in _ _ _ H1) as (_ & Hi1). destruct (sched_in _ _ _ H2) as (_ & Hi2).
                 apply (res_unique _ _ _ Hrnd Hi1 Hi2); [rewrite He1; exact Logic.I | rewrite He2; exact Logic.I |].
                 rewrite He1, He2. reflexivity.
            * intros x t' h' o Hx He. apply in_app_or in Hx as [Hx | Hx].
              -- destruct (ev_answer _ _ _ Hev x _ _ _ Hx He) as (y & rr & Hy & Hey & Hoy).
                 exists y, rr. split; [apply in_or_app; left; exact Hy | auto].
              -- destruct (sched_in _ _ _ Hx) as (Hox & Hin). rewrite He in Hin.
                 pose proof (trace_tid _ _ _ _ _ Hprod Hin) as Ht. cbn in Ht. subst t'.
                 apply In_nth_error in Hin as (j & Hj).
                 destruct (produced_inv_answered t _ _ _ j h' o Hprod Hj) as (j' & rr & _ & Hj').
                 destruct (sched_of_ev (t, h) trace _ (nth_error_In _ _ Hj')) as (y & Hy & Hey & Hoy).
                 exists y, rr. split; [apply in_or_app; right; exact Hy |]. split; [exact Hey |]. rewrite Hoy, Hox. reflexivity.
          + constructor.
            * intros x s Hx. destruct (in_app_both _ _ _ _ Hx) as [Hx' | (-> & _)];
                [exact (st_kind _ _ _ _ Hst x s Hx') | split; discriminate].
            * intros i j x' s' x s Hij Hi Hj Hsame Hmp Hs.
              destruct (nth_app_both _ _ _ _ _ Hj) as [(Hl & Hj') | (_ & -> & _)]; [| discriminate Hs].
              rewrite nth_error_app1 in Hi by lia. exact (st_IC _ _ _ _ Hst i j x' s' x s Hij Hi Hj' Hsame Hmp Hs).
            * intros i j e x re rx Hij Hi Hj Hsame Hmp Hre Hrx Hee Hex.
              destruct (nth_app_both _ _ _ _ _ Hj) as [(Hl & Hj') | (_ & Hb & _)]; [| discriminate Hb].
              rewrite nth_error_app1 in Hi by lia. exact (st_IO _ _ _ _ Hst i j e x re rx Hij Hi Hj' Hsame Hmp Hre Hrx Hee Hex).
            * intros x t' h' o Hx He r st Hr Hk. destruct (in_app_both _ _ _ _ Hx) as [Hx' | (_ & HxS)].
              -- exact (st_inv_both _ _ _ _ Hst x _ _ _ Hx' He r st Hr Hk).
              -- apply (HUK (t', h')); [rewrite <- Hk; exact (HrecU r st Hr) | exact (HiK x _ _ _ HxS He)].
            * intros x Hx. destruct (in_app_both _ _ _ _ Hx) as [Hx' | (Hb & _)]; [| discriminate Hb].
              exact (st_inv_d _ _ _ _ Hst x Hx').
            * intros x t' h' o Hx He. destruct (in_app_both _ _ _ _ Hx) as [Hx' | (Hb & _)]; [| discriminate Hb].
              exact (st_inv_n _ _ _ _ Hst x _ _ _ Hx' He).
            * intros x t' h' o rr Hx He r st Hr Hk. destruct (in_app_both _ _ _ _ Hx) as [Hx' | (_ & HxS)].
              -- exact (st_res_both _ _ _ _ Hst x _ _ _ _ Hx' He r st Hr Hk).
              -- exfalso. apply (HUK (t', h')); [rewrite <- Hk; exact (HrecU r st Hr) | exact (HrK x _ _ _ _ HxS He)].
            * intros x Hx. destruct (in_app_both _ _ _ _ Hx) as [Hx' | (Hb & _)]; [| discriminate Hb].
              exact (st_res_c _ _ _ _ Hst x Hx').
            * intros x t' h' o rr Hx He. destruct (in_app_both _ _ _ _ Hx) as [Hx' | (Hb & _)]; [| discriminate Hb].
              exact (st_res_n _ _ _ _ Hst x _ _ _ _ Hx' He).
            * intros r st Hr. destruct (st_rec _ _ _ _ Hst r st Hr) as (x & s & Hx & He).
              exists x, s. split; [apply in_or_app; left; exact Hx | exact He].
          + exact Hcc.
          + rewrite HQC, proj_app, proj_all; reflexivity.
          + rewrite HQD, proj_app, proj_all; reflexivity.
          + exact Hpath.
        - apply (hist_over M L u sC P QD U _ _ _ _ Hh). unfold Dcfg.
          exact (tagged_invoke (FreeLTS F) M t h op tt P QD U trace ret Hcf Hprod Hfr).
      Qed.

      (** ** [M]'s overlay return *)

      Lemma m_return_step Gh CL L u (q : @TaggedModuleConfig F F VF) P P' QC QD U sC t h op (ret : Sig.ar op) :
        Inv VF v0 Gh CL L u q P QC QD U -> Hist M L u sC P QD U ->
        finish_call t h op ret P P' -> owner_done_tagged (t, h) QC ->
        Inv VF v0 Gh CL L u q P' QC QD U /\ Hist M L u (sC ++ [Build_ThreadEvent t (@ResEv G h op ret)]) P' QD U.
      Proof.
        intros [Hev Hst Hcc HQC HQD Hpath] Hh Hfin Hdone.
        split.
        - constructor; try assumption.
          destruct Hev as [E1 E2 E3 E4 E5 E6 E7]. constructor; try assumption.
          intros x Hx. rewrite <- (finish_call_keys _ _ _ _ _ _ Hfin). exact (E2 x Hx).
        - apply (hist_over M L u sC P QD U _ _ _ _ Hh). unfold Dcfg.
          apply (tagged_return (FreeLTS F) M t h op ret tt P P' QD U Hfin).
          intros Hin. apply in_map_iff in Hin as (x & Hox & Hx). rewrite HQD in Hx.
          destruct (proj_in _ _ _ Hx) as (i & s & _ & Hi & Hs). pose proof (nth_error_In _ _ Hi) as HxG.
          assert (HnotC : forall y sy, In (y, sy) Gh -> ts_owner y = (t, h) -> inC sy = false).
          { intros y sy Hy Hoy. destruct (inC sy) eqn:E; [| reflexivity]. exfalso. apply Hdone.
            rewrite HQC, <- Hoy. apply in_map. unfold proj. apply in_map_iff. exists (y, sy). split; [reflexivity |].
            apply filter_In. split; [exact Hy | exact E]. }
          destruct s; try discriminate Hs.
          + discriminate (HnotC x Both HxG Hox).
          + destruct (st_kind _ _ _ _ Hst x OnlyD HxG) as (Hk & _). specialize (Hk eq_refl).
            unfold isInvE in Hk. destruct (ev x) as [tx [hx ox | hx ox rx]] eqn:Ex; [| destruct Hk]. cbn in Hk.
            destruct (ev_answer _ _ _ Hev x tx hx ox (in_fst _ _ _ HxG) Ex) as (y & rr & Hy & Hey & Hoy).
            destruct (in_fst_inv _ _ Hy) as (sy & HyG).
            destruct (st_inv_d _ _ _ _ Hst x HxG) as (r & Hr & Her).
            assert (Hkr : rkM r = (tx, hx)) by (rewrite Ex in Her; exact (invE_key' r _ _ _ Her)).
            destruct sy.
            * rewrite Hox in Hoy. discriminate (HnotC y Both HyG Hoy).
            * destruct (st_kind _ _ _ _ Hst y OnlyD HyG) as (Hk' & _). specialize (Hk' eq_refl).
              unfold isInvE in Hk'. rewrite Hey in Hk'. destruct Hk'.
            * destruct (st_res_c _ _ _ _ Hst y HyG) as (r' & Hr' & Her').
              pose proof (resE_key r' _ _ _ _ _ Her' Hey) as Hk'.
              destruct (rec_same _ _ _ _ _ (cc_keys Hcc) Hr Hr' (eq_trans Hkr (eq_sym Hk'))) as (_ & Habs). discriminate Habs.
            * destruct (st_res_n _ _ _ _ Hst y _ _ _ _ HyG Hey) as (r' & Hr' & Hk').
              destruct (rec_same _ _ _ _ _ (cc_keys Hcc) Hr Hr' (eq_trans Hkr (eq_sym Hk'))) as (_ & Habs). discriminate Habs.
      Qed.

    End MSteps.

    (** *** Overlay steps of the copy-cat ([M]'s underlay steps in the composite) *)

    Section CCSteps.
      Context {F G : RelaxedSig.t} (VF : LTS F) (v0 : State VF).

      Abbreviation TSE := (TaggedScheduledEvent F G).

      Lemma inv_key_unique (Gh : list (TSE * St)) P U x sx e se t h o o' :
        EvInv (map fst Gh) P U -> In (x, sx) Gh -> In (e, se) Gh ->
        ev x = Build_ThreadEvent t (@InvEv F h o) -> ev e = Build_ThreadEvent t (@InvEv F h o') -> e = x /\ se = sx.
      Proof.
        intros Hev Hx He Hex Hee.
        assert (e = x) as -> by exact (ev_iuniq _ _ _ Hev e x _ _ _ _ (in_fst _ _ _ He) (in_fst _ _ _ Hx) Hee Hex).
        split; [reflexivity | exact (nodup_status _ _ _ _ (ev_nodup _ _ _ Hev) He Hx)].
      Qed.

      Lemma invE_shape r : invE r = Build_ThreadEvent (r_t r) (@InvEv F (r_hM r) (r_op r)).
      Proof. reflexivity. Qed.

      Lemma in_upd_old {A} (G1 G2 : list A) p p' y : In y (G1 ++ p :: G2) -> y = p \/ In y (G1 ++ p' :: G2).
      Proof. intros H. exact (in_upd G1 G2 p' p y H). Qed.

      (** ** The copy-cat's overlay invocation: [M] emits an invocation to [cc] *)

      Lemma cc_invoke_step Gh CL L u σ Pcc Qcc Ucc (P : CallPool G) QC QD U cand pre post t h op trace ret :
        Inv VF v0 Gh CL L u (Build_TaggedModuleConfig σ Pcc Qcc Ucc) P QC QD U ->
        QC = pre ++ cand :: post ->
        Forall (fun e => tagged_can_cross (ts_event e) (ts_event cand)) pre ->
        untag (ts_event cand) = Build_ThreadEvent t (@InvEv F h op) ->
        call_fresh (t, h) Pcc -> program_produces_tagged t (@idF F op t) trace ret -> trace_fresh Ucc (map untag trace) ->
        exists Gh' CL', Inv VF v0 Gh' CL' L u
          (Build_TaggedModuleConfig σ (Build_CallEntry t h (ActiveCall op ret) :: Pcc)
             (Qcc ++ schedule_trace_tagged (t, h) trace) (Ucc ++ invocation_keys (map untag trace)))
          P (pre ++ post) QD U.
      Proof.
        intros [Hev Hst Hcc HQC HQD Hpath] HQ Hcr Hcand Hcf Hprod [Hfnd Hfu].
        destruct (cc_trace t op trace ret Hprod) as (hc & ->).
        set (r := mkRec t h hc op ret).
        change (schedule_trace_tagged (t, h) [cc_inv_ev t hc op; cc_res_ev t hc op ret]) with [ccI r; ccR r].
        change (invocation_keys (map untag [@cc_inv_ev F t hc op; cc_res_ev t hc op ret])) with [rkC r] in Hfu |- *.
        change (Build_CallEntry t h (ActiveCall op ret)) with (entry_of (r, S0)).
        assert (Hhc : ~ In (rkC r) Ucc) by (apply Hfu; left; reflexivity).
        rewrite HQC in HQ. destruct (proj_split _ _ _ _ _ HQ) as (G1 & s & G2 & HG & Hs & Hpre & Hpost).
        assert (Hcev : ev cand = invE r) by exact Hcand.
        assert (HcG : In (cand, s) Gh) by (rewrite HG; apply in_elt).
        assert (Hsb : s = Both).
        { destruct s; try discriminate Hs; [reflexivity |].
          destruct (st_kind _ _ _ _ Hst cand OnlyC HcG) as (_ & Hk). specialize (Hk eq_refl).
          unfold is_res in Hk. rewrite Hcev in Hk. destruct Hk. }
        subst s. clear Hs.
        assert (HnoRec : forall r' st, In (r', st) CL -> rkM r' <> (t, h))
          by exact (st_inv_both _ _ _ _ Hst cand t h op HcG Hcand).
        assert (Hmf : map fst (G1 ++ (cand, OnlyD) :: G2) = map fst Gh) by (rewrite HG; apply map_fst_upd).
        assert (HcG' : In (cand, OnlyD) (G1 ++ (cand, OnlyD) :: G2)) by apply in_elt.
        assert (HndG' : NoDup (map fst (G1 ++ (cand, OnlyD) :: G2))) by (rewrite Hmf; exact (ev_nodup _ _ _ Hev)).
        assert (Hev' : EvInv (map fst (G1 ++ (cand, OnlyD) :: G2)) P U) by (rewrite Hmf; exact Hev).
        (* an inv element with the key of [cand] is [cand] *)
        assert (Hcandk : forall e se o', In (e, se) Gh -> ev e = Build_ThreadEvent t (@InvEv F h o') -> e = cand /\ se = Both).
        { intros e se o' He Hee. exact (inv_key_unique Gh P U cand Both e se t h op o' Hev HcG He Hcand Hee). }
        assert (Hcandk' : forall e se o', In (e, se) (G1 ++ (cand, OnlyD) :: G2) -> ev e = Build_ThreadEvent t (@InvEv F h o') -> e = cand /\ se = OnlyD).
        { intros e se o' He Hee. exact (inv_key_unique (G1 ++ (cand, OnlyD) :: G2) P U cand OnlyD e se t h op o' Hev' HcG' He Hcand Hee). }
        assert (Hcross : forall i e se, i < length G1 -> nth_error Gh i = Some (e, se) -> inC se = true ->
                   tagged_can_cross (ts_event e) (ts_event cand)).
        { intros i e se Hi Hn Hc. rewrite HG, nth_error_app1 in Hn by exact Hi.
          rewrite Forall_forall in Hcr. apply Hcr. rewrite <- Hpre. unfold proj. apply in_map_iff.
          exists (e, se). split; [reflexivity |]. apply filter_In. split; [exact (nth_error_In _ _ Hn) | exact Hc]. }
        (* a record of the new list is [r] or old *)
        assert (HrecE : forall re e se, In (e, se) Gh -> In re (map fst ((r, S0) :: CL)) -> ev e = invE re ->
                   re = r /\ e = cand \/ (In re (map fst CL) /\ e <> cand)).
        { intros re e se He Hre Hee. destruct Hre as [<- | Hre].
          - left. split; [reflexivity |]. exact (proj1 (Hcandk e se op He Hee)).
          - right. split; [exact Hre |]. intros ->. destruct (in_fst_inv _ _ Hre) as (st & Hre').
            apply (HnoRec re st Hre'). rewrite Hcev in Hee. exact (invE_key' re _ _ _ (eq_sym Hee)). }
        exists (G1 ++ (cand, OnlyD) :: G2), ((r, S0) :: CL). constructor.
        - exact Hev'.
        - constructor.
          + intros x s' Hx. destruct (in_upd_old G1 G2 (cand, OnlyD) (cand, Both) _ Hx) as [Heq | Hx'].
            * injection Heq as -> ->. split; [intros _; rewrite Hcev; exact Logic.I | discriminate].
            * rewrite <- HG in Hx'. exact (st_kind _ _ _ _ Hst x s' Hx').
          + intros i j x' s' x s Hij Hi Hj Hsame Hmp Hs.
            destruct (nth_upd_cases G1 G2 (cand, Both) (cand, OnlyD) j _ Hj) as [(Hjk & Hjx) | (Hjk & Hj')].
            * injection Hjx as -> ->. subst j.
              rewrite (nth_upd_ne G1 G2 (cand, Both) (cand, OnlyD) i ltac:(lia)), <- HG in Hi.
              destruct (inC s') eqn:E; [| reflexivity]. exfalso.
              destruct (Hcross i x' s' Hij Hi E) as [Hne | (_ & Hnmp)]; [exact (Hne Hsame) | exact (Hnmp Hmp)].
            * destruct (nth_upd_cases G1 G2 (cand, Both) (cand, OnlyD) i _ Hi) as [(Hik & Hix) | (Hik & Hi')].
              -- injection Hix as -> ->. reflexivity.
              -- rewrite <- HG in Hi', Hj'. exact (st_IC _ _ _ _ Hst i j x' s' x s Hij Hi' Hj' Hsame Hmp Hs).
          + intros i j e x re rx Hij Hi Hj Hsame Hmp Hre Hrx Hee Hex. cbn [tm_queue].
            destruct (nth_upd_cases G1 G2 (cand, Both) (cand, OnlyD) j _ Hj) as [(Hjk & Hjx) | (Hjk & Hj')];
            destruct (nth_upd_cases G1 G2 (cand, Both) (cand, OnlyD) i _ Hi) as [(Hik & Hix) | (Hik & Hi')].
            * lia.
            * injection Hjx as ->. subst j. rewrite <- HG in Hi'.
              pose proof (nth_error_In _ _ Hi') as HeG.
              destruct (HrecE rx cand Both HcG Hrx Hex) as [(-> & _) | (_ & Habs)]; [| contradiction].
              destruct (HrecE re e OnlyD HeG Hre Hee) as [(_ & ->) | (Hre' & _)].
              { exfalso. pose proof (nodup_status_pos _ _ _ _ _ _ (ev_nodup _ _ _ Hev) Hi' (eq_ind_r (fun l => nth_error l (length G1) = Some (cand, Both)) (nth_upd_eq G1 G2 (cand, Both)) HG)). lia. }
              destruct (st_inv_d _ _ _ _ Hst e HeG) as (re' & Hre'' & Hee').
              assert (re' = re) as ->.
              { destruct (in_fst_inv _ _ Hre') as (st & Hst').
                apply (rec_same _ _ _ _ _ (cc_keys Hcc) Hre'' Hst'). apply invE_key. rewrite Hee', Hee. reflexivity. }
              apply bef_snoc. exact (bef_in_l _ _ _ (cc_s0 Hcc re Hre'')).
            * injection Hix as ->. subst i. rewrite <- HG in Hj'. exfalso.
              assert (Hk : nth_error Gh (length G1) = Some (cand, Both)) by (rewrite HG; apply nth_upd_eq).
              discriminate (st_IC _ _ _ _ Hst (length G1) j cand Both x OnlyD Hij Hk Hj' Hsame Hmp eq_refl).
            * rewrite <- HG in Hi', Hj'. apply bef_app_r.
              pose proof (nth_error_In _ _ Hi') as HeG. pose proof (nth_error_In _ _ Hj') as HxG.
              destruct (HrecE re e OnlyD HeG Hre Hee) as [(_ & ->) | (Hre' & _)].
              { exfalso. assert (Hk : nth_error Gh (length G1) = Some (cand, Both)) by (rewrite HG; apply nth_upd_eq).
                pose proof (nodup_status _ _ _ _ (ev_nodup _ _ _ Hev) HeG HcG). discriminate. }
              destruct (HrecE rx x OnlyD HxG Hrx Hex) as [(_ & ->) | (Hrx' & _)].
              { exfalso. pose proof (nodup_status _ _ _ _ (ev_nodup _ _ _ Hev) HxG HcG). discriminate. }
              exact (st_IO _ _ _ _ Hst i j e x re rx Hij Hi' Hj' Hsame Hmp Hre' Hrx' Hee Hex).
          + intros x t' h' o Hx He r' st Hr'.
            destruct (in_upd_old G1 G2 (cand, OnlyD) (cand, Both) _ Hx) as [Heq | Hx']; [discriminate Heq |].
            rewrite <- HG in Hx'. destruct Hr' as [Heq | Hr'].
            * injection Heq as <- <-. intros Hk. cbn in Hk. injection Hk as <- <-.
              destruct (Hcandk x Both o Hx' He) as (-> & _).
              pose proof (nodup_status _ _ _ _ HndG' Hx HcG'). discriminate.
            * exact (st_inv_both _ _ _ _ Hst x t' h' o Hx' He r' st Hr').
          + intros x Hx. destruct (in_upd_old G1 G2 (cand, OnlyD) (cand, Both) _ Hx) as [Heq | Hx'].
            * injection Heq as ->. exists r. split; [left; reflexivity | symmetry; exact Hcev].
            * rewrite <- HG in Hx'. destruct (st_inv_d _ _ _ _ Hst x Hx') as (r' & Hr' & He').
              exists r'. split; [right; exact Hr' | exact He'].
          + intros x t' h' o Hx He. destruct (in_upd_old G1 G2 (cand, OnlyD) (cand, Both) _ Hx) as [Heq | Hx']; [discriminate Heq |].
            rewrite <- HG in Hx'. destruct (st_inv_n _ _ _ _ Hst x _ _ _ Hx' He) as (r' & st & Hr' & H1 & H2 & H3).
            exists r', st. split; [right; exact Hr' | auto].
          + intros x t' h' o rr Hx He r' st Hr' Hk. destruct (in_upd_old G1 G2 (cand, OnlyD) (cand, Both) _ Hx) as [Heq | Hx']; [discriminate Heq |].
            rewrite <- HG in Hx'. destruct Hr' as [Heq | Hr'].
            * injection Heq as <- <-. left. reflexivity.
            * exact (st_res_both _ _ _ _ Hst x _ _ _ _ Hx' He r' st Hr' Hk).
          + intros x Hx. destruct (in_upd_old G1 G2 (cand, OnlyD) (cand, Both) _ Hx) as [Heq | Hx']; [discriminate Heq |].
            rewrite <- HG in Hx'. destruct (st_res_c _ _ _ _ Hst x Hx') as (r' & Hr' & He').
            exists r'. split; [right; exact Hr' | exact He'].
          + intros x t' h' o rr Hx He. destruct (in_upd_old G1 G2 (cand, OnlyD) (cand, Both) _ Hx) as [Heq | Hx']; [discriminate Heq |].
            rewrite <- HG in Hx'. destruct (st_res_n _ _ _ _ Hst x _ _ _ _ Hx' He) as (r' & Hr' & He').
            exists r'. split; [right; exact Hr' | exact He'].
          + intros r' st Hr'. destruct Hr' as [Heq | Hr'].
            * injection Heq as <- <-. exists cand, OnlyD. split; [exact HcG' | exact Hcev].
            * destruct (st_rec _ _ _ _ Hst r' st Hr') as (x & s & Hx & He).
              rewrite HG in Hx. destruct (in_upd_old G1 G2 (cand, Both) (cand, OnlyD) _ Hx) as [Heq | Hx'].
              -- injection Heq as -> ->. exists cand, OnlyD. split; [exact HcG' | exact He].
              -- exists x, s. split; [exact Hx' | exact He].
        - cbn [tm_calls tm_queue tm_used_underlay]. constructor; cbn [tm_calls tm_queue tm_used_underlay].
          + rewrite (cc_pool Hcc : Pcc = map entry_of CL). reflexivity.
          + cbn [map fst]. constructor; [| exact (cc_keys Hcc)].
            intros Hin. apply in_map_iff in Hin as ([r' st] & Hk & Hr'). exact (HnoRec r' st Hr' Hk).
          + intros z Hz. apply in_app_or in Hz as [Hz | Hz].
            * destruct (cc_queue Hcc z Hz) as (r' & st & Hr' & Hc). exists r', st. split; [right; exact Hr' | exact Hc].
            * exists r, S0. split; [left; reflexivity |]. destruct Hz as [<- | [<- | []]]; [left | right]; auto.
          + intros r' [Heq | Hr'].
            * injection Heq as <-. exists (length Qcc), (S (length Qcc)). split; [lia |].
              split; [rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity |].
              rewrite nth_error_app2 by lia. replace (S (length Qcc) - length Qcc) with 1 by lia. reflexivity.
            * apply bef_app_r. exact (cc_s0 Hcc r' Hr').
          + intros r' [Heq | Hr']; [discriminate Heq |]. apply in_or_app. left. exact (cc_s1 Hcc r' Hr').
          + apply NoDup_app; [exact (cc_nodup Hcc) | |].
            * constructor; [| constructor; [intros [] | constructor]]. intros [H | []]. exact (ccI_ne_ccR r r (eq_sym H)).
            * intros z Hz Hz2. destruct (cc_queue Hcc z Hz) as (r' & st & Hr' & Hc).
              apply (HnoRec r' st Hr'). change (t, h) with (rkM r).
              destruct Hz2 as [<- | [<- | []]]; destruct Hc as [(Hc & _) | (Hc & _)].
              -- exact (ccI_owner _ _ (eq_sym Hc)).
              -- exfalso. exact (ccI_ne_ccR _ _ Hc).
              -- exfalso. exact (ccI_ne_ccR _ _ (eq_sym Hc)).
              -- exact (ccR_owner _ _ (eq_sym Hc)).
          + intros r' st [Heq | Hr']; apply in_or_app.
            * injection Heq as <- _. right. left. reflexivity.
            * left. exact (cc_used Hcc r' st Hr').
          + intros r1 st1 r2 st2 [H1 | H1] [H2 | H2] Hk.
            * injection H1 as <- _. injection H2 as <- _. reflexivity.
            * injection H1 as <- _. exfalso. apply Hhc. rewrite Hk. exact (cc_used Hcc r2 st2 H2).
            * injection H2 as <- _. exfalso. apply Hhc. rewrite <- Hk. exact (cc_used Hcc r1 st1 H1).
            * exact (cc_ckeys Hcc r1 st1 r2 st2 H1 H2 Hk).
          + intros k h0 Hk. destruct (cc_Lback Hcc k h0 Hk) as (r' & st & Hr' & H1).
            exists r', st. split; [right; exact Hr' | exact H1].
        - rewrite proj_mid_out by reflexivity. rewrite Hpre, Hpost. reflexivity.
        - rewrite HQD, HG. apply proj_upd_same. reflexivity.
        - exact Hpath.
      Qed.


      (** ** The copy-cat's overlay return: [cc] returns to [M] *)

      Definition cellres (en : CallEntry F) : option (ThreadEvent F) :=
        match ce_cell F en with
        | ActiveCall o x => Some (Build_ThreadEvent (ce_tid F en) (@ResEv F (ce_handle F en) o x))
        | DeadCall => None
        end.

      Lemma some_eq {A} (a b : A) : Some a = Some b -> a = b.
      Proof. intros H. injection H. auto. Qed.

      Lemma finish_map (t : tid) (h : handle F) (op : Sig.op (RelaxedSig.effect F)) (ret : Sig.ar op) (CL : list (@Rec F * Stage)) P' :
        finish_call t h op ret (map entry_of CL) P' ->
        exists C1 r st C2, CL = C1 ++ (r, st) :: C2 /\ entry_of (r, st) = Build_CallEntry t h (ActiveCall op ret) /\
          P' = map entry_of (C1 ++ (r, SD) :: C2).
      Proof.
        remember (map entry_of CL) as P0 eqn:HP0. intros Hf. revert CL HP0.
        induction Hf as [tail | t' h' cell pool pool' Hneq Hf IH]; intros CL HP0.
        - destruct CL as [| [r st] CL]; [discriminate HP0 |].
          pose proof (f_equal (@hd_error _) HP0) as Hhd. pose proof (f_equal (@tl _) HP0) as Htl. cbn [hd_error tl map] in Hhd, Htl.
          apply some_eq in Hhd. exists [], r, st, CL. split; [reflexivity |]. split; [symmetry; exact Hhd |].
          cbn. rewrite <- Htl. f_equal. unfold entry_of. cbn.
          pose proof (f_equal (fun en => ce_tid F en) Hhd) as E1. pose proof (f_equal (fun en => ce_handle F en) Hhd) as E2.
          cbn in E1, E2. rewrite E1, E2. reflexivity.
        - destruct CL as [| p CL]; [discriminate HP0 |].
          pose proof (f_equal (@hd_error _) HP0) as Hhd. pose proof (f_equal (@tl _) HP0) as Htl. cbn [hd_error tl map] in Hhd, Htl.
          apply some_eq in Hhd. destruct (IH CL Htl) as (C1 & r & st & C2 & -> & He & ->).
          exists (p :: C1), r, st, C2. split; [reflexivity |]. split; [exact He |]. cbn. rewrite Hhd. reflexivity.
      Qed.

      Lemma entry_active (r : @Rec F) st (t : tid) (h : handle F) (op : Sig.op (RelaxedSig.effect F)) (ret : Sig.ar op) :
        entry_of (r, st) = Build_CallEntry t h (ActiveCall op ret) ->
        st <> SD /\ rkM r = (t, h) /\ resE r = Build_ThreadEvent t (@ResEv F h op ret).
      Proof.
        intros He. pose proof (f_equal cellres He) as Hc. pose proof (f_equal call_key He) as Hk.
        cbn in Hk. destruct st; cbn in Hc; try discriminate Hc; apply some_eq in Hc; (split; [discriminate | split; [exact Hk | exact Hc]]).
      Qed.

      Lemma cc_return_step Gh CL L u σ Pcc Pcc' Qcc Ucc (P : CallPool G) QC QD U cand pre post t h op (ret : Sig.ar op) :
        Inv VF v0 Gh CL L u (Build_TaggedModuleConfig σ Pcc Qcc Ucc) P QC QD U ->
        QC = pre ++ cand :: post ->
        Forall (fun e => tagged_can_cross (ts_event e) (ts_event cand)) pre ->
        untag (ts_event cand) = Build_ThreadEvent t (@ResEv F h op ret) ->
        finish_call t h op ret Pcc Pcc' -> owner_done_tagged (t, h) Qcc ->
        exists Gh' CL', Inv VF v0 Gh' CL' L u (Build_TaggedModuleConfig σ Pcc' Qcc Ucc) P (pre ++ post) QD U.
      Proof.
        intros [Hev Hst Hcc HQC HQD Hpath] HQ Hcr Hcand Hfin Hdone.
        rewrite (cc_pool Hcc : Pcc = map entry_of CL) in Hfin.
        destruct (finish_map _ _ _ _ _ _ Hfin) as (C1 & r & st & C2 & HCL & Hent & HP').
        destruct (entry_active _ _ _ _ _ _ Hent) as (HstD & Hkr & Hres).
        assert (HrCL : In (r, st) CL) by (rewrite HCL; apply in_elt).
        assert (Hst2 : st = S2).
        { destruct st; [| | reflexivity | contradiction]; exfalso; apply Hdone; rewrite <- Hkr;
            change (rkM r) with (ts_owner (ccR r)); apply in_map.
          - exact (bef_in_r _ _ _ (cc_s0 Hcc r HrCL)).
          - exact (cc_s1 Hcc r HrCL). }
        subst st.
        rewrite HQC in HQ. destruct (proj_split _ _ _ _ _ HQ) as (G1 & s & G2 & HG & Hs & Hpre & Hpost).
        assert (Hcev : ev cand = resE r) by (rewrite Hres; exact Hcand).
        assert (HcG : In (cand, s) Gh) by (rewrite HG; apply in_elt).
        assert (Hsc : s = OnlyC).
        { destruct s; try discriminate Hs; [| reflexivity]. exfalso.
          destruct (st_res_both _ _ _ _ Hst cand t h op ret HcG Hcand r S2 HrCL Hkr) as [H | [H | (_ & H)]];
            [discriminate H | discriminate H | apply H; symmetry; exact Hcev]. }
        subst s. clear Hs.
        assert (HcG' : In (cand, Nei) (G1 ++ (cand, Nei) :: G2)) by apply in_elt.
        assert (Hmf : map fst (G1 ++ (cand, Nei) :: G2) = map fst Gh) by (rewrite HG; apply map_fst_upd).
        assert (Hev' : EvInv (map fst (G1 ++ (cand, Nei) :: G2)) P U) by (rewrite Hmf; exact Hev).
        assert (Hmfc : map fst (C1 ++ (r, SD) :: C2) = map fst CL) by (rewrite HCL; apply map_fst_upd).
        assert (HmkC : map (fun p => rkM (fst p)) (C1 ++ (r, SD) :: C2) = map (fun p => rkM (fst p)) CL)
          by (rewrite HCL, !map_app; reflexivity).
        assert (HCLb : forall y, In y (C1 ++ (r, SD) :: C2) -> y = (r, SD) \/ In y CL).
        { intros y Hy. rewrite HCL. exact (in_upd_old C1 C2 (r, SD) (r, S2) y Hy). }
        assert (HCLf : forall y, In y CL -> y = (r, S2) \/ In y (C1 ++ (r, SD) :: C2)).
        { intros y Hy. rewrite HCL in Hy. exact (in_upd_old C1 C2 (r, S2) (r, SD) y Hy). }
        assert (HrCL' : In (r, SD) (C1 ++ (r, SD) :: C2)) by apply in_elt.
        assert (Hcross : forall i e se, i < length G1 -> nth_error Gh i = Some (e, se) -> inC se = true ->
                   tagged_can_cross (ts_event e) (ts_event cand)).
        { intros i e se Hi Hn Hc. rewrite HG, nth_error_app1 in Hn by exact Hi.
          rewrite Forall_forall in Hcr. apply Hcr. rewrite <- Hpre. unfold proj. apply in_map_iff.
          exists (e, se). split; [reflexivity |]. apply filter_In. split; [exact (nth_error_In _ _ Hn) | exact Hc]. }
        (* a response element with the key of [cand] is [cand] *)
        assert (Hcandr : forall x sx o' (rr : Sig.ar o'), In (x, sx) (G1 ++ (cand, Nei) :: G2) ->
                   ev x = Build_ThreadEvent t (@ResEv F h o' rr) -> x = cand /\ sx = Nei).
        { intros x sx o' rr Hx Hex.
          assert (x = cand) as -> by exact (ev_runiq _ _ _ Hev' x cand _ _ _ _ _ _ (in_fst _ _ _ Hx) (in_fst _ _ _ HcG') Hex Hcand).
          split; [reflexivity | exact (nodup_status _ _ _ _ (ev_nodup _ _ _ Hev') Hx HcG')]. }
        exists (G1 ++ (cand, Nei) :: G2), (C1 ++ (r, SD) :: C2). constructor.
        - exact Hev'.
        - constructor.
          + intros x s' Hx. destruct (in_upd_old G1 G2 (cand, Nei) (cand, OnlyC) _ Hx) as [Heq | Hx'].
            * injection Heq as -> ->. split; discriminate.
            * rewrite <- HG in Hx'. exact (st_kind _ _ _ _ Hst x s' Hx').
          + intros i j x' s' x s Hij Hi Hj Hsame Hmp Hs.
            destruct (nth_upd_cases G1 G2 (cand, OnlyC) (cand, Nei) j _ Hj) as [(Hjk & Hjx) | (Hjk & Hj')].
            * injection Hjx as -> ->. subst j.
              rewrite (nth_upd_ne G1 G2 (cand, OnlyC) (cand, Nei) i ltac:(lia)), <- HG in Hi.
              destruct (inC s') eqn:E; [| reflexivity]. exfalso.
              destruct (Hcross i x' s' Hij Hi E) as [Hne | (_ & Hnmp)]; [exact (Hne Hsame) | exact (Hnmp Hmp)].
            * destruct (nth_upd_cases G1 G2 (cand, OnlyC) (cand, Nei) i _ Hi) as [(Hik & Hix) | (Hik & Hi')].
              -- injection Hix as -> ->. reflexivity.
              -- rewrite <- HG in Hi', Hj'. exact (st_IC _ _ _ _ Hst i j x' s' x s Hij Hi' Hj' Hsame Hmp Hs).
          + intros i j e x re rx Hij Hi Hj Hsame Hmp Hre Hrx Hee Hex. cbn [tm_queue].
            rewrite Hmfc in Hre, Hrx.
            destruct (nth_upd_cases G1 G2 (cand, OnlyC) (cand, Nei) j _ Hj) as [(Hjk & Hjx) | (Hjk & Hj')]; [discriminate Hjx |].
            destruct (nth_upd_cases G1 G2 (cand, OnlyC) (cand, Nei) i _ Hi) as [(Hik & Hix) | (Hik & Hi')]; [discriminate Hix |].
            rewrite <- HG in Hi', Hj'. exact (st_IO _ _ _ _ Hst i j e x re rx Hij Hi' Hj' Hsame Hmp Hre Hrx Hee Hex).
          + intros x t' h' o Hx He r' st' Hr'.
            destruct (in_upd_old G1 G2 (cand, Nei) (cand, OnlyC) _ Hx) as [Heq | Hx']; [discriminate Heq |].
            rewrite <- HG in Hx'. destruct (HCLb _ Hr') as [Heq | Hr''].
            * injection Heq as -> ->. exact (st_inv_both _ _ _ _ Hst x t' h' o Hx' He r S2 HrCL).
            * exact (st_inv_both _ _ _ _ Hst x t' h' o Hx' He r' st' Hr'').
          + intros x Hx. destruct (in_upd_old G1 G2 (cand, Nei) (cand, OnlyC) _ Hx) as [Heq | Hx']; [discriminate Heq |].
            rewrite <- HG in Hx'. destruct (st_inv_d _ _ _ _ Hst x Hx') as (r' & Hr' & He').
            destruct (HCLf _ Hr') as [Heq | Hr'']; [discriminate Heq |]. exists r'. split; [exact Hr'' | exact He'].
          + intros x t' h' o Hx He. destruct (in_upd_old G1 G2 (cand, Nei) (cand, OnlyC) _ Hx) as [Heq | Hx'].
            * injection Heq as ->. rewrite Hcev in He. unfold resE in He. discriminate He.
            * rewrite <- HG in Hx'. destruct (st_inv_n _ _ _ _ Hst x _ _ _ Hx' He) as (r' & st' & Hr' & H1 & H2 & H3).
              destruct (HCLf _ Hr') as [Heq | Hr''].
              -- injection Heq as -> ->. exists r, SD. split; [exact HrCL' |]. split; [exact H1 |]. split; [discriminate | exact H3].
              -- exists r', st'. split; [exact Hr'' | auto].
          + intros x t' h' o rr Hx He r' st' Hr' Hk. destruct (in_upd_old G1 G2 (cand, Nei) (cand, OnlyC) _ Hx) as [Heq | Hx']; [discriminate Heq |].
            rewrite <- HG in Hx'. destruct (HCLb _ Hr') as [Heq | Hr''].
            * injection Heq as -> ->. exfalso. rewrite Hkr in Hk. injection Hk as <- <-.
              destruct (Hcandr x Both o rr Hx He) as (_ & Habs). discriminate Habs.
            * exact (st_res_both _ _ _ _ Hst x _ _ _ _ Hx' He r' st' Hr'' Hk).
          + intros x Hx. destruct (in_upd_old G1 G2 (cand, Nei) (cand, OnlyC) _ Hx) as [Heq | Hx']; [discriminate Heq |].
            rewrite <- HG in Hx'. destruct (st_res_c _ _ _ _ Hst x Hx') as (r' & Hr' & He').
            destruct (HCLf _ Hr') as [Heq | Hr''].
            * injection Heq as ->. exfalso. rewrite Hres in He'.
              destruct (Hcandr x OnlyC op ret Hx (eq_sym He')) as (_ & Habs). discriminate Habs.
            * exists r'. split; [exact Hr'' | exact He'].
          + intros x t' h' o rr Hx He. destruct (in_upd_old G1 G2 (cand, Nei) (cand, OnlyC) _ Hx) as [Heq | Hx'].
            * injection Heq as ->. exists r. split; [exact HrCL' |]. rewrite Hkr.
              rewrite Hcev, Hres in He. apply (f_equal te_key) in He. exact He.
            * rewrite <- HG in Hx'. destruct (st_res_n _ _ _ _ Hst x _ _ _ _ Hx' He) as (r' & Hr' & He').
              destruct (HCLf _ Hr') as [Heq | Hr'']; [discriminate Heq |]. exists r'. split; [exact Hr'' | exact He'].
          + intros r' st' Hr'. destruct (HCLb _ Hr') as [Heq | Hr''].
            * injection Heq as -> ->. destruct (st_rec _ _ _ _ Hst r S2 HrCL) as (x & s & Hx & He).
              rewrite HG in Hx. destruct (in_upd_old G1 G2 (cand, OnlyC) (cand, Nei) _ Hx) as [Heq | Hx'].
              -- injection Heq as -> ->. exists cand, Nei. split; [exact HcG' | exact He].
              -- exists x, s. split; [exact Hx' | exact He].
            * destruct (st_rec _ _ _ _ Hst r' st' Hr'') as (x & s & Hx & He).
              rewrite HG in Hx. destruct (in_upd_old G1 G2 (cand, OnlyC) (cand, Nei) _ Hx) as [Heq | Hx'].
              -- injection Heq as -> ->. exists cand, Nei. split; [exact HcG' | exact He].
              -- exists x, s. split; [exact Hx' | exact He].
        - constructor; cbn [tm_calls tm_queue tm_used_underlay].
          + exact HP'.
          + rewrite HmkC. exact (cc_keys Hcc).
          + intros z Hz. destruct (cc_queue Hcc z Hz) as (r' & st' & Hr' & Hc).
            destruct (HCLf _ Hr') as [Heq | Hr''].
            * injection Heq as -> ->. exfalso. destruct Hc as [(_ & H) | (_ & [H | H])]; discriminate H.
            * exists r', st'. split; [exact Hr'' | exact Hc].
          + intros r' Hr'. destruct (HCLb _ Hr') as [Heq | Hr'']; [discriminate Heq | exact (cc_s0 Hcc r' Hr'')].
          + intros r' Hr'. destruct (HCLb _ Hr') as [Heq | Hr'']; [discriminate Heq | exact (cc_s1 Hcc r' Hr'')].
          + exact (cc_nodup Hcc).
          + intros r' st' Hr'. destruct (HCLb _ Hr') as [Heq | Hr''].
            * injection Heq as -> ->. exact (cc_used Hcc r S2 HrCL).
            * exact (cc_used Hcc r' st' Hr'').
          + intros r1 st1 r2 st2 H1 H2 Hk.
            destruct (HCLb _ H1) as [Heq1 | H1']; destruct (HCLb _ H2) as [Heq2 | H2'].
            * injection Heq1 as -> ->. injection Heq2 as -> ->. reflexivity.
            * injection Heq1 as -> ->. exact (cc_ckeys Hcc r S2 r2 st2 HrCL H2' Hk).
            * injection Heq2 as -> ->. exact (cc_ckeys Hcc r1 st1 r S2 H1' HrCL Hk).
            * exact (cc_ckeys Hcc r1 st1 r2 st2 H1' H2' Hk).
          + intros k h0 Hk. destruct (cc_Lback Hcc k h0 Hk) as (r' & st' & Hr' & H1 & H2 & H3).
            destruct (HCLf _ Hr') as [Heq | Hr''].
            * injection Heq as -> ->. exists r, SD. split; [exact HrCL' | auto]. split; [exact H1 |]. split; [exact H2 | discriminate].
            * exists r', st'. split; [exact Hr'' | auto].
        - rewrite proj_mid_out by reflexivity. rewrite Hpre, Hpost. reflexivity.
        - rewrite HQD, HG. apply proj_upd_same. reflexivity.
        - exact Hpath.
      Qed.

    End CCSteps.

    (** *** The copy-cat forwards one event to [VF]; the direct run takes zero or one underlay step *)

    Section Inner.
      Context {F G : RelaxedSig.t} (VF : LTS F) (v0 : State VF) (M : RelaxedModuleImpl F G).

      Abbreviation TSE := (TaggedScheduledEvent F G).

      Lemma select_from_proj (G1 G2 : list (TSE * St)) x s :
        inD s = true ->
        (forall e, In e (proj inD G1) -> tagged_can_cross (ts_event e) (ts_event x)) ->
        select_frontier_tagged x (proj inD (G1 ++ (x, s) :: G2)) (proj inD G1 ++ proj inD G2).
      Proof. intros Hs Hc. rewrite proj_mid by exact Hs. apply select_of_cross. exact Hc. Qed.

      Lemma proj_prefix_nth (G1 G2 : list (TSE * St)) p e :
        In e (proj inD G1) -> exists i se, i < length G1 /\ nth_error (G1 ++ p :: G2) i = Some (e, se) /\ inD se = true.
      Proof.
        intros He. destruct (proj_in _ _ _ He) as (i & se & Hi & Hn & Hs). exists i, se.
        split; [exact Hi |]. split; [rewrite nth_error_app1 by exact Hi; exact Hn | exact Hs].
      Qed.

      (** ** Forwarding the invocation of a copy-cat call *)

      Lemma inner_inv Gh CL L u σ Pcc Qcc Ucc (P : CallPool G) QC QD U sC r pre post σ' :
        Inv VF v0 Gh CL L u (Build_TaggedModuleConfig σ Pcc Qcc Ucc) P QC QD U ->
        Hist M L u sC P QD U ->
        In (r, S0) CL -> Qcc = pre ++ ccI r :: post ->
        Forall (fun e => tagged_can_cross (ts_event e) (ts_event (ccI r))) pre ->
        Step VF (untag (ts_event (ccI r))) σ σ' ->
        exists Gh' CL' L' QD', Inv VF v0 Gh' CL' L' (u ++ [untag (ts_event (ccI r))])
            (Build_TaggedModuleConfig σ' Pcc (pre ++ post) Ucc) P QC QD' U /\
          Hist M L' (u ++ [untag (ts_event (ccI r))]) sC P QD' U.
      Proof.
        intros [Hev Hst Hcc HQC HQD Hpath] Hh Hr HQ Hcr Hstep.
        assert (Hnd : NoDup Qcc) by exact (cc_nodup Hcc).
        assert (HnotI : ~ In (ccI r) (pre ++ post)) by (rewrite HQ in Hnd; exact (NoDup_remove_2 _ _ _ Hnd)).
        assert (Hpath' : vf_path VF v0 (u ++ [untag (ts_event (ccI r))]) σ') by exact (vf_path_snoc VF _ _ _ _ _ Hpath Hstep).
        destruct (st_rec _ _ _ _ Hst r S0 Hr) as (x & s & HxG & Hex).
        assert (Hs : s = OnlyD).
        { destruct s; [| reflexivity | |].
          - exfalso. exact (st_inv_both _ _ _ _ Hst x _ _ _ HxG Hex r S0 Hr eq_refl).
          - exfalso. destruct (st_kind _ _ _ _ Hst x OnlyC HxG) as (_ & Hk). specialize (Hk eq_refl).
            unfold is_res in Hk. rewrite Hex in Hk. exact Hk.
          - exfalso. destruct (st_inv_n _ _ _ _ Hst x _ _ _ HxG Hex) as (r' & st' & Hr' & He' & Hst' & _).
            destruct (rec_same _ _ _ _ _ (cc_keys Hcc) Hr' Hr (invE_key _ _ (eq_trans He' Hex))) as (_ & ->).
            exact (Hst' eq_refl). }
        subst s.
        destruct (in_split _ _ HxG) as (G1 & G2 & HG).
        destruct (in_split _ _ Hr) as (C1 & C2 & HCL).
        set (k := length G1).
        assert (Hxk : nth_error Gh k = Some (x, OnlyD)) by (rewrite HG; apply nth_upd_eq).
        assert (HndG : NoDup (map fst Gh)) by exact (ev_nodup _ _ _ Hev).
        assert (HkeysCL : NoDup (map (fun p => rkM (fst p)) CL)) by exact (cc_keys Hcc).
        (* the element with the key of [r] *)
        assert (Hxuniq : forall e se o', In (e, se) Gh -> ev e = Build_ThreadEvent (r_t r) (@InvEv F (r_hM r) o') -> e = x /\ se = OnlyD).
        { intros e se o' He Hee. exact (inv_key_unique Gh P U x OnlyD e se (r_t r) (r_hM r) (r_op r) o' Hev HxG He Hex Hee). }
        set (Gh' := G1 ++ (x, Nei) :: G2).
        set (CL' := C1 ++ (r, S1) :: C2).
        set (L' := (rkC r, r_hM r) :: L).
        assert (HxG' : In (x, Nei) Gh') by apply in_elt.
        assert (Hmf : map fst Gh' = map fst Gh) by (unfold Gh'; rewrite HG; apply map_fst_upd).
        assert (Hev' : EvInv (map fst Gh') P U) by (rewrite Hmf; exact Hev).
        assert (HGb : forall y, In y Gh' -> y = (x, Nei) \/ In y Gh).
        { intros y Hy. rewrite HG. exact (in_upd_old G1 G2 (x, Nei) (x, OnlyD) y Hy). }
        assert (HGf : forall y, In y Gh -> y = (x, OnlyD) \/ In y Gh').
        { intros y Hy. rewrite HG in Hy. exact (in_upd_old G1 G2 (x, OnlyD) (x, Nei) y Hy). }
        assert (HCLb : forall y, In y CL' -> y = (r, S1) \/ In y CL).
        { intros y Hy. rewrite HCL. exact (in_upd_old C1 C2 (r, S1) (r, S0) y Hy). }
        assert (HCLf : forall y, In y CL -> y = (r, S0) \/ In y CL').
        { intros y Hy. rewrite HCL in Hy. exact (in_upd_old C1 C2 (r, S0) (r, S1) y Hy). }
        assert (HrCL' : In (r, S1) CL') by apply in_elt.
        assert (Hmfc : map fst CL' = map fst CL) by (unfold CL'; rewrite HCL; apply map_fst_upd).
        assert (HmkC : map (fun p => rkM (fst p)) CL' = map (fun p => rkM (fst p)) CL)
          by (unfold CL'; rewrite HCL, !map_app; reflexivity).
        assert (HkeyCL' : forall r' st', In (r', st') CL' -> rkM r' = rkM r -> r' = r /\ st' = S1).
        { intros r' st' Hr' Hk. rewrite HCL in HkeysCL.
          pose proof (nodup_upd_key (fun p => rkM (fst p)) C1 C2 (r, S0) (r, S1) (r', st') HkeysCL Hr' Hk eq_refl) as E.
          injection E; auto. }
        (* the direct run emits [x] *)
        assert (Hcross : forall e, In e (proj inD G1) -> tagged_can_cross (ts_event e) (ts_event x)).
        { intros e He. destruct (proj_prefix_nth G1 G2 (x, OnlyD) e He) as (i & se & Hi & Hn & Hse). rewrite <- HG in Hn.
          apply cross_same_thread. intros Hsame Hmp.
          pose proof (st_IC _ _ _ _ Hst i k e se x OnlyD Hi Hn Hxk Hsame Hmp eq_refl) as HC.
          assert (se = OnlyD) as -> by (destruct se; try discriminate; reflexivity).
          pose proof (nth_error_In _ _ Hn) as HeG.
          destruct (st_inv_d _ _ _ _ Hst e HeG) as (re & Hre & Hee).
          pose proof (st_IO _ _ _ _ Hst i k e x re r Hi Hn Hxk Hsame Hmp (in_fst _ _ _ Hre) (in_fst _ _ _ Hr)
                        (eq_sym Hee) Hex) as Hbef.
          rewrite HQ in Hbef, Hnd. pose proof (bef_in_pre _ _ _ _ Hnd Hbef) as Hin.
          rewrite Forall_forall in Hcr. destruct (Hcr _ Hin) as [Hne | (_ & Hnmp)].
          - apply Hne. cbn. change (te_tid F (ev e) = te_tid F (ev x)) in Hsame. rewrite <- Hee, Hex in Hsame. exact Hsame.
          - apply Hnmp. cbn. exact (mp_inv_inv _ _ _ _ _ _ _ _ Hmp (eq_sym Hee) Hex). }
        pose proof (select_from_proj G1 G2 x OnlyD eq_refl Hcross) as HselD.
        exists Gh', CL', L', (proj inD G1 ++ proj inD G2). split.
        2: { apply (hist_keep M L L' u sC P QD _ U x (untag (ts_event (ccI r))) (r_hM r) Hh).
             - rewrite HQD, HG. exact HselD.
             - intros k0 h0 Hk. right. exact Hk.
             - left. reflexivity.
             - exact Hex. }
        constructor.
        - exact Hev'.
        - constructor.
          + intros y s' Hy. destruct (HGb _ Hy) as [Heq | Hy'].
            * injection Heq as -> ->. split; discriminate.
            * exact (st_kind _ _ _ _ Hst y s' Hy').
          + intros i j x' s' y s0 Hij Hi Hj Hsame Hmp Hs0.
            unfold Gh' in Hi, Hj.
            destruct (nth_upd_cases G1 G2 (x, OnlyD) (x, Nei) j _ Hj) as [(Hjk & Hjx) | (Hjk & Hj')];
            destruct (nth_upd_cases G1 G2 (x, OnlyD) (x, Nei) i _ Hi) as [(Hik & Hix) | (Hik & Hi')].
            * lia.
            * injection Hjx as -> ->. rewrite <- HG in Hi'. subst j.
              exact (st_IC _ _ _ _ Hst i k x' s' x OnlyD Hij Hi' Hxk Hsame Hmp eq_refl).
            * injection Hix as -> ->. reflexivity.
            * rewrite <- HG in Hi', Hj'. exact (st_IC _ _ _ _ Hst i j x' s' y s0 Hij Hi' Hj' Hsame Hmp Hs0).
          + intros i j e y re ry Hij Hi Hj Hsame Hmp Hre Hry Hee Hey. cbn [tm_queue].
            rewrite Hmfc in Hre, Hry. unfold Gh' in Hi, Hj.
            destruct (nth_upd_cases G1 G2 (x, OnlyD) (x, Nei) j _ Hj) as [(Hjk & Hjx) | (Hjk & Hj')]; [discriminate Hjx |].
            destruct (nth_upd_cases G1 G2 (x, OnlyD) (x, Nei) i _ Hi) as [(Hik & Hix) | (Hik & Hi')]; [discriminate Hix |].
            rewrite <- HG in Hi', Hj'.
            pose proof (st_IO _ _ _ _ Hst i j e y re ry Hij Hi' Hj' Hsame Hmp Hre Hry Hee Hey) as Hb.
            rewrite HQ in Hb. apply (bef_remove _ _ _ _ _ Hb).
            * intros Heq. apply Hik. apply ccI_owner in Heq.
              assert (Hk2 : ev e = Build_ThreadEvent (r_t r) (@InvEv F (r_hM r) (r_op re))).
              { rewrite Hee. unfold invE. change (r_t re) with (fst (rkM re)). change (r_hM re) with (snd (rkM re)).
                rewrite Heq. reflexivity. }
              destruct (Hxuniq e OnlyD _ (nth_error_In _ _ Hi') Hk2) as (-> & _).
              exact (nodup_status_pos _ _ _ _ _ _ HndG Hi' Hxk).
            * intros Heq. apply Hjk. apply ccI_owner in Heq.
              assert (Hk2 : ev y = Build_ThreadEvent (r_t r) (@InvEv F (r_hM r) (r_op ry))).
              { rewrite Hey. unfold invE. change (r_t ry) with (fst (rkM ry)). change (r_hM ry) with (snd (rkM ry)).
                rewrite Heq. reflexivity. }
              destruct (Hxuniq y OnlyD _ (nth_error_In _ _ Hj') Hk2) as (-> & _).
              exact (nodup_status_pos _ _ _ _ _ _ HndG Hj' Hxk).
          + intros y t' h' o Hy He r' st' Hr'.
            destruct (HGb _ Hy) as [Heq | Hy']; [discriminate Heq |].
            destruct (HCLb _ Hr') as [Heq | Hr''].
            * injection Heq as -> ->. exact (st_inv_both _ _ _ _ Hst y _ _ _ Hy' He r S0 Hr).
            * exact (st_inv_both _ _ _ _ Hst y _ _ _ Hy' He r' st' Hr'').
          + intros y Hy. destruct (HGb _ Hy) as [Heq | Hy']; [discriminate Heq |].
            destruct (st_inv_d _ _ _ _ Hst y Hy') as (r' & Hr' & He').
            destruct (HCLf _ Hr') as [Heq | Hr''].
            * injection Heq as ->. exfalso.
              destruct (Hxuniq y OnlyD (r_op r) Hy' (eq_sym He')) as (-> & _).
              pose proof (nodup_status _ _ _ _ (ev_nodup _ _ _ Hev') Hy HxG'). discriminate.
            * exists r'. split; [exact Hr'' | exact He'].
          + intros y t' h' o Hy He. destruct (HGb _ Hy) as [Heq | Hy'].
            * injection Heq as ->. exists r, S1. split; [exact HrCL' |]. split; [symmetry; exact Hex |].
              split; [discriminate | left; reflexivity].
            * destruct (st_inv_n _ _ _ _ Hst y _ _ _ Hy' He) as (r' & st' & Hr' & H1 & H2 & H3).
              destruct (HCLf _ Hr') as [Heq | Hr''].
              -- injection Heq as -> ->. exfalso. exact (H2 eq_refl).
              -- exists r', st'. split; [exact Hr'' |]. split; [exact H1 |]. split; [exact H2 | right; exact H3].
          + intros y t' h' o rr Hy He r' st' Hr' Hk.
            destruct (HGb _ Hy) as [Heq | Hy']; [discriminate Heq |].
            destruct (HCLb _ Hr') as [Heq | Hr''].
            * injection Heq as -> ->. right. left. reflexivity.
            * exact (st_res_both _ _ _ _ Hst y _ _ _ _ Hy' He r' st' Hr'' Hk).
          + intros y Hy. destruct (HGb _ Hy) as [Heq | Hy']; [discriminate Heq |].
            destruct (st_res_c _ _ _ _ Hst y Hy') as (r' & Hr' & He').
            destruct (HCLf _ Hr') as [Heq | Hr'']; [discriminate Heq |]. exists r'. split; [exact Hr'' | exact He'].
          + intros y t' h' o rr Hy He. destruct (HGb _ Hy) as [Heq | Hy'].
            * injection Heq as ->. rewrite Hex in He. discriminate He.
            * destruct (st_res_n _ _ _ _ Hst y _ _ _ _ Hy' He) as (r' & Hr' & He').
              destruct (HCLf _ Hr') as [Heq | Hr'']; [discriminate Heq |]. exists r'. split; [exact Hr'' | exact He'].
          + intros r' st' Hr'. destruct (HCLb _ Hr') as [Heq | Hr''].
            * injection Heq as -> ->. exists x, Nei. split; [exact HxG' | exact Hex].
            * destruct (st_rec _ _ _ _ Hst r' st' Hr'') as (y & s & Hy & He).
              destruct (HGf _ Hy) as [Heq | Hy'].
              -- injection Heq as -> ->. exists x, Nei. split; [exact HxG' | exact He].
              -- exists y, s. split; [exact Hy' | exact He].
        - constructor; cbn [tm_calls tm_queue tm_used_underlay].
          + rewrite (cc_pool Hcc : Pcc = map entry_of CL). unfold CL'. rewrite HCL, !map_app. reflexivity.
          + rewrite HmkC. exact (cc_keys Hcc).
          + intros z Hz. assert (HzQ : In z Qcc) by (rewrite HQ; apply in_or_app; apply in_app_or in Hz as [Hz | Hz]; [left | right; right]; exact Hz).
            destruct (cc_queue Hcc z HzQ) as (r' & st' & Hr' & Hc).
            destruct (HCLf _ Hr') as [Heq | Hr''].
            * injection Heq as -> ->. destruct Hc as [(-> & _) | (-> & _)].
              -- exfalso. exact (HnotI Hz).
              -- exists r, S1. split; [exact HrCL' | right; split; [reflexivity | right; reflexivity]].
            * exists r', st'. split; [exact Hr'' | exact Hc].
          + intros r' Hr'. destruct (HCLb _ Hr') as [Heq | Hr'']; [discriminate Heq |].
            pose proof (cc_s0 Hcc r' Hr'') as Hb. rewrite HQ in Hb. apply (bef_remove _ _ _ _ _ Hb).
            * intros Heq. apply ccI_owner in Heq. destruct (HkeyCL' r' S0 Hr' Heq) as (_ & Habs). discriminate Habs.
            * intros Heq. exact (ccI_ne_ccR _ _ (eq_sym Heq)).
          + intros r' Hr'. destruct (HCLb _ Hr') as [Heq | Hr''].
            * injection Heq as ->. apply (in_remove_ne pre post (ccI r)); [rewrite <- HQ; exact (bef_in_r _ _ _ (cc_s0 Hcc r Hr)) |].
              intros Heq. exact (ccI_ne_ccR _ _ (eq_sym Heq)).
            * apply (in_remove_ne pre post (ccI r)); [rewrite <- HQ; exact (cc_s1 Hcc r' Hr'') |].
              intros Heq. exact (ccI_ne_ccR _ _ (eq_sym Heq)).
          + rewrite HQ in Hnd. exact (NoDup_remove_1 _ _ _ Hnd).
          + intros r' st' Hr'. destruct (HCLb _ Hr') as [Heq | Hr''].
            * injection Heq as -> ->. exact (cc_used Hcc r S0 Hr).
            * exact (cc_used Hcc r' st' Hr'').
          + intros r1 st1 r2 st2 H1 H2 Hk.
            destruct (HCLb _ H1) as [Heq1 | H1']; destruct (HCLb _ H2) as [Heq2 | H2'].
            * injection Heq1 as -> ->. injection Heq2 as -> ->. reflexivity.
            * injection Heq1 as -> ->. exact (cc_ckeys Hcc r S0 r2 st2 Hr H2' Hk).
            * injection Heq2 as -> ->. exact (cc_ckeys Hcc r1 st1 r S0 H1' Hr Hk).
            * exact (cc_ckeys Hcc r1 st1 r2 st2 H1' H2' Hk).
          + intros k0 h0 [Heq | Hk].
            * injection Heq as <- <-. exists r, S1. split; [exact HrCL' |]. split; [reflexivity |]. split; [reflexivity | discriminate].
            * destruct (cc_Lback Hcc k0 h0 Hk) as (r' & st' & Hr' & H1 & H2 & H3).
              destruct (HCLf _ Hr') as [Heq | Hr''].
              -- injection Heq as -> ->. exfalso. exact (H3 eq_refl).
              -- exists r', st'. split; [exact Hr'' | auto].
        - rewrite HQC, HG. apply proj_upd_same. reflexivity.
        - unfold Gh'. rewrite proj_mid_out by reflexivity. reflexivity.
        - exact Hpath'.
      Qed.


      (** ** Forwarding the response of a copy-cat call *)

      Lemma inner_res Gh CL L u σ Pcc Qcc Ucc (P : CallPool G) QC QD U sC r st pre post σ' :
        Inv VF v0 Gh CL L u (Build_TaggedModuleConfig σ Pcc Qcc Ucc) P QC QD U ->
        Hist M L u sC P QD U ->
        In (r, st) CL -> (st = S0 \/ st = S1) -> Qcc = pre ++ ccR r :: post ->
        Forall (fun e => tagged_can_cross (ts_event e) (ts_event (ccR r))) pre ->
        Step VF (untag (ts_event (ccR r))) σ σ' ->
        exists Gh' CL' L' QD', Inv VF v0 Gh' CL' L' (u ++ [untag (ts_event (ccR r))])
            (Build_TaggedModuleConfig σ' Pcc (pre ++ post) Ucc) P QC QD' U /\
          Hist M L' (u ++ [untag (ts_event (ccR r))]) sC P QD' U.
      Proof.
        intros [Hev Hst Hcc HQC HQD Hpath] Hh Hr Hst01 HQ Hcr Hstep.
        assert (Hnd : NoDup Qcc) by exact (cc_nodup Hcc).
        assert (HnotR : ~ In (ccR r) (pre ++ post)) by (rewrite HQ in Hnd; exact (NoDup_remove_2 _ _ _ Hnd)).
        assert (Hpath' : vf_path VF v0 (u ++ [untag (ts_event (ccR r))]) σ') by exact (vf_path_snoc VF _ _ _ _ _ Hpath Hstep).
        assert (HndG : NoDup (map fst Gh)) by exact (ev_nodup _ _ _ Hev).
        assert (HkeysCL : NoDup (map (fun p => rkM (fst p)) CL)) by exact (cc_keys Hcc).
        assert (Hst1 : st = S1).
        { destruct Hst01 as [-> | ->]; [| reflexivity]. exfalso.
          pose proof (cc_s0 Hcc r Hr) as Hb. rewrite HQ in Hb, Hnd. pose proof (bef_in_pre _ _ _ _ Hnd Hb) as Hin.
          rewrite Forall_forall in Hcr. destruct (Hcr _ Hin) as [Hne | (_ & Hnmp)]; [apply Hne; reflexivity |].
          apply Hnmp. cbn. reflexivity. }
        subst st. clear Hst01.
        (* the invocation of the call has been forwarded *)
        destruct (st_rec _ _ _ _ Hst r S1 Hr) as (x & sx & HxG & Hex).
        assert (Hsx : sx = Nei).
        { destruct sx; [| | | reflexivity].
          - exfalso. exact (st_inv_both _ _ _ _ Hst x _ _ _ HxG Hex r S1 Hr eq_refl).
          - exfalso. destruct (st_inv_d _ _ _ _ Hst x HxG) as (r' & Hr' & He').
            destruct (rec_same _ _ _ _ _ HkeysCL Hr' Hr (invE_key _ _ (eq_trans He' Hex))) as (_ & Habs). discriminate Habs.
          - exfalso. destruct (st_kind _ _ _ _ Hst x OnlyC HxG) as (_ & Hk). specialize (Hk eq_refl).
            unfold is_res in Hk. rewrite Hex in Hk. exact Hk. }
        subst sx.
        assert (HL : In (rkC r, r_hM r) L).
        { destruct (st_inv_n _ _ _ _ Hst x _ _ _ HxG Hex) as (r' & st' & Hr' & He' & _ & HL').
          destruct (rec_same _ _ _ _ _ HkeysCL Hr' Hr (invE_key _ _ (eq_trans He' Hex))) as (-> & _). exact HL'. }
        (* the response of [M] for that call *)
        destruct (ev_answer _ _ _ Hev x _ _ _ (in_fst _ _ _ HxG) Hex) as (y & rr & Hy & Hey & Hoy).
        destruct (in_fst_inv _ _ Hy) as (sy & HyG).
        assert (Hsy : sy = Both).
        { destruct sy; [reflexivity | | |].
          - exfalso. destruct (st_kind _ _ _ _ Hst y OnlyD HyG) as (Hk & _). specialize (Hk eq_refl).
            unfold isInvE in Hk. rewrite Hey in Hk. exact Hk.
          - exfalso. destruct (st_res_c _ _ _ _ Hst y HyG) as (r' & Hr' & He').
            destruct (rec_same _ _ _ _ _ HkeysCL Hr' Hr (resE_key _ _ _ _ _ _ He' Hey)) as (_ & Habs). discriminate Habs.
          - exfalso. destruct (st_res_n _ _ _ _ Hst y _ _ _ _ HyG Hey) as (r' & Hr' & Hk).
            destruct (rec_same _ _ _ _ _ HkeysCL Hr' Hr Hk) as (_ & Habs). discriminate Habs. }
        subst sy.
        assert (Hyuniq : forall e se o' (rr' : Sig.ar o'), In (e, se) Gh -> ev e = Build_ThreadEvent (r_t r) (@ResEv F (r_hM r) o' rr') -> e = y /\ se = Both).
        { intros e se o' rr' He Hee.
          assert (e = y) as -> by exact (ev_runiq _ _ _ Hev e y _ _ _ _ _ _ (in_fst _ _ _ He) Hy Hee Hey).
          split; [reflexivity | exact (nodup_status _ _ _ _ HndG He HyG)]. }
        destruct (in_split _ _ Hr) as (C1 & C2 & HCL).
        set (CL' := C1 ++ (r, S2) :: C2).
        assert (HCLb : forall p, In p CL' -> p = (r, S2) \/ In p CL).
        { intros p Hp. rewrite HCL. exact (in_upd_old C1 C2 (r, S2) (r, S1) p Hp). }
        assert (HCLf : forall p, In p CL -> p = (r, S1) \/ In p CL').
        { intros p Hp. rewrite HCL in Hp. exact (in_upd_old C1 C2 (r, S1) (r, S2) p Hp). }
        assert (HrCL' : In (r, S2) CL') by apply in_elt.
        assert (Hmfc : map fst CL' = map fst CL) by (unfold CL'; rewrite HCL; apply map_fst_upd).
        assert (HmkC : map (fun p => rkM (fst p)) CL' = map (fun p => rkM (fst p)) CL)
          by (unfold CL'; rewrite HCL, !map_app; reflexivity).
        assert (HkeyCL' : forall r' st', In (r', st') CL' -> rkM r' = rkM r -> r' = r /\ st' = S2).
        { intros r' st' Hr' Hk. pose proof HkeysCL as Hk0. rewrite HCL in Hk0.
          pose proof (nodup_upd_key (fun p => rkM (fst p)) C1 C2 (r, S1) (r, S2) (r', st') Hk0 Hr' Hk eq_refl) as E.
          injection E; auto. }
        (* the copy-cat invariant after the forward, shared by both cases *)
        assert (Hcc' : CCInv VF CL' L (Build_TaggedModuleConfig σ' Pcc (pre ++ post) Ucc)).
        { constructor; cbn [tm_calls tm_queue tm_used_underlay].
          + rewrite (cc_pool Hcc : Pcc = map entry_of CL). unfold CL'. rewrite HCL, !map_app. reflexivity.
          + rewrite HmkC. exact (cc_keys Hcc).
          + intros z Hz. assert (HzQ : In z Qcc) by (rewrite HQ; apply in_or_app; apply in_app_or in Hz as [Hz | Hz]; [left | right; right]; exact Hz).
            destruct (cc_queue Hcc z HzQ) as (r' & st' & Hr' & Hc).
            destruct (HCLf _ Hr') as [Heq | Hr''].
            * injection Heq as -> ->. destruct Hc as [(_ & Habs) | (-> & _)]; [discriminate Habs |]. exfalso. exact (HnotR Hz).
            * exists r', st'. split; [exact Hr'' | exact Hc].
          + intros r' Hr'. destruct (HCLb _ Hr') as [Heq | Hr'']; [discriminate Heq |].
            pose proof (cc_s0 Hcc r' Hr'') as Hb. rewrite HQ in Hb. apply (bef_remove _ _ _ _ _ Hb).
            * intros Heq. exact (ccI_ne_ccR _ _ Heq).
            * intros Heq. apply ccR_owner in Heq. destruct (HkeyCL' r' S0 Hr' Heq) as (_ & Habs). discriminate Habs.
          + intros r' Hr'. destruct (HCLb _ Hr') as [Heq | Hr'']; [discriminate Heq |].
            apply (in_remove_ne pre post (ccR r)); [rewrite <- HQ; exact (cc_s1 Hcc r' Hr'') |].
            intros Heq. apply ccR_owner in Heq. destruct (HkeyCL' r' S1 Hr' Heq) as (_ & Habs). discriminate Habs.
          + rewrite HQ in Hnd. exact (NoDup_remove_1 _ _ _ Hnd).
          + intros r' st' Hr'. destruct (HCLb _ Hr') as [Heq | Hr''].
            * injection Heq as -> ->. exact (cc_used Hcc r S1 Hr).
            * exact (cc_used Hcc r' st' Hr'').
          + intros r1 st1 r2 st2 H1 H2 Hk.
            destruct (HCLb _ H1) as [Heq1 | H1']; destruct (HCLb _ H2) as [Heq2 | H2'].
            * injection Heq1 as -> ->. injection Heq2 as -> ->. reflexivity.
            * injection Heq1 as -> ->. exact (cc_ckeys Hcc r S1 r2 st2 Hr H2' Hk).
            * injection Heq2 as -> ->. exact (cc_ckeys Hcc r1 st1 r S1 H1' Hr Hk).
            * exact (cc_ckeys Hcc r1 st1 r2 st2 H1' H2' Hk).
          + intros k0 h0 Hk. destruct (cc_Lback Hcc k0 h0 Hk) as (r' & st' & Hr' & H1 & H2 & H3).
            destruct (HCLf _ Hr') as [Heq | Hr''].
            * injection Heq as -> ->. exists r, S2. split; [exact HrCL' |]. split; [exact H1 |]. split; [exact H2 | discriminate].
            * exists r', st'. split; [exact Hr'' | auto]. }
        (* IO after removing [ccR r] from the copy-cat queue *)
        assert (HIO : forall Gh0, (forall i e, nth_error Gh0 i = Some (e, OnlyD) -> nth_error Gh i = Some (e, OnlyD)) ->
                   forall i j e x' re rx, i < j -> nth_error Gh0 i = Some (e, OnlyD) -> nth_error Gh0 j = Some (x', OnlyD) ->
                   sameT e x' -> must_precede (ts_event e) (ts_event x') ->
                   In re (map fst CL') -> In rx (map fst CL') -> ev e = invE re -> ev x' = invE rx ->
                   bef (pre ++ post) (ccI re) (ccI rx)).
        { intros Gh0 H0 i j e x' re rx Hij Hi Hj Hsame Hmp Hre Hrx Hee Hex'. rewrite Hmfc in Hre, Hrx.
          pose proof (st_IO _ _ _ _ Hst i j e x' re rx Hij (H0 _ _ Hi) (H0 _ _ Hj) Hsame Hmp Hre Hrx Hee Hex') as Hb.
          rewrite HQ in Hb. apply (bef_remove _ _ _ _ _ Hb); intros Heq; exact (ccI_ne_ccR _ _ Heq). }
        destruct (classic (resE r = ev y)) as [Hkeep | Hdrop].
        - (* keep: the direct run emits [M]'s response [y] now *)
          destruct (in_split _ _ HyG) as (G1 & G2 & HG).
          set (k := length G1).
          assert (Hyk : nth_error Gh k = Some (y, Both)) by (rewrite HG; apply nth_upd_eq).
          set (Gh' := G1 ++ (y, OnlyC) :: G2).
          assert (HyG' : In (y, OnlyC) Gh') by apply in_elt.
          assert (Hmf : map fst Gh' = map fst Gh) by (unfold Gh'; rewrite HG; apply map_fst_upd).
          assert (Hev' : EvInv (map fst Gh') P U) by (rewrite Hmf; exact Hev).
          assert (HGb : forall p, In p Gh' -> p = (y, OnlyC) \/ In p Gh).
          { intros p Hp. rewrite HG. exact (in_upd_old G1 G2 (y, OnlyC) (y, Both) p Hp). }
          assert (HGf : forall p, In p Gh -> p = (y, Both) \/ In p Gh').
          { intros p Hp. rewrite HG in Hp. exact (in_upd_old G1 G2 (y, Both) (y, OnlyC) p Hp). }
          assert (Hcross : forall e, In e (proj inD G1) -> tagged_can_cross (ts_event e) (ts_event y)).
          { intros e He. destruct (proj_prefix_nth G1 G2 (y, Both) e He) as (i & se & Hi & Hn & Hse). rewrite <- HG in Hn.
            apply cross_same_thread. intros Hsame Hmp.
            destruct (mp_to_res _ _ _ _ _ _ Hmp Hey) as (o' & Hte).
            pose proof (ev_inv_shape _ _ _ Hte) as Hshape. change (untag (ts_event e)) with (ev e) in Hshape.
            change (te_tid F (ev e) = te_tid F (ev y)) in Hsame. rewrite Hsame, Hey in Hshape. cbn in Hshape.
            destruct (inv_key_unique Gh P U x Nei e se (r_t r) (r_hM r) (r_op r) o' Hev HxG (nth_error_In _ _ Hn) Hex Hshape)
              as (_ & ->).
            discriminate Hse. }
          pose proof (select_from_proj G1 G2 y Both eq_refl Hcross) as HselD.
          exists Gh', CL', L, (proj inD G1 ++ proj inD G2). split.
          2: { apply (hist_keep M L L u sC P QD _ U y (untag (ts_event (ccR r))) (r_hM r) Hh).
               - rewrite HQD, HG. exact HselD.
               - auto.
               - exact HL.
               - change (ev y = resE r). symmetry. exact Hkeep. }
          constructor.
          + exact Hev'.
          + constructor.
            * intros e s' He. destruct (HGb _ He) as [Heq | He'].
              -- injection Heq as -> ->. split; [discriminate | intros _; rewrite Hey; exact Logic.I].
              -- exact (st_kind _ _ _ _ Hst e s' He').
            * intros i j x' s' e s0 Hij Hi Hj Hsame Hmp Hs0.
              unfold Gh' in Hi, Hj.
              destruct (nth_upd_cases G1 G2 (y, Both) (y, OnlyC) j _ Hj) as [(Hjk & Hjx) | (Hjk & Hj')];
              destruct (nth_upd_cases G1 G2 (y, Both) (y, OnlyC) i _ Hi) as [(Hik & Hix) | (Hik & Hi')].
              -- lia.
              -- injection Hjx as -> ->. discriminate Hs0.
              -- injection Hix as -> ->. rewrite <- HG in Hj'. subst i.
                 discriminate (st_IC _ _ _ _ Hst k j y Both e s0 Hij Hyk Hj' Hsame Hmp Hs0).
              -- rewrite <- HG in Hi', Hj'. exact (st_IC _ _ _ _ Hst i j x' s' e s0 Hij Hi' Hj' Hsame Hmp Hs0).
            * cbn [tm_queue]. apply HIO. intros i e Hi. unfold Gh' in Hi.
              destruct (nth_upd_cases G1 G2 (y, Both) (y, OnlyC) i _ Hi) as [(_ & Hix) | (_ & Hi')]; [discriminate Hix |].
              rewrite <- HG in Hi'. exact Hi'.
            * intros e t' h' o He Hee r' st' Hr'. destruct (HGb _ He) as [Heq | He']; [discriminate Heq |].
              destruct (HCLb _ Hr') as [Heq | Hr''].
              -- injection Heq as -> ->. exact (st_inv_both _ _ _ _ Hst e _ _ _ He' Hee r S1 Hr).
              -- exact (st_inv_both _ _ _ _ Hst e _ _ _ He' Hee r' st' Hr'').
            * intros e He. destruct (HGb _ He) as [Heq | He']; [discriminate Heq |].
              destruct (st_inv_d _ _ _ _ Hst e He') as (r' & Hr' & He'').
              destruct (HCLf _ Hr') as [Heq | Hr'']; [discriminate Heq |]. exists r'. split; [exact Hr'' | exact He''].
            * intros e t' h' o He Hee. destruct (HGb _ He) as [Heq | He']; [discriminate Heq |].
              destruct (st_inv_n _ _ _ _ Hst e _ _ _ He' Hee) as (r' & st' & Hr' & H1 & H2 & H3).
              destruct (HCLf _ Hr') as [Heq | Hr''].
              -- injection Heq as -> ->. exists r, S2. split; [exact HrCL' |]. split; [exact H1 |]. split; [discriminate | exact H3].
              -- exists r', st'. split; [exact Hr'' | auto].
            * intros e t' h' o rr' He Hee r' st' Hr' Hk. destruct (HGb _ He) as [Heq | He']; [discriminate Heq |].
              destruct (HCLb _ Hr') as [Heq | Hr''].
              -- injection Heq as -> ->. exfalso. unfold rkM in Hk. injection Hk as Ht Hh0. subst t' h'.
                 destruct (Hyuniq e Both o rr' He' Hee) as (-> & _).
                 pose proof (nodup_status _ _ _ _ (ev_nodup _ _ _ Hev') He HyG'). discriminate.
              -- exact (st_res_both _ _ _ _ Hst e _ _ _ _ He' Hee r' st' Hr'' Hk).
            * intros e He. destruct (HGb _ He) as [Heq | He'].
              -- injection Heq as ->. exists r. split; [exact HrCL' | exact Hkeep].
              -- destruct (st_res_c _ _ _ _ Hst e He') as (r' & Hr' & He'').
                 destruct (HCLf _ Hr') as [Heq | Hr'']; [discriminate Heq |]. exists r'. split; [exact Hr'' | exact He''].
            * intros e t' h' o rr' He Hee. destruct (HGb _ He) as [Heq | He']; [discriminate Heq |].
              destruct (st_res_n _ _ _ _ Hst e _ _ _ _ He' Hee) as (r' & Hr' & He'').
              destruct (HCLf _ Hr') as [Heq | Hr'']; [discriminate Heq |]. exists r'. split; [exact Hr'' | exact He''].
            * intros r' st' Hr'. destruct (HCLb _ Hr') as [Heq | Hr''].
              -- injection Heq as -> ->. exists x, Nei. split; [| exact Hex].
                 destruct (HGf _ HxG) as [Heq | H']; [discriminate Heq | exact H'].
              -- destruct (st_rec _ _ _ _ Hst r' st' Hr'') as (e & s & He & Hee).
                 destruct (HGf _ He) as [Heq | He'].
                 ++ injection Heq as -> ->. exists y, OnlyC. split; [exact HyG' | exact Hee].
                 ++ exists e, s. split; [exact He' | exact Hee].
          + exact Hcc'.
          + rewrite HQC, HG. apply proj_upd_same. reflexivity.
          + unfold Gh'. rewrite proj_mid_out by reflexivity. reflexivity.
          + exact Hpath'.
        - (* drop: the committed result of the copy-cat differs from [M]'s; the response is deleted *)
          exists Gh, CL', L, QD. split.
          2: { apply hist_drop; [exact Hh | exact Logic.I]. }
          constructor.
          + exact Hev.
          + constructor.
            * exact (st_kind _ _ _ _ Hst).
            * exact (st_IC _ _ _ _ Hst).
            * cbn [tm_queue]. apply HIO. auto.
            * intros e t' h' o He Hee r' st' Hr'.
              destruct (HCLb _ Hr') as [Heq | Hr''].
              -- injection Heq as -> ->. exact (st_inv_both _ _ _ _ Hst e _ _ _ He Hee r S1 Hr).
              -- exact (st_inv_both _ _ _ _ Hst e _ _ _ He Hee r' st' Hr'').
            * intros e He. destruct (st_inv_d _ _ _ _ Hst e He) as (r' & Hr' & He'').
              destruct (HCLf _ Hr') as [Heq | Hr'']; [discriminate Heq |]. exists r'. split; [exact Hr'' | exact He''].
            * intros e t' h' o He Hee.
              destruct (st_inv_n _ _ _ _ Hst e _ _ _ He Hee) as (r' & st' & Hr' & H1 & H2 & H3).
              destruct (HCLf _ Hr') as [Heq | Hr''].
              -- injection Heq as -> ->. exists r, S2. split; [exact HrCL' |]. split; [exact H1 |]. split; [discriminate | exact H3].
              -- exists r', st'. split; [exact Hr'' | auto].
            * intros e t' h' o rr' He Hee r' st' Hr' Hk.
              destruct (HCLb _ Hr') as [Heq | Hr''].
              -- injection Heq as -> ->. right. right. split; [reflexivity |].
                 unfold rkM in Hk. injection Hk as Ht Hh0. subst t' h'.
                 destruct (Hyuniq e Both o rr' He Hee) as (-> & _). exact Hdrop.
              -- exact (st_res_both _ _ _ _ Hst e _ _ _ _ He Hee r' st' Hr'' Hk).
            * intros e He. destruct (st_res_c _ _ _ _ Hst e He) as (r' & Hr' & He'').
              destruct (HCLf _ Hr') as [Heq | Hr'']; [discriminate Heq |]. exists r'. split; [exact Hr'' | exact He''].
            * intros e t' h' o rr' He Hee. destruct (st_res_n _ _ _ _ Hst e _ _ _ _ He Hee) as (r' & Hr' & He'').
              destruct (HCLf _ Hr') as [Heq | Hr'']; [discriminate Heq |]. exists r'. split; [exact Hr'' | exact He''].
            * intros r' st' Hr'. destruct (HCLb _ Hr') as [Heq | Hr''].
              -- injection Heq as -> ->. exists x, Nei. split; [exact HxG | exact Hex].
              -- exact (st_rec _ _ _ _ Hst r' st' Hr'').
          + exact Hcc'.
          + exact HQC.
          + exact HQD.
          + exact Hpath'.
      Qed.

    End Inner.

    (** *** The simulation and its conclusion *)

    Section Main.
      Context {F G : RelaxedSig.t} (VF : LTS F) (v0 : State VF) (M : RelaxedModuleImpl F G).

      Abbreviation X := (ModLTS VF (@idF F)).

      Lemma inner_exec q evs q1 :
        module_execution_tagged VF (@idF F) q evs q1 ->
        forall us, evs = map (@UnderlayEvent F F) us ->
        forall Gh CL L u (P : CallPool G) QC QD U sC,
          Inv VF v0 Gh CL L u q P QC QD U -> Hist M L u sC P QD U ->
          exists Gh' CL' L' u' QD', Inv VF v0 Gh' CL' L' u' q1 P QC QD' U /\ Hist M L' u' sC P QD' U.
      Proof.
        induction 1 as [q | q q2 q3 me evs Hstep Hex IH]; intros us Hus Gh CL L u P QC QD U sC HI HH.
        - exists Gh, CL, L, u, QD. split; assumption.
        - destruct us as [| e us]; [discriminate Hus |]. cbn in Hus. injection Hus as Hme Hus.
          subst me.
          remember (@UnderlayEvent F F e) as me eqn:Hme.
          destruct Hstep as [t h op q0 pool Q used trace ret Hcf Hprod Hfr | cand σ σ' Pcc Qcc Qcc' Ucc Hsel Hlts
                            | t h op ret q0 pool pool' Q used Hfin Hdone]; try discriminate Hme.
          destruct (select_frontier_tagged_split _ _ _ Hsel) as (pre & post & HQ & HQ' & Hcr).
          assert (Hin : In cand Qcc) by (rewrite HQ; apply in_elt).
          destruct (cc_queue (i_cc _ _ _ _ _ _ _ _ _ _ _ HI) cand Hin) as (r & st & Hr & [(-> & ->) | (-> & Hst01)]).
          + destruct (inner_inv VF v0 M Gh CL L u σ Pcc Qcc Ucc P QC QD U sC r pre post σ' HI HH Hr HQ Hcr Hlts)
              as (Gh' & CL' & L' & QD' & HI' & HH').
            rewrite <- HQ' in HI'. exact (IH us Hus Gh' CL' L' _ P QC QD' U sC HI' HH').
          + destruct (inner_res VF v0 M Gh CL L u σ Pcc Qcc Ucc P QC QD U sC r st pre post σ' HI HH Hr Hst01 HQ Hcr Hlts)
              as (Gh' & CL' & L' & QD' & HI' & HH').
            rewrite <- HQ' in HI'. exact (IH us Hus Gh' CL' L' _ P QC QD' U sC HI' HH').
      Qed.

      Lemma over_inj {E1 E2 : RelaxedSig.t} (a b : ThreadEvent E2) : @OverlayEvent E1 E2 a = OverlayEvent b -> a = b.
      Proof. intros H. injection H. auto. Qed.

      Lemma outer_underlay Gh CL L u q q' (P : CallPool G) QC QC' QD U sC cand :
        Inv VF v0 Gh CL L u q P QC QD U -> Hist M L u sC P QD U ->
        select_frontier_tagged cand QC QC' -> mod_step VF (@idF F) (untag (ts_event cand)) q q' ->
        exists Gh' CL' L' u' QD', Inv VF v0 Gh' CL' L' u' q' P QC' QD' U /\ Hist M L' u' sC P QD' U.
      Proof.
        intros HI HH Hsel (us & q1 & Hinner & Hlast).
        destruct (inner_exec _ _ _ Hinner us eq_refl Gh CL L u P QC QD U sC HI HH) as (Gh1 & CL1 & L1 & u1 & QD1 & HI1 & HH1).
        destruct (select_frontier_tagged_split _ _ _ Hsel) as (pre & post & HQ & HQ' & Hcr).
        pose proof (i_QC _ _ _ _ _ _ _ _ _ _ _ HI1) as HQC1.
        remember (@OverlayEvent F F (untag (ts_event cand))) as me eqn:Hme.
        destruct Hlast as [t h op σ Pcc Qcc Ucc trace ret Hcf Hprod Hfr | cand' σ σ' Pcc Qcc Qcc' Ucc Hsel' Hlts
                          | t h op ret σ Pcc Pcc' Qcc Ucc Hfin Hdone]; [| discriminate Hme |].
        - apply over_inj in Hme.
          destruct (cc_invoke_step VF v0 Gh1 CL1 L1 u1 σ Pcc Qcc Ucc P QC QD1 U cand pre post t h op trace ret
                      HI1 HQ Hcr (eq_sym Hme) Hcf Hprod Hfr) as (Gh2 & CL2 & HI2).
          rewrite <- HQ' in HI2. exists Gh2, CL2, L1, u1, QD1. split; assumption.
        - apply over_inj in Hme.
          destruct (cc_return_step VF v0 Gh1 CL1 L1 u1 σ Pcc Pcc' Qcc Ucc P QC QD1 U cand pre post t h op ret
                      HI1 HQ Hcr (eq_sym Hme) Hfin Hdone) as (Gh2 & CL2 & HI2).
          rewrite <- HQ' in HI2. exists Gh2, CL2, L1, u1, QD1. split; assumption.
      Qed.

      Lemma sim C evs C' :
        module_execution_tagged X M C evs C' ->
        forall Gh CL L u QD sC,
          Inv VF v0 Gh CL L u (tm_lts_state C) (tm_calls C) (tm_queue C) QD (tm_used_underlay C) ->
          Hist M L u sC (tm_calls C) QD (tm_used_underlay C) ->
          exists Gh' CL' L' u' QD',
            Inv VF v0 Gh' CL' L' u' (tm_lts_state C') (tm_calls C') (tm_queue C') QD' (tm_used_underlay C') /\
            Hist M L' u' (sC ++ overlay_events evs) (tm_calls C') QD' (tm_used_underlay C').
      Proof.
        induction 1 as [C | C1 C2 C3 me evs Hstep Hex IH]; intros Gh CL L u QD sC HI HH.
        - exists Gh, CL, L, u, QD. rewrite app_nil_r. split; assumption.
        - rewrite overlay_events_cons, app_assoc.
          destruct Hstep as [t h op q P QC U trace ret Hcf Hprod Hfr | cand q q' P QC QC' U Hsel Hlts
                            | t h op ret q P P' QC U Hfin Hdone]; cbn in HI, HH |- *.
          + destruct (m_invoke_step VF v0 M Gh CL L u q P QC QD U sC t h op trace ret HI HH Hcf Hprod Hfr) as (HI' & HH').
            exact (IH _ _ _ _ _ _ HI' HH').
          + destruct (outer_underlay Gh CL L u q q' P QC QC' QD U sC cand HI HH Hsel Hlts)
              as (Gh' & CL' & L' & u' & QD' & HI' & HH').
            rewrite app_nil_r. exact (IH _ _ _ _ _ _ HI' HH').
          + destruct (m_return_step VF v0 M Gh CL L u q P P' QC QD U sC t h op ret HI HH Hfin Hdone) as (HI' & HH').
            exact (IH _ _ _ _ _ _ HI' HH').
      Qed.

      (** The underlay trace of the direct run is a [ccimg] of the [VF]
          path along a key relation that is functional and injective within
          a thread. *)
      Theorem core_absorb s :
        MTraces X M (initial_tagged_module VF v0) s ->
        exists (Rk : CallKey F -> handle F -> Prop) u devs D,
          (forall k h1 h2, Rk k h1 -> Rk k h2 -> h1 = h2) /\
          (forall k1 k2 h, Rk k1 h -> Rk k2 h -> fst k1 = fst k2 -> k1 = k2) /\
          LPaths VF v0 u /\ ccimg Rk u (ViewLHL.underlay_events devs) /\
          module_execution_tagged (FreeLTS F) M (initial_tagged_module (FreeLTS F) tt) devs D /\
          overlay_events devs = s.
      Proof.
        intros (evs & C & Hex & Hov).
        destruct (sim _ _ _ Hex [] [] [] [] [] [] (inv_init VF v0) (hist_init M))
          as (Gh & CL & L & u & QD & HI & (devs & Hd & Hdo & Himg)).
        destruct HI as [_ _ Hcc _ _ Hpath].
        exists (InL L), u, devs, (Dcfg (tm_calls C) QD (tm_used_underlay C)).
        split; [| split; [| split; [| split; [| split]]]].
        - intros k h1 h2 H1 H2.
          destruct (cc_Lback Hcc k h1 H1) as (r1 & st1 & Hr1 & -> & -> & _).
          destruct (cc_Lback Hcc _ h2 H2) as (r2 & st2 & Hr2 & Hk & -> & _).
          pose proof (cc_ckeys Hcc r1 st1 r2 st2 Hr1 Hr2 Hk) as E. exact (f_equal snd E).
        - intros k1 k2 h H1 H2 Ht.
          destruct (cc_Lback Hcc k1 h H1) as (r1 & st1 & Hr1 & -> & -> & _).
          destruct (cc_Lback Hcc k2 _ H2) as (r2 & st2 & Hr2 & -> & Hh & _).
          assert (Hk : rkM r1 = rkM r2) by (unfold rkM; cbn in Ht; rewrite Ht, Hh; reflexivity).
          destruct (rec_same _ _ _ _ _ (cc_keys Hcc) Hr1 Hr2 Hk) as (-> & _). reflexivity.
        - exists (tm_lts_state (tm_lts_state C)). exact Hpath.
        - exact Himg.
        - exact Hd.
        - rewrite Hdo. exact Hov.
      Qed.
    End Main.
  End Simulation.

  (** ** Absorption *)

  (** The closure-free core: every composite overlay trace is the
      overlay trace of an execution of [M] over the chaos LTS whose
      underlay trace is a [ccimg Rk] image of a path of [VF] from [v0],
      along a key relation [Rk] that is functional and injective within a
      thread. *)
  Definition CoreAbsorb {F G : RelaxedSig.t} (VF : LTS F) (v0 : State VF) (M : RelaxedModuleImpl F G) : Prop :=
    forall s, MTraces (ModLTS VF (@idF F)) M (initial_tagged_module VF v0) s ->
      exists (Rk : CallKey F -> RelaxedSig.handle F -> Prop) u evs c,
        (forall k h1 h2, Rk k h1 -> Rk k h2 -> h1 = h2) /\
        (forall k1 k2 h, Rk k1 h -> Rk k2 h -> fst k1 = fst k2 -> k1 = k2) /\
        LPaths VF v0 u /\ ccimg Rk u (ViewLHL.underlay_events evs) /\
        module_execution_tagged (FreeLTS F) M (initial_tagged_module (FreeLTS F) tt) evs c /\
        overlay_events evs = s.

  (** [CoreAbsorb] holds for every [VF], [v0] and [M]. *)
  Theorem core_absorb_holds {F G : RelaxedSig.t} (VF : LTS F) (v0 : State VF) (M : RelaxedModuleImpl F G) :
    CoreAbsorb VF v0 M.
  Proof. intros s Hs. exact (Simulation.core_absorb VF v0 M s Hs). Qed.

  (** [CCClosed] turns [CoreAbsorb] into the absorption inclusion. *)
  Lemma absorb_of_core_at {F G : RelaxedSig.t} (VF : LTS F) (v0 : State VF) (M : RelaxedModuleImpl F G) :
    CoreAbsorb VF v0 M -> CCClosed VF v0 ->
    forall s, MTraces (ModLTS VF (@idF F)) M (initial_tagged_module VF v0) s -> MTraces VF M v0 s.
  Proof.
    intros Hcore Hcc s Hs.
    destruct (Hcore s Hs) as (Rk & u & evs & c & Hf & Hi & Hu & Himg & Hex & Hov).
    apply (proj2 (mtraces_free VF M v0 s)). exists evs, c. split; [exact Hex |]. split; [| exact Hov].
    exact (Hcc Rk u _ Hf Hi Hu Himg).
  Qed.

  Theorem absorb_of_core :
    (forall (F G : RelaxedSig.t) (VF : LTS F) (v0 : State VF) (M : RelaxedModuleImpl F G), CoreAbsorb VF v0 M) ->
    forall (F G : RelaxedSig.t) (VF : LTS F) (v0 : State VF) (M : RelaxedModuleImpl F G) s,
      CCClosed VF v0 ->
      MTraces (ModLTS VF (@idF F)) M (@initial_tagged_module F F VF v0) s ->
      MTraces VF M v0 s.
  Proof.
    intros Hcore F G VF v0 M s Hcc Hs. exact (absorb_of_core_at VF v0 M (Hcore F G VF v0 M) Hcc s Hs).
  Qed.

  (** Absorption: for every [CCClosed] underlay [VF] and every module
      [M], every overlay trace of [M] over the copy-cat run over [VF] is
      an overlay trace of [M] over [VF]. *)
  Theorem absorb {F G : RelaxedSig.t} (VF : LTS F) (v0 : State VF) (M : RelaxedModuleImpl F G) s :
    CCClosed VF v0 ->
    MTraces (ModLTS VF (@idF F)) M (initial_tagged_module VF v0) s -> MTraces VF M v0 s.
  Proof. intros Hcc. exact (absorb_of_core_at VF v0 M (core_absorb_holds VF v0 M) Hcc s). Qed.

  (** The absorption equation, for every [CCClosed] underlay. *)
  Corollary absorb_iff {F G : RelaxedSig.t} (VF : LTS F) (v0 : State VF) (M : RelaxedModuleImpl F G) s :
    CCClosed VF v0 ->
    (MTraces (ModLTS VF idF) M (initial_tagged_module VF v0) s <-> MTraces VF M v0 s).
  Proof.
    intros Hcl. split; [exact (absorb VF v0 M s Hcl) | exact (unabsorb VF v0 M s)].
  Qed.

  (** ** Relaxed vertical composition over a [CCClosed] middle layer

      If [M] (over [VE]) copy-cat-refines [VF] and [N] (over [VF])
      copy-cat-refines [VG], then [N] run over the module [M] (the
      semantic composite [ModLTS VE M]) copy-cat-refines [VG].  This is
      the fixed-underlay analogue of the first rule of Prop.
      [prop:vertical-composition]: [N] is verified over the presentation
      [VF] itself, and [CCClosed VF v0] lets [N] run over every module
      that copy-cat-refines [VF].  [verimpl_vcomp] below is the rule for
      the judgement that quantifies over every underlay implementation. *)

  Theorem rcomplin_vcomp_core {E F G : RelaxedSig.t}
      (VE : LTS E) (σ0 : State VE) (VF : LTS F) (v0 : State VF) (VG : LTS G) (w0 : State VG)
      (M : RelaxedModuleImpl E F) (N : RelaxedModuleImpl F G) :
    CoreAbsorb VF v0 N -> CCClosed VF v0 ->
    RCompLin M VE σ0 VF v0 -> RCompLin N VF v0 VG w0 ->
    RCompLin N (ModLTS VE M) (initial_tagged_module VE σ0) VG w0.
  Proof.
    intros Hcore Hcc HM HN.
    apply (complin_mono_under N _ (ModLTS VF idF) _ (initial_tagged_module VF v0)).
    - intros u Hu. apply modlts_paths in Hu. apply modlts_paths. exact (HM u Hu).
    - intros s Hs. apply HN. exact (absorb_of_core_at VF v0 N Hcore Hcc s Hs).
  Qed.

  Theorem rcomplin_vcomp {E F G : RelaxedSig.t}
      (VE : LTS E) (σ0 : State VE) (VF : LTS F) (v0 : State VF) (VG : LTS G) (w0 : State VG)
      (M : RelaxedModuleImpl E F) (N : RelaxedModuleImpl F G) :
    CCClosed VF v0 ->
    RCompLin M VE σ0 VF v0 ->
    RCompLin N VF v0 VG w0 ->
    RCompLin N (ModLTS VE M) (initial_tagged_module VE σ0) VG w0.
  Proof.
    intros Hcl. exact (rcomplin_vcomp_core VE σ0 VF v0 VG w0 M N (core_absorb_holds VF v0 N) Hcl).
  Qed.

  (** ** Verified implementations over every underlay

      An underlay implementation of [VE] from [σ0] is an underlay [V]
      from [v] whose paths are copy-cat traces over [VE] from [σ0]
      ([LPaths V v ⊆ RTraces VE σ0]).  [VerImpl M VE σ0 VF v0] is the
      copy-cat form of the judgement ⊨ M : ν_E → ν_F of the paper:
      over every underlay implementation of [VE], every overlay trace
      of [M] is a copy-cat trace over [VF] from [v0]. *)

  Definition VerImpl {E F : RelaxedSig.t} (M : RelaxedModuleImpl E F)
      (VE : LTS E) (σ0 : State VE) (VF : LTS F) (v0 : State VF) : Prop :=
    forall (V : LTS E) (v : State V), (forall u, LPaths V v u -> RTraces VE σ0 u) -> RCompLin M V v VF v0.

  (** The copy-cat run over [VE] is an underlay implementation of
      [VE]. *)
  Lemma cc_impl {E : RelaxedSig.t} (VE : LTS E) (σ0 : State VE) :
    forall u, LPaths (ModLTS VE idF) (initial_tagged_module VE σ0) u -> RTraces VE σ0 u.
  Proof. intros u Hu. exact (proj1 (modlts_paths VE idF σ0 u) Hu). Qed.

  (** Prop. [prop:obs-refinement] as the inclusion that its proof
      gives: over every underlay implementation [V] of [VE], the
      overlay traces of [M] are overlay traces of [M] over the copy-cat
      run over [VE]. *)
  Theorem obs_refinement_cc {E F : RelaxedSig.t} (M : RelaxedModuleImpl E F)
      (VE : LTS E) (σ0 : State VE) (V : LTS E) (v : State V) :
    (forall u, LPaths V v u -> RTraces VE σ0 u) ->
    forall s, MTraces V M v s -> MTraces (ModLTS VE idF) M (initial_tagged_module VE σ0) s.
  Proof.
    intros HV. apply mtraces_mono. intros u Hu. exact (proj2 (modlts_paths VE idF σ0 u) (HV u Hu)).
  Qed.

  (** [ModLTS VE idF] is the largest underlay implementation of [VE]:
      its paths from [initial_tagged_module VE σ0] are exactly the
      copy-cat traces over [VE] from [σ0] ([modlts_paths]), so [V] from
      [v] is an underlay implementation of [VE] iff every path of [V]
      from [v] is a path of [ModLTS VE idF]. *)
  Lemma cc_impl_largest {E : RelaxedSig.t} (VE : LTS E) (σ0 : State VE) (V : LTS E) (v : State V) :
    (forall u, LPaths V v u -> RTraces VE σ0 u) <->
    (forall u, LPaths V v u -> LPaths (ModLTS VE idF) (initial_tagged_module VE σ0) u).
  Proof.
    split; intros H u Hu.
    - exact (proj2 (modlts_paths VE idF σ0 u) (H u Hu)).
    - exact (proj1 (modlts_paths VE idF σ0 u) (H u Hu)).
  Qed.

  (** [VerImpl] is [RCompLin] over the largest underlay implementation
      [ModLTS VE idF], for every [VE]: the copy-cat form of
      ν_E;cc_E;⟦M⟧ ⊆ ν_F;cc_F, with [VE] and [VF] the presentations of
      ν_E and ν_F. *)
  Theorem verimpl_cc_iff {E F : RelaxedSig.t} (M : RelaxedModuleImpl E F)
      (VE : LTS E) (σ0 : State VE) (VF : LTS F) (v0 : State VF) :
    VerImpl M VE σ0 VF v0 <-> RCompLin M (ModLTS VE idF) (initial_tagged_module VE σ0) VF v0.
  Proof.
    split.
    - intros H. exact (H _ _ (cc_impl VE σ0)).
    - intros H V v HV s Hs. apply H. exact (obs_refinement_cc M VE σ0 V v HV s Hs).
  Qed.

  (** Over a [CCClosed] [VE], the overlay traces of [M] over every
      underlay implementation of [VE] are overlay traces of [M] over
      [VE]. *)
  Corollary obs_refinement_absorb {E F : RelaxedSig.t} (M : RelaxedModuleImpl E F)
      (VE : LTS E) (σ0 : State VE) (V : LTS E) (v : State V) :
    CCClosed VE σ0 -> (forall u, LPaths V v u -> RTraces VE σ0 u) ->
    forall s, MTraces V M v s -> MTraces VE M σ0 s.
  Proof. intros Hcc HV s Hs. exact (absorb VE σ0 M s Hcc (obs_refinement_cc M VE σ0 V v HV s Hs)). Qed.

  (** cc;cc ⊆ cc over a [CCClosed] presentation: [absorb] at
      [M := idF].  [RelaxedHoareAbsorb.rtraces_unabsorb] is the
      converse. *)
  Corollary rtraces_absorb {F : RelaxedSig.t} (V : LTS F) (v0 : State V) s :
    CCClosed V v0 -> RTraces (ModLTS V idF) (initial_tagged_module V v0) s -> RTraces V v0 s.
  Proof. intros Hcc. exact (absorb V v0 idF s Hcc). Qed.

  (** Transitivity of copy-cat refinement into a [CCClosed]
      presentation (Lemma [lem:rlxlin-trans] in copy-cat form): if the
      paths of [W] from [w] are copy-cat traces over [V] from [v0], so
      are the copy-cat traces over [W]. *)
  Corollary rtraces_trans {F : RelaxedSig.t} (W : LTS F) (w : State W) (V : LTS F) (v0 : State V) :
    CCClosed V v0 -> (forall u, LPaths W w u -> RTraces V v0 u) ->
    forall s, RTraces W w s -> RTraces V v0 s.
  Proof. intros Hcc HW. exact (obs_refinement_absorb idF V v0 W w Hcc HW). Qed.

  (** [VerImpl] implies [RCompLin] over the presentation [VE] itself,
      for every [VE]. *)
  Theorem verimpl_rcomplin {E F : RelaxedSig.t} (M : RelaxedModuleImpl E F)
      (VE : LTS E) (σ0 : State VE) (VF : LTS F) (v0 : State VF) :
    VerImpl M VE σ0 VF v0 -> RCompLin M VE σ0 VF v0.
  Proof. intros H. apply complin_unabsorb. exact (H _ _ (cc_impl VE σ0)). Qed.

  (** Transfer: over a [CCClosed] [VE], a module verified over the
      presentation [VE] is verified over every underlay implementation
      of [VE]. *)
  Theorem rcomplin_verimpl {E F : RelaxedSig.t} (M : RelaxedModuleImpl E F)
      (VE : LTS E) (σ0 : State VE) (VF : LTS F) (v0 : State VF) :
    CCClosed VE σ0 -> RCompLin M VE σ0 VF v0 -> VerImpl M VE σ0 VF v0.
  Proof.
    intros Hcc HM V v HV s Hs. apply HM. exact (obs_refinement_absorb M VE σ0 V v Hcc HV s Hs).
  Qed.

  Corollary verimpl_iff {E F : RelaxedSig.t} (M : RelaxedModuleImpl E F)
      (VE : LTS E) (σ0 : State VE) (VF : LTS F) (v0 : State VF) :
    CCClosed VE σ0 -> (VerImpl M VE σ0 VF v0 <-> RCompLin M VE σ0 VF v0).
  Proof.
    intros Hcc. split; [exact (verimpl_rcomplin M VE σ0 VF v0) | exact (rcomplin_verimpl M VE σ0 VF v0 Hcc)].
  Qed.

  (** Underlay implementations from relaxed linearizability: an LTS
      whose paths are prefixes of complete, well-formed traces that are
      relaxed-linearizable to [seq_legal δ s0] under the
      semi-independence relation of [E] ([ViewLHL.rl_prefix]) is an
      underlay implementation of [EI δ] from [(s0, [])]
      ([RelaxedGSimSetRelLin.rl_prefix_rtraces_ei]). *)
  Corollary rl_prefix_impl {E : RelaxedSig.t} {St : Type}
      (δ : St -> forall o : Sig.op (RelaxedSig.effect E), Sig.ar o -> St -> Prop) (s0 : St)
      (V : LTS E) (v : State V) :
    (forall u, LPaths V v u -> ViewLHL.rl_prefix (RelaxedHoareSpec.seq_legal δ s0) u) ->
    forall u, LPaths V v u -> RTraces (RelaxedHoareSpec.EI δ) (s0, []) u.
  Proof.
    intros HV u Hu. exact (RelaxedGSimSetRelLin.rl_prefix_rtraces_ei δ s0 u (HV u Hu)).
  Qed.

  (** The semantic layering of a verified module over an underlay
      implementation of [VE] is an underlay implementation of [VF]. *)
  Theorem verimpl_layer {E F : RelaxedSig.t} (M : RelaxedModuleImpl E F)
      (VE : LTS E) (σ0 : State VE) (VF : LTS F) (v0 : State VF) :
    VerImpl M VE σ0 VF v0 ->
    forall (V : LTS E) (v : State V), (forall u, LPaths V v u -> RTraces VE σ0 u) ->
      forall u, LPaths (ModLTS V M) (initial_tagged_module V v) u -> RTraces VF v0 u.
  Proof.
    intros HM V v HV u Hu. exact (HM V v HV u (proj1 (modlts_paths V M v u) Hu)).
  Qed.

  (** Prop. [prop:vertical-composition], first rule, in copy-cat form:
      if [M] is verified from [VE] to [VF] and [N] from [VF] to [VG],
      then [N] run over [M] run over every underlay implementation of
      [VE] copy-cat-refines [VG].  No closure hypothesis. *)
  Theorem verimpl_vcomp {E F G : RelaxedSig.t} (M : RelaxedModuleImpl E F) (N : RelaxedModuleImpl F G)
      (VE : LTS E) (σ0 : State VE) (VF : LTS F) (v0 : State VF) (VG : LTS G) (w0 : State VG) :
    VerImpl M VE σ0 VF v0 -> VerImpl N VF v0 VG w0 ->
    forall (V : LTS E) (v : State V), (forall u, LPaths V v u -> RTraces VE σ0 u) ->
      RCompLin N (ModLTS V M) (initial_tagged_module V v) VG w0.
  Proof.
    intros HM HN V v HV.
    exact (HN (ModLTS V M) (initial_tagged_module V v) (verimpl_layer M VE σ0 VF v0 HM V v HV)).
  Qed.

  (** Monotonicity in the copy-cat traces of both specifications. *)
  Theorem verimpl_mono {E F : RelaxedSig.t} (M : RelaxedModuleImpl E F)
      (VE VE' : LTS E) (σ0 : State VE) (σ0' : State VE') (VF VF' : LTS F) (v0 : State VF) (v0' : State VF') :
    (forall u, RTraces VE' σ0' u -> RTraces VE σ0 u) ->
    (forall u, RTraces VF v0 u -> RTraces VF' v0' u) ->
    VerImpl M VE σ0 VF v0 -> VerImpl M VE' σ0' VF' v0'.
  Proof.
    intros HE HF HM V v HV s Hs. apply HF. apply (HM V v); [| exact Hs]. intros u Hu. exact (HE u (HV u Hu)).
  Qed.

  (** Prop. [prop:vertical-composition], second rule, in copy-cat form:
      ν'_E ⊑ ν_E is [LPaths VE' σ0' ⊆ RTraces VE σ0] and ν_F ⊑ ν'_F is
      [LPaths VF v0 ⊆ RTraces VF' v0'], for [CCClosed] [VE] and [VF']. *)
  Theorem verimpl_conseq {E F : RelaxedSig.t} (M : RelaxedModuleImpl E F)
      (VE VE' : LTS E) (σ0 : State VE) (σ0' : State VE') (VF VF' : LTS F) (v0 : State VF) (v0' : State VF') :
    CCClosed VE σ0 -> CCClosed VF' v0' ->
    (forall u, LPaths VE' σ0' u -> RTraces VE σ0 u) ->
    (forall u, LPaths VF v0 u -> RTraces VF' v0' u) ->
    VerImpl M VE σ0 VF v0 -> VerImpl M VE' σ0' VF' v0'.
  Proof.
    intros HccE HccF HE HF. apply verimpl_mono.
    - exact (rtraces_trans VE' σ0' VE σ0 HccE HE).
    - exact (rtraces_trans VF v0 VF' v0' HccF HF).
  Qed.

  (** ** [CCClosed] beyond effect-at-invocation

      An LTS is handle-blind when its steps do not depend on the handle
      of the event.  A handle-blind LTS whose response steps leave the
      state unchanged is [CCClosed] from every state: renaming preserves
      every step, and a deleted response is a self-loop. *)

  Definition HandleBlind {F : RelaxedSig.t} (V : LTS F) : Prop :=
    (forall t h h' op v v',
       Step V (Build_ThreadEvent t (@InvEv F h op)) v v' -> Step V (Build_ThreadEvent t (@InvEv F h' op)) v v') /\
    (forall t h h' op (r : Sig.ar op) v v',
       Step V (Build_ThreadEvent t (@ResEv F h op r)) v v' -> Step V (Build_ThreadEvent t (@ResEv F h' op r)) v v').

  Lemma blind_resloop_path {F : RelaxedSig.t} (V : LTS F) :
    HandleBlind V -> (forall e v v', is_res e -> Step V e v v' -> v' = v) ->
    forall Rk u u', ccimg Rk u u' -> forall v v', vf_path V v u v' -> LPaths V v u'.
  Proof.
    intros [Hi Hr] Hloop Rk u u' Himg.
    induction Himg as [| e h u u' Hk Hc IH | e u u' Hres Hc IH]; intros v v' Hp.
    - exists v. constructor.
    - inversion Hp as [| ? ? v1 ? ? Hs Hp']; subst.
      destruct (IH _ _ Hp') as (v'' & Hp''). exists v''. econstructor; [| exact Hp''].
      destruct e as [t [h0 o | h0 o r]]; cbn.
      + exact (Hi _ _ _ _ _ _ Hs).
      + exact (Hr _ _ _ _ _ _ _ Hs).
    - inversion Hp as [| ? ? v1 ? ? Hs Hp']; subst.
      rewrite (Hloop _ _ _ Hres Hs) in Hp'. exact (IH _ _ Hp').
  Qed.

  Theorem blind_resloop_ccclosed {F : RelaxedSig.t} (V : LTS F) (v0 : State V) :
    HandleBlind V -> (forall e v v', is_res e -> Step V e v v' -> v' = v) -> CCClosed V v0.
  Proof.
    intros Hb Hl Rk u u' _ _ (v' & Hp) Himg. exact (blind_resloop_path V Hb Hl Rk u u' Himg v0 v' Hp).
  Qed.

  (** ** The two clauses of [CCClosed]

      [RenameClosed V v0]: the paths of [V] from [v0] are closed under
      renaming the handle of every event along every key relation that
      is functional and injective within a thread, with no deletion.
      [DelClosed V v0]: the paths of [V] from [v0] are closed under
      deleting responses ([ccimg] along the identity key relation).
      [ccclosed_iff]: [CCClosed V v0] is their conjunction, since every
      [ccimg Rk] image factors as a deletion followed by a renaming
      ([ccimg_factor]).  [DelClosed V v0] is closure of the paths of [V]
      under the del(·) of Def. [def:underlay-model]. *)

  Definition RenameClosed {F : RelaxedSig.t} (V : LTS F) (v0 : State V) : Prop :=
    forall (Rk : CallKey F -> RelaxedSig.handle F -> Prop) u u',
      (forall k h1 h2, Rk k h1 -> Rk k h2 -> h1 = h2) ->
      (forall k1 k2 h, Rk k1 h -> Rk k2 h -> fst k1 = fst k2 -> k1 = k2) ->
      LPaths V v0 u ->
      Forall2 (fun e e' => exists h, Rk (te_key e) h /\ e' = rehandle h e) u u' ->
      LPaths V v0 u'.

  Definition DelClosed {F : RelaxedSig.t} (V : LTS F) (v0 : State V) : Prop :=
    forall u u', LPaths V v0 u -> ccimg (fun (k : CallKey F) h => h = snd k) u u' -> LPaths V v0 u'.

  Lemma rehandle_self {F : RelaxedSig.t} (e : ThreadEvent F) : rehandle (snd (te_key e)) e = e.
  Proof. destruct e as [t [h o | h o r]]; reflexivity. Qed.

  Lemma forall2_ccimg {F : RelaxedSig.t} (Rk : CallKey F -> RelaxedSig.handle F -> Prop) u u' :
    Forall2 (fun e e' => exists h, Rk (te_key e) h /\ e' = rehandle h e) u u' -> ccimg Rk u u'.
  Proof.
    induction 1 as [| e e' u u' (h & Hk & ->) _ IH]; [constructor | exact (ccimg_keep Rk e h u u' Hk IH)].
  Qed.

  Lemma ccimg_factor {F : RelaxedSig.t} (Rk : CallKey F -> RelaxedSig.handle F -> Prop) u u' :
    ccimg Rk u u' ->
    exists u1, ccimg (fun (k : CallKey F) h => h = snd k) u u1 /\
               Forall2 (fun e e' => exists h, Rk (te_key e) h /\ e' = rehandle h e) u1 u'.
  Proof.
    induction 1 as [| e h u u' Hk _ (u1 & H1 & H2) | e u u' Hres _ (u1 & H1 & H2)].
    - exists []. split; constructor.
    - exists (e :: u1). split.
      + pose proof (ccimg_keep (fun (k : CallKey F) h => h = snd k) e (snd (te_key e)) u u1 eq_refl H1) as H.
        rewrite rehandle_self in H. exact H.
      + constructor; [exists h; split; [exact Hk | reflexivity] | exact H2].
    - exists u1. split; [exact (ccimg_drop _ e u u1 Hres H1) | exact H2].
  Qed.

  Theorem ccclosed_iff {F : RelaxedSig.t} (V : LTS F) (v0 : State V) :
    CCClosed V v0 <-> RenameClosed V v0 /\ DelClosed V v0.
  Proof.
    split.
    - intros Hcc. split.
      + intros Rk u u' Hf Hi Hu Hr. exact (Hcc Rk u u' Hf Hi Hu (forall2_ccimg Rk u u' Hr)).
      + intros u u' Hu Hc. apply (Hcc (fun (k : CallKey F) h => h = snd k) u u'); [| | exact Hu | exact Hc].
        * intros k h1 h2 -> ->. reflexivity.
        * intros [t1 h1] [t2 h2] h E1 E2 Et. cbn in *. subst. reflexivity.
    - intros [Hren Hdel] Rk u u' Hf Hi Hu Hc.
      destruct (ccimg_factor Rk u u' Hc) as (u1 & H1 & H2).
      exact (Hren Rk u1 u' Hf Hi (Hdel u u1 Hu H1) H2).
  Qed.

  (** Every LTS whose response steps leave the state unchanged is
      [DelClosed] from every state. *)
  Theorem resloop_delclosed {F : RelaxedSig.t} (V : LTS F) (v0 : State V) :
    (forall e v v', is_res e -> Step V e v v' -> v' = v) -> DelClosed V v0.
  Proof.
    intros Hloop u u' (v' & Hp) Hc. revert v0 v' Hp.
    induction Hc as [| e h u u' Hk _ IH | e u u' Hres _ IH]; intros v v' Hp.
    - exists v. constructor.
    - assert (Hh : h = snd (te_key e)) by exact Hk. rewrite Hh, rehandle_self.
      inversion Hp as [| ? ? v1 ? ? Hs Hp']; subst.
      destruct (IH _ _ Hp') as (v'' & Hp''). exists v''. econstructor; [exact Hs | exact Hp''].
    - inversion Hp as [| ? ? v1 ? ? Hs Hp']; subst.
      rewrite (Hloop _ _ _ Hres Hs) in Hp'. exact (IH _ _ Hp').
  Qed.

  (** ** Absorption needs both clauses of [CCClosed]

      [RenAllClosed V v0]: the paths of [V] from [v0] are closed under
      renaming the handle of every event along every key relation, with
      no deletion.  Every handle-blind LTS is [RenAllClosed]
      ([handleblind_path]), and [RenAllClosed] implies [RenameClosed]
      ([renall_rename]). *)

  Definition RenAllClosed {F : RelaxedSig.t} (V : LTS F) (v0 : State V) : Prop :=
    forall (Rk : CallKey F -> RelaxedSig.handle F -> Prop) u u',
      LPaths V v0 u ->
      Forall2 (fun e e' => exists h, Rk (te_key e) h /\ e' = rehandle h e) u u' ->
      LPaths V v0 u'.

  Lemma handleblind_path {F : RelaxedSig.t} (V : LTS F) : HandleBlind V ->
    forall v u v' u', vf_path V v u v' ->
      Forall2 (fun e e' => exists h, e' = rehandle h e) u u' -> vf_path V v u' v'.
  Proof.
    intros [Hi Hr] v u v' u' Hp. revert u'.
    induction Hp as [v | v e v1 u v' Hs Hp IH]; intros u' Hf; inversion Hf as [| ? e' ? u'' He Hf']; subst.
    - constructor.
    - destruct He as (h & ->). econstructor; [| exact (IH _ Hf')].
      destruct e as [t [h0 o | h0 o r]]; cbn.
      + exact (Hi _ _ _ _ _ _ Hs).
      + exact (Hr _ _ _ _ _ _ _ Hs).
  Qed.

  (** [NeedsDeletion]: a handle-blind, [RenAllClosed] underlay for which
      absorption fails.  The failure comes from a response that the
      copy-cat receives from [VF1] and never delivers, because the module
      committed another result for the call at its invocation.  This is
      the Coq counterpart of Remark [rem:fsim-pending]: the paper's
      example uses an assertion and two threads, this one divergence and
      one thread.  It runs in the complete-summary module semantics: a
      local summary of a method is a complete run of its body
      ([program_produces_tagged]), and every complete run of bump's body
      receives [true] from its call.

      - [VF1]: one operation with result [bool]; at most one pending call
        (state [true] = busy); every response carries [false].
      - [M1]: overlay operation [true] ("bump") calls the underlay and
        continues on the answer [true] (it diverges on [false]); overlay
        operation [false] ("peek") is the copy-cat body.
      - [s1 = Inv(t1, 0, bump); Inv(t1, 1, peek); Res(t1, 1, peek, false)].
      - Over [ModLTS VF1 idF] ([composite_s1]): the inner copy-cat
        forwards bump's call, receives [false] from [VF1] and keeps it
        (bump committed [true]), so [VF1] is free again and peek runs.
      - Directly over [VF1] ([direct_not_s1]): bump's invocation precedes
        peek's (same thread, empty semi-independence), and [VF1] stays
        busy, since bump accepts the response [true] and [VF1] answers
        [false]. *)

  Module NeedsDeletion.

    Definition FE : Sig.t := {| Sig.op := unit; Sig.ar := fun _ => bool |}.
    Definition GE : Sig.t := {| Sig.op := bool; Sig.ar := fun _ => bool |}.
    Definition F1 : RelaxedSig.t := RelaxedSig.sc FE nat.
    Definition G1 : RelaxedSig.t := RelaxedSig.sc GE nat.

    Definition vf_step (e : ThreadEvent F1) (v v' : bool) : Prop :=
      match te_ev F1 e with
      | InvEv _ _ => v = false /\ v' = true
      | ResEv _ _ r => v = true /\ (r : bool) = false /\ v' = false
      end.

    Definition VF1 : LTS F1 := {| State := bool; Step := vf_step; Error := fun _ _ => False |}.

    (** [VF1] is handle-blind and closed under every handle renaming. *)

    Lemma vf1_handleblind : HandleBlind VF1.
    Proof. split; intros; exact H. Qed.

    Lemma vf1_ren_closed v0 : RenAllClosed VF1 v0.
    Proof.
      intros Rk u u' (v' & Hp) Hf. exists v'. apply (handleblind_path VF1 vf1_handleblind _ _ _ _ Hp).
      eapply Forall2_impl; [| exact Hf]. intros e e' (h & _ & ->). exists h. reflexivity.
    Qed.

    Abbreviation t1 := 1%positive.

    (** [VF1] is not closed under deleting a response. *)
    Lemma vf1_not_ccclosed : ~ CCClosed VF1 false.
    Proof.
      intros Hcc.
      set (Rk := fun (k : CallKey F1) (h : nat) => h = snd k).
      set (u := [Build_ThreadEvent t1 (@InvEv F1 0 tt); Build_ThreadEvent t1 (@ResEv F1 0 tt false);
                 Build_ThreadEvent t1 (@InvEv F1 1 tt)]).
      set (u' := [Build_ThreadEvent t1 (@InvEv F1 0 tt); Build_ThreadEvent t1 (@InvEv F1 1 tt)]).
      destruct (Hcc Rk u u') as (v & Hp).
      - intros k h1 h2 H1 H2. unfold Rk in H1, H2. subst. reflexivity.
      - intros [ta a] [tb b] h Ha Hb Ht. unfold Rk in Ha, Hb. cbn in *. subst. reflexivity.
      - exists true. unfold u.
        econstructor; [split; reflexivity |].
        econstructor; [split; [reflexivity | split; reflexivity] |].
        econstructor; [split; reflexivity | constructor].
      - unfold u, u'.
        change (Build_ThreadEvent t1 (@InvEv F1 0 tt)) with (@rehandle F1 0 (Build_ThreadEvent t1 (@InvEv F1 0 tt))) at 2.
        apply ccimg_keep; [reflexivity |].
        apply ccimg_drop; [exact Logic.I |].
        change (Build_ThreadEvent t1 (@InvEv F1 1 tt)) with (@rehandle F1 1 (Build_ThreadEvent t1 (@InvEv F1 1 tt))) at 2.
        apply ccimg_keep; [reflexivity | constructor].
      - inversion Hp as [| ? ? v1 ? ? Hs1 Hp1]; subst.
        inversion Hp1 as [| ? ? v2 ? ? Hs2 Hp2]; subst.
        cbn in Hs1, Hs2. destruct Hs1 as (_ & ->). destruct Hs2 as (Hf & _). discriminate Hf.
    Qed.

    (** ** The module *)

    CoFixpoint div {R : Type} : Prog F1 R := Tau div.

    Lemma div_unfold {R} : @div R = Tau div.
    Proof. rewrite (PPid div) at 1. reflexivity. Qed.

    Definition kB (r : bool) : Prog F1 bool := if r then Ret true else div.

    Definition bump : Prog F1 bool := Future (tt : Sig.op (RelaxedSig.effect F1)) (fun f => Wait f kB).

    Definition M1 : RelaxedModuleImpl F1 G1 :=
      fun op t => if op then bump else @idF F1 (tt : Sig.op (RelaxedSig.effect F1)) t.

    Definition s1 : list (ThreadEvent G1) :=
      [Build_ThreadEvent t1 (@InvEv G1 0 true); Build_ThreadEvent t1 (@InvEv G1 1 false);
       Build_ThreadEvent t1 (@ResEv G1 1 false false)].

    (** ** The composite produces [s1] *)

    Definition trB (h : nat) : list (TaggedEvent F1) := [@cc_inv_ev F1 t1 h tt; @cc_res_ev F1 t1 h tt true].
    Definition trP (h : nat) (r : bool) : list (TaggedEvent F1) := [@cc_inv_ev F1 t1 h tt; @cc_res_ev F1 t1 h tt r].

    Lemma bump_produces t h : program_produces_tagged t (M1 true t) [@cc_inv_ev F1 t h tt; @cc_res_ev F1 t h tt true] true.
    Proof.
      exists (Build_ProgramConfig (Ret true) [@Build_FutureEntry F1 h (@Resolved F1 tt true)]). split.
      - eapply tagged_execution_emit.
        { apply (@tagged_future F1 bool t tt (fun f => Wait f kB) h (@empty_store F1)). intros []. }
        eapply tagged_execution_emit.
        { apply (@tagged_wait_pending F1 bool t tt h true kB). apply resolve_here. }
        apply tagged_execution_refl.
      - constructor. constructor; [exact Logic.I | constructor].
    Qed.

    Abbreviation X := (ModLTS VF1 (@idF F1)).
    Abbreviation CX := (@TaggedModuleConfig F1 F1 VF1).

    Definition q0 : CX := initial_tagged_module VF1 false.
    Definition ccI (k : CallKey F1) (h : nat) : TaggedScheduledEvent F1 F1 := Build_TaggedScheduledEvent k (@cc_inv_ev F1 t1 h tt).
    Definition ccR (k : CallKey F1) (h : nat) : TaggedScheduledEvent F1 F1 := Build_TaggedScheduledEvent k (@cc_res_ev F1 t1 h tt false).

    Definition q1 : CX :=
      @Build_TaggedModuleConfig F1 F1 VF1 false [@Build_CallEntry F1 t1 5 (@ActiveCall F1 tt false)]
        [ccI (t1, 5) 0; ccR (t1, 5) 0] [(t1, 0)].
    Definition q1' : CX :=
      @Build_TaggedModuleConfig F1 F1 VF1 false [@Build_CallEntry F1 t1 5 (@ActiveCall F1 tt false)] [] [(t1, 0)].
    Definition q2 : CX :=
      @Build_TaggedModuleConfig F1 F1 VF1 false
        [@Build_CallEntry F1 t1 6 (@ActiveCall F1 tt false); @Build_CallEntry F1 t1 5 (@ActiveCall F1 tt false)]
        [ccI (t1, 6) 1; ccR (t1, 6) 1] [(t1, 0); (t1, 1)].
    Definition q2' : CX :=
      @Build_TaggedModuleConfig F1 F1 VF1 false
        [@Build_CallEntry F1 t1 6 (@ActiveCall F1 tt false); @Build_CallEntry F1 t1 5 (@ActiveCall F1 tt false)]
        [] [(t1, 0); (t1, 1)].
    Definition q3 : CX :=
      @Build_TaggedModuleConfig F1 F1 VF1 false
        [@Build_CallEntry F1 t1 6 (@DeadCall F1); @Build_CallEntry F1 t1 5 (@ActiveCall F1 tt false)]
        [] [(t1, 0); (t1, 1)].

    (** The copy-cat takes M1's invocation of handle 5 (commits [false]). *)
    Lemma x_inv5 : mod_step VF1 idF (Build_ThreadEvent t1 (@InvEv F1 5 tt)) q0 q1.
    Proof.
      exists [], q0. split; [constructor |].
      apply (tagged_invoke VF1 idF t1 5 tt false [] [] [] [@cc_inv_ev F1 t1 0 tt; @cc_res_ev F1 t1 0 tt false] false).
      - intros [].
      - exact (@idF_produces F1 t1 0 tt false).
      - split; cbn; [constructor; [intros [] | constructor] | intros k _ []].
    Qed.

    (** It forwards handle 5's call to [VF1] and gets [false] (never
        delivered), then takes M1's invocation of handle 6. *)
    Lemma x_inv6 : mod_step VF1 idF (Build_ThreadEvent t1 (@InvEv F1 6 tt)) q1 q2.
    Proof.
      exists [Build_ThreadEvent t1 (@InvEv F1 0 tt); Build_ThreadEvent t1 (@ResEv F1 0 tt false)], q1'. split.
      - eapply tagged_module_execution_cons.
        { apply (tagged_underlay VF1 idF (ccI (t1, 5) 0) false true).
          - apply tagged_select_here.
          - split; reflexivity. }
        eapply tagged_module_execution_cons.
        { apply (tagged_underlay VF1 idF (ccR (t1, 5) 0) true false).
          - apply tagged_select_here.
          - split; [reflexivity | split; reflexivity]. }
        apply tagged_module_execution_refl.
      - apply (tagged_invoke VF1 idF t1 6 tt false _ [] [(t1, 0)] [@cc_inv_ev F1 t1 1 tt; @cc_res_ev F1 t1 1 tt false] false).
        + intros [Hk | []]. discriminate Hk.
        + exact (@idF_produces F1 t1 1 tt false).
        + split; cbn; [constructor; [intros [] | constructor] |].
          intros k [<- | []] [Hk | []]. discriminate Hk.
    Qed.

    (** It forwards handle 6's call, gets [false] and returns it. *)
    Lemma x_res6 : mod_step VF1 idF (Build_ThreadEvent t1 (@ResEv F1 6 tt false)) q2 q3.
    Proof.
      exists [Build_ThreadEvent t1 (@InvEv F1 1 tt); Build_ThreadEvent t1 (@ResEv F1 1 tt false)], q2'. split.
      - eapply tagged_module_execution_cons.
        { apply (tagged_underlay VF1 idF (ccI (t1, 6) 1) false true).
          - apply tagged_select_here.
          - split; reflexivity. }
        eapply tagged_module_execution_cons.
        { apply (tagged_underlay VF1 idF (ccR (t1, 6) 1) true false).
          - apply tagged_select_here.
          - split; [reflexivity | split; reflexivity]. }
        apply tagged_module_execution_refl.
      - apply (tagged_return VF1 idF t1 6 tt false false). { apply finish_here. } intros [].
    Qed.

    Abbreviation CM := (@TaggedModuleConfig F1 G1 X).

    Definition mI (k : CallKey G1) (h : nat) : TaggedScheduledEvent F1 G1 := Build_TaggedScheduledEvent k (@cc_inv_ev F1 t1 h tt).
    Definition mR (k : CallKey G1) (h : nat) (r : bool) : TaggedScheduledEvent F1 G1 :=
      Build_TaggedScheduledEvent k (@cc_res_ev F1 t1 h tt r).

    Theorem composite_s1 : MTraces X M1 q0 s1.
    Proof.
      exists [OverlayEvent (Build_ThreadEvent t1 (@InvEv G1 0 true));
              OverlayEvent (Build_ThreadEvent t1 (@InvEv G1 1 false));
              UnderlayEvent (Build_ThreadEvent t1 (@InvEv F1 5 tt));
              UnderlayEvent (Build_ThreadEvent t1 (@InvEv F1 6 tt));
              UnderlayEvent (Build_ThreadEvent t1 (@ResEv F1 6 tt false));
              OverlayEvent (Build_ThreadEvent t1 (@ResEv G1 1 false false))].
      eexists. split; [| reflexivity].
      eapply tagged_module_execution_cons.
      { apply (tagged_invoke X M1 t1 0 true q0 [] [] [] [@cc_inv_ev F1 t1 5 tt; @cc_res_ev F1 t1 5 tt true] true).
        - intros [].
        - exact (bump_produces t1 5).
        - split; cbn; [constructor; [intros [] | constructor] | intros k _ []]. }
      eapply tagged_module_execution_cons.
      { apply (tagged_invoke X M1 t1 1 false q0 _ _ [(t1, 5)] [@cc_inv_ev F1 t1 6 tt; @cc_res_ev F1 t1 6 tt false] false).
        - intros [Hk | []]. discriminate Hk.
        - exact (@idF_produces F1 t1 6 tt false).
        - split; cbn; [constructor; [intros [] | constructor] |].
          intros k [<- | []] [Hk | []]. discriminate Hk. }
      cbn [app schedule_trace_tagged map].
      eapply tagged_module_execution_cons.
      { apply (tagged_underlay X M1 (mI (t1, 0) 5) q0 q1).
        - apply tagged_select_here.
        - exact x_inv5. }
      eapply tagged_module_execution_cons.
      { apply (tagged_underlay X M1 (mI (t1, 1) 6) q1 q2).
        - apply tagged_select_next; [| apply tagged_select_here].
          right. split; [reflexivity |]. cbn. intros (o & r & Hin). destruct Hin.
        - exact x_inv6. }
      eapply tagged_module_execution_cons.
      { apply (tagged_underlay X M1 (mR (t1, 1) 6 false) q2 q3).
        - apply tagged_select_next; [| apply tagged_select_here].
          right. split; [reflexivity |]. cbn. intros [].
        - exact x_res6. }
      eapply tagged_module_execution_cons.
      { apply (tagged_return X M1 t1 1 false false q3). { apply finish_here. }
        intros [Hk | []]. discriminate Hk. }
      apply tagged_module_execution_refl.
    Qed.

    (** ** Directly over [VF1], [s1] is not a trace *)

    (** The method traces of bump: an invocation and the response [true]. *)
    Section BumpTrace.
      Variable t : tid.

      Definition kres (x : bool) (p : Prog F1 bool) : Prop :=
        if x then p = Ret true else p = div.

      Definition bwait (h0 : nat) (p : Prog F1 bool) : Prop :=
        match p with
        | Wait f k =>
            match f in FutureRef _ A return (A -> Prog F1 bool) -> Prop with
            | MkFutureRef o h => fun k => h = h0 /\ forall x : Sig.ar o, kres x (k x)
            end k
        | _ => False
        end.

      Lemma stage_div (c c' : ProgramConfig F1 bool) tr r :
        program_execution_tagged t c tr c' -> program_terminal c' r -> pc_prog c = div -> False.
      Proof.
        intros Hex Hterm.
        assert (Hinv : forall (c c' : ProgramConfig F1 bool) tr, program_execution_tagged t c tr c' -> pc_prog c = div -> pc_prog c' = div).
        { clear. intros c tr c' H. induction H as [c | c1 c2 c3 tr Hs Hx IH | c1 c2 c3 m tr Hs Hx IH]; intros Hc; auto;
            apply IH; destruct c1 as [p H]; cbn in Hc; subst p; rewrite div_unfold in Hs; inversion Hs; subst; cbn;
            first [reflexivity | symmetry; apply div_unfold]. }
        intros Hc. specialize (Hinv _ _ _ Hex Hc). destruct Hterm as [H0 r0 _]. cbn in Hinv.
        rewrite div_unfold in Hinv. discriminate.
      Qed.

      Lemma stage_ret' (c c' : ProgramConfig F1 bool) tr r :
        program_execution_tagged t c tr c' -> program_terminal c' r ->
        all_resolved (pc_futures c) -> pc_prog c = Ret true -> tr = [] /\ r = true.
      Proof.
        intros Hex Hterm Hall Hy. destruct Hex as [c | c1 c2 c3 tr Hstep Hex | c1 c2 c3 m tr Hstep Hex].
        - destruct Hterm as [H r0 _]. cbn in Hy. injection Hy as ->. split; reflexivity.
        - exfalso. remember (@TSilent F1) as a eqn:Ha.
          destruct Hstep as [o k h H Hf | o d k h H Hf | o h ret k H Hr | o h ret k H H' Hr | o h ret p H H' Hr | p H];
            try discriminate Ha; cbn in Hy; discriminate Hy.
        - exfalso. remember (TEmit m) as a eqn:Ha.
          destruct Hstep as [o k h H Hf | o d k h H Hf | o h ret k H Hr | o h ret k H H' Hr | o h ret p H H' Hr | p H];
            try discriminate Ha; cbn in Hy, Hall; try discriminate Hy.
          pose proof (resolve_store_in _ _ _ _ _ Hr) as Hin. unfold all_resolved in Hall. rewrite Forall_forall in Hall.
          exact (Hall _ Hin).
      Qed.

      Lemma after_k (x : bool) (p : Prog F1 bool) H (c' : ProgramConfig F1 bool) tr r :
        kres x p -> all_resolved H ->
        program_execution_tagged t (Build_ProgramConfig p H) tr c' -> program_terminal c' r ->
        x = true /\ tr = [] /\ r = true.
      Proof.
        intros Hk Hall Hex Hterm. destruct x; cbn in Hk.
        - destruct (stage_ret' _ _ _ _ Hex Hterm Hall Hk) as (-> & ->). auto.
        - exfalso. exact (stage_div _ _ _ _ Hex Hterm Hk).
      Qed.

      Lemma resolved_all h o (x : bool) : all_resolved [@Build_FutureEntry F1 h (@Resolved F1 o x)].
      Proof. constructor; [exact Logic.I | constructor]. Qed.

      Lemma stage_wait_resolved' h (x : bool) (c c' : ProgramConfig F1 bool) tr r :
        program_execution_tagged t c tr c' -> program_terminal c' r -> bwait h (pc_prog c) ->
        pc_futures c = [@Build_FutureEntry F1 h (@Resolved F1 tt x)] -> x = true /\ tr = [] /\ r = true.
      Proof.
        intros Hex Hterm Hv Hst. destruct Hex as [c | c1 c2 c3 tr Hstep Hex | c1 c2 c3 m tr Hstep Hex].
        - exfalso. destruct Hterm. exact Hv.
        - remember (@TSilent F1) as a eqn:Ha.
          destruct Hstep as [o k h' H Hf | o d k h' H Hf | o h' ret k H Hres | o h' ret k H H' Hr | o h' ret p H H' Hr | p H];
            try discriminate Ha; cbn in Hv, Hst; [| destruct Hv].
          destruct Hv as (-> & Hk). subst H.
          destruct Hres as [Heq | []]. destruct (entry_res_ev _ _ _ _ _ _ Heq) as (_ & Hev).
          assert (Hx : ret = x).
          { apply (f_equal (fun e : Event F1 => match e with ResEv _ _ r => (r : bool) | InvEv _ _ => false end)) in Hev.
            symmetry; exact Hev. }
          subst ret.
          exact (after_k x (k x) _ _ _ _ (Hk x) (resolved_all _ _ _) Hex Hterm).
        - exfalso. remember (TEmit m) as a eqn:Ha.
          destruct Hstep as [o k h' H Hf | o d k h' H Hf | o h' ret k H Hres | o h' ret k H H' Hr | o h' ret p H H' Hr | p H];
            try discriminate Ha; cbn in Hv, Hst; try contradiction; subst H;
            destruct (resolve_store_in _ _ _ _ _ Hr) as [Heq | []]; exact (pending_not_resolved _ _ _ _ _ (eq_sym Heq)).
      Qed.

      Lemma stage_wait_pending' h (c c' : ProgramConfig F1 bool) tr r :
        program_execution_tagged t c tr c' -> program_terminal c' r -> bwait h (pc_prog c) ->
        pc_futures c = [@Build_FutureEntry F1 h (@Pending F1 tt)] ->
        tr = [@cc_res_ev F1 t h tt true] /\ r = true.
      Proof.
        intros Hex Hterm Hv Hst. destruct Hex as [c | c1 c2 c3 tr Hstep Hex | c1 c2 c3 m tr Hstep Hex].
        - exfalso. destruct Hterm. exact Hv.
        - exfalso. remember (@TSilent F1) as a eqn:Ha.
          destruct Hstep as [o k h' H Hf | o d k h' H Hf | o h' ret k H Hres | o h' ret k H H' Hr | o h' ret p H H' Hr | p H];
            try discriminate Ha; cbn in Hv, Hst; [| destruct Hv].
          subst H. destruct Hres as [Heq | []]. exact (pending_not_resolved _ _ _ _ _ Heq).
        - remember (TEmit m) as a eqn:Ha.
          destruct Hstep as [o k h' H Hf | o d k h' H Hf | o h' ret k H Hres | o h' ret k H H' Hr | o h' ret p H H' Hr | p H];
            try discriminate Ha; cbn in Hv, Hst; try contradiction; subst H; injection Ha as <-.
          + destruct Hv as (-> & Hk). destruct (resolve_store_single _ _ _ _ _ _ Hr) as (_ & Ho & ->).
            destruct o.
            destruct (after_k ret (k ret) _ _ _ _ (Hk ret) (resolved_all _ _ _) Hex Hterm) as (-> & -> & ->).
            split; reflexivity.
          + destruct (resolve_store_single _ _ _ _ _ _ Hr) as (-> & Ho & ->). destruct o.
            destruct (stage_wait_resolved' h ret _ _ _ _ Hex Hterm Hv eq_refl) as (-> & -> & ->).
            split; reflexivity.
      Qed.

      Theorem bump_trace tr (r : bool) :
        program_produces_tagged t bump tr r -> exists h, tr = [@cc_inv_ev F1 t h tt; @cc_res_ev F1 t h tt true].
      Proof.
        intros (c' & Hex & Hterm). unfold initial_program in Hex.
        remember (Build_ProgramConfig bump (@empty_store F1)) as c0 eqn:Hc0.
        assert (Hv : match pc_prog c0 with
                     | Future o k => forall h, bwait h (k (MkFutureRef o h))
                     | _ => False end).
        { rewrite Hc0. cbn. intros h. split; [reflexivity |]. intros [|]; reflexivity. }
        assert (Hst : pc_futures c0 = []) by (rewrite Hc0; reflexivity).
        clear Hc0.
        destruct Hex as [c | c1 c2 c3 tr Hstep Hex | c1 c2 c3 m tr Hstep Hex].
        - exfalso. destruct Hterm. exact Hv.
        - exfalso. remember (@TSilent F1) as a eqn:Ha.
          destruct Hstep; try discriminate Ha; cbn in Hv; exact Hv.
        - remember (TEmit m) as a eqn:Ha.
          destruct Hstep as [o k h H Hf | o d k h H Hf | o h ret k H Hr | o h ret k H H' Hr | o h ret p H H' Hr | p H];
            try discriminate Ha; cbn in Hv, Hst; try contradiction; subst H; injection Ha as <-.
          + destruct o. exists h.
            destruct (stage_wait_pending' h _ _ _ _ Hex Hterm (Hv h) eq_refl) as (-> & _). reflexivity.
          + inversion Hr.
      Qed.
    End BumpTrace.

    (** The reachable direct configurations along prefixes of [s1]. *)

    Abbreviation CD := (@TaggedModuleConfig F1 G1 VF1).

    Definition DInv (o : list (ThreadEvent G1)) (c : CD) : Prop :=
      match o with
      | [] => tm_queue c = [] /\ tm_lts_state c = false
      | [_] => exists hB, In (t1, hB) (tm_used_underlay c) /\
                 ((tm_queue c = [mI (t1, 0) hB; mR (t1, 0) hB true] /\ tm_lts_state c = false) \/
                  (tm_queue c = [mR (t1, 0) hB true] /\ tm_lts_state c = true))
      | [_; _] => exists hB hP rP, hB <> hP /\
                 ((tm_queue c = [mI (t1, 0) hB; mR (t1, 0) hB true; mI (t1, 1) hP; mR (t1, 1) hP rP] /\
                   tm_lts_state c = false) \/
                  (tm_queue c = [mR (t1, 0) hB true; mI (t1, 1) hP; mR (t1, 1) hP rP] /\ tm_lts_state c = true))
      | _ => False
      end.

    Definition prefix1 (o : list (ThreadEvent G1)) : Prop := exists s2, o ++ s2 = s1.

    Lemma split_cases {A : Type} (pre post : list A) (c : A) (l : list A) :
      l = pre ++ c :: post ->
      match l with
      | [] => False
      | x1 :: l1 => (pre = [] /\ c = x1 /\ post = l1) \/
          match l1 with
          | [] => False
          | x2 :: l2 => (pre = [x1] /\ c = x2 /\ post = l2) \/
              match l2 with
              | [] => False
              | x3 :: l3 => (pre = [x1; x2] /\ c = x3 /\ post = l3) \/
                  match l3 with
                  | [] => False
                  | x4 :: l4 => (pre = [x1; x2; x3] /\ c = x4 /\ post = l4) \/ (exists p', pre = [x1; x2; x3; x4] ++ p')
                  end
              end
          end
      end.
    Proof.
      intros ->. destruct pre as [| a1 [| a2 [| a3 [| a4 p']]]]; cbn.
      - left. repeat split.
      - right. left. repeat split.
      - right. right. left. repeat split.
      - right. right. right. left. repeat split.
      - right. right. right. right. exists p'. reflexivity.
    Qed.

    Ltac no_cross Hall :=
      let H := fresh in
      inversion Hall as [| ? ? H]; subst;
      destruct H as [H | [_ H]]; [apply H; reflexivity | apply H; cbn; first [reflexivity | intros []]].

    Lemma dinv_underlay o (c c' : CD) cand :
      DInv o c -> select_frontier_tagged cand (tm_queue c) (tm_queue c') ->
      Step VF1 (untag (ts_event cand)) (tm_lts_state c) (tm_lts_state c') ->
      tm_used_underlay c' = tm_used_underlay c -> DInv o c'.
    Proof.
      intros Hd Hsel Hst Hus. destruct (select_frontier_tagged_split _ _ _ Hsel) as (pre & post & Hq & Hq' & Hall).
      destruct o as [| e1 [| e2 [| e3 o]]]; cbn in Hd |- *; try contradiction.
      - destruct Hd as (Hq0 & _). rewrite Hq0 in Hq. destruct pre; discriminate Hq.
      - destruct Hd as (hB & Hu & [(Hq0 & Hs0) | (Hq0 & Hs0)]); rewrite Hq0 in Hq;
          pose proof (split_cases _ _ _ _ Hq) as Hc; cbn in Hc.
        + destruct Hc as [(-> & -> & ->) | [(-> & -> & ->) | []]].
          * exists hB. rewrite Hus. split; [exact Hu |]. right. split; [exact Hq' |].
            cbn in Hst. destruct Hst as (_ & ->). reflexivity.
          * exfalso. no_cross Hall.
        + destruct Hc as [(-> & -> & ->) | []]. exfalso. cbn in Hst. rewrite Hs0 in Hst.
          destruct Hst as (_ & Hf & _). discriminate Hf.
      - destruct Hd as (hB & hP & rP & Hne & [(Hq0 & Hs0) | (Hq0 & Hs0)]); rewrite Hq0 in Hq;
          pose proof (split_cases _ _ _ _ Hq) as Hc; cbn in Hc.
        + destruct Hc as [(-> & -> & ->) | [(-> & -> & ->) | [(-> & -> & ->) | [(-> & -> & ->) | (p' & Hp')]]]].
          * exists hB, hP, rP. split; [exact Hne |]. right. split; [exact Hq' |].
            cbn in Hst. destruct Hst as (_ & ->). reflexivity.
          * exfalso. no_cross Hall.
          * exfalso. no_cross Hall.
          * exfalso. inversion Hall as [| ? ? _ Hall2]; subst. inversion Hall2 as [| ? ? _ Hall3]; subst.
            no_cross Hall3.
          * exfalso. subst pre.
            apply (f_equal (@length _)) in Hq. rewrite !length_app in Hq. cbn in Hq. lia.
        + destruct Hc as [(-> & -> & ->) | [(-> & -> & ->) | [(-> & -> & ->) | []]]].
          * exfalso. cbn in Hst. rewrite Hs0 in Hst. destruct Hst as (_ & Hf & _). discriminate Hf.
          * exfalso. cbn in Hst. rewrite Hs0 in Hst. destruct Hst as (Hf & _). discriminate Hf.
          * exfalso. inversion Hall as [| ? ? _ Hall2]; subst. no_cross Hall2.
    Qed.

    Lemma prefix_app o e : prefix1 (o ++ [e]) -> prefix1 o.
    Proof. intros (s2 & Hs). exists (e :: s2). rewrite <- Hs, <- app_assoc. reflexivity. Qed.

    Lemma dinv_step o ev (c c' : CD) :
      DInv o c -> module_step_tagged VF1 M1 ev c c' -> prefix1 (o ++ overlay_events [ev]) ->
      DInv (o ++ overlay_events [ev]) c'.
    Proof.
      intros Hd Hst Hpre.
      destruct Hst as [t h op q pool Q used tr ret Hcf Hprod Hft
                      | cand q q' pool Q Q' used Hsel Hlts
                      | t h op ret q pool pool' Q used Hfin Hdone].
      - cbn [overlay_events flat_map app] in Hpre |- *.
        destruct Hpre as (s2 & Hs). unfold s1 in Hs.
        destruct o as [| e1 [| e2 [| e3 o]]]; cbn in Hd, Hs |- *; try contradiction.
        + injection Hs; intros; subst.
          destruct (bump_trace t1 tr ret Hprod) as (hB & ->). cbn in Hd. destruct Hd as (-> & Hs0).
          exists hB. cbn. split; [apply in_or_app; right; left; reflexivity |]. left. split; [reflexivity | exact Hs0].
        + injection Hs; intros; subst.
          destruct (cc_trace (F := F1) t1 tt tr ret Hprod) as (hP & ->).
          destruct Hd as (hB & Hu & Hq).
          assert (Hne : hB <> hP).
          { intros <-. destruct Hft as (_ & Hft). apply (Hft (t1, hB)); [cbn; left; reflexivity | exact Hu]. }
          exists hB, hP, ret. split; [exact Hne |]. cbn [tm_queue tm_lts_state] in Hq |- *.
          destruct Hq as [(-> & Hs0) | (-> & Hs0)]; [left | right]; split; auto.
        + discriminate Hs.
      - cbn [overlay_events flat_map app]. try rewrite app_nil_r.
        exact (dinv_underlay o (Build_TaggedModuleConfig q pool Q used) (Build_TaggedModuleConfig q' pool Q' used) cand Hd Hsel Hlts eq_refl).
      - cbn [overlay_events flat_map app] in Hpre |- *. exfalso.
        destruct Hpre as (s2 & Hs). unfold s1 in Hs.
        destruct o as [| e1 [| e2 [| e3 o]]]; cbn in Hd, Hs; try contradiction.
        + discriminate Hs.
        + discriminate Hs.
        + pose proof (f_equal (fun l : list (ThreadEvent G1) => match nth_error l 2 with Some e => te_key e | None => ((1%positive, 0) : CallKey G1) end) Hs) as Hk.
          cbn in Hk. injection Hk as -> ->.
          destruct Hd as (hB & hP & rP & _ & [(Hq & _) | (Hq & _)]); cbn in Hq; subst Q; apply Hdone; cbn; auto 10.
    Qed.

    Lemma dinv_exec (c c' : CD) evs : module_execution_tagged VF1 M1 c evs c' ->
      forall o, DInv o c -> prefix1 (o ++ overlay_events evs) -> DInv (o ++ overlay_events evs) c'.
    Proof.
      induction 1 as [c | c1 c2 c3 ev evs Hst Hex IH]; intros o Hd Hp.
      - cbn. rewrite app_nil_r. exact Hd.
      - rewrite overlay_events_cons, app_assoc in Hp |- *.
        apply IH; [| exact Hp].
        apply (dinv_step o ev c1 c2 Hd Hst).
        destruct Hp as (s2 & Hs). exists (overlay_events evs ++ s2). rewrite app_assoc. exact Hs.
    Qed.

    Theorem direct_not_s1 : ~ MTraces VF1 M1 false s1.
    Proof.
      intros (evs & c & Hex & Hov).
      assert (H0 : DInv [] (initial_tagged_module VF1 false)) by (split; reflexivity).
      pose proof (dinv_exec _ _ _ Hex [] H0) as H. cbn [app] in H. rewrite Hov in H.
      exact (H (ex_intro _ [] (app_nil_r _))).
    Qed.

  End NeedsDeletion.

  (** [VF1] is handle-blind and closed under every handle renaming, it is
      not closed under response deletion, and the absorption inclusion
      fails for it. *)
  Theorem absorb_fails_vf1 :
    HandleBlind NeedsDeletion.VF1 /\ RenAllClosed NeedsDeletion.VF1 false /\ ~ CCClosed NeedsDeletion.VF1 false /\
    MTraces (ModLTS NeedsDeletion.VF1 idF) NeedsDeletion.M1 (initial_tagged_module NeedsDeletion.VF1 false) NeedsDeletion.s1 /\
    ~ MTraces NeedsDeletion.VF1 NeedsDeletion.M1 false NeedsDeletion.s1.
  Proof.
    split; [exact NeedsDeletion.vf1_handleblind |]. split; [exact (NeedsDeletion.vf1_ren_closed false) |].
    split; [exact NeedsDeletion.vf1_not_ccclosed |].
    split; [exact NeedsDeletion.composite_s1 | exact NeedsDeletion.direct_not_s1].
  Qed.

  (** Absorption with [RenAllClosed] in place of [CCClosed] is false. *)
  Corollary absorb_renallclosed_false :
    ~ (forall (F G : RelaxedSig.t) (VF : LTS F) (v0 : State VF) (M : RelaxedModuleImpl F G) s,
         RenAllClosed VF v0 ->
         MTraces (ModLTS VF (@idF F)) M (@initial_tagged_module F F VF v0) s ->
         MTraces VF M v0 s).
  Proof.
    intros H. destruct absorb_fails_vf1 as (_ & Hren & _ & Hc & Hd).
    exact (Hd (H NeedsDeletion.F1 NeedsDeletion.G1 NeedsDeletion.VF1 false NeedsDeletion.M1 NeedsDeletion.s1 Hren Hc)).
  Qed.

  Lemma renall_rename {F : RelaxedSig.t} (V : LTS F) (v0 : State V) : RenAllClosed V v0 -> RenameClosed V v0.
  Proof. intros H Rk u u' _ _. exact (H Rk u u'). Qed.

  (** Absorption with the renaming clause of [CCClosed] alone is
      false. *)
  Corollary absorb_renameclosed_false :
    ~ (forall (F G : RelaxedSig.t) (VF : LTS F) (v0 : State VF) (M : RelaxedModuleImpl F G) s,
         RenameClosed VF v0 ->
         MTraces (ModLTS VF (@idF F)) M (@initial_tagged_module F F VF v0) s ->
         MTraces VF M v0 s).
  Proof.
    intros H. apply absorb_renallclosed_false.
    intros F G VF v0 M s Hren. exact (H F G VF v0 M s (renall_rename VF v0 Hren)).
  Qed.

  (** [RelaxedHoareAbsorb.NeedsClosure.VF0] accepts invocations on
      handle [0] only, and its responses leave its one state unchanged.
      It is closed under response deletion, it is not [CCClosed], and
      the absorption inclusion fails for it.  The module
      [NeedsClosure.M0] returns the raw handle of its one future
      ([RelaxedLang.future_handle]). *)
  Lemma vf0_del_closed : DelClosed NeedsClosure.VF0 tt.
  Proof. apply resloop_delclosed. intros e [] [] _ _. reflexivity. Qed.

  Theorem absorb_fails_vf0 :
    DelClosed NeedsClosure.VF0 tt /\ ~ CCClosed NeedsClosure.VF0 tt /\
    MTraces (ModLTS NeedsClosure.VF0 idF) NeedsClosure.M0 (initial_tagged_module NeedsClosure.VF0 tt) NeedsClosure.s0 /\
    ~ MTraces NeedsClosure.VF0 NeedsClosure.M0 tt NeedsClosure.s0.
  Proof.
    split; [exact vf0_del_closed |]. split; [exact NeedsClosure.vf0_not_ccclosed |].
    split; [exact NeedsClosure.composite_s0 | exact NeedsClosure.direct_not_s0].
  Qed.

  (** Absorption with the deletion clause of [CCClosed] alone is
      false. *)
  Corollary absorb_delclosed_false :
    ~ (forall (F G : RelaxedSig.t) (VF : LTS F) (v0 : State VF) (M : RelaxedModuleImpl F G) s,
         DelClosed VF v0 ->
         MTraces (ModLTS VF (@idF F)) M (@initial_tagged_module F F VF v0) s ->
         MTraces VF M v0 s).
  Proof.
    intros H. destruct absorb_fails_vf0 as (Hdel & _ & Hc & Hd).
    exact (Hd (H NeedsClosure.F0 NeedsClosure.G0 NeedsClosure.VF0 tt NeedsClosure.M0 NeedsClosure.s0 Hdel Hc)).
  Qed.

  (** ** The canonical underlay implementation of a presentation

      The underlay implementations of [VE] are compared with the
      copy-cat traces over [VE], and [ModLTS VE idF] is the largest one
      ([cc_impl], [cc_impl_largest]).  A presentation can have paths
      that are not copy-cat traces: [SelfPaths.δ1] is the trivial
      specification over the signature [NeedsDeletion.F1] (one operation
      with boolean results, handles [nat], empty semi-independence).
      The path [u1 = Inv(1, 0, tt); Inv(1, 0, tt)] of [EI δ1] from
      [(tt, [])] invokes the key [(1, 0)] twice, and every copy-cat trace
      over [EI δ1] is well formed
      ([RelaxedHoareCompLinSpec.cc_trace_wf]). *)

  Module SelfPaths.
    Import NeedsDeletion.

    Definition δ1 : unit -> forall o : Sig.op (RelaxedSig.effect F1), Sig.ar o -> unit -> Prop :=
      fun _ _ _ _ => True.

    Definition u1 : list (ThreadEvent F1) :=
      [Build_ThreadEvent 1%positive (@InvEv F1 0 tt); Build_ThreadEvent 1%positive (@InvEv F1 0 tt)].

    Lemma u1_path : LPaths (RelaxedHoareSpec.EI δ1) (tt, []) u1.
    Proof.
      unfold u1. eexists. eapply vf_cons; [| eapply vf_cons; [| apply vf_nil]].
      all: cbn; exists true, tt; split; [exact Logic.I | reflexivity].
    Qed.

    Lemma u1_not_rtrace : ~ RTraces (RelaxedHoareSpec.EI δ1) (tt, []) u1.
    Proof.
      intros H. destruct (RelaxedHoareCompLinSpec.cc_trace_wf δ1 tt u1 H) as (Hinv & _ & _).
      assert (H01 : 0 = 1).
      { apply (Hinv 0 1 (1%positive, 0) tt tt); eexists; split; reflexivity. }
      discriminate H01.
    Qed.
  End SelfPaths.

  (** [EI δ1] from [(tt, [])] is [CCClosed], and it is not an underlay
      implementation of itself. *)
  Theorem ei_not_self_impl :
    CCClosed (RelaxedHoareSpec.EI SelfPaths.δ1) (tt, []) /\
    LPaths (RelaxedHoareSpec.EI SelfPaths.δ1) (tt, []) SelfPaths.u1 /\
    ~ RTraces (RelaxedHoareSpec.EI SelfPaths.δ1) (tt, []) SelfPaths.u1.
  Proof.
    split; [exact (ei_ccclosed SelfPaths.δ1 tt) |].
    split; [exact SelfPaths.u1_path | exact SelfPaths.u1_not_rtrace].
  Qed.

End RelaxedHoareAbsorbProof.
