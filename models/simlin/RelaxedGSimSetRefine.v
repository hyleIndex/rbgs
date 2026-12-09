(** * Possibility refinement by sets: from a single-possibility simulation to a set simulation

    This file turns a single-possibility global simulation
    [RelaxedGSim.GSimRel] over an overlay presentation [VF1] into a
    possibility-set simulation [RelaxedGSimSet.GSimSetRel] over another
    presentation [VF2] of the same overlay signature, by a refinement
    that relates each possibility of [VF1] to a set of possibilities of
    [VF2].  No intermediate module and no vertical composition occur:
    the two presentations are composed at the level of possibilities.
    It defines effect-at-invocation specifications with abandoned calls
    ([EIA]).  The complete, well-formed paths of [EIA δ ab] from
    [(s0, [])] are those of [RelaxedHoareSpec.EI δ] ([eia_complete_iff]),
    so [EIA δ ab] is a sound presentation of [seq_legal δ s0] in the sense
    of [ViewLHL.sound_pres], a property of complete, well-formed paths
    ([eia_sound_pres]).  It also provides the generic tools that the
    refinement is used with: complete traces of a set simulation (Part 5)
    and the transfer of an RLHL proof along a map of presentations
    (Part 6).

    ** Part 1: possibility refinement by sets

    [PRefSet VF1 VF2 R], for [R : Poss VF1 -> PSet VF2 -> Prop]: whenever
    [R p1 D],
    - [D] is nonempty and every element of [D] is [PossOk];
    - every abstract linearization step [poss_step VF1 p1 p1'] to a
      [PossOk] possibility is matched by a set [D'] with [R p1' D'] whose
      every element is reached from an element of [D] by abstract
      linearization steps of [VF2] ([poss_steps]);
    - every overlay bookkeeping step [poss_overlay VF1 e p1 p1'] (the
      insertion of an invoked call, the removal of a returned call) is
      matched by a set [D'] with [R p1' D'] whose every element is
      reached from an element of [D] by one weak transition
      [pweak VF2 (Some e)] of [VF2] labelled by the same event.

    The set may grow (one [VF1] possibility has several speculative
    linearizations in [VF2]) and shrink (a [VF1] step refutes some of
    them).  [pref_steps], [pref_weak] and [pref_weaks] lift the
    single-step clauses to chains of linearization steps, to weak
    transitions of [VF1] and to runs of weak transitions along an overlay
    trace ([RelaxedGSimSet.pweaks]): every possibility on a chain that ends
    in a [PossOk] possibility is [PossOk]
    ([RelaxedPossibility.poss_steps_from_error], [pweaks_ok_src]).

    The initial data of the results below: [R (PossOk v1 []) D0], every
    element of [D0] equal to [PossOk v2 []], and, for the module results,
    [S1 (initial_tagged_module VE σ0) (PossOk v1 [])].
    - [pref_ptraces]: every realizer trace of [VF1] from [v1] is a realizer
      trace of [VF2] from [v2] ([RelaxedGSimSet.PTraces]).
    - [gsim_refine_gsimset]: for every [VE] and module [M], if [S1] is a
      [GSimRel VE VF1 M S1] and [PRefSet VF1 VF2 R], then
      [fun c D => exists p1, S1 c p1 /\ R p1 D] is a
      [GSimSetRel VE VF2 M].
    - [gsim_refine_init] (a [GSimSet] from [D0]), [gsim_refine_rlinp]
      (every overlay trace of the module is a realizer trace of [VF2] from
      [v2], [RelaxedGSimSet.RLinP]) and [gsim_refine_complin] (copy-cat
      inclusion [RelaxedHoareCompLin.RCompLin] into [VF2] from [v2]), for
      every execution, complete or not.
    - [gsim_refine_rel_lin]: for every execution [evs] from the initial
      configuration to a configuration [c] in which every call is returned
      ([ce_cell F e = DeadCall] for every [e] in [tm_calls c]), the overlay
      trace of [evs] is relaxed-linearizable to [nu], when every complete,
      well-formed path of [VF2] from [v2] is
      ([RelaxedGSimSet.gsimset_rel_lin]).
    - [gsim_refine_rel_lin_traces]: under the same hypothesis on [VF2],
      every complete trace in [MTraces VE M σ0] is relaxed-linearizable to
      [nu]; a complete overlay trace leaves every call of the final
      configuration returned
      ([RelaxedHoareCompLinSpec.gsim_complete_dead]).

    ** Part 2: effect-at-invocation specifications with abandoned calls

    [EIA δ ab] has the states and the steps of
    [RelaxedHoareSpec.EI δ], and one more step: an invocation of an
    operation [o] with [ab o] may leave the state unchanged
    ([abandon_step]).  Such a call gets no pending record, and a response
    step of [EIA δ ab] is a response step of [EI δ], which consumes the
    pending record of its key; along a well-formed path from [(s0, [])],
    no response of an abandoned call follows its abandonment
    ([eia_abandon_no_res]).  The abandonment is the
    specification-side counterpart of a call that the module has started
    and that never returns while later calls of its thread proceed.  In
    the possibility LTS it is an abstract invocation step
    ([poss_abandon]): the entry of the call moves from [ls_inv o] to
    [ls_lini o].  An entry in phase [ls_inv o] blocks the abstract
    invocation of every younger call of its thread whose operation is
    not semi-independent of [o] ([inv_entry_blocks]); an entry in phase
    [ls_lini o] blocks none ([lini_entry_allows],
    [RelaxedPossibility.invocation_ready]).

    - [ei_path_eia]: every path of [EI δ] is a path of [EIA δ ab].
    - [eia_prefix]: along every well-formed path of [EIA δ ab] from
      [(s0, [])], either the path is a path of [EI δ], or some invoked
      key has no response and no pending record.
    - [eia_abandon_no_res]: for a well-formed path [T1 ++ ev :: T2] of
      [EIA δ ab] from [(s0, [])] whose step at the invocation [ev] of
      [(t, h)] is the abandonment, [T2] has no response of [(t, h)]
      ([eia_recs_invoked]: the keys of the pending records are invoked
      keys).
    - [eia_complete_ei], [eia_complete_iff]: the complete, well-formed
      paths of [EIA δ ab] from [(s0, [])] are exactly the complete,
      well-formed paths of [EI δ] from [(s0, [])].
    - [eia_hvf]: every complete, well-formed path of [EIA δ ab] from
      [(s0, [])] is relaxed-linearizable to [seq_legal δ s0], for the
      semi-independence relation of the signature, in the form that
      [RelaxedGSimSet.gsimset_rel_lin] and [gsim_refine_rel_lin] consume
      (from [RelaxedHoareSpec.ei_hvf]); [eia_sound_pres] is the same fact
      as [ViewLHL.sound_pres (seq_legal δ s0) (EIA δ ab) (s0, [])].

    ** Part 3: refinement into [EIA]

    [gsim_refine_complin_eia] and [gsim_refine_rel_lin_eia]: Part 1 with
    [VF2 := EIA δ ab] and [v2 := (s0, [])].  A single-possibility
    simulation over [VF1] and a refinement into sets of [EIA δ ab]
    possibilities give copy-cat inclusion into [EIA δ ab] for every
    execution, and relaxed linearizability of every complete overlay
    trace to [seq_legal δ s0].

    ** Part 4: two singleton instances

    - [pref_id]: the identity refinement [RId] (each [PossOk]
      possibility related to its singleton) satisfies [PRefSet VF VF];
      with it [gsim_refine_gsimset] gives the singleton simulation of
      [RelaxedGSimSet.gsim_gsimset].
    - [pref_ei_eia]: [EI δ] refines into [EIA δ ab] by the identity on
      states ([REIA]); [gsim_ei_eia_gsimset]: every [GSimRel] over
      [EI δ] gives a [GSimSetRel] over [EIA δ ab].  [pweaks_ei_eia] maps
      every run of weak transitions of [EI δ] to a run of [EIA δ ab] along
      the same overlay trace, and [ptraces_ei_eia]: every realizer trace
      of [EI δ] from [v] is a realizer trace of [EIA δ ab] from [v].

    ** Part 5: complete traces of a set simulation

    For a set simulation [S] that relates the initial configuration to a
    set [D0] whose every element is [PossOk v0 []]:
    - [gsimset_complete_dead]: in an execution from the initial
      configuration, a complete overlay trace leaves every call of the
      final configuration returned;
    - [gsimset_rel_lin_traces]: if every complete, well-formed path of
      [VF] from [v0] is relaxed-linearizable to [nu], then every complete
      trace in [MTraces VE M σ0] is relaxed-linearizable to [nu].

    ** Part 6: transfer of an RLHL proof along a map of presentations

    For presentations [VF] and [VF'] of one signature and a map
    [er : State VF' -> State VF]:
    - [rlhl2_transfer]: under [GLift], [RLHL2Hyps I R G M σ0 (er v0)] over
      [VF] gives [RLHL2Hyps (tI er I) (tR er R) (tG er G) M σ0 v0] over
      [VF'], where [tI], [tR], [tG] read the assertions through [er].
      [GLift]: every run of abstract linearization steps of [VF] taken by
      a guarantee step of [G], between [I]-states, is the image of a run
      of [VF'].
    - [rsim_erase]: when [er] maps steps to steps and errors to errors and
      has a right inverse, [RSim (tI er I) (tR er R) (tG er G) c p] gives
      [RSim I R G c (perase er p)].
    - [step_at_shape], [steps_rank]: an abstract linearization step at a
      key [j] moves the entry of [j] to a later phase and leaves every
      other entry in place; along a run, the phase of every key is
      nondecreasing.  [liu_split], [lu_split] and [lr_split] decompose
      the three pool updates around the entry they change.

    ** K / S

    - K ([Print Assumptions]): [pref_steps], [pref_weak], [pweaks_ok_src],
      [pref_weaks], [pref_ptraces], [gsim_refine_gsimset],
      [gsim_refine_init], [gsim_refine_rlinp], [ei_path_eia],
      [eia_prefix], [eia_recs_invoked], [eia_no_rec_no_res],
      [eia_abandon_no_res], [eia_complete_ei], [eia_complete_iff], [eia_hvf],
      [eia_sound_pres], [poss_abandon], [inv_entry_blocks],
      [lini_entry_allows], [pref_id], [pref_ei_eia],
      [gsim_ei_eia_gsimset], [pweak_ei_eia], [pweaks_ei_eia],
      [ptraces_ei_eia], [gsimset_complete_dead], [rlhl2_transfer],
      [rsim_erase], [callsafe_erase], [retcond_erase], [step_at_shape],
      [steps_rank] and the pool lemmas of Part 6 are closed;
      [gsim_refine_complin] and [gsim_refine_complin_eia] use
      [Classical_Prop.classic] (through
      [RelaxedGSimSet.gsimset_complin]); [gsim_refine_rel_lin],
      [gsim_refine_rel_lin_traces], [gsim_refine_rel_lin_eia] and
      [gsimset_rel_lin_traces] use [Eqdep.Eq_rect_eq.eq_rect_eq] (through
      [RelaxedGSimSet.gsimset_rel_lin]).
    - S: generic in the underlay [VE], the module [M], the presentations
      [VF1], [VF2], [VF], [VF'], the refinement [R], the map [er], the
      sequential specification [δ], the abandonment predicate [ab], the
      initial states and the semi-independence relation of the overlay
      signature.  The copy-cat and realizer results cover every
      execution, complete or not; the relaxed-linearizability results
      cover complete executions, as [RelaxedGSim.gsim_rel_lin] does. *)

Require Import Stdlib.Lists.List.
Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.micromega.Lia.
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
Require Import models.simlin.RelaxedHoareBase.
Require Import models.simlin.RelaxedHoareSpec.
Require Import models.simlin.RelaxedHoareGSim.
Require Import models.simlin.RelaxedHoareCompLin.
Require Import models.simlin.RelaxedHoareCompLinSpec.
Require Import models.simlin.RelaxedGSimSet.

Import ListNotations.

Module RelaxedGSimSetRefine.
  Import LinCCALBase RelaxedSig RelaxedLTSSpec RelaxedTraceLin.
  Import RelaxedLang RelaxedPossibility RelaxedModuleSemantics.
  Import RelaxedGSim RelaxedHoareCompLin RelaxedGSimSet.

  (** ** Part 1: possibility refinement by sets *)

  Section Refine.
    Context {F : RelaxedSig.t} (VF1 VF2 : LTS F).
    Context (R : Poss VF1 -> PSet VF2 -> Prop).

    Definition PRefSet : Prop :=
      forall p1 D, R p1 D ->
        (exists p2, D p2) /\
        (forall p2, D p2 -> is_ok p2) /\
        (forall p1', poss_step VF1 p1 p1' -> is_ok p1' ->
           exists D', R p1' D' /\ forall p2', D' p2' -> exists p2, D p2 /\ poss_steps VF2 p2 p2') /\
        (forall e p1', poss_overlay VF1 e p1 p1' ->
           exists D', R p1' D' /\ forall p2', D' p2' -> exists p2, D p2 /\ pweak VF2 (Some e) p2 p2').

    Lemma poss_overlay_ok_r e p p' : poss_overlay VF1 e p p' -> is_ok p'.
    Proof.
      unfold poss_overlay. destruct (te_ev F e); intros H; inversion H; subst; do 2 eexists; reflexivity.
    Qed.

    (** Chains of linearization steps. *)
    Lemma pref_steps (HR : PRefSet) p1 p1' :
      poss_steps VF1 p1 p1' -> is_ok p1' ->
      forall D, R p1 D -> exists D', R p1' D' /\ forall p2', D' p2' -> exists p2, D p2 /\ poss_steps VF2 p2 p2'.
    Proof.
      intros Hst. apply clos_rt_rt1n in Hst.
      induction Hst as [p | p q p' Hpq Hqp IH]; intros Hok D HD.
      - exists D. split; [exact HD |]. intros p2' Hp2'. exists p2'. split; [exact Hp2' | apply rt_refl].
      - assert (Hq : is_ok q).
        { destruct q as [v pool |]; [do 2 eexists; reflexivity |].
          apply clos_rt1n_rt in Hqp. apply poss_steps_from_error in Hqp. subst p'.
          destruct Hok as (v & pool & Hv). discriminate. }
        destruct (HR _ _ HD) as (_ & _ & Hstep & _).
        destruct (Hstep q Hpq Hq) as (Dq & HDq & Hbq).
        destruct (IH Hok Dq HDq) as (D' & HD' & Hb').
        exists D'. split; [exact HD' |]. intros p2' Hp2'.
        destruct (Hb' _ Hp2') as (p2q & Hp2q & Hs2). destruct (Hbq _ Hp2q) as (p2 & Hp2 & Hs1).
        exists p2. split; [exact Hp2 | eapply rt_trans; eauto].
    Qed.

    (** Weak transitions. *)
    Lemma pref_weak (HR : PRefSet) o p1 p1' D :
      R p1 D -> pweak VF1 o p1 p1' -> is_ok p1' ->
      exists D', R p1' D' /\ forall p2', D' p2' -> exists p2, D p2 /\ pweak VF2 o p2 p2'.
    Proof.
      intros HD Hw Hok. destruct o as [e |]; cbn in Hw.
      - destruct Hw as (pa & pb & H1 & H2 & H3).
        destruct (pref_steps HR _ _ H1 (poss_overlay_ok VF1 e pa pb H2) D HD) as (Da & HDa & Hba).
        destruct (HR _ _ HDa) as (_ & _ & _ & Hov).
        destruct (Hov e pb H2) as (Db & HDb & Hbb).
        destruct (pref_steps HR _ _ H3 Hok Db HDb) as (D' & HD' & Hb').
        exists D'. split; [exact HD' |]. intros p2' Hp2'.
        destruct (Hb' _ Hp2') as (p2b & Hp2b & Hs3).
        destruct (Hbb _ Hp2b) as (p2a & Hp2a & Hw2).
        destruct (Hba _ Hp2a) as (p2 & Hp2 & Hs1).
        exists p2. split; [exact Hp2 |].
        exact (pweak_steps_r VF2 (Some e) _ _ _ (pweak_steps_l VF2 (Some e) _ _ _ Hs1 Hw2) Hs3).
      - exact (pref_steps HR _ _ Hw Hok D HD).
    Qed.

    (** The source of a run that ends in a [PossOk] possibility is [PossOk]. *)
    Lemma pweaks_ok_src p s p' : pweaks VF1 p s p' -> is_ok p' -> is_ok p.
    Proof.
      intros H Hok. destruct H as [p p' Hs | p e p1 s p' Hw _].
      - destruct p as [v pool |]; [do 2 eexists; reflexivity |].
        apply poss_steps_from_error in Hs. subst p'. destruct Hok as (v & pool & Hv). discriminate.
      - exact (pweak_some_ok VF1 e p p1 Hw).
    Qed.

    (** Weak transitions along an overlay trace. *)
    Lemma pref_weaks (HR : PRefSet) p1 s p1' :
      pweaks VF1 p1 s p1' -> is_ok p1' ->
      forall D, R p1 D -> exists D', R p1' D' /\ forall p2', D' p2' -> exists p2, D p2 /\ pweaks VF2 p2 s p2'.
    Proof.
      induction 1 as [p p' Hs | p e p1 s p' Hw Hr IH]; intros Hok D HD.
      - destruct (pref_weak HR None p p' D HD Hs Hok) as (D' & HD' & Hb).
        exists D'. split; [exact HD' |]. intros p2' Hp2'. destruct (Hb _ Hp2') as (p2 & Hp2 & Hw2).
        exists p2. split; [exact Hp2 | constructor; exact Hw2].
      - assert (Hok1 : is_ok p1) by exact (pweaks_ok_src _ _ _ Hr Hok).
        destruct (pref_weak HR (Some e) p p1 D HD Hw Hok1) as (D1 & HD1 & Hb1).
        destruct (IH Hok D1 HD1) as (D' & HD' & Hb').
        exists D'. split; [exact HD' |]. intros p2' Hp2'.
        destruct (Hb' _ Hp2') as (p2a & Hp2a & Hws). destruct (Hb1 _ Hp2a) as (p2 & Hp2 & Hw2).
        exists p2. split; [exact Hp2 | econstructor; [exact Hw2 | exact Hws]].
    Qed.

    (** Inclusion of the realizer traces. *)
    Corollary pref_ptraces (HR : PRefSet) (v1 : State VF1) (v2 : State VF2) (D0 : PSet VF2) :
      R (PossOk v1 []) D0 -> (forall p, D0 p -> p = PossOk v2 []) ->
      forall s, PTraces VF1 v1 s -> PTraces VF2 v2 s.
    Proof.
      intros H0 Hinit s (p1 & Hw & Hok).
      destruct (pref_weaks HR _ _ _ Hw Hok D0 H0) as (D' & HD' & Hb).
      destruct (HR _ _ HD') as ((p2' & Hp2') & Hok' & _).
      destruct (Hb _ Hp2') as (p2 & Hp2 & Hw2). rewrite (Hinit _ Hp2) in Hw2.
      exists p2'. split; [exact Hw2 | exact (Hok' _ Hp2')].
    Qed.

    Section Sim.
      Context {E : RelaxedSig.t} (VE : LTS E) (M : RelaxedModuleImpl E F).

      Abbreviation Cfg := (@TaggedModuleConfig E F VE).

      (** A single-possibility simulation over [VF1] and a refinement give a
          set simulation over [VF2]. *)
      Theorem gsim_refine_gsimset (S1 : Cfg -> Poss VF1 -> Prop) :
        GSimRel VE VF1 M S1 -> PRefSet ->
        GSimSetRel VE VF2 M (fun c D => exists p1, S1 c p1 /\ R p1 D).
      Proof.
        intros HS HR c D (p1 & H1 & HD).
        destruct (HR _ _ HD) as (Hne & Hok & _ & _).
        split; [exact Hne |]. split; [exact Hok |].
        intros ev c' Hst.
        destruct (gsim_gsimset VE VF1 M S1 HS c (fun q => q = p1)
                    (ex_intro _ p1 (conj H1 (fun q => iff_refl _)))) as (_ & _ & Hsim).
        destruct (Hsim _ _ Hst) as (D1 & (p1' & H1' & HD1) & Hb1).
        destruct (Hb1 p1' (proj2 (HD1 p1') eq_refl)) as (q & Hq & Hw). cbn in Hq. subst q.
        assert (Hok1 : is_ok p1').
        { destruct (HS _ _ H1') as ((v & pool & ->) & _). do 2 eexists; reflexivity. }
        destruct (pref_weak HR _ _ _ _ HD Hw Hok1) as (D' & HD' & Hb').
        exists D'. split; [exists p1'; split; [exact H1' | exact HD'] | exact Hb'].
      Qed.

      Corollary gsim_refine_init (S1 : Cfg -> Poss VF1 -> Prop) (σ0 : State VE) (v1 : State VF1) (D0 : PSet VF2) :
        GSimRel VE VF1 M S1 -> PRefSet ->
        S1 (initial_tagged_module VE σ0) (PossOk v1 []) -> R (PossOk v1 []) D0 ->
        GSimSet VE VF2 M (initial_tagged_module VE σ0) D0.
      Proof.
        intros HS HR H1 HD. exists (fun c D => exists p1, S1 c p1 /\ R p1 D).
        split; [exact (gsim_refine_gsimset S1 HS HR) | exists (PossOk v1 []); split; assumption].
      Qed.

      Corollary gsim_refine_rlinp (S1 : Cfg -> Poss VF1 -> Prop) (σ0 : State VE) (v1 : State VF1)
          (v2 : State VF2) (D0 : PSet VF2) :
        GSimRel VE VF1 M S1 -> PRefSet ->
        S1 (initial_tagged_module VE σ0) (PossOk v1 []) -> R (PossOk v1 []) D0 ->
        (forall p, D0 p -> p = PossOk v2 []) ->
        RLinP VE VF2 M σ0 v2.
      Proof.
        intros HS HR H1 HD Hinit.
        exact (gsimset_rlinp VE VF2 M _ σ0 v2 D0 (gsim_refine_gsimset S1 HS HR)
                 (ex_intro _ (PossOk v1 []) (conj H1 HD)) Hinit).
      Qed.

      Corollary gsim_refine_complin (S1 : Cfg -> Poss VF1 -> Prop) (σ0 : State VE) (v1 : State VF1)
          (v2 : State VF2) (D0 : PSet VF2) :
        GSimRel VE VF1 M S1 -> PRefSet ->
        S1 (initial_tagged_module VE σ0) (PossOk v1 []) -> R (PossOk v1 []) D0 ->
        (forall p, D0 p -> p = PossOk v2 []) ->
        RCompLin M VE σ0 VF2 v2.
      Proof.
        intros HS HR H1 HD Hinit.
        exact (gsimset_complin VE VF2 M v2 _ σ0 D0 (gsim_refine_gsimset S1 HS HR)
                 (ex_intro _ (PossOk v1 []) (conj H1 HD)) Hinit).
      Qed.

      Theorem gsim_refine_rel_lin (nu : list (Op F) -> Prop) (S1 : Cfg -> Poss VF1 -> Prop)
          (σ0 : State VE) (v1 : State VF1) (v2 : State VF2) (D0 : PSet VF2) evs c :
        GSimRel VE VF1 M S1 -> PRefSet ->
        S1 (initial_tagged_module VE σ0) (PossOk v1 []) -> R (PossOk v1 []) D0 ->
        (forall p, D0 p -> p = PossOk v2 []) ->
        module_execution_tagged VE M (initial_tagged_module VE σ0) evs c ->
        (forall e, In e (tm_calls c) -> ce_cell F e = DeadCall) ->
        (forall T v, vf_path VF2 v2 T v -> PrefixView.wf T -> PrefixView.complete T ->
           rel_lin (@PrefixView.sel F) T (RelaxedSig.semi_independent F) nu) ->
        rel_lin (@PrefixView.sel F) (overlay_events evs) (RelaxedSig.semi_independent F) nu.
      Proof.
        intros HS HR H1 HD Hinit Hex Hdead HVF.
        exact (gsimset_rel_lin VE VF2 M v2 nu _ σ0 D0 evs c (gsim_refine_gsimset S1 HS HR)
                 (ex_intro _ (PossOk v1 []) (conj H1 HD)) Hinit Hex Hdead HVF).
      Qed.

      Corollary gsim_refine_rel_lin_traces (nu : list (Op F) -> Prop) (S1 : Cfg -> Poss VF1 -> Prop)
          (σ0 : State VE) (v1 : State VF1) (v2 : State VF2) (D0 : PSet VF2) :
        GSimRel VE VF1 M S1 -> PRefSet ->
        S1 (initial_tagged_module VE σ0) (PossOk v1 []) -> R (PossOk v1 []) D0 ->
        (forall p, D0 p -> p = PossOk v2 []) ->
        (forall T v, vf_path VF2 v2 T v -> PrefixView.wf T -> PrefixView.complete T ->
           rel_lin (@PrefixView.sel F) T (RelaxedSig.semi_independent F) nu) ->
        forall s, MTraces VE M σ0 s -> PrefixView.complete s ->
          rel_lin (@PrefixView.sel F) s (RelaxedSig.semi_independent F) nu.
      Proof.
        intros HS HR H1 HD Hinit HVF s (evs & c & Hex & <-) Hcomp.
        exact (gsim_refine_rel_lin nu S1 σ0 v1 v2 D0 evs c HS HR H1 HD Hinit Hex
                 (RelaxedHoareCompLinSpec.gsim_complete_dead VE VF1 M S1 σ0 v1 HS H1 evs c Hex Hcomp) HVF).
      Qed.
    End Sim.
  End Refine.

  Arguments PRefSet {F} VF1 VF2 R.

  (** ** Part 2: effect-at-invocation specifications with abandoned calls *)

  Section EIA.
    Context {F : RelaxedSig.t} {St : Type}.
    Context (δ : St -> forall o : Sig.op (RelaxedSig.effect F), Sig.ar o -> St -> Prop).
    Context (ab : Sig.op (RelaxedSig.effect F) -> Prop).

    Abbreviation inv L := (inv_at (@PrefixView.sel F) L).
    Abbreviation res L := (res_at (@PrefixView.sel F) L).

    (** The abandonment of a call of an operation [o] with [ab o]: the
        state is unchanged and no record is kept. *)
    Definition abandon_step (ev : ThreadEvent F) (s s' : St * list (Op F)) : Prop :=
      match te_ev F ev with
      | InvEv _ o => ab o /\ s' = s
      | ResEv _ _ _ => False
      end.

    Definition eia_step (ev : ThreadEvent F) (s s' : St * list (Op F)) : Prop :=
      RelaxedHoareSpec.ei_step δ ev s s' \/ abandon_step ev s s'.

    Definition EIA : LTS F :=
      {| State := (St * list (Op F))%type; Step := eia_step; Error := fun _ _ => False |}.

    Lemma ei_path_eia v T v' : vf_path (RelaxedHoareSpec.EI δ) v T v' -> vf_path EIA v T v'.
    Proof.
      induction 1 as [v | v ev v1 T v2 Hs Hp IH]; [constructor |].
      econstructor; [left; exact Hs | exact IH].
    Qed.

    (** The key of an event. *)
    Definition ev_key (e : ThreadEvent F) : CallKey F :=
      (te_tid F e, match te_ev F e with InvEv h _ => h | ResEv h _ _ => h end).

    (** Along a well-formed path of [EIA] from [(s0, [])], either no call
        has been abandoned (the path is a path of [EI δ]), or some invoked
        key has no response and no pending record. *)
    Lemma eia_prefix s0 T v :
      vf_path EIA (s0, []) T v -> PrefixView.wf T ->
      vf_path (RelaxedHoareSpec.EI δ) (s0, []) T v \/
      exists k o i, inv T i k o /\ (forall j o' (r : Sig.ar o'), ~ res T j k o' r) /\
                    (forall x, In x (snd v) -> op_key x <> k).
    Proof.
      revert v. induction T as [| ev T IH] using rev_ind; intros v Hp Hwf.
      - left. inversion Hp; subst. constructor.
      - destruct (RelaxedHoareSpec.vf_path_app_inv EIA _ _ _ _ Hp) as (v1 & Hp1 & Hp2).
        inversion Hp2 as [| ? ? v2 ? ? Hs Hp3]; subst. inversion Hp3; subst.
        pose proof (RelaxedHoareSpec.wf_app_l _ _ Hwf) as HwfT.
        destruct Hwf as (Hw1 & _ & Hw3).
        destruct ev as [t [h op | h op r]].
        + (* an invocation *)
          assert (Hfresh : forall i op', ~ inv T i (t, h) op').
          { intros i op' Hi.
            pose proof (Hw1 i (length T) (t, h) op' op (RelaxedHoareSpec.inv_app_l _ _ _ _ _ Hi)
                          (RelaxedHoareSpec.inv_snoc_last T t h op)) as ->.
            pose proof (RelaxedHoareSpec.inv_lt _ _ _ _ Hi). lia. }
          destruct (IH v1 Hp1 HwfT) as [HEI | (k & o & i & Hi & Hnr & Hrec)].
          * destruct Hs as [Hs | Hs].
            -- left. exact (vf_path_snoc (RelaxedHoareSpec.EI δ) _ _ _ _ _ HEI Hs).
            -- cbn in Hs. destruct Hs as [_ ->]. right. exists (t, h), op, (length T).
               split; [apply RelaxedHoareSpec.inv_snoc_last |]. split.
               ++ intros j o' r' Hj. apply RelaxedHoareSpec.res_not_inv_ev in Hj.
                  destruct (Hw3 j (t, h) o' r' (RelaxedHoareSpec.res_app_l _ _ _ _ _ _ Hj)) as (i' & Hij & Hi').
                  pose proof (Hw1 _ _ _ _ _ Hi' (RelaxedHoareSpec.inv_snoc_last T t h op)) as ->.
                  pose proof (RelaxedHoareSpec.res_lt _ _ _ _ _ Hj). lia.
               ++ destruct (RelaxedHoareSpec.einv_path δ (RelaxedSig.semi_independent F) s0 T _ HEI HwfT) as (W & HW).
                  destruct HW as [_ _ Hinv _ Hpend _ _ _].
                  intros x Hx Hk. destruct (Hpend x Hx) as [HxW _].
                  destruct (Hinv x HxW) as (i & Hi). rewrite Hk in Hi. exact (Hfresh _ _ Hi).
          * right. exists k, o, i. split; [exact (RelaxedHoareSpec.inv_app_l _ _ _ _ _ Hi) |]. split.
            -- intros j o' r' Hj. exact (Hnr j o' r' (RelaxedHoareSpec.res_not_inv_ev _ _ _ _ _ _ _ _ Hj)).
            -- destruct Hs as [Hs | Hs]; cbn in Hs.
               ++ destruct Hs as (r & st' & _ & ->). intros x [<- | Hx].
                  ** cbn. intros <-. exact (Hfresh _ _ Hi).
                  ** exact (Hrec x Hx).
               ++ destruct Hs as [_ ->]. exact Hrec.
        + (* a response *)
          destruct Hs as [Hs | Hs]; [| cbn in Hs; contradiction].
          destruct (IH v1 Hp1 HwfT) as [HEI | (k & o & i & Hi & Hnr & Hrec)].
          * left. exact (vf_path_snoc (RelaxedHoareSpec.EI δ) _ _ _ _ _ HEI Hs).
          * right. cbn in Hs. destruct Hs as (P1 & P2 & HP & ->).
            assert (Hk : (t, h) <> k).
            { intros <-. apply (Hrec (Build_Op (t, h) op r)); [| reflexivity].
              rewrite HP. apply in_or_app. right. left. reflexivity. }
            exists k, o, i. split; [exact (RelaxedHoareSpec.inv_app_l _ _ _ _ _ Hi) |]. split.
            -- intros j o' r' Hj. destruct (RelaxedHoareSpec.res_snoc_inv _ _ _ _ _ _ Hj) as [Hj' | [_ Heq]].
               ++ exact (Hnr _ _ _ Hj').
               ++ apply Hk. apply (f_equal ev_key) in Heq. cbn in Heq. destruct k as [tk hk]. exact Heq.
            -- intros x Hx. apply Hrec. rewrite HP. apply in_app_or in Hx. apply in_or_app.
               destruct Hx as [Hx | Hx]; [left; exact Hx | right; right; exact Hx].
    Qed.

    (** The keys of the pending records are invoked keys. *)
    Lemma eia_recs_invoked s0 T v :
      vf_path EIA (s0, []) T v -> forall x, In x (snd v) -> exists i o, inv T i (op_key x) o.
    Proof.
      revert v. induction T as [| ev T IH] using rev_ind; intros v Hp.
      - inversion Hp; subst. intros x [].
      - destruct (RelaxedHoareSpec.vf_path_app_inv EIA _ _ _ _ Hp) as (v1 & Hp1 & Hp2).
        inversion Hp2 as [| ? ? v2 ? ? Hs Hp3]; subst. inversion Hp3; subst.
        intros x Hx.
        assert (Hold : In x (snd v1) -> exists i o, inv (T ++ [ev]) i (op_key x) o).
        { intros Hx1. destruct (IH v1 Hp1 x Hx1) as (i & o & Hi).
          exists i, o. exact (RelaxedHoareSpec.inv_app_l _ _ _ _ _ Hi). }
        destruct ev as [t [h op | h op r]]; destruct Hs as [Hs | Hs]; cbn in Hs.
        + destruct Hs as (r & st' & _ & ->). cbn in Hx. destruct Hx as [<- | Hx]; [| exact (Hold Hx)].
          exists (length T), op. apply RelaxedHoareSpec.inv_snoc_last.
        + destruct Hs as [_ ->]. exact (Hold Hx).
        + destruct Hs as (P1 & P2 & HP & ->). apply Hold. rewrite HP. cbn in Hx.
          apply in_app_or in Hx as [Hx | Hx]; apply in_or_app; [left | right; right]; exact Hx.
        + contradiction.
    Qed.

    (** Along a path from a state with no pending record of [k], on which
        [k] is not invoked, [k] has no response. *)
    Lemma eia_no_rec_no_res (k : CallKey F) v T v' :
      vf_path EIA v T v' -> (forall x, In x (snd v) -> op_key x <> k) ->
      (forall i o, ~ inv T i k o) -> forall j o (r : Sig.ar o), ~ res T j k o r.
    Proof.
      induction 1 as [v | v ev v1 T v2 Hs Hp IH]; intros Hrec Hinv j o r Hj.
      - destruct Hj as (x & Hx & _). destruct j; discriminate Hx.
      - destruct j as [| j].
        + destruct Hj as (x & Hx & Hsel). cbn in Hx. injection Hx as Hx. subst x.
          cbn in Hsel. injection Hsel as Hsel. subst ev.
          destruct Hs as [Hs | Hs]; cbn in Hs; [| contradiction].
          destruct Hs as (P1 & P2 & HP & _). apply (Hrec (Build_Op (fst k, snd k) o r)).
          * rewrite HP. apply in_or_app. right. left. reflexivity.
          * destruct k; reflexivity.
        + refine (IH _ (fun i o' Hi => Hinv (S i) o' (RelaxedHoareSpec.inv_cons_S _ _ _ _ _ Hi)) j o r Hj).
          destruct ev as [t [h op | h op ret]]; destruct Hs as [Hs | Hs]; cbn in Hs.
          * destruct Hs as (r' & st' & _ & ->). cbn. intros x [<- | Hx] Hk.
            -- cbn in Hk. subst k. exact (Hinv 0 op (RelaxedHoareSpec.inv_cons_0 T (t, h) op)).
            -- exact (Hrec x Hx Hk).
          * destruct Hs as [_ ->]. exact Hrec.
          * destruct Hs as (P1 & P2 & HP & ->). cbn. intros x Hx. apply Hrec. rewrite HP.
            apply in_app_or in Hx as [Hx | Hx]; apply in_or_app; [left | right; right]; exact Hx.
          * contradiction.
    Qed.

    (** An abandoned call never responds: along a well-formed path of
        [EIA] from [(s0, [])] whose step at the invocation of [(t, h)] is
        the abandonment (the state [v1] is unchanged), no response of
        [(t, h)] follows. *)
    Theorem eia_abandon_no_res s0 T1 v1 t h o T2 v2 :
      vf_path EIA (s0, []) T1 v1 -> ab o -> vf_path EIA v1 T2 v2 ->
      PrefixView.wf (T1 ++ Build_ThreadEvent t (InvEv h o) :: T2) ->
      forall j o' (r : Sig.ar o'), ~ res T2 j (t, h) o' r.
    Proof.
      intros Hp1 _ Hp2 (Hw1 & _ & _).
      assert (Hlast : inv (T1 ++ Build_ThreadEvent t (InvEv h o) :: T2) (length T1) (t, h) o).
      { replace (T1 ++ Build_ThreadEvent t (InvEv h o) :: T2) with ((T1 ++ [Build_ThreadEvent t (InvEv h o)]) ++ T2)
          by (rewrite <- app_assoc; reflexivity).
        apply RelaxedHoareSpec.inv_app_l. apply RelaxedHoareSpec.inv_snoc_last. }
      apply (eia_no_rec_no_res (t, h) v1 T2 v2 Hp2).
      - intros x Hx Hk. destruct (eia_recs_invoked s0 T1 v1 Hp1 x Hx) as (i & o'' & Hi). rewrite Hk in Hi.
        pose proof (RelaxedHoareSpec.inv_lt _ _ _ _ Hi) as Hlt.
        pose proof (Hw1 _ _ _ _ _ (RelaxedHoareSpec.inv_app_l _ (Build_ThreadEvent t (InvEv h o) :: T2) _ _ _ Hi) Hlast).
        lia.
      - intros i o'' Hi.
        assert (Hi' : inv (T1 ++ Build_ThreadEvent t (InvEv h o) :: T2) (S (length T1 + i)) (t, h) o'').
        { destruct Hi as (x & Hx & Hs). exists x. split; [| exact Hs].
          rewrite nth_error_app2 by lia. replace (S (length T1 + i) - length T1) with (S i) by lia. exact Hx. }
        pose proof (Hw1 _ _ _ _ _ Hi' Hlast). lia.
    Qed.

    (** Complete, well-formed paths abandon no call. *)
    Theorem eia_complete_ei s0 T v :
      vf_path EIA (s0, []) T v -> PrefixView.wf T -> PrefixView.complete T ->
      vf_path (RelaxedHoareSpec.EI δ) (s0, []) T v.
    Proof.
      intros Hp Hwf Hc. destruct (eia_prefix s0 T v Hp Hwf) as [H | (k & o & i & Hi & Hnr & _)]; [exact H |].
      destruct (Hc _ _ _ Hi) as (j & r & Hj). destruct (Hnr _ _ _ Hj).
    Qed.

    Corollary eia_complete_iff s0 T v :
      PrefixView.wf T -> PrefixView.complete T ->
      (vf_path EIA (s0, []) T v <-> vf_path (RelaxedHoareSpec.EI δ) (s0, []) T v).
    Proof.
      intros Hwf Hc. split; [intros Hp; exact (eia_complete_ei s0 T v Hp Hwf Hc) | apply ei_path_eia].
    Qed.

    (** The hypothesis [HVF] of [RelaxedGSimSet.gsimset_rel_lin] for
        [VF := EIA δ ab], [v0 := (s0, [])] and [nu := seq_legal δ s0]. *)
    Theorem eia_hvf (s0 : St) :
      forall T v, vf_path EIA (s0, []) T v -> PrefixView.wf T -> PrefixView.complete T ->
        rel_lin (@PrefixView.sel F) T (RelaxedSig.semi_independent F) (RelaxedHoareSpec.seq_legal δ s0).
    Proof.
      intros T v Hp Hwf Hc. exact (RelaxedHoareSpec.ei_hvf δ s0 T v (eia_complete_ei s0 T v Hp Hwf Hc) Hwf Hc).
    Qed.

    Corollary eia_sound_pres (s0 : St) : ViewLHL.sound_pres (RelaxedHoareSpec.seq_legal δ s0) EIA (s0, []).
    Proof. exact (eia_hvf s0). Qed.

    (** In the possibility LTS of [EIA δ ab], the abandonment of a call is
        an abstract invocation step: its entry moves from [ls_inv o] to
        [ls_lini o], the state is unchanged. *)
    Lemma poss_abandon t h o (v : State EIA) pool pool' :
      ab o -> lin_invoke_update t h o pool pool' -> poss_step EIA (PossOk v pool) (PossOk v pool').
    Proof.
      intros Hab Hlin. exists (t, h). eapply psa_inv; [exact Hlin |]. right. cbn. split; [exact Hab | reflexivity].
    Qed.

    (** A pending entry in phase [ls_inv o] blocks the abstract invocation
        of a younger call of its thread whose operation is not
        semi-independent of [o]; an entry in phase [ls_lini o] blocks
        none. *)
    Lemma inv_entry_blocks t h o op :
      ~ RelaxedSig.semi_independent F o op ->
      ~ older_entry_allows_invocation t op (make_lin_entry (t, h) (ls_inv o)).
    Proof. intros Hn [Ht | Hs]; [apply Ht; reflexivity | exact (Hn Hs)]. Qed.

    Lemma lini_entry_allows t op k o : older_entry_allows_invocation t op (make_lin_entry k (@ls_lini F o)).
    Proof. right. exact I. Qed.
  End EIA.

  Arguments abandon_step {F St} ab ev s s'.
  Arguments eia_step {F St} δ ab ev s s'.
  Arguments EIA {F St} δ ab.

  (** ** Part 3: refinement into [EIA] *)

  Section RefineEIA.
    Context {E F : RelaxedSig.t} {St : Type} (VE : LTS E) (VF1 : LTS F) (M : RelaxedModuleImpl E F).
    Context (δ : St -> forall o : Sig.op (RelaxedSig.effect F), Sig.ar o -> St -> Prop).
    Context (ab : Sig.op (RelaxedSig.effect F) -> Prop).

    Corollary gsim_refine_complin_eia (R : Poss VF1 -> PSet (EIA δ ab) -> Prop)
        (S1 : @TaggedModuleConfig E F VE -> Poss VF1 -> Prop) (σ0 : State VE) (v1 : State VF1)
        (s0 : St) (D0 : PSet (EIA δ ab)) :
      GSimRel VE VF1 M S1 -> PRefSet VF1 (EIA δ ab) R ->
      S1 (initial_tagged_module VE σ0) (PossOk v1 []) -> R (PossOk v1 []) D0 ->
      (forall p, D0 p -> p = @PossOk F (EIA δ ab) (s0, []) []) ->
      RCompLin M VE σ0 (EIA δ ab) (s0, []).
    Proof. exact (gsim_refine_complin VF1 (EIA δ ab) R VE M S1 σ0 v1 (s0, []) D0). Qed.

    Theorem gsim_refine_rel_lin_eia (R : Poss VF1 -> PSet (EIA δ ab) -> Prop)
        (S1 : @TaggedModuleConfig E F VE -> Poss VF1 -> Prop) (σ0 : State VE) (v1 : State VF1)
        (s0 : St) (D0 : PSet (EIA δ ab)) :
      GSimRel VE VF1 M S1 -> PRefSet VF1 (EIA δ ab) R ->
      S1 (initial_tagged_module VE σ0) (PossOk v1 []) -> R (PossOk v1 []) D0 ->
      (forall p, D0 p -> p = @PossOk F (EIA δ ab) (s0, []) []) ->
      forall s, MTraces VE M σ0 s -> PrefixView.complete s ->
        rel_lin (@PrefixView.sel F) s (RelaxedSig.semi_independent F) (RelaxedHoareSpec.seq_legal δ s0).
    Proof.
      intros HS HR H1 HD Hinit.
      exact (gsim_refine_rel_lin_traces VF1 (EIA δ ab) R VE M (RelaxedHoareSpec.seq_legal δ s0) S1 σ0 v1 (s0, []) D0
               HS HR H1 HD Hinit (eia_hvf δ ab s0)).
    Qed.
  End RefineEIA.

  (** ** Part 4: two singleton instances *)

  (** The identity refinement: every possibility is related to its
      singleton.  With it, [gsim_refine_gsimset] gives
      [RelaxedGSimSet.gsim_gsimset]. *)
  Section Identity.
    Context {F : RelaxedSig.t} (VF : LTS F).

    Definition RId (p : Poss VF) (D : PSet VF) : Prop := is_ok p /\ forall q, D q <-> q = p.

    Lemma pref_id : PRefSet VF VF RId.
    Proof.
      intros p D (Hok & HD). split; [exists p; apply HD; reflexivity |]. split.
      { intros q Hq. apply HD in Hq. subst q. exact Hok. }
      split.
      - intros p' Hst Hok'. exists (fun q => q = p'). split; [split; [exact Hok' | tauto] |].
        intros q ->. exists p. split; [apply HD; reflexivity | apply rt_step; exact Hst].
      - intros e p' Hov. exists (fun q => q = p').
        split; [split; [exact (poss_overlay_ok_r VF e p p' Hov) | tauto] |].
        intros q ->. exists p. split; [apply HD; reflexivity |].
        exists p, p'. split; [apply rt_refl | split; [exact Hov | apply rt_refl]].
    Qed.
  End Identity.

  (** [EI δ] refines into [EIA δ ab] by the identity on states: every
      simulation over [EI δ] gives a set simulation over [EIA δ ab]. *)
  Section EIEIA.
    Context {F : RelaxedSig.t} {St : Type}.
    Context (δ : St -> forall o : Sig.op (RelaxedSig.effect F), Sig.ar o -> St -> Prop).
    Context (ab : Sig.op (RelaxedSig.effect F) -> Prop).

    Definition poss_ei_eia (p : Poss (RelaxedHoareSpec.EI δ)) : Poss (EIA δ ab) :=
      match p with
      | PossOk v pool => @PossOk F (EIA δ ab) v pool
      | PossError => @PossError F (EIA δ ab)
      end.

    Lemma poss_step_ei_eia p p' :
      poss_step (RelaxedHoareSpec.EI δ) p p' -> poss_step (EIA δ ab) (poss_ei_eia p) (poss_ei_eia p').
    Proof.
      intros (owner & Hst).
      destruct Hst as [t h op v v' pool pool' Hlin Hlts | t h op ret v v' pool pool' Hlin Hlts
                      | t h op v pool Hlin Herr | t h op ret v pool Hlin Herr]; cbn.
      - exists (t, h). eapply psa_inv; [exact Hlin | left; exact Hlts].
      - exists (t, h). eapply psa_ret; [exact Hlin | left; exact Hlts].
      - destruct Herr.
      - destruct Herr.
    Qed.

    Lemma poss_overlay_ei_eia e p p' :
      poss_overlay (RelaxedHoareSpec.EI δ) e p p' -> poss_overlay (EIA δ ab) e (poss_ei_eia p) (poss_ei_eia p').
    Proof.
      unfold poss_overlay. destruct (te_ev F e); intros H; inversion H; subst; cbn; constructor; assumption.
    Qed.

    Lemma pweak_ei_eia o p p' :
      pweak (RelaxedHoareSpec.EI δ) o p p' -> pweak (EIA δ ab) o (poss_ei_eia p) (poss_ei_eia p').
    Proof.
      assert (Hs : forall q q', poss_steps (RelaxedHoareSpec.EI δ) q q' ->
                     poss_steps (EIA δ ab) (poss_ei_eia q) (poss_ei_eia q')).
      { clear p p'. induction 1 as [p p' H | p | p p1 p' _ IH1 _ IH2].
        - apply rt_step. exact (poss_step_ei_eia _ _ H).
        - apply rt_refl.
        - exact (rt_trans _ _ _ _ _ IH1 IH2). }
      destruct o as [e |]; cbn.
      - intros (p1 & p2 & H1 & H2 & H3). exists (poss_ei_eia p1), (poss_ei_eia p2).
        split; [exact (Hs _ _ H1) |]. split; [exact (poss_overlay_ei_eia e p1 p2 H2) | exact (Hs _ _ H3)].
      - exact (Hs p p').
    Qed.

    Lemma pweaks_ei_eia p s p' :
      pweaks (RelaxedHoareSpec.EI δ) p s p' -> pweaks (EIA δ ab) (poss_ei_eia p) s (poss_ei_eia p').
    Proof.
      induction 1 as [p p' H | p e p1 s p' Hw _ IH].
      - constructor. exact (pweak_ei_eia None p p' H).
      - econstructor; [exact (pweak_ei_eia (Some e) p p1 Hw) | exact IH].
    Qed.

    (** Every realizer trace of [EI δ] is a realizer trace of [EIA δ ab]. *)
    Corollary ptraces_ei_eia (v : St * list (Op F)) s :
      PTraces (RelaxedHoareSpec.EI δ) v s -> PTraces (EIA δ ab) v s.
    Proof.
      intros (p & Hw & (v' & pool & ->)). exists (@PossOk F (EIA δ ab) v' pool).
      split; [exact (pweaks_ei_eia _ _ _ Hw) | do 2 eexists; reflexivity].
    Qed.

    Definition REIA (p : Poss (RelaxedHoareSpec.EI δ)) (D : PSet (EIA δ ab)) : Prop :=
      is_ok p /\ forall q, D q <-> q = poss_ei_eia p.

    Lemma pref_ei_eia : PRefSet (RelaxedHoareSpec.EI δ) (EIA δ ab) REIA.
    Proof.
      assert (Hcok : forall p, is_ok p -> is_ok (poss_ei_eia p)).
      { intros p (v & pool & ->). do 2 eexists; reflexivity. }
      intros p D (Hok & HD). split; [exists (poss_ei_eia p); apply HD; reflexivity |]. split.
      { intros q Hq. apply HD in Hq. subst q. exact (Hcok p Hok). }
      split.
      - intros p' Hst Hok'. exists (fun q => q = poss_ei_eia p'). split; [split; [exact Hok' | tauto] |].
        intros q ->. exists (poss_ei_eia p). split; [apply HD; reflexivity |].
        apply rt_step. exact (poss_step_ei_eia p p' Hst).
      - intros e p' Hov. exists (fun q => q = poss_ei_eia p').
        split; [split; [exact (poss_overlay_ok_r _ e p p' Hov) | tauto] |].
        intros q ->. exists (poss_ei_eia p). split; [apply HD; reflexivity |].
        exists (poss_ei_eia p), (poss_ei_eia p'). split; [apply rt_refl |].
        split; [exact (poss_overlay_ei_eia e p p' Hov) | apply rt_refl].
    Qed.

    Corollary gsim_ei_eia_gsimset {E : RelaxedSig.t} (VE : LTS E) (M : RelaxedModuleImpl E F)
        (S1 : @TaggedModuleConfig E F VE -> Poss (RelaxedHoareSpec.EI δ) -> Prop) :
      GSimRel VE (RelaxedHoareSpec.EI δ) M S1 ->
      GSimSetRel VE (EIA δ ab) M (fun c D => exists p1, S1 c p1 /\ REIA p1 D).
    Proof.
      intros HS. exact (gsim_refine_gsimset _ (EIA δ ab) REIA VE M S1 HS pref_ei_eia).
    Qed.
  End EIEIA.

  (** ** Part 5: complete traces of a set simulation *)

  Section SetTraces.
    Context {E F : RelaxedSig.t} (VE : LTS E) (VF : LTS F) (M : RelaxedModuleImpl E F) (v0 : State VF).

    (** A complete overlay trace of an execution simulated by sets leaves
        every call of the final configuration returned. *)
    Lemma gsimset_complete_dead S σ0 D0 evs c :
      GSimSetRel VE VF M S -> S (initial_tagged_module VE σ0) D0 -> (forall p, D0 p -> p = PossOk v0 []) ->
      module_execution_tagged VE M (initial_tagged_module VE σ0) evs c ->
      PrefixView.complete (overlay_events evs) ->
      forall e, In e (tm_calls c) -> ce_cell F e = DeadCall.
    Proof.
      intros HS H0 Hinit Hex Hcomp e He.
      destruct (gsimset_run VE VF M v0 S σ0 D0 evs c HS H0 Hinit Hex) as (run & v & pool & HI & Hc).
      destruct e as [t h [op ret |]]; [exfalso | reflexivity].
      destruct (ri_cact _ _ _ _ _ _ HI t h op ret He) as ((i & Hi) & Hno).
      rewrite Hc in Hi, Hno. destruct (Hcomp _ _ _ Hi) as (j & r & Hj). exact (Hno _ _ _ Hj).
    Qed.

    (** [RelaxedGSimSet.gsimset_rel_lin] on the trace set [MTraces]. *)
    Theorem gsimset_rel_lin_traces (nu : list (Op F) -> Prop) S σ0 D0 :
      GSimSetRel VE VF M S -> S (initial_tagged_module VE σ0) D0 -> (forall p, D0 p -> p = PossOk v0 []) ->
      (forall T v, vf_path VF v0 T v -> PrefixView.wf T -> PrefixView.complete T ->
         rel_lin (@PrefixView.sel F) T (RelaxedSig.semi_independent F) nu) ->
      forall s, MTraces VE M σ0 s -> PrefixView.complete s ->
        rel_lin (@PrefixView.sel F) s (RelaxedSig.semi_independent F) nu.
    Proof.
      intros HS H0 Hinit HVF s (evs & c & Hex & <-) Hcomp.
      exact (gsimset_rel_lin VE VF M v0 nu S σ0 D0 evs c HS H0 Hinit Hex
               (gsimset_complete_dead S σ0 D0 evs c HS H0 Hinit Hex Hcomp) HVF).
    Qed.
  End SetTraces.

  (** ** Part 6: transfer of an RLHL proof along a map of presentations

      [er] maps the states of a presentation [VF'] to those of [VF].  The
      invariant, the rely and the guarantee of an RLHL proof over [VF] are
      read through [er] ([tI], [tR], [tG]).  [GLift]: every run of
      abstract linearization steps of [VF] that a guarantee step of the
      proof takes, from an [I]-state to an [I]-state, is the image of a run
      of [VF'].  Under [GLift], [rlhl2_transfer] turns the RLHL hypotheses
      over [VF] into the RLHL hypotheses over [VF'], for the same module,
      the same underlay and the initial state [v0] with [er v0] the initial
      state over [VF]. *)

  Section Transfer.
    Import RelaxedHoareBase.
    Context {E F : RelaxedSig.t} {VE : LTS E} {VF VF' : LTS F}.
    Context (er : State VF' -> State VF).

    Definition perase (p : Poss VF') : Poss VF :=
      match p with PossOk v pool => PossOk (er v) pool | PossError => PossError end.

    Definition pserase (s : PState VE VF') : PState VE VF :=
      (ps_mem s, perase (ps_poss s), ps_ghost s).

    Context (I : Assn VE VF) (R G : CallKey F -> PRel VE VF).

    Definition tI : Assn VE VF' := fun s => I (pserase s).
    Definition tR (k : CallKey F) : PRel VE VF' := fun s s' => R k (pserase s) (pserase s').
    Definition tG (k : CallKey F) : PRel VE VF' := fun s s' => G k (pserase s) (pserase s').

    (** The lifting condition. *)
    Definition GLift : Prop :=
      forall k s σ' p1 γ', I (pserase s) -> I (σ', p1, γ') -> G k (pserase s) (σ', p1, γ') ->
        poss_steps VF (perase (ps_poss s)) p1 ->
        exists p1', perase p1' = p1 /\ poss_steps VF' (ps_poss s) p1'.

    Lemma perase_invoke t h op p p' :
      poss_invoke VF' t h op p p' -> poss_invoke VF t h op (perase p) (perase p').
    Proof. intros H. inversion H; subst. cbn. constructor. exact Hinsert. Qed.

    Lemma perase_return t h op r p p' :
      poss_return VF' t h op r p p' -> poss_return VF t h op r (perase p) (perase p').
    Proof. intros H. inversion H; subst. cbn. constructor. exact Hremove. Qed.

    Lemma perase_ok p v pool : perase p = PossOk v pool -> exists v', p = PossOk v' pool /\ er v' = v.
    Proof. destruct p as [v' pool' |]; cbn; [intros H; injection H as <- <-; eauto | discriminate]. Qed.

    Lemma cr_cases {X : Type} (r : X -> X -> Prop) x y : clos_refl X r x y -> r x y \/ x = y.
    Proof. intros []; auto. Qed.

    Theorem rlhl2_transfer (M : RelaxedModuleImpl E F) (σ0 : State VE) (v0 : State VF') :
      GLift -> RLHL2Hyps I R G M σ0 (er v0) -> RLHL2Hyps tI tR tG M σ0 v0.
    Proof.
      intros HL [Hsem Hgr Hir Hrr Hok Hinit]. constructor.
      - intros t op h tr ret Hprod.
        destruct (Hsem t op h tr ret Hprod) as (A & [Hemit Hstab Hret] & Hin).
        exists (fun l s => A l (pserase s)). split.
        + constructor.
          * intros pre m post Hfr σ p γ γ' Hge HA HI σ' Hst.
            destruct (Hemit pre m post Hfr σ (perase p) γ γ' Hge HA HI σ' Hst)
              as (p1 & Hps & HA' & HI' & HG).
            destruct (HL (t, h) (σ, p, γ) σ' p1 γ' HI HI' HG Hps) as (p1' & <- & Hps').
            exists p1'. split; [exact Hps' |]. split; [exact HA' |]. split; [exact HI' | exact HG].
          * intros l s s' HA Hr HI. exact (Hstab l _ _ HA Hr HI).
          * intros [[σ p] γ] HA HI Hno.
            destruct (Hret _ HA HI Hno) as (p1 & Hps & (v & pool & -> & Hlk) & HI1 & HG & Hrm).
            assert (Hlift : exists p1', perase p1' = PossOk v pool /\ poss_steps VF' p p1' /\
                              clos_refl _ (tG (t, h)) (σ, p, γ) (σ, p1', γ)).
            { destruct (cr_cases _ _ _ HG) as [HG' | Heq].
              - destruct (HL (t, h) (σ, p, γ) σ (PossOk v pool) γ HI HI1 HG' Hps) as (p1' & Hp1' & Hps').
                exists p1'. split; [exact Hp1' |]. split; [exact Hps' |]. apply r_step.
                unfold tG, pserase. cbn. rewrite Hp1'. exact HG'.
              - exists p. injection Heq as Heq. split; [exact Heq |]. split; [apply rt_refl | apply r_refl]. }
            destruct Hlift as (p1' & Hp1' & Hps' & HG').
            destruct (perase_ok _ _ _ Hp1') as (v' & -> & Hv').
            exists (PossOk v' pool). split; [exact Hps' |]. split; [exists v', pool; split; [reflexivity | exact Hlk] |].
            split; [unfold tI, pserase; cbn; rewrite Hv'; exact HI1 |]. split; [exact HG' |].
            intros p2 Hpr. apply perase_return in Hpr. cbn in Hpr. rewrite Hv' in Hpr.
            exact (Hrm _ Hpr).
        + intros σ p γ p' HI Hpi. exact (Hin σ (perase p) γ (perase p') HI (perase_invoke _ _ _ _ _ Hpi)).
      - intros k k' s s' Hne HG. exact (Hgr k k' _ _ Hne HG).
      - intros k k' op tr ret s p' Hne Hprod HI Hpi.
        exact (Hir k k' op tr ret (pserase s) (perase p') Hne Hprod HI (perase_invoke _ _ _ _ _ Hpi)).
      - intros k k' op r s p2 Hne HI Hpr Hno.
        exact (Hrr k k' op r (pserase s) (perase p2) Hne HI (perase_return _ _ _ _ _ _ Hpr) Hno).
      - intros [[σ p] γ] HI. destruct (Hok _ HI) as (v & pool & Hp & Hwf). cbn in Hp.
        destruct (perase_ok _ _ _ Hp) as (v' & -> & _). exists v', pool. split; [reflexivity | exact Hwf].
      - exact Hinit.
    Qed.
  End Transfer.

  (** *** Erasing a global simulation along a map of presentations

      For a map [er] that maps steps to steps and errors to errors and has
      a right inverse [el], the global simulation [RSim] of the proof read
      through [er] erases to the global simulation of the original proof
      ([rsim_erase]). *)

  Section Erase.
    Import RelaxedHoareBase RelaxedHoareGSim.
    Context {E F : RelaxedSig.t} {VE : LTS E} {VF VF' : LTS F}.
    Context (er : State VF' -> State VF) (el : State VF -> State VF').
    Context (Hel : forall v, er (el v) = v).
    Context (Hstep : forall ev v v', Step VF' ev v v' -> Step VF ev (er v) (er v')).
    Context (Herr : forall ev v, Error VF' ev v -> Error VF ev (er v)).
    Context (I : Assn VE VF) (R G : CallKey F -> PRel VE VF).

    Lemma perase_step p p' : poss_step VF' p p' -> poss_step VF (perase er p) (perase er p').
    Proof.
      intros [k H]. exists k. destruct H; cbn.
      - eapply psa_inv; [exact Hlin | exact (Hstep _ _ _ Hlts)].
      - eapply psa_ret; [exact Hlin | exact (Hstep _ _ _ Hlts)].
      - eapply psa_inv_error; [exact Hlin | exact (Herr _ _ Herror)].
      - eapply psa_ret_error; [exact Hlin | exact (Herr _ _ Herror)].
    Qed.

    Lemma perase_steps p p' : poss_steps VF' p p' -> poss_steps VF (perase er p) (perase er p').
    Proof.
      induction 1 as [p p' H | p | p p1 p' _ IH1 _ IH2].
      - apply rt_step. exact (perase_step _ _ H).
      - apply rt_refl.
      - exact (rt_trans _ _ _ _ _ IH1 IH2).
    Qed.

    Definition plift (p : Poss VF) : Poss VF' :=
      match p with PossOk v pool => PossOk (el v) pool | PossError => PossError end.

    Lemma perase_plift p : perase er (plift p) = p.
    Proof. destruct p as [v pool |]; cbn; [rewrite Hel |]; reflexivity. Qed.

    Definition pslift (s : PState VE VF) : PState VE VF' := (ps_mem s, plift (ps_poss s), ps_ghost s).

    Lemma pserase_pslift s : pserase er (pslift s) = s.
    Proof.
      destruct s as [[σ p] γ]. unfold pserase, pslift. cbn. rewrite perase_plift. reflexivity.
    Qed.

    Lemma return_lift t h op r p1 p2 :
      poss_return VF t h op r (perase er p1) p2 -> exists p2', poss_return VF' t h op r p1 p2' /\ perase er p2' = p2.
    Proof.
      destruct p1 as [v pool |]; cbn; intros H; inversion H; subst.
      exists (PossOk v pool'). split; [constructor; exact Hremove | reflexivity].
    Qed.

    Lemma retcond_erase k op r s :
      RetCond (tI er I) (tG er G) k op r s -> RetCond I G k op r (pserase er s).
    Proof.
      intros (p1 & Hps & (v & pool & -> & Hlk) & HI & HG & Hrm).
      exists (PossOk (er v) pool). split; [exact (perase_steps _ _ Hps) |].
      split; [exists (er v), pool; split; [reflexivity | exact Hlk] |].
      split; [exact HI |]. split.
      - destruct (cr_cases _ _ _ HG) as [HG' | Heq].
        + apply r_step. exact HG'.
        + destruct s as [[σ p] γ]. cbn in Heq. injection Heq as Hp. subst p. apply r_refl.
      - intros p2 Hr. destruct (return_lift _ _ _ _ (PossOk v pool) p2 Hr) as (p2' & Hr' & <-).
        exact (Hrm p2' Hr').
    Qed.

    Lemma callsafe_erase k op ret :
      forall l s, (exists s', pserase er s' = s /\ CallSafe (tI er I) (tR er R) (tG er G) k op ret l s') ->
        CallSafe I R G k op ret l s.
    Proof.
      cofix CIH. intros l s (s' & <- & Hcs).
      destruct Hcs as [l1 s1 HI Hemit Hrely Hret]. constructor.
      - exact HI.
      - intros pre m post Hl Hfr γ' σ' Hge Hst.
        destruct (Hemit pre m post Hl Hfr γ' σ' Hge Hst) as (p' & Hps & HI' & HG & Hcs').
        exists (perase er p'). split; [exact (perase_steps _ _ Hps) |]. split; [exact HI' |]. split; [exact HG |].
        apply CIH. exists (σ', p', γ'). split; [reflexivity | exact Hcs'].
      - intros s2 HR HI2. apply CIH. exists (pslift s2). split; [apply pserase_pslift |].
        apply Hrely.
        + unfold tR. rewrite pserase_pslift. exact HR.
        + unfold tI. rewrite pserase_pslift. exact HI2.
      - intros Hl Hno. exact (retcond_erase k op ret s1 (Hret Hl Hno)).
    Qed.

    (** A configuration related to [p] by the simulation of the proof read
        through [er] is related to [perase er p] by the simulation of the
        original proof. *)
    Lemma rsim_erase c p : RSim (tI er I) (tR er R) (tG er G) c p -> RSim I R G c (perase er p).
    Proof.
      intros [Hinv Hown Hdom Hcalls]. constructor.
      - exact Hinv.
      - exact Hown.
      - destruct Hdom as (v & pool & -> & Hd). exists (er v), pool. split; [reflexivity | exact Hd].
      - intros e He. specialize (Hcalls e He). unfold CallSt in Hcalls |- *.
        destruct (ce_cell F e) as [op ret |]; [| exact Hcalls].
        destruct Hcalls as (l & Hq & Hf & Hcs). exists l. split; [exact Hq |]. split; [exact Hf |].
        apply (callsafe_erase (call_key e) op ret l). exists (proj c p). split; [reflexivity | exact Hcs].
    Qed.
  End Erase.

  (** *** Phases are monotone

      An abstract linearization step at a key [j] moves the entry of [j]
      to a later phase and leaves every other entry in place
      ([step_at_shape]); along a run, the phase of every key is
      nondecreasing ([steps_rank]). *)

  Section PoolSplit.
    Context {F : RelaxedSig.t}.

    Lemma make_lin_entry_key (k : CallKey F) st : lin_key (make_lin_entry k st) = k.
    Proof. destruct k; reflexivity. Qed.

    Lemma make_lin_entry_inj (k k' : CallKey F) st st' :
      make_lin_entry k st = make_lin_entry k' st' -> k = k' /\ st = st'.
    Proof.
      destruct k, k'. unfold make_lin_entry. cbn. intros H. injection H as -> -> ->. auto.
    Qed.

    Lemma in_mid {X : Type} (pre post : list X) x y : In y (pre ++ x :: post) <-> y = x \/ In y (pre ++ post).
    Proof.
      rewrite !in_app_iff. cbn. split; [intros [H | [H | H]]; auto | intros [H | [H | H]]; auto].
    Qed.

    Lemma liu_split t h op (pool pool' : LinPool F) :
      lin_invoke_update t h op pool pool' ->
      exists pre post, pool = pre ++ make_lin_entry (t, h) (ls_inv op) :: post /\
        pool' = pre ++ make_lin_entry (t, h) (ls_lini op) :: post /\
        ~ In (t, h) (lin_domain pre) /\ invocation_ready t op post.
    Proof.
      induction 1 as [older Hready | e pool pool' Hneq Hu IH].
      - exists [], older. split; [reflexivity |]. split; [reflexivity |]. split; [intros [] | exact Hready].
      - destruct IH as (pre & post & -> & -> & Hn & Hr). exists (e :: pre), post.
        split; [reflexivity |]. split; [reflexivity |]. split; [| exact Hr].
        cbn. intros [H | H]; [exact (Hneq H) | exact (Hn H)].
    Qed.

    Lemma lu_split k b a (pool pool' : LinPool F) :
      lin_update k b a pool pool' ->
      exists pre post, pool = pre ++ make_lin_entry k b :: post /\
        pool' = pre ++ make_lin_entry k a :: post /\ ~ In k (lin_domain pre).
    Proof.
      induction 1 as [tail | e pool pool' Hneq Hu IH].
      - exists [], tail. split; [reflexivity |]. split; [reflexivity | intros []].
      - destruct IH as (pre & post & -> & -> & Hn). exists (e :: pre), post.
        split; [reflexivity |]. split; [reflexivity |].
        cbn. intros [H | H]; [exact (Hneq H) | exact (Hn H)].
    Qed.

    Lemma lr_split k st (pool pool' : LinPool F) :
      lin_remove k st pool pool' ->
      exists pre post, pool = pre ++ make_lin_entry k st :: post /\ pool' = pre ++ post /\
        ~ In k (lin_domain pre).
    Proof.
      induction 1 as [tail | e pool pool' Hneq Hr IH].
      - exists [], tail. split; [reflexivity |]. split; [reflexivity | intros []].
      - destruct IH as (pre & post & -> & -> & Hn). exists (e :: pre), post.
        split; [reflexivity |]. split; [reflexivity |].
        cbn. intros [H | H]; [exact (Hneq H) | exact (Hn H)].
    Qed.
  End PoolSplit.

  Section Rank.
    Context {F : RelaxedSig.t} (VF : LTS F).

    Definition phase_rank (st : LinState F) : nat :=
      match st with ls_inv _ => 0 | ls_lini _ => 1 | ls_linr _ _ => 2 end.

    Lemma step_at_shape j c P c' P' :
      poss_step_at VF j (PossOk c P) (PossOk c' P') ->
      exists pre post b a, P = pre ++ make_lin_entry j b :: post /\ P' = pre ++ make_lin_entry j a :: post /\
        ~ In j (lin_domain pre) /\ phase_rank b < phase_rank a.
    Proof.
      intros H. inversion H; subst.
      - destruct (liu_split _ _ _ _ _ Hlin) as (pre & post & -> & -> & Hn & _).
        exists pre, post, (ls_inv op), (ls_lini op). cbn. auto.
      - destruct (lu_split _ _ _ _ _ Hlin) as (pre & post & -> & -> & Hn).
        exists pre, post, (ls_lini op), (ls_linr op ret). cbn. auto.
    Qed.

    Lemma steps_rank p p' : poss_steps VF p p' ->
      forall c P c' P', p = PossOk c P -> p' = PossOk c' P' ->
      forall k ls, lin_lookup k ls P -> exists ls', lin_lookup k ls' P' /\ phase_rank ls <= phase_rank ls'.
    Proof.
      intros Hs. apply clos_rt_rt1n in Hs.
      induction Hs as [p | p p1 p' [j Hj] Hs IH]; intros c P c' P' -> Hp' k ls Hl.
      - injection Hp' as -> ->. exists ls. split; [exact Hl | lia].
      - destruct p1 as [c1 P1 |].
        2: { apply clos_rt1n_rt in Hs. apply poss_steps_from_error in Hs. subst. discriminate. }
        destruct (step_at_shape _ _ _ _ _ Hj) as (pre & post & b & a & -> & -> & _ & Hlt).
        unfold lin_lookup in Hl. apply in_mid in Hl as [Heq | Hl].
        + apply make_lin_entry_inj in Heq as [-> ->].
          destruct (IH c1 _ c' P' eq_refl Hp' j a ltac:(apply in_mid; left; reflexivity)) as (ls' & Hl' & Hle).
          exists ls'. split; [exact Hl' | lia].
        + exact (IH c1 _ c' P' eq_refl Hp' k ls ltac:(apply in_mid; right; exact Hl)).
    Qed.
  End Rank.
End RelaxedGSimSetRefine.
