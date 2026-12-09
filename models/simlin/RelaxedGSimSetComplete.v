(** * Possibility-set simulation: completeness for copy-cat inclusion

    [RelaxedGSimSet] relates the set simulation
    [RelaxedGSimSet.GSimSetRel VE VF M] of a module [M] over an underlay
    [VE] against a specification [VF] to two trace criteria.
    - The realizer criterion [RelaxedGSimSet.RLinP]: every overlay trace
      of [M] is a realizer trace [PTraces VF v0], a trace of the
      possibility LTS of [VF].  A set simulation from [{PossOk v0 []}]
      exists iff [RLinP] holds, for every [VE], [VF] and [M]
      ([RelaxedGSimSet.gsimset_iff_rlinp]).
    - Copy-cat inclusion [RelaxedHoareCompLin.RCompLin]: every overlay
      trace of [M] is a trace [RTraces VF v0] of the copy-cat [idF] over
      [VF].  [RLinP] implies it, for every [VF]
      ([RelaxedGSimSet.rlinp_complin]).
    This file characterizes the specifications for which the set
    simulation is also complete for copy-cat inclusion: they are exactly
    those whose copy-cat traces are realizer traces ([RsubP]).  Every
    specification whose path language is invariant under renaming of
    handles, the convention of the paper's game model, is one of them.

    ** Part 1: the exact condition [RsubP]

    - [RsubP VF v0]: [forall s, RTraces VF v0 s -> PTraces VF v0 s].
    - [rsubp_iff_complin]: under [RsubP VF v0], for every [VE], [M] and
      [σ0], a set simulation relating the initial configuration to
      [{PossOk v0 []}] exists iff [RCompLin M VE σ0 VF v0].
    - [complin_complete_necessary]: if this equivalence holds for the
      copy-cat [idF] over [VF] itself, then [RsubP VF v0].
    - [rsubp_exact]: [RsubP VF v0] holds iff the equivalence holds for
      every underlay, module and initial underlay state.
    - [ccsim_rsubp]: every copy-cat simulable specification
      ([RelaxedGSimSet.CCSim]) satisfies [RsubP]; so [rsubp_iff_complin]
      generalizes [RelaxedGSimSet.gsimset_iff_complin].
    - [rlhls_iff_complin]: under [RsubP VF v0], the semantic call-local
      hypotheses [RelaxedHoareSet.RLHLSHyps] (an invariant, rely and
      guarantee relations on configurations and possibility sets, and a
      certificate for every call) are satisfiable iff [RCompLin] holds;
      it generalizes [RelaxedHoareSet.rlhls_iff_complin], which assumes
      [CCSim].  The objects proved complete in this file are the
      semantic simulations [GSimSetRel] and [RLHLSHyps].

    ** Part 2: specifications invariant under renaming of call keys

    - [KeyRenSim V Ren]: [Ren ρ v w] relates two states of [V], where [ρ]
      lists the pairs (underlay key, overlay key) linked so far.
      - [kr_inv]: let [Ren ρ v w], and let [v] take an invocation step of
        operation [op] under an underlay key [(t, u)] that is not in the
        domain of [ρ], to [v'].  Then, for every key [(t, h)] of the same
        thread [t] that is not in the range of [ρ], [w] has an invocation
        step of [op] under [(t, h)] to some [w'] with
        [Ren (((t, u), (t, h)) :: ρ) v' w'].
      - [kr_res]: let [Ren ρ v w], and let [v] take a response step of
        [op] with result [r] under [(t, u)] to [v'], where
        [((t, u), (t, h))] is in [ρ].  Then [w] has a response step of
        [op] with result [r] under [(t, h)] to some [w'] with
        [Ren ρ v' w'].
      [KeyRen V v0]: such a [Ren] exists with [Ren [] v0 v0].
    - [cc_gsim_ren]: under [KeyRenSim V Ren], [SCC V Ren] is a
      single-possibility global simulation [RelaxedGSim.GSimRel] of the
      copy-cat [idF] over [V] by the possibilities over [V].  [SCC] and
      its invariant [CCInv] are those of [RelaxedHoareCompLinSpec], with
      the pending records of [EI] and their rekeying replaced by [Ren].
      [keyren_ccsim]: [KeyRen V v0] implies [CCSim V v0];
      [keyren_rsubp], [keyren_iff_complin].
    - [HandleBlind V]: the steps of [V] do not depend on the handle.
      [HandleBlind] is [RelaxedHoareAbsorbProof.HandleBlind], the
      hypothesis of [RelaxedHoareAbsorbProof.blind_resloop_ccclosed].
      [handleblind_keyren] (with [Ren ρ v w := v = w]),
      [handleblind_ccsim], [handleblind_iff_complin].
    - Instances.  [ei_keyren]: [EI δ] from [(s0, [])], so
      [ei_keyren_ccsim] re-derives [RelaxedGSimSet.ei_ccsim].
      [hl_keyren]: [KeyRen] is preserved by the handle-linear
      presentation [RelaxedHoareCompLinSpec.HL]; [eihl_ccsim] for
      [EIhl δ].  [log_keyren]: [KeyRen] is preserved by the history
      presentation [RelaxedHoareLog.Log]; [eihlv_ccsim] for [EIhlv δ].
      [eie_keyren]: the effect-at-invocation LTS with an error predicate
      [RelaxedHoareErrSpec.EIe δ bad].

    ** Part 3: path languages closed under renaming

    - [ptraces_statefree]: the realizer traces of [V] from [v0] are the
      overlay traces of the state-free pool runs [Qrun] whose abstract
      trace is a path of [V] from [v0].  [ptraces_mono]: [PTraces V v0]
      is monotone in the path language [LPaths V v0], as [RTraces] is
      ([RelaxedHoareLayer.rtraces_mono]).
    - [RenClosed T]: the trace set [T] is closed under renaming of call
      keys along every finite, thread-preserving partial bijection
      ([PBij], [renev]).  [RenClosed (LPaths VF v0)] is the renaming
      invariance of specifications in the game model of the technical
      report, where an admissible renaming is an injection on the
      handles of each thread.
    - [renclosed_rtraces_ptraces]: [RenClosed (LPaths VF v0)] implies
      [RsubP VF v0], since the trace LTS [RelaxedHoareLayer.TrLTS] of a
      renaming-closed language satisfies [KeyRen] ([tr_keyren]);
      [renclosed_iff_complin].
    - [ccclosed_renclosed]: [RelaxedHoareAbsorb.CCClosed VF v0] (closure
      under renaming and deletion of responses) implies
      [RenClosed (LPaths VF v0)]; [ccclosed_iff_complin].
    - [renameclosed_iff_renclosed]: on the path language of [V] from
      [v0], [RenClosed] coincides with the renaming clause
      [RelaxedHoareAbsorbProof.RenameClosed V v0] of [CCClosed] (closure
      under renaming along every key relation that is functional and
      injective within a thread).  Its directions are
      [renameclosed_renclosed] and [renclosed_renameclosed].
      [renallclosed_renclosed]: closure under every rehandling
      ([RelaxedHoareAbsorbProof.RenAllClosed]) implies [RenClosed].
    - [ccclosed_iff_renclosed_delclosed]: with
      [RelaxedHoareAbsorbProof.ccclosed_iff],
      [CCClosed V v0 <-> RenClosed (LPaths V v0) /\ DelClosed V v0],
      where [RelaxedHoareAbsorbProof.DelClosed V v0] is closure of the
      paths of [V] from [v0] under deleting responses, the del(·) of
      Def. [def:underlay-model].  [renclosed_ccclosed_iff_delclosed]: if
      [RenClosed (LPaths V v0)], then [CCClosed V v0 <-> DelClosed V v0].
      So for a presentation whose path language is renaming-invariant,
      the convention for specifications in the technical report,
      [CCClosed] is closure under del(·).

    ** Part 4: translated RGSimLin specifications

    - [rlts_handleblind], [rlts_ccsim], [rlts_iff_complin]: the
      translation [RelaxedEmbedRG.rlts V] of every RGSimLin LTS [V]
      ignores handles, so the set simulation is sound and complete for
      copy-cat inclusion into it.

    ** Part 5: the boundary

    - [gsimset_iff_complin_fails]: [RsubP] is needed.  The equivalence
      between the set simulation and copy-cat inclusion holds for some,
      and not every, specification over a well-formed signature.  The
      witness [HandleCounterexample.V0] accepts an event iff its handle
      is [0]; the copy-cat over [V0] is in [RCompLin] and has no set
      simulation ([HandleCounterexample.complin_not_rlinp]).
      [rtraces_not_ptraces] and [ccsim_not_universal] follow.
    - [ptraces_not_rtraces]: the converse inclusion
      [PTraces ⊆ RTraces] does not hold for every handle-blind
      specification: a realizer run may invoke a returned call key again,
      while a module execution keeps every returned call as [DeadCall]
      ([KeyReuse]).
    - [rsubp_not_ccsim]: [RsubP] is strictly weaker than [CCSim]:
      [Separation.V] has a renaming-closed path language and is not
      [CCSim].  [renclosed_not_keyren]: [RenClosed] does not imply
      [KeyRen].
    - [single_poss_incomplete]: for a fixed presentation, the set
      simulation is complete where the single-possibility simulation
      [RelaxedGSim.GSimRel] is not.  Over the sequentially consistent
      signature [RelaxedSig.sc], the copy-cat [idF] over [Separation.V]
      from [None] is in [RCompLin] and has a set simulation from
      [{PossOk None []}], and no single-possibility simulation relates
      its initial configuration to [PossOk None []]; the path language
      of [Separation.V] is renaming-closed.  The separation is a property
      of the presentation [Separation.V]: the handle-blind
      [Separation.W] has the same path language from [None] and admits
      a single-possibility simulation of its copy-cat
      ([Separation.sep_w_ccsim]).
    The implications proved here are
    [HandleBlind -> KeyRen -> CCSim -> RsubP],
    [CCClosed <-> RenClosed /\ DelClosed],
    [RenAllClosed -> RenameClosed <-> RenClosed] and
    [RenClosed -> RsubP], and none of [RsubP], [RenClosed] implies
    [CCSim] or [KeyRen].

    ** K / S

    - K ([Print Assumptions]): [cc_gsim_ren] uses [classic] (one
      [NNPP] in [scc_underlay], for [semi_independent], as in
      [RelaxedHoareCompLinSpec.scc_underlay]), and so do the results
      built on it: [keyren_ccsim], [keyren_rsubp], [keyren_iff_complin],
      [handleblind_ccsim], [handleblind_iff_complin], [ei_keyren_ccsim],
      [eihl_ccsim], [eihlv_ccsim], [renclosed_rtraces_ptraces],
      [renclosed_iff_complin], [ccclosed_iff_complin], [rlts_ccsim],
      [rlts_iff_complin], [ptraces_not_rtraces], [Separation.sep_rsubp],
      [Separation.sep_not_keyren], [Separation.sep_w_ccsim],
      [rsubp_not_ccsim], [renclosed_not_keyren] and
      [single_poss_incomplete].  [rsubp_iff_complin], [rsubp_exact] and
      [rlhls_iff_complin] use [classic] through
      [RelaxedGSimSet.rlinp_complin].  [renclosed_renameclosed],
      [renameclosed_iff_renclosed], [ccclosed_iff_renclosed_delclosed]
      and [renclosed_ccclosed_iff_delclosed] use [classic] to list the
      renamed keys without repetition ([nodup_cover]; the handle type
      [RelaxedSig.handle F] is an arbitrary type).  Closed: [complin_complete_necessary],
      [ccsim_rsubp], [handleblind_keyren], [ei_keyren], [hl_keyren],
      [log_keyren], [eie_keyren], [ptraces_statefree], [ptraces_mono],
      [ccclosed_renclosed], [renameclosed_renclosed],
      [renallclosed_renclosed], [gsimset_iff_complin_fails],
      [rtraces_not_ptraces], [ccsim_not_universal],
      [Separation.sep_renclosed] and [Separation.sep_not_ccsim].
    - S: generic in [VE], [VF], [M], the initial states and the
      semi-independence relation of the signature; every execution,
      complete or not.  The boundary theorems are stated over
      well-formed signatures ([RelaxedSig.well_formed]). *)

Require Import Stdlib.Lists.List.
Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.PArith.PArith.
Require Import Stdlib.Logic.Classical_Prop.
Require Import Stdlib.Relations.Relation_Operators.
Require Import Stdlib.Relations.Operators_Properties.

Require Import models.EffectSignatures.
Require Import models.RelaxedSignature.
Require Import models.LinCCAL.
Require Import models.simlin.LTS.
Require Import models.simlin.RelaxedLTS.
Require Import models.simlin.RelaxedLang.
Require Import models.simlin.RelaxedSemantics.
Require Import models.simlin.RelaxedModuleSemantics.
Require Import models.simlin.RelaxedPossibility.
Require Import models.simlin.RelaxedTraceLin.
Require Import models.simlin.RelaxedGSim.
Require Import models.view.PrefixView.
Require Import models.view.ViewPossibility.
Require Import models.simlin.RelaxedHoareBase.
Require Import models.simlin.RelaxedHoareSpec.
Require Import models.simlin.RelaxedHoareGSim.
Require Import models.simlin.RelaxedHoareCompLin.
Require Import models.simlin.RelaxedHoareCompLinSpec.
Require Import models.simlin.RelaxedGSimSet.
Require Import models.simlin.RelaxedHoareSet.
Require Import models.simlin.RelaxedHoareLayer.
Require Import models.simlin.RelaxedHoareAbsorb.
Require Import models.simlin.RelaxedHoareAbsorbProof.
Require Import models.simlin.RelaxedHoareErrSpec.
Require Import models.simlin.RelaxedHoareLog.
Require Import models.simlin.RelaxedEmbedRG.

Import ListNotations.

Module RelaxedGSimSetComplete.
  Import LinCCALBase.
  Import RelaxedSig.
  Import RelaxedLTSSpec.
  Import RelaxedLang.
  Import RelaxedSemantics.
  Import RelaxedModuleSemantics.
  Import RelaxedPossibility.
  Import RelaxedTraceLin.
  Import ViewPossibility.
  Import RelaxedGSim.
  Import RelaxedHoareCompLin.
  Import RelaxedGSimSet.

  Module CS := RelaxedHoareCompLinSpec.
  Module AP := RelaxedHoareAbsorbProof.

  (** [HandleBlind V]: the steps of [V] do not depend on the handle.
      The definition is [RelaxedHoareAbsorbProof.HandleBlind]. *)
  Abbreviation HandleBlind := AP.HandleBlind.

  (** ** Part 1: the exact condition [RsubP] *)

  (** Every copy-cat trace of [VF] from [v0] is a realizer trace. *)
  Definition RsubP {F : RelaxedSig.t} (VF : LTS F) (v0 : State VF) : Prop :=
    forall s, RTraces VF v0 s -> PTraces VF v0 s.

  Theorem rsubp_iff_complin {E F : RelaxedSig.t} (VE : LTS E) (VF : LTS F) (M : RelaxedModuleImpl E F)
      (σ0 : State VE) (v0 : State VF) :
    RsubP VF v0 ->
    ((exists S, GSimSetRel VE VF M S /\ S (initial_tagged_module VE σ0) (fun p => p = PossOk v0 [])) <->
     RCompLin M VE σ0 VF v0).
  Proof.
    intros Hrp. split.
    - intros H. apply (rlinp_complin VE VF M v0 σ0). exact (proj1 (gsimset_iff_rlinp VE VF M σ0 v0) H).
    - intros H. apply (proj2 (gsimset_iff_rlinp VE VF M σ0 v0)). intros s Hs. exact (Hrp s (H s Hs)).
  Qed.

  (** Completeness for the single module [idF] over [VF] gives
      [RsubP]. *)
  Theorem complin_complete_necessary {F : RelaxedSig.t} (VF : LTS F) (v0 : State VF) :
    (RCompLin idF VF v0 VF v0 ->
     exists S, GSimSetRel VF VF idF S /\ S (initial_tagged_module VF v0) (fun p => p = PossOk v0 [])) ->
    RsubP VF v0.
  Proof.
    intros H. apply (proj1 (gsimset_iff_rlinp VF VF idF v0 v0)). apply H. intros s Hs. exact Hs.
  Qed.

  (** [RsubP VF v0] is exactly the condition under which the set
      simulation is sound and complete for copy-cat inclusion into [VF]
      from [v0], for every underlay, module and initial underlay state. *)
  Theorem rsubp_exact {F : RelaxedSig.t} (VF : LTS F) (v0 : State VF) :
    RsubP VF v0 <->
    (forall (E : RelaxedSig.t) (VE : LTS E) (M : RelaxedModuleImpl E F) (σ0 : State VE),
       (exists S, GSimSetRel VE VF M S /\ S (initial_tagged_module VE σ0) (fun p => p = PossOk v0 [])) <->
       RCompLin M VE σ0 VF v0).
  Proof.
    split.
    - intros H E VE M σ0. exact (rsubp_iff_complin VE VF M σ0 v0 H).
    - intros H. apply complin_complete_necessary. exact (proj2 (H F VF idF v0)).
  Qed.

  (** Every copy-cat simulable specification satisfies [RsubP]; so
      [rsubp_iff_complin] generalizes [RelaxedGSimSet.gsimset_iff_complin]. *)
  Theorem ccsim_rsubp {F : RelaxedSig.t} (VF : LTS F) (v0 : State VF) : CCSim VF v0 -> RsubP VF v0.
  Proof. exact (ccsim_rtraces VF v0). Qed.

  (** The call-local set simulation [RelaxedHoareSet.RLHLSHyps] is sound
      and complete for copy-cat inclusion under [RsubP]. *)
  Theorem rlhls_iff_complin {E F : RelaxedSig.t} (VE : LTS E) (VF : LTS F) (M : RelaxedModuleImpl E F)
      (σ0 : State VE) (v0 : State VF) :
    RsubP VF v0 ->
    ((exists I R G, RelaxedHoareSet.RLHLSHyps VE VF M I R G σ0 v0) <-> RCompLin M VE σ0 VF v0).
  Proof.
    intros Hrp. split.
    - intros H. apply (rlinp_complin VE VF M v0 σ0). exact (proj1 (RelaxedHoareSet.rlhls_iff_rlinp VE VF M σ0 v0) H).
    - intros H. apply (proj2 (RelaxedHoareSet.rlhls_iff_rlinp VE VF M σ0 v0)). intros s Hs. exact (Hrp s (H s Hs)).
  Qed.

  Lemma nodup_key_eq {A K : Type} (f : A -> K) (l : list A) x y :
    NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
  Proof.
    induction l as [| z l IH]; intros Hnd Hx Hy Hk; [destruct Hx |].
    cbn in Hnd. apply NoDup_cons_iff in Hnd as [Hn Hnd].
    destruct Hx as [-> | Hx]; destruct Hy as [-> | Hy].
    - reflexivity.
    - exfalso. apply Hn. rewrite Hk. apply in_map. exact Hy.
    - exfalso. apply Hn. rewrite <- Hk. apply in_map. exact Hx.
    - exact (IH Hnd Hx Hy Hk).
  Qed.

  (** ** Part 2: specifications invariant under renaming of call keys *)

  Section KeyRenDef.
    Context {F : RelaxedSig.t} (V : LTS F).

    Definition KMap : Type := list (CallKey F * CallKey F).

    Record KeyRenSim (Ren : KMap -> State V -> State V -> Prop) : Prop := {
      kr_inv : forall ρ v w t u h op v',
        Ren ρ v w -> ~ In (t, u) (map fst ρ) -> ~ In (t, h) (map snd ρ) ->
        Step V (Build_ThreadEvent t (@InvEv F u op)) v v' ->
        exists w', Step V (Build_ThreadEvent t (@InvEv F h op)) w w' /\ Ren (((t, u), (t, h)) :: ρ) v' w';
      kr_res : forall ρ v w t u h op (r : Sig.ar op) v',
        Ren ρ v w -> In ((t, u), (t, h)) ρ ->
        Step V (Build_ThreadEvent t (@ResEv F u op r)) v v' ->
        exists w', Step V (Build_ThreadEvent t (@ResEv F h op r)) w w' /\ Ren ρ v' w'
    }.

    Definition KeyRen (v0 : State V) : Prop := exists Ren, KeyRenSim Ren /\ Ren [] v0 v0.

    Lemma handleblind_keyren (v0 : State V) : HandleBlind V -> KeyRen v0.
    Proof.
      intros [Hi Hr]. exists (fun _ v w => v = w). split; [| reflexivity].
      constructor.
      - intros ρ v w t u h op v' <- _ _ Hst. exists v'. split; [exact (Hi _ _ _ _ _ _ Hst) | reflexivity].
      - intros ρ v w t u h op r v' <- _ Hst. exists v'. split; [exact (Hr _ _ _ _ _ _ _ Hst) | reflexivity].
    Qed.
  End KeyRenDef.

  Arguments KMap F : clear implicits.

  (** *** The identity simulation of the copy-cat over a key-renaming
      invariant LTS *)

  Section CopyCat.
    Context {F : RelaxedSig.t} (V : LTS F).
    Context (Ren : KMap F -> State V -> State V -> Prop) (HR : KeyRenSim V Ren).

    Abbreviation Cfg := (@TaggedModuleConfig F F V).
    Abbreviation TSE := (TaggedScheduledEvent F F).

    Record ACall : Type := mkACall {
      ac_key : CallKey F;
      ac_uh : RelaxedSig.handle F;
      ac_op : Sig.op (RelaxedSig.effect F);
      ac_ret : Sig.ar ac_op
    }.

    Definition ac_ukey (a : ACall) : CallKey F := (fst (ac_key a), ac_uh a).

    Definition a_inv (a : ACall) : TSE :=
      Build_TaggedScheduledEvent (ac_key a) (cc_inv_ev (fst (ac_key a)) (ac_uh a) (ac_op a)).

    Definition a_res (a : ACall) : TSE :=
      Build_TaggedScheduledEvent (ac_key a) (cc_res_ev (fst (ac_key a)) (ac_uh a) (ac_op a) (ac_ret a)).

    Definition a_entry (a : ACall) : CallEntry F :=
      Build_CallEntry (fst (ac_key a)) (snd (ac_key a)) (ActiveCall (ac_op a) (ac_ret a)).

    (** The phase of a call: nothing emitted; the underlay invocation
        emitted; both emitted. *)
    Inductive APhase : Type := ph0 | ph1 | ph2.

    Definition gkey (g : ACall * APhase) : CallKey F := ac_key (fst g).
    Definition gukey (g : ACall * APhase) : CallKey F := ac_ukey (fst g).

    Definition a_ls (g : ACall * APhase) : LinState F :=
      match snd g with
      | ph0 => ls_inv (ac_op (fst g))
      | ph1 => ls_lini (ac_op (fst g))
      | ph2 => ls_linr (ac_op (fst g)) (ac_ret (fst g))
      end.

    Definition a_lin (g : ACall * APhase) : LinEntry F := make_lin_entry (gkey g) (a_ls g).

    Definition PhaseOK (c : Cfg) (ρ : KMap F) (g : ACall * APhase) : Prop :=
      match snd g with
      | ph0 => before (tm_queue c) (a_inv (fst g)) (a_res (fst g)) /\
               ~ In (gukey g) (map fst ρ) /\ ~ In (gkey g) (map snd ρ)
      | ph1 => ~ In (a_inv (fst g)) (tm_queue c) /\ In (a_res (fst g)) (tm_queue c) /\ In (gukey g, gkey g) ρ
      | ph2 => ~ In (a_inv (fst g)) (tm_queue c) /\ ~ In (a_res (fst g)) (tm_queue c)
      end.

    (** The invariant: [G] lists the active calls, newest first, with
        their phases; the abstract pool is [map a_lin G]; [ρ] lists the
        key pairs of the calls whose underlay invocation has been
        emitted. *)
    Record CCInv (c : Cfg) (ρ : KMap F) (G : list (ACall * APhase)) : Prop := {
      sc_ndk : NoDup (map gkey G);
      sc_ndu : NoDup (map gukey G);
      sc_used : forall g, In g G -> In (gukey g) (tm_used_underlay c);
      sc_calls : forall g, In g G -> In (a_entry (fst g)) (tm_calls c);
      sc_act : forall t h op (ret : Sig.ar op), In (Build_CallEntry t h (ActiveCall op ret)) (tm_calls c) ->
                 exists g, In g G /\ gkey g = (t, h);
      sc_cwf : NoDup (map call_key (tm_calls c));
      sc_ph : forall g, In g G -> PhaseOK c ρ g;
      sc_q : forall y, In y (tm_queue c) -> exists g, In g G /\ (y = a_inv (fst g) \/ y = a_res (fst g));
      sc_ndq : NoDup (tm_queue c);
      sc_ru : forall k, In k (map fst ρ) -> In k (tm_used_underlay c);
      sc_rc : forall k, In k (map snd ρ) -> In k (map call_key (tm_calls c));
      sc_ord : forall a a', before (map fst G) a a' -> In (a_inv a') (tm_queue c) -> In (a_inv a) (tm_queue c) ->
                 before (tm_queue c) (a_inv a') (a_inv a)
    }.

    Definition SCC (c : Cfg) (p : Poss V) : Prop :=
      exists (w : State V) (ρ : KMap F) (G : list (ACall * APhase)),
        p = @PossOk F V w (map a_lin G) /\ CCInv c ρ G /\ Ren ρ (tm_lts_state c) w.

    (** *** Small facts *)

    Lemma a_entry_key a : call_key (a_entry a) = ac_key a.
    Proof. unfold call_key, a_entry. cbn. symmetry. apply surjective_pairing. Qed.

    Lemma a_lin_key g : lin_key (a_lin g) = gkey g.
    Proof. apply lin_key_make_lin_entry. Qed.

    Lemma a_inv_ne_res a a' : a_inv a <> a_res a'.
    Proof. intros H. apply (f_equal (fun x => te_ev F (untag (ts_event x)))) in H. discriminate H. Qed.

    Lemma a_inv_owner a a' : a_inv a = a_inv a' -> ac_key a = ac_key a'.
    Proof. intros H. exact (f_equal ts_owner H). Qed.

    Lemma a_res_owner a a' : a_res a = a_res a' -> ac_key a = ac_key a'.
    Proof. intros H. exact (f_equal ts_owner H). Qed.

    Lemma g_eq_of_key G g g' : NoDup (map gkey G) -> In g G -> In g' G -> gkey g = gkey g' -> g = g'.
    Proof. apply nodup_key_eq. Qed.

    Lemma g_eq_of_ukey G g g' : NoDup (map gukey G) -> In g G -> In g' G -> gukey g = gukey g' -> g = g'.
    Proof. apply nodup_key_eq. Qed.

    Lemma split_key_ne (G1 G2 : list (ACall * APhase)) g0 g :
      NoDup (map gkey (G1 ++ g0 :: G2)) -> In g (G1 ++ G2) -> gkey g <> gkey g0.
    Proof.
      intros Hnd Hg Hk. rewrite map_app in Hnd. cbn in Hnd. apply NoDup_remove_2 in Hnd. apply Hnd.
      rewrite <- map_app, <- Hk. apply in_map. exact Hg.
    Qed.

    Lemma split_ukey_ne (G1 G2 : list (ACall * APhase)) g0 g :
      NoDup (map gukey (G1 ++ g0 :: G2)) -> In g (G1 ++ G2) -> gukey g <> gukey g0.
    Proof.
      intros Hnd Hg Hk. rewrite map_app in Hnd. cbn in Hnd. apply NoDup_remove_2 in Hnd. apply Hnd.
      rewrite <- map_app, <- Hk. apply in_map. exact Hg.
    Qed.

    Lemma map_upd {B : Type} (f : ACall * APhase -> B) (G1 G2 : list (ACall * APhase)) a p p' :
      (forall p0, f (a, p0) = f (a, p)) ->
      map f (G1 ++ (a, p') :: G2) = map f (G1 ++ (a, p) :: G2).
    Proof. intros Hf. rewrite !map_app. cbn. rewrite Hf. reflexivity. Qed.

    Lemma in_upd (G1 G2 : list (ACall * APhase)) g0' g :
      In g (G1 ++ g0' :: G2) -> g = g0' \/ In g (G1 ++ G2).
    Proof.
      intros Hg. apply in_app_or in Hg as [Hg | [<- | Hg]];
        [right; apply in_or_app; left; exact Hg | left; reflexivity | right; apply in_or_app; right; exact Hg].
    Qed.

    Lemma in_rest (G1 G2 : list (ACall * APhase)) g0 g : In g (G1 ++ G2) -> In g (G1 ++ g0 :: G2).
    Proof. intros Hg. apply in_app_or in Hg as [Hg | Hg]; apply in_or_app; [left | right; right]; exact Hg. Qed.

    Lemma map_fst_split (G1 G2 : list (ACall * APhase)) a p :
      map fst (G1 ++ (a, p) :: G2) = map fst G1 ++ a :: map fst G2.
    Proof. rewrite map_app. reflexivity. Qed.

    (** *** Preservation: an overlay invocation *)

    Lemma scc_invoke t h op q calls Q used trace (ret : Sig.ar op) ρ G :
      CCInv (Build_TaggedModuleConfig q calls Q used) ρ G ->
      call_fresh (t, h) calls ->
      program_produces_tagged t (@idF F op t) trace ret ->
      trace_fresh used (map untag trace) ->
      exists G' : list (ACall * APhase),
        lin_insert (t, h) (ls_inv op) (map a_lin G) (map a_lin G') /\
        CCInv (Build_TaggedModuleConfig q (Build_CallEntry t h (ActiveCall op ret) :: calls)
                 (Q ++ schedule_trace_tagged (t, h) trace) (used ++ invocation_keys (map untag trace))) ρ G'.
    Proof.
      intros HC Hcf Hprod Hft.
      destruct (cc_trace t op trace ret Hprod) as (u & ->).
      set (a := mkACall (t, h) u op ret).
      destruct Hft as [_ Hfu].
      assert (Hu : ~ In (t, u) used) by (apply Hfu; left; reflexivity).
      change (schedule_trace_tagged (t, h) [cc_inv_ev t u op; cc_res_ev t u op ret]) with [a_inv a; a_res a].
      change (invocation_keys (map untag [@cc_inv_ev F t u op; @cc_res_ev F t u op ret])) with [ac_ukey a].
      destruct HC as [Hndk Hndu Hused Hcalls Hact Hcwf Hph Hq Hndq Hru Hrc Hord];
        cbn [tm_lts_state tm_calls tm_queue tm_used_underlay] in *.
      assert (Hko : forall g, In g G -> gkey g <> (t, h)).
      { intros g Hg Hk. apply Hcf. rewrite <- Hk. unfold gkey. rewrite <- a_entry_key.
        apply in_map. exact (Hcalls g Hg). }
      assert (Huo : forall g, In g G -> gukey g <> (t, u)).
      { intros g Hg Hk. apply Hu. rewrite <- Hk. exact (Hused g Hg). }
      assert (Hqo : forall y, In y Q -> ts_owner y <> (t, h)).
      { intros y Hy Hk. destruct (Hq y Hy) as (g & Hg & [-> | ->]); exact (Hko g Hg Hk). }
      assert (Hnew_i : forall y, In y Q -> y <> a_inv a).
      { intros y Hy ->. exact (Hqo _ Hy eq_refl). }
      assert (Hnew_r : forall y, In y Q -> y <> a_res a).
      { intros y Hy ->. exact (Hqo _ Hy eq_refl). }
      assert (HinQ' : forall y, In y (Q ++ [a_inv a; a_res a]) -> In y Q \/ y = a_inv a \/ y = a_res a).
      { intros y Hy. apply in_app_or in Hy as [Hy | [<- | [<- | []]]]; auto. }
      exists ((a, ph0) :: G). split.
      - apply (lin_insert_fresh (t, h) (ls_inv op) (map a_lin G)).
        intros Hin. unfold lin_domain in Hin. rewrite map_map in Hin.
        apply in_map_iff in Hin as (g & Hk & Hg). rewrite a_lin_key in Hk. exact (Hko g Hg Hk).
      - constructor; cbn [tm_lts_state tm_calls tm_queue tm_used_underlay].
        + cbn [map]. constructor; [| exact Hndk].
          intros Hin. apply in_map_iff in Hin as (g & Hk & Hg). exact (Hko g Hg Hk).
        + cbn [map]. constructor; [| exact Hndu].
          intros Hin. apply in_map_iff in Hin as (g & Hk & Hg). exact (Huo g Hg Hk).
        + intros g [<- | Hg]; apply in_or_app; [right; left; reflexivity | left; exact (Hused g Hg)].
        + intros g [<- | Hg]; [left; reflexivity | right; exact (Hcalls g Hg)].
        + intros t' h' op' ret' [Heq | Hin].
          * exists (a, ph0). split; [left; reflexivity |].
            exact (f_equal call_key Heq).
          * destruct (Hact t' h' op' ret' Hin) as (g & Hg & Hk). exists g. split; [right; exact Hg | exact Hk].
        + cbn [map]. constructor; [exact Hcf | exact Hcwf].
        + intros g [<- | Hg].
          * unfold PhaseOK. cbn [snd fst tm_queue]. split; [| split].
            -- exists Q, [a_res a]. split; [reflexivity | left; reflexivity].
            -- intros Hin. exact (Hu (Hru _ Hin)).
            -- intros Hin. exact (Hcf (Hrc _ Hin)).
          * pose proof (Hph g Hg) as Hp. unfold PhaseOK in Hp |- *. cbn [tm_queue tm_lts_state] in Hp |- *.
            assert (Hgi : a_inv (fst g) <> a_inv a /\ a_inv (fst g) <> a_res a).
            { split; [intros Heq; exact (Hko g Hg (a_inv_owner _ _ Heq)) | apply a_inv_ne_res]. }
            assert (Hgr : a_res (fst g) <> a_inv a /\ a_res (fst g) <> a_res a).
            { split; [intros Heq; exact (a_inv_ne_res _ _ (eq_sym Heq)) |].
              intros Heq. exact (Hko g Hg (a_res_owner _ _ Heq)). }
            destruct (snd g) as [| |].
            -- destruct Hp as (Hb & Hnu & Hnk). split; [exact (CS.before_app_r _ _ _ _ Hb) | split; assumption].
            -- destruct Hp as (Hni & Hr & Hρ). split; [| split; [| exact Hρ]].
               ++ intros Hin. destruct (HinQ' _ Hin) as [Hin' | [Heq | Heq]]; [exact (Hni Hin') | exact (proj1 Hgi Heq) | exact (proj2 Hgi Heq)].
               ++ apply in_or_app. left. exact Hr.
            -- destruct Hp as (Hni & Hnr). split.
               ++ intros Hin. destruct (HinQ' _ Hin) as [Hin' | [Heq | Heq]]; [exact (Hni Hin') | exact (proj1 Hgi Heq) | exact (proj2 Hgi Heq)].
               ++ intros Hin. destruct (HinQ' _ Hin) as [Hin' | [Heq | Heq]]; [exact (Hnr Hin') | exact (proj1 Hgr Heq) | exact (proj2 Hgr Heq)].
        + intros y Hy. destruct (HinQ' _ Hy) as [Hy' | [-> | ->]].
          * destruct (Hq y Hy') as (g & Hg & Hform). exists g. split; [right; exact Hg | exact Hform].
          * exists (a, ph0). split; [left; reflexivity | left; reflexivity].
          * exists (a, ph0). split; [left; reflexivity | right; reflexivity].
        + apply NoDup_app; [exact Hndq | |].
          * constructor; [intros [H | []]; exact (a_inv_ne_res _ _ (eq_sym H)) | constructor; [intros [] | constructor]].
          * intros y Hy [Heq | [Heq | []]]; [exact (Hnew_i y Hy (eq_sym Heq)) | exact (Hnew_r y Hy (eq_sym Heq))].
        + intros k Hk. apply in_or_app. left. exact (Hru k Hk).
        + intros k Hk. right. exact (Hrc k Hk).
        + intros a1 a2 Hb Hi2 Hi1. cbn [map] in Hb.
          destruct (CS.before_cons_inv _ _ _ _ Hb) as [(-> & Hin) | Hb'].
          * apply in_map_iff in Hin as (g2 & <- & Hg2).
            destruct (HinQ' _ Hi2) as [Hi2' | [Heq | Heq]].
            -- destruct (in_split _ _ Hi2') as (l1 & l2 & ->). exists l1, (l2 ++ [a_inv a; a_res a]).
               rewrite <- app_assoc. split; [reflexivity | apply in_or_app; right; left; reflexivity].
            -- exfalso. exact (Hko g2 Hg2 (a_inv_owner _ _ Heq)).
            -- exfalso. exact (a_inv_ne_res _ _ Heq).
          * destruct (CS.before_in _ _ _ Hb') as (Ha1 & Ha2).
            apply in_map_iff in Ha1 as (g1 & <- & Hg1). apply in_map_iff in Ha2 as (g2 & <- & Hg2).
            assert (Hi1' : In (a_inv (fst g1)) Q).
            { destruct (HinQ' _ Hi1) as [H | [Heq | Heq]]; [exact H | | exfalso; exact (a_inv_ne_res _ _ Heq)].
              exfalso. exact (Hko g1 Hg1 (a_inv_owner _ _ Heq)). }
            assert (Hi2' : In (a_inv (fst g2)) Q).
            { destruct (HinQ' _ Hi2) as [H | [Heq | Heq]]; [exact H | | exfalso; exact (a_inv_ne_res _ _ Heq)].
              exfalso. exact (Hko g2 Hg2 (a_inv_owner _ _ Heq)). }
            exact (CS.before_app_r _ _ _ _ (Hord _ _ Hb' Hi2' Hi1')).
    Qed.

    (** *** Preservation: an underlay emission *)

    Lemma scc_underlay cand q q' calls Q Q' used ρ G w :
      CCInv (Build_TaggedModuleConfig q calls Q used) ρ G ->
      Ren ρ q w ->
      select_frontier_tagged cand Q Q' ->
      Step V (untag (ts_event cand)) q q' ->
      exists (w' : State V) (ρ' : KMap F) (G' : list (ACall * APhase)),
        poss_steps V (@PossOk F V w (map a_lin G)) (@PossOk F V w' (map a_lin G')) /\
        CCInv (Build_TaggedModuleConfig q' calls Q' used) ρ' G' /\ Ren ρ' q' w'.
    Proof.
      intros HC HRen Hsel Hst.
      destruct (select_frontier_tagged_split _ _ _ Hsel) as (pre & post & HQ & -> & Hcross).
      rewrite Forall_forall in Hcross.
      destruct HC as [Hndk Hndu Hused Hcalls Hact Hcwf Hph Hq Hndq Hru Hrc Hord];
        cbn [tm_lts_state tm_calls tm_queue tm_used_underlay] in *.
      assert (Hcand : In cand Q) by (rewrite HQ; apply in_or_app; right; left; reflexivity).
      assert (Hndq' : NoDup (pre ++ post)) by (rewrite HQ in Hndq; exact (NoDup_remove_1 _ _ _ Hndq)).
      assert (Hnc : ~ In cand (pre ++ post)) by (rewrite HQ in Hndq; exact (NoDup_remove_2 _ _ _ Hndq)).
      assert (Hsub : forall y, In y (pre ++ post) -> In y Q)
        by (intros y Hy; rewrite HQ; exact (in_remove_in _ _ _ _ Hy)).
      assert (Hkeep : forall y, In y Q -> y <> cand -> In y (pre ++ post))
        by (intros y Hy Hne; rewrite HQ in Hy; exact (in_remove_ne _ _ _ _ Hy Hne)).
      assert (Hbef : forall y z, before Q y z -> y <> cand -> z <> cand -> before (pre ++ post) y z)
        by (intros y z Hb Hy Hz; rewrite HQ in Hb; exact (before_remove _ _ _ _ _ Hb Hy Hz)).
      destruct (Hq cand Hcand) as (g & Hg & Hform).
      destruct g as [a p]. cbn [fst] in Hform.
      destruct (in_split _ _ Hg) as (G1 & G2 & HG). subst G.
      pose proof (Hph (a, p) Hg) as Hph_a. unfold PhaseOK in Hph_a. cbn [snd fst tm_queue tm_lts_state] in Hph_a.
      assert (Hoth : forall g', In g' (G1 ++ G2) -> gkey g' <> ac_key a)
        by (intros g' Hg'; exact (split_key_ne G1 G2 (a, p) g' Hndk Hg')).
      assert (Hothu : forall g', In g' (G1 ++ G2) -> gukey g' <> ac_ukey a)
        by (intros g' Hg'; exact (split_ukey_ne G1 G2 (a, p) g' Hndu Hg')).
      assert (Hord' : forall a1 a2, before (map fst (G1 ++ (a, p) :: G2)) a1 a2 ->
                In (a_inv a2) (pre ++ post) -> In (a_inv a1) (pre ++ post) ->
                before (pre ++ post) (a_inv a2) (a_inv a1)).
      { intros a1 a2 Hb Hi2 Hi1. apply Hbef; [exact (Hord _ _ Hb (Hsub _ Hi2) (Hsub _ Hi1)) | |];
          intros Heq; rewrite Heq in *; contradiction. }
      destruct Hform as [-> | ->].
      - (* the emission of the underlay invocation of [a] *)
        destruct p as [| |];
          [| destruct Hph_a as (Hni & _); exfalso; exact (Hni Hcand)
           | destruct Hph_a as (Hni & _); exfalso; exact (Hni Hcand)].
        destruct Hph_a as (Hph_a & Hnu_a & Hnk_a).
        destruct a as [[t h] u op ret]. cbn in Hst.
        set (a := mkACall (t, h) u op ret) in *.
        destruct (kr_inv V Ren HR ρ q w t u h op q' HRen Hnu_a Hnk_a Hst) as (w' & Hst' & HRen').
        exists w', (((t, u), (t, h)) :: ρ), (G1 ++ (a, ph1) :: G2). split; [| split; [| exact HRen']].
        + apply rt_step. rewrite !map_app. cbn [map].
          apply (ps_inv V t h op w w').
          * apply CS.liu_app.
            -- intros y Hy. apply in_map_iff in Hy as (g' & <- & Hg'). rewrite a_lin_key.
               apply (Hoth g'). apply in_or_app. left. exact Hg'.
            -- apply lin_invoke_update_here. unfold invocation_ready. rewrite Forall_forall. intros y Hy.
               apply in_map_iff in Hy as (g2 & <- & Hg2). destruct g2 as [a2 p2].
               unfold older_entry_allows_invocation.
               destruct p2 as [| |]; cbn; [| right; exact Logic.I | right; exact Logic.I].
               destruct (Pos.eq_dec (fst (ac_key a2)) t) as [Ht | Ht]; [right | left; exact Ht].
               apply NNPP. intros Hn.
               assert (Hg2G : In (a2, ph0) (G1 ++ (a, ph0) :: G2)) by (apply in_or_app; right; right; exact Hg2).
               pose proof (Hph _ Hg2G) as Hp2. unfold PhaseOK in Hp2. cbn in Hp2.
               destruct (CS.before_in _ _ _ (proj1 Hp2)) as (Hi2 & _).
               assert (Hb : before (map fst (G1 ++ (a, ph0) :: G2)) a a2).
               { rewrite map_fst_split. exists (map fst G1), (map fst G2). split; [reflexivity |].
                 apply in_map_iff. exists (a2, ph0). split; [reflexivity | exact Hg2]. }
               pose proof (Hord _ _ Hb Hi2 Hcand) as Hb2.
               pose proof (CS.before_nodup_pre Q pre post _ _ Hndq HQ Hb2) as Hpre.
               pose proof (Hcross _ Hpre) as Hc. unfold tagged_can_cross, must_precede in Hc. cbn in Hc.
               destruct Hc as [Hc | (_ & Hc)]; [exact (Hc Ht) | exact (Hc Hn)].
          * exact Hst'.
        + assert (Hres_a : In (a_res a) (pre ++ post)).
          { apply Hkeep; [exact (proj2 (CS.before_in _ _ _ Hph_a)) |]. intros Heq. exact (a_inv_ne_res _ _ (eq_sym Heq)). }
          constructor; cbn [tm_lts_state tm_calls tm_queue tm_used_underlay snd fst].
          * rewrite (map_upd gkey G1 G2 a ph0 ph1 (fun _ => eq_refl)). exact Hndk.
          * rewrite (map_upd gukey G1 G2 a ph0 ph1 (fun _ => eq_refl)). exact Hndu.
          * intros g' Hg'. destruct (in_upd G1 G2 _ g' Hg') as [-> | Hg''];
              [exact (Hused _ (in_elt _ _ _)) | exact (Hused _ (in_rest _ _ _ _ Hg''))].
          * intros g' Hg'. destruct (in_upd G1 G2 _ g' Hg') as [-> | Hg''];
              [exact (Hcalls _ (in_elt _ _ _)) | exact (Hcalls _ (in_rest _ _ _ _ Hg''))].
          * intros t' h' op' ret' Hin. destruct (Hact t' h' op' ret' Hin) as (g' & Hg' & Hk).
            destruct (in_upd G1 G2 _ g' Hg') as [-> | Hg''].
            -- exists (a, ph1). split; [apply in_elt | exact Hk].
            -- exists g'. split; [exact (in_rest _ _ _ _ Hg'') | exact Hk].
          * exact Hcwf.
          * intros g' Hg'. destruct (in_upd G1 G2 _ g' Hg') as [-> | Hg''].
            -- unfold PhaseOK. cbn [snd fst tm_queue tm_lts_state].
               split; [exact Hnc |]. split; [exact Hres_a | left; reflexivity].
            -- pose proof (Hph g' (in_rest _ _ _ _ Hg'')) as Hp'. pose proof (Hoth g' Hg'') as Hgk.
               pose proof (Hothu g' Hg'') as Hgu.
               destruct g' as [a' p']. unfold PhaseOK in Hp' |- *. cbn [snd fst tm_queue tm_lts_state] in Hp' |- *.
               assert (Hia : a_inv a' <> a_inv a) by (intros Heq; exact (Hgk (a_inv_owner _ _ Heq))).
               assert (Hra : a_res a' <> a_inv a) by (intros Heq; exact (a_inv_ne_res _ _ (eq_sym Heq))).
               destruct p' as [| |].
               ++ destruct Hp' as (Hb' & Hnu' & Hnk'). split; [exact (Hbef _ _ Hb' Hia Hra) | split].
                  ** intros [Heq | Hin]; [exact (Hgu (eq_sym Heq)) | exact (Hnu' Hin)].
                  ** intros [Heq | Hin]; [exact (Hgk (eq_sym Heq)) | exact (Hnk' Hin)].
               ++ destruct Hp' as (Hni & Hr & Hρ).
                  split; [intros Hin; exact (Hni (Hsub _ Hin)) |]. split; [exact (Hkeep _ Hr Hra) | right; exact Hρ].
               ++ destruct Hp' as (Hni & Hnr). split; intros Hin; [exact (Hni (Hsub _ Hin)) | exact (Hnr (Hsub _ Hin))].
          * intros y Hy. destruct (Hq y (Hsub y Hy)) as (g' & Hg' & Hf).
            destruct (in_upd G1 G2 _ g' Hg') as [-> | Hg''].
            -- exists (a, ph1). split; [apply in_elt | exact Hf].
            -- exists g'. split; [exact (in_rest _ _ _ _ Hg'') | exact Hf].
          * exact Hndq'.
          * intros k [<- | Hk]; [exact (Hused _ (in_elt _ _ _)) | exact (Hru k Hk)].
          * intros k [<- | Hk]; [| exact (Hrc k Hk)].
            pose proof (in_map call_key _ _ (Hcalls _ (in_elt (a, ph0) G1 G2))) as Hin.
            cbn [fst] in Hin. rewrite a_entry_key in Hin. exact Hin.
          * rewrite (map_upd fst G1 G2 a ph0 ph1 (fun _ => eq_refl)). exact Hord'.
      - (* the emission of the underlay response of [a] *)
        destruct p as [| |].
        + exfalso. pose proof (CS.before_nodup_pre Q pre post _ _ Hndq HQ (proj1 Hph_a)) as Hpre.
          pose proof (Hcross _ Hpre) as Hc. unfold tagged_can_cross, must_precede in Hc. cbn in Hc.
          destruct Hc as [Hc | (_ & Hc)]; exact (Hc eq_refl).
        + destruct Hph_a as (Hni & _ & Hρ_a).
          destruct a as [[t h] u op ret]. cbn in Hst.
          set (a := mkACall (t, h) u op ret) in *.
          destruct (kr_res V Ren HR ρ q w t u h op ret q' HRen Hρ_a Hst) as (w' & Hst' & HRen').
          exists w', ρ, (G1 ++ (a, ph2) :: G2). split; [| split; [| exact HRen']].
          * apply rt_step. rewrite !map_app. cbn [map].
            apply (ps_ret V t h op ret w w').
            -- apply CS.lu_app. intros y Hy. apply in_map_iff in Hy as (g' & <- & Hg'). rewrite a_lin_key.
               apply (Hoth g'). apply in_or_app. left. exact Hg'.
            -- exact Hst'.
          * constructor; cbn [tm_lts_state tm_calls tm_queue tm_used_underlay snd fst].
            -- rewrite (map_upd gkey G1 G2 a ph1 ph2 (fun _ => eq_refl)). exact Hndk.
            -- rewrite (map_upd gukey G1 G2 a ph1 ph2 (fun _ => eq_refl)). exact Hndu.
            -- intros g' Hg'. destruct (in_upd G1 G2 _ g' Hg') as [-> | Hg''];
                 [exact (Hused _ (in_elt _ _ _)) | exact (Hused _ (in_rest _ _ _ _ Hg''))].
            -- intros g' Hg'. destruct (in_upd G1 G2 _ g' Hg') as [-> | Hg''];
                 [exact (Hcalls _ (in_elt _ _ _)) | exact (Hcalls _ (in_rest _ _ _ _ Hg''))].
            -- intros t' h' op' ret' Hin. destruct (Hact t' h' op' ret' Hin) as (g' & Hg' & Hk).
               destruct (in_upd G1 G2 _ g' Hg') as [-> | Hg''].
               ++ exists (a, ph2). split; [apply in_elt | exact Hk].
               ++ exists g'. split; [exact (in_rest _ _ _ _ Hg'') | exact Hk].
            -- exact Hcwf.
            -- intros g' Hg'. destruct (in_upd G1 G2 _ g' Hg') as [-> | Hg''].
               ++ unfold PhaseOK. cbn [snd fst tm_queue tm_lts_state].
                  split; [intros Hin; exact (Hni (Hsub _ Hin)) | exact Hnc].
               ++ pose proof (Hph g' (in_rest _ _ _ _ Hg'')) as Hp'. pose proof (Hoth g' Hg'') as Hgk.
                  destruct g' as [a' p']. unfold PhaseOK in Hp' |- *. cbn [snd fst tm_queue tm_lts_state] in Hp' |- *.
                  assert (Hia : a_inv a' <> a_res a) by (apply a_inv_ne_res).
                  assert (Hra : a_res a' <> a_res a) by (intros Heq; exact (Hgk (a_res_owner _ _ Heq))).
                  destruct p' as [| |].
                  ** destruct Hp' as (Hb' & Hnu' & Hnk'). split; [exact (Hbef _ _ Hb' Hia Hra) | split; assumption].
                  ** destruct Hp' as (Hni' & Hr & Hρ').
                     split; [intros Hin; exact (Hni' (Hsub _ Hin)) |]. split; [exact (Hkeep _ Hr Hra) | exact Hρ'].
                  ** destruct Hp' as (Hni' & Hnr). split; intros Hin; [exact (Hni' (Hsub _ Hin)) | exact (Hnr (Hsub _ Hin))].
            -- intros y Hy. destruct (Hq y (Hsub y Hy)) as (g' & Hg' & Hf).
               destruct (in_upd G1 G2 _ g' Hg') as [-> | Hg''].
               ++ exists (a, ph2). split; [apply in_elt | exact Hf].
               ++ exists g'. split; [exact (in_rest _ _ _ _ Hg'') | exact Hf].
            -- exact Hndq'.
            -- exact Hru.
            -- exact Hrc.
            -- rewrite (map_upd fst G1 G2 a ph1 ph2 (fun _ => eq_refl)). exact Hord'.
        + exfalso. destruct Hph_a as (_ & Hnr). exact (Hnr Hcand).
    Qed.

    (** *** Preservation: an overlay return *)

    Lemma scc_return t h op (ret : Sig.ar op) q calls calls' Q used ρ G :
      CCInv (Build_TaggedModuleConfig q calls Q used) ρ G ->
      finish_call t h op ret calls calls' -> owner_done_tagged (t, h) Q ->
      exists G' : list (ACall * APhase),
        lin_remove (t, h) (ls_linr op ret) (map a_lin G) (map a_lin G') /\
        CCInv (Build_TaggedModuleConfig q calls' Q used) ρ G'.
    Proof.
      intros HC Hfin Hdone.
      destruct HC as [Hndk Hndu Hused Hcalls Hact Hcwf Hph Hq Hndq Hru Hrc Hord];
        cbn [tm_lts_state tm_calls tm_queue tm_used_underlay] in *.
      pose proof (finish_src _ _ _ _ _ _ Hfin) as Hsrc.
      destruct (Hact t h op ret Hsrc) as (g & Hg & Hk).
      destruct g as [a p].
      assert (Hres_out : ~ In (a_res a) Q).
      { intros Hin. apply Hdone. rewrite <- Hk. change (gkey (a, p)) with (ts_owner (a_res a)). apply in_map. exact Hin. }
      assert (Hp2 : p = ph2).
      { pose proof (Hph _ Hg) as Hp. unfold PhaseOK in Hp. cbn [snd fst tm_queue] in Hp.
        destruct p as [| |]; [| | reflexivity]; exfalso.
        - exact (Hres_out (proj2 (CS.before_in _ _ _ (proj1 Hp)))).
        - exact (Hres_out (proj1 (proj2 Hp))). }
      subst p.
      assert (Hls : ls_linr (ac_op a) (ac_ret a) = ls_linr op ret).
      { assert (Hke : call_key (a_entry a) = call_key (Build_CallEntry t h (ActiveCall op ret)))
          by (rewrite a_entry_key; exact Hk).
        pose proof (nodup_key_eq call_key _ _ _ Hcwf (Hcalls _ Hg) Hsrc Hke) as He.
        exact (f_equal (fun e => match ce_cell F e with ActiveCall o r => ls_linr o r | DeadCall => ls_linr op ret end) He). }
      destruct (in_split _ _ Hg) as (G1 & G2 & HG). subst G.
      assert (Hoth : forall g', In g' (G1 ++ G2) -> gkey g' <> (t, h))
        by (intros g' Hg'; rewrite <- Hk; exact (split_key_ne G1 G2 (a, ph2) g' Hndk Hg')).
      exists (G1 ++ G2). split.
      - rewrite !map_app. cbn [map].
        change (a_lin (a, ph2)) with (make_lin_entry (gkey (a, ph2)) (ls_linr (ac_op a) (ac_ret a))).
        rewrite Hk, Hls. apply CS.lr_app.
        intros y Hy. apply in_map_iff in Hy as (g' & <- & Hg'). rewrite a_lin_key.
        apply Hoth. apply in_or_app. left. exact Hg'.
      - constructor; cbn [tm_lts_state tm_calls tm_queue tm_used_underlay].
        + rewrite map_app in Hndk |- *. cbn [map] in Hndk. exact (NoDup_remove_1 _ _ _ Hndk).
        + rewrite map_app in Hndu |- *. cbn [map] in Hndu. exact (NoDup_remove_1 _ _ _ Hndu).
        + intros g' Hg'. exact (Hused g' (in_rest _ _ _ _ Hg')).
        + intros g' Hg'. apply (finish_keep t h op ret calls calls' _ Hfin (Hcalls _ (in_rest _ _ _ _ Hg'))).
          rewrite a_entry_key. exact (Hoth g' Hg').
        + intros t' h' op' ret' Hin. destruct (finish_back _ _ _ _ _ _ _ Hfin Hin) as [Hin' | Heq]; [| discriminate Heq].
          destruct (Hact t' h' op' ret' Hin') as (g' & Hg' & Hk').
          destruct (in_upd G1 G2 _ g' Hg') as [-> | Hg''].
          * exfalso. pose proof (finish_call_well_formed _ _ _ _ _ _ Hfin Hcwf) as Hcwf'.
            assert (Hke : call_key (Build_CallEntry t' h' (ActiveCall op' ret')) = call_key (@Build_CallEntry F t h DeadCall)).
            { change ((t', h') = (t, h)). rewrite <- Hk', Hk. reflexivity. }
            pose proof (nodup_key_eq call_key _ _ _ Hcwf' Hin (finish_tgt _ _ _ _ _ _ Hfin) Hke) as He.
            discriminate He.
          * exists g'. split; [exact Hg'' | exact Hk'].
        + exact (finish_call_well_formed _ _ _ _ _ _ Hfin Hcwf).
        + intros g' Hg'. exact (Hph g' (in_rest _ _ _ _ Hg')).
        + intros y Hy. destruct (Hq y Hy) as (g' & Hg' & Hf).
          destruct (in_upd G1 G2 _ g' Hg') as [-> | Hg''].
          * exfalso. apply Hdone. rewrite <- Hk. apply in_map_iff. exists y.
            split; [destruct Hf as [-> | ->]; reflexivity | exact Hy].
          * exists g'. split; [exact Hg'' | exact Hf].
        + exact Hndq.
        + exact Hru.
        + intros k Hk0. rewrite <- (finish_call_keys _ _ _ _ _ _ Hfin). exact (Hrc k Hk0).
        + intros a1 a2 Hb Hi2 Hi1. apply Hord; [| exact Hi2 | exact Hi1].
          rewrite map_fst_split. rewrite map_app in Hb. exact (CS.before_insert _ _ _ _ _ Hb).
    Qed.

    (** *** The identity simulation *)

    Theorem cc_gsim_ren : GSimRel V V (@idF F) SCC.
    Proof.
      intros c p (w & ρ & G & -> & HC & HRen). split; [| split; [| split]].
      - eexists _, _. reflexivity.
      - intros t h op c' Hst. remember (OverlayEvent (Build_ThreadEvent t (@InvEv F h op))) as ev eqn:Hev.
        revert HC HRen.
        destruct Hst as [t0 h0 op0 q calls Q used trace ret Hcf Hprod Hft
                        | cand q q' calls Q Q' used Hsel Hlts
                        | t0 h0 op0 ret q calls calls' Q used Hfin Hdone]; intros HC HRen.
        + injection Hev as -> -> ->.
          destruct (scc_invoke t h op q calls Q used trace ret ρ G HC Hcf Hprod Hft) as (G' & Hins & HC').
          eexists. split; [exact (poss_invoke_ok V t h op w _ _ Hins) |].
          exists w, ρ, G'. split; [reflexivity | split; [exact HC' | exact HRen]].
        + discriminate Hev.
        + discriminate Hev.
      - intros ev c' Hst. remember (@UnderlayEvent F F ev) as e eqn:Hev.
        revert HC HRen.
        destruct Hst as [t0 h0 op0 q calls Q used trace ret Hcf Hprod Hft
                        | cand q q' calls Q Q' used Hsel Hlts
                        | t0 h0 op0 ret q calls calls' Q used Hfin Hdone]; intros HC HRen;
          [discriminate Hev | | discriminate Hev].
        destruct (scc_underlay cand q q' calls Q Q' used ρ G w HC HRen Hsel Hlts) as (w' & ρ' & G' & Hps & HC' & HRen').
        exists (@PossOk F V w' (map a_lin G')). split; [exact Hps |].
        exists w', ρ', G'. split; [reflexivity | split; [exact HC' | exact HRen']].
      - intros t h op ret c' Hst. remember (OverlayEvent (Build_ThreadEvent t (@ResEv F h op ret))) as ev eqn:Hev.
        revert HC HRen.
        destruct Hst as [t0 h0 op0 q calls Q used trace ret0 Hcf Hprod Hft
                        | cand q q' calls Q Q' used Hsel Hlts
                        | t0 h0 op0 ret0 q calls calls' Q used Hfin Hdone]; intros HC HRen;
          [discriminate Hev | discriminate Hev |].
        assert (Ht : t0 = t)
          by exact (f_equal (fun e => match e with OverlayEvent x => te_tid F x | UnderlayEvent _ => t0 end) Hev).
        assert (Hh : h0 = h)
          by exact (f_equal (fun e => match e with OverlayEvent x => event_handle (te_ev F x) | UnderlayEvent _ => h0 end) Hev).
        assert (Hls : ls_linr op0 ret0 = ls_linr op ret)
          by exact (f_equal (fun e => match e with
                                      | OverlayEvent x => match te_ev F x with ResEv _ o r => ls_linr o r | InvEv _ o => ls_inv o end
                                      | UnderlayEvent _ => ls_linr op0 ret0 end) Hev).
        subst t0 h0.
        destruct (scc_return t h op0 ret0 q calls calls' Q used ρ G HC Hfin Hdone) as (G' & Hrem & HC').
        rewrite Hls in Hrem.
        exists (@PossOk F V w (map a_lin G)), (@PossOk F V w (map a_lin G')).
        split; [apply rt_refl |]. split; [exact (poss_return_ok V t h op ret w _ _ Hrem) |].
        exists w, ρ, G'. split; [reflexivity | split; [exact HC' | exact HRen]].
    Qed.

    Lemma cc_init_ren (v0 : State V) : Ren [] v0 v0 -> SCC (initial_tagged_module V v0) (@PossOk F V v0 []).
    Proof.
      intros H0. exists v0, [], []. split; [reflexivity |]. split; [| exact H0].
      constructor; cbn.
      - constructor.
      - constructor.
      - intros g [].
      - intros g [].
      - intros t h op ret [].
      - constructor.
      - intros g [].
      - intros y [].
      - constructor.
      - intros k [].
      - intros k [].
      - intros a a' Hb. destruct (CS.before_in _ _ _ Hb) as [[] _].
    Qed.
  End CopyCat.

  (** *** Copy-cat simulation and completeness *)

  Theorem keyren_ccsim {F : RelaxedSig.t} (V : LTS F) (v0 : State V) : KeyRen V v0 -> CCSim V v0.
  Proof.
    intros (Ren & HR & H0). exists (SCC V Ren). split; [exact (cc_gsim_ren V Ren HR) | exact (cc_init_ren V Ren v0 H0)].
  Qed.

  Corollary keyren_rsubp {F : RelaxedSig.t} (V : LTS F) (v0 : State V) : KeyRen V v0 -> RsubP V v0.
  Proof. intros H. exact (ccsim_rsubp V v0 (keyren_ccsim V v0 H)). Qed.

  Theorem keyren_iff_complin {E F : RelaxedSig.t} (VE : LTS E) (VF : LTS F) (M : RelaxedModuleImpl E F)
      (σ0 : State VE) (v0 : State VF) :
    KeyRen VF v0 ->
    ((exists S, GSimSetRel VE VF M S /\ S (initial_tagged_module VE σ0) (fun p => p = PossOk v0 [])) <->
     RCompLin M VE σ0 VF v0).
  Proof. intros H. exact (rsubp_iff_complin VE VF M σ0 v0 (keyren_rsubp VF v0 H)). Qed.

  Theorem handleblind_ccsim {F : RelaxedSig.t} (V : LTS F) (v0 : State V) : HandleBlind V -> CCSim V v0.
  Proof. intros H. exact (keyren_ccsim V v0 (handleblind_keyren V v0 H)). Qed.

  Theorem handleblind_iff_complin {E F : RelaxedSig.t} (VE : LTS E) (VF : LTS F) (M : RelaxedModuleImpl E F)
      (σ0 : State VE) (v0 : State VF) :
    HandleBlind VF ->
    ((exists S, GSimSetRel VE VF M S /\ S (initial_tagged_module VE σ0) (fun p => p = PossOk v0 [])) <->
     RCompLin M VE σ0 VF v0).
  Proof. intros H. exact (keyren_iff_complin VE VF M σ0 v0 (handleblind_keyren VF v0 H)). Qed.

  (** *** Instances *)

  (** *** [EI δ] from an empty pending list *)

  Section EIInst.
    Context {F : RelaxedSig.t} {St : Type}.
    Context (δ : St -> forall o : Sig.op (RelaxedSig.effect F), Sig.ar o -> St -> Prop).

    Abbreviation VEI := (RelaxedHoareSpec.EI δ).

    Definition rekey (k : CallKey F) (x : Op F) : Op F := Build_Op k (op_op x) (op_ret x).

    (** The sequential states agree; [ρ] is a partial injection; the
        concrete pending records have distinct keys, and each has its
        rekeyed copy among the abstract pending records. *)
    Definition ei_ren (ρ : KMap F) (c a : State VEI) : Prop :=
      fst c = fst a /\ NoDup (map fst ρ) /\ NoDup (map snd ρ) /\ NoDup (map op_key (snd c)) /\
      forall x, In x (snd c) -> exists k, In (op_key x, k) ρ /\ In (rekey k x) (snd a).

    Lemma ei_keyrensim : KeyRenSim VEI ei_ren.
    Proof.
      constructor.
      - intros ρ [s Pc] [s' Pa] t u h op v' (Hs & Hn1 & Hn2 & Hnp & Hrec) Hu Hh Hst.
        cbn [fst snd] in Hs, Hnp, Hrec. subst s'.
        cbn in Hst. destruct Hst as (r & st' & Hd & ->).
        exists (st', Build_Op (t, h) op r :: Pa). split.
        + cbn. exists r, st'. split; [exact Hd | reflexivity].
        + split; [reflexivity |]. split; [cbn; constructor; assumption |].
          split; [cbn; constructor; assumption |]. split.
          * cbn. constructor; [| exact Hnp]. intros Hin. apply in_map_iff in Hin as (x & Hk & Hx).
            destruct (Hrec x Hx) as (k & Hρ & _). apply Hu. rewrite <- Hk.
            apply in_map_iff. exists (op_key x, k). split; [reflexivity | exact Hρ].
          * cbn [fst snd]. intros x [<- | Hx].
            -- exists (t, h). split; [left; reflexivity | left; reflexivity].
            -- destruct (Hrec x Hx) as (k & Hρ & Hin). exists k. split; [right; exact Hρ | right; exact Hin].
      - intros ρ [s Pc] [s' Pa] t u h op r v' (Hs & Hn1 & Hn2 & Hnp & Hrec) Hρ Hst.
        cbn [fst snd] in Hs, Hnp, Hrec. subst s'.
        cbn in Hst. destruct Hst as (P1 & P2 & HP & ->). subst Pc.
        destruct (Hrec (Build_Op (t, u) op r) (in_elt _ _ _)) as (k & Hk & Hin). cbn [op_key] in Hk.
        assert (Hkeq : k = (t, h)) by exact (f_equal snd (nodup_key_eq fst ρ _ _ Hn1 Hk Hρ eq_refl)).
        subst k.
        destruct (in_split _ _ Hin) as (Pa1 & Pa2 & HPa).
        exists (s, Pa1 ++ Pa2). split.
        + cbn. exists Pa1, Pa2. split; [exact HPa | reflexivity].
        + split; [reflexivity |]. split; [exact Hn1 |]. split; [exact Hn2 |]. split.
          * cbn [fst snd]. rewrite map_app in Hnp |- *. cbn [map] in Hnp. exact (NoDup_remove_1 _ _ _ Hnp).
          * cbn [fst snd]. intros x Hx.
            destruct (Hrec x (in_remove_in _ _ _ _ Hx)) as (k' & Hk' & Hin').
            exists k'. split; [exact Hk' |]. rewrite HPa in Hin'.
            apply (in_remove_ne _ _ _ _ Hin'). intros Heq.
            assert (Hk'eq : k' = (t, h)) by exact (f_equal op_key Heq).
            subst k'.
            pose proof (nodup_key_eq snd ρ _ _ Hn2 Hk' Hρ eq_refl) as Hpair.
            assert (Hkx : op_key x = (t, u)) by exact (f_equal fst Hpair).
            rewrite map_app in Hnp. cbn [map] in Hnp. apply (NoDup_remove_2 _ _ _ Hnp).
            rewrite <- map_app. cbn [op_key]. rewrite <- Hkx. apply in_map. exact Hx.
    Qed.

    Lemma ei_keyren (s0 : St) : KeyRen VEI (s0, []).
    Proof.
      exists ei_ren. split; [exact ei_keyrensim |].
      split; [reflexivity |]. split; [constructor |]. split; [constructor |]. split; [constructor |]. intros x [].
    Qed.

    (** [RelaxedGSimSet.ei_ccsim], from the generic theorem. *)
    Corollary ei_keyren_ccsim (s0 : St) : CCSim VEI (s0, []).
    Proof. exact (keyren_ccsim VEI (s0, []) (ei_keyren s0)). Qed.
  End EIInst.

  (** *** [KeyRen] is preserved by the handle-linear presentation [HL] *)

  Section Closure.
    Context {F : RelaxedSig.t} (V : LTS F).

    Lemma hl_keyren (v0 : State V) : KeyRen V v0 -> KeyRen (CS.HL V) (v0, []).
    Proof.
      intros (Ren & [Hi Hr] & H0).
      exists (fun ρ (σ τ : State (CS.HL V)) => Ren ρ (fst σ) (fst τ) /\ forall k, In k (snd τ) -> In k (map snd ρ)).
      split; [| split; [exact H0 | intros k []]].
      constructor.
      - intros ρ [v l] [w l'] t u h op [v' l1] (HRn & Hl) Hu Hh Hst. cbn [fst snd] in HRn, Hl.
        cbn in Hst. destruct Hst as (_ & Hst & Hl1).
        destruct (Hi ρ v w t u h op v' HRn Hu Hh Hst) as (w' & Hst' & HR').
        exists (w', (t, h) :: l'). split.
        + cbn. split; [intros Hin; exact (Hh (Hl _ Hin)) | split; [exact Hst' | reflexivity]].
        + split; [exact HR' |]. cbn. intros k [<- | Hk]; [left; reflexivity | right; exact (Hl k Hk)].
      - intros ρ [v l] [w l'] t u h op r [v' l1] (HRn & Hl) Hρ Hst. cbn [fst snd] in HRn, Hl.
        cbn in Hst. destruct Hst as (Hst & Hl1).
        destruct (Hr ρ v w t u h op r v' HRn Hρ Hst) as (w' & Hst' & HR').
        exists (w', l'). split.
        + cbn. split; [exact Hst' | reflexivity].
        + split; [exact HR' | exact Hl].
    Qed.
  End Closure.

  (** [EIhl δ = HL (EI δ)]. *)
  Corollary eihl_ccsim {F : RelaxedSig.t} {St : Type}
      (δ : St -> forall o : Sig.op (RelaxedSig.effect F), Sig.ar o -> St -> Prop) (s0 : St) :
    CCSim (CS.EIhl δ) ((s0, []), []).
  Proof. exact (keyren_ccsim _ _ (hl_keyren _ _ (ei_keyren δ s0))). Qed.


  (** *** [KeyRen] is preserved by the history presentation [Log]; the
      effect-at-invocation LTS with an error predicate [EIe] *)

  Lemma log_keyren {F : RelaxedSig.t} (V : LTS F) (v0 : State V) (l0 : list (ThreadEvent F)) :
    KeyRen V v0 -> KeyRen (RelaxedHoareLog.Log V) (v0, l0).
  Proof.
    intros (Ren & [Hi Hr] & H0).
    exists (fun ρ (σ τ : State (RelaxedHoareLog.Log V)) => Ren ρ (fst σ) (fst τ)).
    split; [| exact H0].
    constructor.
    - intros ρ [v l] [w l'] t u h op [v' l1] HRn Hu Hh [Hst Hl1]. cbn [fst snd] in *.
      destruct (Hi ρ v w t u h op v' HRn Hu Hh Hst) as (w' & Hst' & HR').
      eexists (w', _ :: l'). split; [split; [exact Hst' | reflexivity] | exact HR'].
    - intros ρ [v l] [w l'] t u h op r [v' l1] HRn Hρ [Hst Hl1]. cbn [fst snd] in *.
      destruct (Hr ρ v w t u h op r v' HRn Hρ Hst) as (w' & Hst' & HR').
      eexists (w', _ :: l'). split; [split; [exact Hst' | reflexivity] | exact HR'].
  Qed.

  Lemma eie_keyren {F : RelaxedSig.t} {St : Type}
      (δ : St -> forall o : Sig.op (RelaxedSig.effect F), Sig.ar o -> St -> Prop)
      (bad : St * list (Op F) -> LinCCAL.LinCCALBase.tid -> Sig.op (RelaxedSig.effect F) -> Prop) (s0 : St) :
    KeyRen (RelaxedHoareErrSpec.EIe δ bad) (s0, []).
  Proof.
    destruct (ei_keyren δ s0) as (Ren & [Hi Hr] & H0).
    exists Ren. split; [constructor; [exact Hi | exact Hr] | exact H0].
  Qed.

  Corollary eihlv_ccsim {F : RelaxedSig.t} {St : Type}
      (δ : St -> forall o : Sig.op (RelaxedSig.effect F), Sig.ar o -> St -> Prop) (s0 : St) :
    CCSim (RelaxedHoareLog.EIhlv δ) (((s0, []), []), []).
  Proof. exact (keyren_ccsim _ _ (log_keyren _ _ _ (hl_keyren _ _ (ei_keyren δ s0)))). Qed.

  Import RelaxedHoareLayer.

  (** ** Part 3: realizer traces are determined by the path language *)

  Section StateFree.
    Context {F : RelaxedSig.t}.

    (** Pool runs: the overlay trace [s] and the abstract trace [u]. *)
    Inductive Qrun : LinPool F -> list (ThreadEvent F) -> list (ThreadEvent F) -> LinPool F -> Prop :=
    | q_nil pool : Qrun pool [] [] pool
    | q_ainv t h op pool pool1 s u pool' :
        lin_invoke_update t h op pool pool1 -> Qrun pool1 s u pool' ->
        Qrun pool s (Build_ThreadEvent t (@InvEv F h op) :: u) pool'
    | q_aret t h op (ret : Sig.ar op) pool pool1 s u pool' :
        lin_update (t, h) (ls_lini op) (ls_linr op ret) pool pool1 -> Qrun pool1 s u pool' ->
        Qrun pool s (Build_ThreadEvent t (@ResEv F h op ret) :: u) pool'
    | q_oinv t h op pool pool1 s u pool' :
        lin_insert (t, h) (ls_inv op) pool pool1 -> Qrun pool1 s u pool' ->
        Qrun pool (Build_ThreadEvent t (@InvEv F h op) :: s) u pool'
    | q_oret t h op (ret : Sig.ar op) pool pool1 s u pool' :
        lin_remove (t, h) (ls_linr op ret) pool pool1 -> Qrun pool1 s u pool' ->
        Qrun pool (Build_ThreadEvent t (@ResEv F h op ret) :: s) u pool'.

    Lemma qrun_app pool s1 u1 pool1 s2 u2 pool2 :
      Qrun pool s1 u1 pool1 -> Qrun pool1 s2 u2 pool2 -> Qrun pool (s1 ++ s2) (u1 ++ u2) pool2.
    Proof.
      induction 1 as [pool | t h op pool pl s u pool' Hl Hq IH | t h op ret pool pl s u pool' Hl Hq IH
                     | t h op pool pl s u pool' Hl Hq IH | t h op ret pool pl s u pool' Hl Hq IH]; intros H2; cbn.
      - exact H2.
      - eapply q_ainv; [exact Hl | exact (IH H2)].
      - eapply q_aret; [exact Hl | exact (IH H2)].
      - eapply q_oinv; [exact Hl | exact (IH H2)].
      - eapply q_oret; [exact Hl | exact (IH H2)].
    Qed.

    Context (V : LTS F).

    Lemma vf_path_app v u1 v' u2 v'' : vf_path V v u1 v' -> vf_path V v' u2 v'' -> vf_path V v (u1 ++ u2) v''.
    Proof. induction 1; intros H2; cbn; [exact H2 | econstructor; eauto]. Qed.

    Lemma steps_qrun p p' :
      poss_steps V p p' -> forall x pool x' pool', p = PossOk x pool -> p' = PossOk x' pool' ->
      exists u, Qrun pool [] u pool' /\ vf_path V x u x'.
    Proof.
      intros H. apply clos_rt_rt1n in H. induction H as [p | p q r Hpq Hqr IH]; intros x pool x' pool' Hp Hr.
      - subst p. injection Hr as <- <-. exists []. split; constructor.
      - subst p r. destruct Hpq as (owner & Hst).
        inversion Hst as [t h op st st' pl pl' Hlin Hlts | t h op ret st st' pl pl' Hlin Hlts
                         | t h op st pl Hlin Herr | t h op ret st pl Hlin Herr]; subst.
        + destruct (IH _ _ _ _ eq_refl eq_refl) as (u & Hq & Hpath).
          eexists (_ :: u). split; [eapply q_ainv; [exact Hlin | exact Hq] | econstructor; [exact Hlts | exact Hpath]].
        + destruct (IH _ _ _ _ eq_refl eq_refl) as (u & Hq & Hpath).
          eexists (_ :: u). split; [eapply q_aret; [exact Hlin | exact Hq] | econstructor; [exact Hlts | exact Hpath]].
        + exfalso. apply clos_rt1n_rt in Hqr. apply (poss_steps_from_error V) in Hqr. discriminate Hqr.
        + exfalso. apply clos_rt1n_rt in Hqr. apply (poss_steps_from_error V) in Hqr. discriminate Hqr.
    Qed.

    Lemma pweaks_from_error s x pool : ~ pweaks V PossError s (@PossOk F V x pool).
    Proof.
      intros H. inversion H as [p p' Hs | p e p1 s' p' Hw Hr]; subst.
      - apply (poss_steps_from_error V) in Hs. discriminate Hs.
      - destruct (pweak_some_ok V _ _ _ Hw) as (v & pl & Heq). discriminate Heq.
    Qed.

    Lemma pweaks_qrun p s p' :
      pweaks V p s p' -> forall x pool x' pool', p = PossOk x pool -> p' = PossOk x' pool' ->
      exists u, Qrun pool s u pool' /\ vf_path V x u x'.
    Proof.
      induction 1 as [p p' Hs | p e p1 s p' Hw Hr IH]; intros x pool x' pool' Hp Hp'.
      - exact (steps_qrun _ _ Hs _ _ _ _ Hp Hp').
      - subst p p'. destruct Hw as (a & b & Ha & Hb & Hc).
        destruct p1 as [x1 pool1 |]; [| exfalso; exact (pweaks_from_error _ _ _ Hr)].
        destruct (IH _ _ _ _ eq_refl eq_refl) as (u3 & Hq3 & Hp3).
        unfold poss_overlay in Hb. destruct e as [t [h op | h op ret]]; cbn in Hb.
        + inversion Hb as [st pl pl' Hins]; subst.
          destruct (steps_qrun _ _ Ha _ _ _ _ eq_refl eq_refl) as (u1 & Hq1 & Hp1).
          destruct (steps_qrun _ _ Hc _ _ _ _ eq_refl eq_refl) as (u2 & Hq2 & Hp2).
          exists (u1 ++ u2 ++ u3). split.
          * apply (qrun_app _ [] u1 _ _ (u2 ++ u3) _ Hq1).
            eapply q_oinv; [exact Hins |]. exact (qrun_app _ [] u2 _ _ u3 _ Hq2 Hq3).
          * exact (vf_path_app _ _ _ _ _ Hp1 (vf_path_app _ _ _ _ _ Hp2 Hp3)).
        + inversion Hb as [st pl pl' Hrem]; subst.
          destruct (steps_qrun _ _ Ha _ _ _ _ eq_refl eq_refl) as (u1 & Hq1 & Hp1).
          destruct (steps_qrun _ _ Hc _ _ _ _ eq_refl eq_refl) as (u2 & Hq2 & Hp2).
          exists (u1 ++ u2 ++ u3). split.
          * apply (qrun_app _ [] u1 _ _ (u2 ++ u3) _ Hq1).
            eapply q_oret; [exact Hrem |]. exact (qrun_app _ [] u2 _ _ u3 _ Hq2 Hq3).
          * exact (vf_path_app _ _ _ _ _ Hp1 (vf_path_app _ _ _ _ _ Hp2 Hp3)).
    Qed.

    Lemma qrun_pweaks pool s u pool' :
      Qrun pool s u pool' -> forall x x', vf_path V x u x' ->
      pweaks V (@PossOk F V x pool) s (@PossOk F V x' pool').
    Proof.
      induction 1 as [pool | t h op pool pl s u pool' Hl Hq IH | t h op ret pool pl s u pool' Hl Hq IH
                     | t h op pool pl s u pool' Hl Hq IH | t h op ret pool pl s u pool' Hl Hq IH]; intros x x' Hp.
      - inversion Hp; subst. constructor. apply rt_refl.
      - inversion Hp as [| ? ? x1 ? ? Hst Hp']; subst.
        apply (pweaks_steps_l V _ (@PossOk F V x1 pl)); [| exact (IH _ _ Hp')].
        apply rt_step. exact (ps_inv V t h op x x1 pool pl Hl Hst).
      - inversion Hp as [| ? ? x1 ? ? Hst Hp']; subst.
        apply (pweaks_steps_l V _ (@PossOk F V x1 pl)); [| exact (IH _ _ Hp')].
        apply rt_step. exact (ps_ret V t h op ret x x1 pool pl Hl Hst).
      - econstructor; [| exact (IH _ _ Hp)].
        exists (@PossOk F V x pool), (@PossOk F V x pl). split; [apply rt_refl |]. split; [| apply rt_refl].
        hnf. cbn. exact (poss_invoke_ok V t h op x pool pl Hl).
      - econstructor; [| exact (IH _ _ Hp)].
        exists (@PossOk F V x pool), (@PossOk F V x pl). split; [apply rt_refl |]. split; [| apply rt_refl].
        hnf. cbn. exact (poss_return_ok V t h op ret x pool pl Hl).
    Qed.

    Theorem ptraces_statefree (v0 : State V) s :
      PTraces V v0 s <-> exists u pool, Qrun [] s u pool /\ LPaths V v0 u.
    Proof.
      split.
      - intros (p & Hw & (v & pool & ->)).
        destruct (pweaks_qrun _ _ _ Hw _ _ _ _ eq_refl eq_refl) as (u & Hq & Hp).
        exists u, pool. split; [exact Hq | exists v; exact Hp].
      - intros (u & pool & Hq & (v & Hp)).
        exists (@PossOk F V v pool). split; [exact (qrun_pweaks _ _ _ _ Hq _ _ Hp) | eexists _, _; reflexivity].
    Qed.
  End StateFree.

  Theorem ptraces_mono {F : RelaxedSig.t} (V1 V2 : LTS F) (v1 : State V1) (v2 : State V2) :
    (forall u, LPaths V1 v1 u -> LPaths V2 v2 u) ->
    forall s, PTraces V1 v1 s -> PTraces V2 v2 s.
  Proof.
    intros Hp s Hs. apply (ptraces_statefree V1) in Hs as (u & pool & Hq & Hu).
    apply (ptraces_statefree V2). exists u, pool. split; [exact Hq | exact (Hp u Hu)].
  Qed.

  (** *** Renaming-closed path languages *)

  Section TraceLevel.
    Context {F : RelaxedSig.t}.

    (** [e'] is [e] with its key renamed along [ρ]. *)
    Definition renev (ρ : KMap F) (e e' : ThreadEvent F) : Prop :=
      In (te_key e, te_key e') ρ /\
      e' = RelaxedHoareAbsorb.rehandle (event_handle (te_ev F e')) e.

    (** A finite thread-preserving partial bijection on call keys. *)
    Definition PBij (ρ : KMap F) : Prop :=
      NoDup (map fst ρ) /\ NoDup (map snd ρ) /\ forall k k', In (k, k') ρ -> fst k = fst k'.

    Definition RenClosed (T : list (ThreadEvent F) -> Prop) : Prop :=
      forall ρ u w, PBij ρ -> Forall2 (renev ρ) u w -> T u -> T w.

    Lemma renev_mono ρ x e e' : renev ρ e e' -> renev (x :: ρ) e e'.
    Proof. intros [H1 H2]. split; [right; exact H1 | exact H2]. Qed.

    Context (T : list (ThreadEvent F) -> Prop) (HT : RenClosed T).

    Definition tr_ren (ρ : KMap F) (u w : State (TrLTS T)) : Prop :=
      PBij ρ /\ Forall2 (renev ρ) u w.

    Lemma tr_keyrensim : KeyRenSim (TrLTS T) tr_ren.
    Proof.
      constructor.
      - intros ρ u w t a h op u' ((Hn1 & Hn2 & Hth) & Hf) Ha Hh Hst.
        cbn in Hst. destruct Hst as (-> & HTu).
        assert (HB : PBij (((t, a), (t, h)) :: ρ)).
        { split; [cbn; constructor; assumption |]. split; [cbn; constructor; assumption |].
          intros k k' [Heq | Hin]; [injection Heq as <- <-; reflexivity | exact (Hth _ _ Hin)]. }
        assert (Hf' : Forall2 (renev (((t, a), (t, h)) :: ρ))
                        (u ++ [Build_ThreadEvent t (@InvEv F a op)]) (w ++ [Build_ThreadEvent t (@InvEv F h op)])).
        { apply Forall2_app.
          - eapply Forall2_impl; [| exact Hf]. intros e e' He. apply renev_mono. exact He.
          - constructor; [| constructor]. split; [left; reflexivity | reflexivity]. }
        exists (w ++ [Build_ThreadEvent t (@InvEv F h op)]). split.
        + cbn. split; [reflexivity | exact (HT _ _ _ HB Hf' HTu)].
        + split; assumption.
      - intros ρ u w t a h op r u' ((Hn1 & Hn2 & Hth) & Hf) Hin Hst.
        cbn in Hst. destruct Hst as (-> & HTu).
        assert (HB : PBij ρ) by (split; [assumption | split; assumption]).
        assert (Hf' : Forall2 (renev ρ)
                        (u ++ [Build_ThreadEvent t (@ResEv F a op r)]) (w ++ [Build_ThreadEvent t (@ResEv F h op r)])).
        { apply Forall2_app; [exact Hf |]. constructor; [| constructor]. split; [exact Hin | reflexivity]. }
        exists (w ++ [Build_ThreadEvent t (@ResEv F h op r)]). split.
        + cbn. split; [reflexivity | exact (HT _ _ _ HB Hf' HTu)].
        + split; assumption.
    Qed.

    Lemma tr_keyren : KeyRen (TrLTS T) [].
    Proof.
      exists tr_ren. split; [exact tr_keyrensim |].
      split; [| constructor]. split; [constructor |]. split; [constructor | intros k k' []].
    Qed.
  End TraceLevel.

  (** The trace-level theorem: a renaming-closed path language makes
      every copy-cat trace a realizer trace. *)
  Theorem renclosed_rtraces_ptraces {F : RelaxedSig.t} (V : LTS F) (v0 : State V) :
    RenClosed (LPaths V v0) -> RsubP V v0.
  Proof.
    intros HT s Hs.
    assert (Hpaths : forall u, LPaths (TrLTS (LPaths V v0)) [] u <-> LPaths V v0 u).
    { apply trlts_paths; [apply lpaths_nil | intros s1 s2 H; exact (lpaths_prefix V v0 s1 s2 H)]. }
    apply (ptraces_mono (TrLTS (LPaths V v0)) V [] v0); [intros u Hu; apply Hpaths; exact Hu |].
    apply (keyren_rsubp (TrLTS (LPaths V v0)) [] (tr_keyren (LPaths V v0) HT)).
    apply (rtraces_mono V (TrLTS (LPaths V v0)) v0 []); [intros u Hu; apply Hpaths; exact Hu | exact Hs].
  Qed.

  Theorem renclosed_iff_complin {E F : RelaxedSig.t} (VE : LTS E) (VF : LTS F) (M : RelaxedModuleImpl E F)
      (σ0 : State VE) (v0 : State VF) :
    RenClosed (LPaths VF v0) ->
    ((exists S, GSimSetRel VE VF M S /\ S (initial_tagged_module VE σ0) (fun p => p = PossOk v0 [])) <->
     RCompLin M VE σ0 VF v0).
  Proof. intros H. exact (rsubp_iff_complin VE VF M σ0 v0 (renclosed_rtraces_ptraces VF v0 H)). Qed.

  (** *** [RelaxedHoareAbsorb.CCClosed] implies [RenClosed] *)

  Theorem ccclosed_renclosed {F : RelaxedSig.t} (V : LTS F) (v0 : State V) :
    RelaxedHoareAbsorb.CCClosed V v0 -> RenClosed (LPaths V v0).
  Proof.
    intros HC ρ u w (Hn1 & Hn2 & Hth) Hf Hu.
    apply (HC (fun k h => In (k, (fst k, h)) ρ) u w).
    - intros k h1 h2 H1 H2.
      pose proof (nodup_key_eq fst ρ _ _ Hn1 H1 H2 eq_refl) as Heq.
      exact (f_equal (fun x => snd (snd x)) Heq).
    - intros k1 k2 h H1 H2 Hfst.
      assert (Hs : snd (k1, (fst k1, h)) = snd (k2, (fst k2, h))) by (cbn; rewrite Hfst; reflexivity).
      pose proof (nodup_key_eq snd ρ _ _ Hn2 H1 H2 Hs) as Heq.
      exact (f_equal fst Heq).
    - exact Hu.
    - clear Hu. induction Hf as [| e e' u w (Hin & He) Hf IH]; [constructor |].
      rewrite He. apply RelaxedHoareAbsorb.ccimg_keep; [| exact IH].
      pose proof (Hth _ _ Hin) as Hfst.
      assert (Hk : te_key e' = (fst (te_key e), event_handle (te_ev F e'))).
      { unfold te_key in Hfst |- *. cbn in Hfst |- *. rewrite Hfst. reflexivity. }
      rewrite <- Hk. exact Hin.
  Qed.

  Corollary ccclosed_iff_complin {E F : RelaxedSig.t} (VE : LTS E) (VF : LTS F) (M : RelaxedModuleImpl E F)
      (σ0 : State VE) (v0 : State VF) :
    RelaxedHoareAbsorb.CCClosed VF v0 ->
    ((exists S, GSimSetRel VE VF M S /\ S (initial_tagged_module VE σ0) (fun p => p = PossOk v0 [])) <->
     RCompLin M VE σ0 VF v0).
  Proof. intros H. exact (renclosed_iff_complin VE VF M σ0 v0 (ccclosed_renclosed VF v0 H)). Qed.

  (** *** [RenClosed] and the renaming clause of [CCClosed]

      On path languages, [RenClosed] coincides with the renaming clause
      [RelaxedHoareAbsorbProof.RenameClosed] of
      [RelaxedHoareAbsorbProof.ccclosed_iff].  A finite thread-preserving
      partial bijection [ρ] gives the key relation
      [Rk k h := In (k, (fst k, h)) ρ], which is functional and injective
      within a thread ([renameclosed_renclosed]).  Conversely, the pairs
      of keys that a renaming along such a key relation assigns to the
      events of [u], listed without repetition, form a finite
      thread-preserving partial bijection ([renclosed_renameclosed]). *)

  Lemma rehandle_key {F : RelaxedSig.t} (h : RelaxedSig.handle F) (e : ThreadEvent F) :
    te_key (RelaxedHoareAbsorb.rehandle h e) = (fst (te_key e), h).
  Proof. destruct e as [t [h0 o | h0 o r]]; reflexivity. Qed.

  Lemma rehandle_handle {F : RelaxedSig.t} (h : RelaxedSig.handle F) (e : ThreadEvent F) :
    event_handle (te_ev F (RelaxedHoareAbsorb.rehandle h e)) = h.
  Proof. destruct e as [t [h0 o | h0 o r]]; reflexivity. Qed.

  Lemma nodup_cover {A : Type} (L : list A) : exists l, NoDup l /\ forall x, In x l <-> In x L.
  Proof.
    induction L as [| x L (l & Hnd & Hin)].
    - exists []. split; [constructor | intros y; split; intros []].
    - destruct (classic (In x l)) as [Hx | Hx].
      + exists l. split; [exact Hnd |]. intros y. split.
        * intros Hy. right. exact (proj1 (Hin y) Hy).
        * intros [<- | Hy]; [exact Hx | exact (proj2 (Hin y) Hy)].
      + exists (x :: l). split; [constructor; assumption |]. intros y. split.
        * intros [<- | Hy]; [left; reflexivity | right; exact (proj1 (Hin y) Hy)].
        * intros [<- | Hy]; [left; reflexivity | right; exact (proj2 (Hin y) Hy)].
  Qed.

  Lemma nodup_map_on {A B : Type} (f : A -> B) (l : list A) :
    NoDup l -> (forall x y, In x l -> In y l -> f x = f y -> x = y) -> NoDup (map f l).
  Proof.
    induction l as [| x l IH]; intros Hnd Hinj; [constructor |].
    apply NoDup_cons_iff in Hnd as [Hx Hnd]. cbn. constructor.
    - intros Hm. apply in_map_iff in Hm as (y & Hy & Hin).
      apply Hx. rewrite (Hinj x y (or_introl eq_refl) (or_intror Hin) (eq_sym Hy)). exact Hin.
    - apply IH; [exact Hnd |]. intros y z Hy Hz. exact (Hinj y z (or_intror Hy) (or_intror Hz)).
  Qed.

  Theorem renameclosed_renclosed {F : RelaxedSig.t} (V : LTS F) (v0 : State V) :
    AP.RenameClosed V v0 -> RenClosed (LPaths V v0).
  Proof.
    intros HR ρ u w (Hn1 & Hn2 & Hth) Hf Hu.
    apply (HR (fun k h => In (k, (fst k, h)) ρ) u w).
    - intros k h1 h2 H1 H2.
      pose proof (nodup_key_eq fst ρ _ _ Hn1 H1 H2 eq_refl) as Heq.
      exact (f_equal (fun x => snd (snd x)) Heq).
    - intros k1 k2 h H1 H2 Hfst.
      assert (Hs : snd (k1, (fst k1, h)) = snd (k2, (fst k2, h))) by (cbn; rewrite Hfst; reflexivity).
      pose proof (nodup_key_eq snd ρ _ _ Hn2 H1 H2 Hs) as Heq.
      exact (f_equal fst Heq).
    - exact Hu.
    - clear Hu. induction Hf as [| e e' u w (Hin & He) Hf IH]; [constructor |].
      constructor; [| exact IH].
      exists (event_handle (te_ev F e')). split; [| exact He].
      pose proof (Hth _ _ Hin) as Hfst.
      assert (Hk : te_key e' = (fst (te_key e), event_handle (te_ev F e'))).
      { unfold te_key in Hfst |- *. cbn in Hfst |- *. rewrite Hfst. reflexivity. }
      rewrite <- Hk. exact Hin.
  Qed.

  Theorem renclosed_renameclosed {F : RelaxedSig.t} (V : LTS F) (v0 : State V) :
    RenClosed (LPaths V v0) -> AP.RenameClosed V v0.
  Proof.
    intros HT Rk u u' Hfun Hinj Hu Hf.
    set (G := fun (p : CallKey F * CallKey F) => exists k h, Rk k h /\ p = (k, (fst k, h))).
    assert (HL : exists L, (forall p, In p L -> G p) /\
                           Forall2 (fun e e' => In (te_key e, te_key e') L /\
                                                e' = RelaxedHoareAbsorb.rehandle (event_handle (te_ev F e')) e) u u').
    { clear Hu. induction Hf as [| e e' u u' (h & Hk & ->) _ (L & HG & HL)].
      - exists []. split; [intros p [] | constructor].
      - exists ((te_key e, te_key (RelaxedHoareAbsorb.rehandle h e)) :: L). split.
        + intros p [<- | Hp]; [| exact (HG p Hp)].
          exists (te_key e), h. split; [exact Hk |]. rewrite rehandle_key. reflexivity.
        + constructor.
          * split; [left; reflexivity |]. rewrite rehandle_handle. reflexivity.
          * eapply Forall2_impl; [| exact HL]. intros a b [Hin Hb]. split; [right; exact Hin | exact Hb]. }
    destruct HL as (L & HG & HL).
    destruct (nodup_cover L) as (ρ & Hnd & Hcov).
    assert (HGρ : forall p, In p ρ -> G p) by (intros p Hp; exact (HG p (proj1 (Hcov p) Hp))).
    apply (HT ρ u u'); [| | exact Hu].
    - split; [| split].
      + apply nodup_map_on; [exact Hnd |]. intros p q Hp Hq Hpq.
        destruct (HGρ p Hp) as (k1 & h1 & Hk1 & ->). destruct (HGρ q Hq) as (k2 & h2 & Hk2 & ->).
        cbn in Hpq. subst k2. rewrite (Hfun k1 h1 h2 Hk1 Hk2). reflexivity.
      + apply nodup_map_on; [exact Hnd |]. intros p q Hp Hq Hpq.
        destruct (HGρ p Hp) as (k1 & h1 & Hk1 & ->). destruct (HGρ q Hq) as (k2 & h2 & Hk2 & ->).
        cbn in Hpq. injection Hpq as Ht Hh. subst h2.
        rewrite (Hinj k1 k2 h1 Hk1 Hk2 Ht). reflexivity.
      + intros k k' Hin. destruct (HGρ _ Hin) as (k1 & h1 & _ & Heq). injection Heq as -> ->. reflexivity.
    - eapply Forall2_impl; [| exact HL]. intros e e' [Hin He]. split; [exact (proj2 (Hcov _) Hin) | exact He].
  Qed.

  Theorem renameclosed_iff_renclosed {F : RelaxedSig.t} (V : LTS F) (v0 : State V) :
    AP.RenameClosed V v0 <-> RenClosed (LPaths V v0).
  Proof. split; [exact (renameclosed_renclosed V v0) | exact (renclosed_renameclosed V v0)]. Qed.

  (** [CCClosed] is the conjunction of [RenClosed] and the deletion
      clause [RelaxedHoareAbsorbProof.DelClosed]. *)
  Theorem ccclosed_iff_renclosed_delclosed {F : RelaxedSig.t} (V : LTS F) (v0 : State V) :
    RelaxedHoareAbsorb.CCClosed V v0 <-> RenClosed (LPaths V v0) /\ AP.DelClosed V v0.
  Proof.
    split.
    - intros H. destruct (proj1 (AP.ccclosed_iff V v0) H) as [Hr Hd].
      split; [exact (renameclosed_renclosed V v0 Hr) | exact Hd].
    - intros [Hr Hd]. apply (proj2 (AP.ccclosed_iff V v0)).
      split; [exact (renclosed_renameclosed V v0 Hr) | exact Hd].
  Qed.

  (** For a renaming-closed path language, [CCClosed] is the deletion
      clause [DelClosed]. *)
  Corollary renclosed_ccclosed_iff_delclosed {F : RelaxedSig.t} (V : LTS F) (v0 : State V) :
    RenClosed (LPaths V v0) -> (RelaxedHoareAbsorb.CCClosed V v0 <-> AP.DelClosed V v0).
  Proof.
    intros Hr. split.
    - intros H. exact (proj2 (proj1 (ccclosed_iff_renclosed_delclosed V v0) H)).
    - intros Hd. exact (proj2 (ccclosed_iff_renclosed_delclosed V v0) (conj Hr Hd)).
  Qed.

  (** Closure under every rehandling ([RelaxedHoareAbsorbProof.RenAllClosed])
      implies [RenClosed]. *)
  Corollary renallclosed_renclosed {F : RelaxedSig.t} (V : LTS F) (v0 : State V) :
    AP.RenAllClosed V v0 -> RenClosed (LPaths V v0).
  Proof. intros H. exact (renameclosed_renclosed V v0 (AP.renall_rename V v0 H)). Qed.

  (** ** Part 4: translated RGSimLin specifications *)

  Lemma rlts_handleblind {E : Sig.t} (V : @LTSSpec.LTS E) : HandleBlind (RelaxedEmbedRG.rlts V).
  Proof. split; intros; assumption. Qed.

  Theorem rlts_ccsim {E : Sig.t} (V : @LTSSpec.LTS E) (v0 : LTSSpec.State V) :
    CCSim (RelaxedEmbedRG.rlts V) v0.
  Proof. exact (handleblind_ccsim (RelaxedEmbedRG.rlts V) v0 (rlts_handleblind V)). Qed.

  Theorem rlts_iff_complin {E0 : RelaxedSig.t} {E : Sig.t} (VE : LTS E0) (V : @LTSSpec.LTS E)
      (M : RelaxedModuleImpl E0 (RelaxedEmbedRG.rsig E)) (σ0 : State VE) (v0 : LTSSpec.State V) :
    (exists S, GSimSetRel VE (RelaxedEmbedRG.rlts V) M S /\
       S (initial_tagged_module VE σ0) (fun p => p = @PossOk _ (RelaxedEmbedRG.rlts V) v0 [])) <->
    RCompLin M VE σ0 (RelaxedEmbedRG.rlts V) v0.
  Proof. exact (handleblind_iff_complin VE (RelaxedEmbedRG.rlts V) M σ0 v0 (rlts_handleblind V)). Qed.

  (** ** Part 5: the boundary *)

  (** *** A specification whose steps read the handle

      [V0] is an LTS over the SC signature [RelaxedSig.sc] (no
      semi-independence, every operation [Fence]) with one operation.  It
      accepts an event iff its handle is [0].  The copy-cat [idF] issues
      its underlay call under a handle that the module semantics chooses
      ([trace_fresh]), independently of the handle of the overlay call;
      the possibility LTS runs [V0] under the overlay handle.  The
      overlay trace [Inv (t1, 1); Res (t1, 1)] is a copy-cat trace
      (underlay handle [0]) and not a realizer trace. *)
  Module HandleCounterexample.
    Import LinCCALBase RelaxedSig RelaxedLTSSpec RelaxedLang RelaxedSemantics.
    Import RelaxedPossibility RelaxedModuleSemantics RelaxedGSim RelaxedHoareCompLin RelaxedGSimSet.

    Definition UEff : Sig.t := {| Sig.op := unit; Sig.ar := fun _ => unit |}.

    (** The SC signature: no relaxation at all. *)
    Definition F : RelaxedSig.t := RelaxedSig.sc UEff nat.

    Lemma F_wf : RelaxedSig.well_formed F.
    Proof. apply RelaxedSig.sc_well_formed. Qed.

    Definition h0_step (ev : ThreadEvent F) (v v' : unit) : Prop := event_handle (te_ev F ev) = 0.

    Definition V0 : LTS F := {| State := unit; Step := h0_step; Error := fun _ _ => False |}.

    Definition t1 : tid := 1%positive.
    Definition u : Sig.op (RelaxedSig.effect F) := tt.

    Definition s : list (ThreadEvent F) :=
      [Build_ThreadEvent t1 (@InvEv F 1 u); Build_ThreadEvent t1 (@ResEv F 1 u tt)].

    Definition trc : list (TaggedEvent F) := [@cc_inv_ev F t1 0 u; @cc_res_ev F t1 0 u tt].
    Definition k1 : CallKey F := (t1, 1).
    Definition cI : TaggedScheduledEvent F F := Build_TaggedScheduledEvent k1 (@cc_inv_ev F t1 0 u).
    Definition cR : TaggedScheduledEvent F F := Build_TaggedScheduledEvent k1 (@cc_res_ev F t1 0 u tt).

    (** [s] is a copy-cat trace: the copy-cat serves the overlay call
        [(t1, 1)] with the underlay handle [0]. *)
    Theorem s_rtrace : RTraces V0 tt s.
    Proof.
      eexists. eexists. split.
      - eapply tagged_module_execution_cons.
        { apply (@tagged_invoke F F V0 idF t1 1 u tt [] [] [] trc tt).
          - intros [].
          - apply idF_produces.
          - split; [cbn; constructor; [intros [] | constructor] | intros k [<- | []] []]. }
        eapply tagged_module_execution_cons.
        { eapply (tagged_underlay V0 idF cI tt tt).
          - cbn. apply tagged_select_here.
          - reflexivity. }
        eapply tagged_module_execution_cons.
        { eapply (tagged_underlay V0 idF cR tt tt).
          - cbn. apply tagged_select_here.
          - reflexivity. }
        eapply tagged_module_execution_cons.
        { apply (@tagged_return F F V0 idF t1 1 u tt).
          - apply finish_here.
          - cbn. intros []. }
        apply tagged_module_execution_refl.
      - reflexivity.
    Qed.

    Definition e1 : LinEntry F := @make_lin_entry F k1 (ls_inv u).

    (** With the call [(t1, 1)] pending, the possibility LTS over [V0] has
        no linearization step: its one candidate is the [V0] step of the
        event [Inv(t1, 1)], whose handle is not [0]. *)
    Lemma stuck_step p : ~ poss_step V0 (@PossOk F V0 tt [e1]) p.
    Proof.
      intros (owner & H). inversion H as
        [t h op st st' pool pool' Hlin Hlts
        | t h op ret st st' pool pool' Hlin Hlts
        | t h op st pool Hlin Herr
        | t h op ret st pool Hlin Herr]; subst.
      - inversion Hlin as [older Hready Heq | entry pl pl' Hneq Hupd]; subst.
        + hnf in Hlts. cbn in Hlts. discriminate Hlts.
        + inversion Hupd.
      - inversion Hlin as [tail Heq | entry pl pl' Hneq Hupd]; subst. inversion Hupd.
      - exact Herr.
      - exact Herr.
    Qed.

    Lemma stuck_steps p : poss_steps V0 (@PossOk F V0 tt [e1]) p -> p = @PossOk F V0 tt [e1].
    Proof.
      intros H. apply clos_rt_rt1n in H. destruct H as [| y z Hy _]; [reflexivity |].
      exfalso. exact (stuck_step y Hy).
    Qed.

    (** [s] is not a realizer trace. *)
    Theorem s_not_ptrace : ~ PTraces V0 tt s.
    Proof.
      intros (p & Hw & _). unfold s in Hw.
      apply (pweaks_cons_inv V0) in Hw as (p1 & Hw1 & Hw).
      apply (pweaks_cons_inv V0) in Hw as (p2 & Hw2 & _).
      destruct Hw1 as (a & b & Ha & Hb & Hc).
      apply (poss_steps_empty V0) in Ha. subst a.
      hnf in Hb. cbn in Hb.
      inversion Hb as [st pool pool' Hins]; subst.
      inversion Hins; subst.
      change (@make_lin_entry F (t1, 1) (ls_inv u) :: []) with [e1] in Hc.
      apply stuck_steps in Hc. subst p1.
      destruct Hw2 as (a & b & Ha & Hb' & _).
      apply stuck_steps in Ha. subst a.
      hnf in Hb'. cbn in Hb'.
      inversion Hb' as [st pool pool' Hrem]; subst.
      inversion Hrem as [tail Heq | entry pl pl' Hneq Hrm]; subst.
      inversion Hrm.
    Qed.

    (** Hence [V0] is not copy-cat simulable. *)
    Theorem not_ccsim : ~ CCSim V0 tt.
    Proof. intros H. exact (s_not_ptrace (ccsim_rtraces V0 tt H s s_rtrace)). Qed.

    (** The realizer criterion [RLinP] and the copy-cat criterion [RCompLin]
        differ on [V0]: the copy-cat itself, as a module over [V0], is in
        [RCompLin] (reflexivity) and not in [RLinP]. *)
    Theorem complin_not_rlinp : RCompLin idF V0 tt V0 tt /\ ~ RLinP V0 V0 idF tt tt.
    Proof.
      split.
      - intros s' Hs'. exact Hs'.
      - intros H. exact (s_not_ptrace (H s s_rtrace)).
    Qed.

    (** So the copy-cat over [V0] is in [RCompLin] and has no set
        simulation. *)
    Theorem copycat_iff_complin_fails :
      ~ ((exists S, GSimSetRel V0 V0 idF S /\ S (initial_tagged_module V0 tt) (fun p => p = @PossOk F V0 tt [])) <->
         RCompLin idF V0 tt V0 tt).
    Proof.
      intros [_ H]. destruct complin_not_rlinp as [HC HN]. apply HN.
      exact (proj1 (gsimset_iff_rlinp V0 V0 idF tt tt) (H HC)).
    Qed.
  End HandleCounterexample.

  (** *** Reuse of a returned call key

      [poss_invoke] asks that the key be fresh in the pool of live calls
      ([lin_fresh]); a returned call leaves the pool, so a realizer run may
      invoke the same key again.  The module semantics keeps a returned
      call as [DeadCall] ([call_fresh]), so no module trace reuses a key.
      Over the free LTS (every step allowed, handle-blind), the trace
      [Inv (t1, 0); Res (t1, 0); Inv (t1, 0)] is a realizer trace and not a
      copy-cat trace. *)
  Module KeyReuse.
    Import LinCCALBase RelaxedSig RelaxedLTSSpec RelaxedLang RelaxedSemantics.
    Import RelaxedModuleSemantics RelaxedPossibility RelaxedGSim RelaxedHoareCompLin RelaxedGSimSet.
    Import RelaxedHoareLayer.

    Definition UEff : Sig.t := {| Sig.op := unit; Sig.ar := fun _ => unit |}.
    Definition F : RelaxedSig.t := RelaxedSig.sc UEff nat.
    Definition V : LTS F := FreeLTS F.

    Definition t1 : tid := 1%positive.
    Definition u : Sig.op (RelaxedSig.effect F) := tt.
    Definition eI : ThreadEvent F := Build_ThreadEvent t1 (@InvEv F 0 u).
    Definition eR : ThreadEvent F := Build_ThreadEvent t1 (@ResEv F 0 u tt).
    Definition s : list (ThreadEvent F) := [eI; eR; eI].

    Theorem s_ptrace : PTraces V tt s.
    Proof.
      apply (ptraces_statefree V tt s).
      exists [eI; eR], [@make_lin_entry F (t1, 0) (ls_inv u)]. split.
      - unfold s, eI, eR.
        eapply q_oinv. { apply lin_insert_fresh. intros []. }
        eapply q_ainv. { apply lin_invoke_update_here. constructor. }
        eapply q_aret. { apply lin_update_here. }
        eapply q_oret. { apply lin_remove_here. }
        eapply q_oinv. { apply lin_insert_fresh. intros []. }
        apply q_nil.
      - exists tt. apply free_path.
    Qed.

    Lemma v_handleblind : HandleBlind V.
    Proof. split; intros; exact I. Qed.

    (** Every copy-cat trace over [V] is a concurrent play: a key is
        invoked at most once. *)
    Lemma rtraces_wf s' : RTraces V tt s' -> PrefixView.wf s'.
    Proof.
      intros (evs & c & Hex & <-).
      destruct (handleblind_ccsim V tt v_handleblind) as (S & HS & H0).
      destruct (gsimset_run V V idF tt (singleton_rel V V S) tt (fun q : Poss V => q = @PossOk F V tt []) evs c
                  (gsim_gsimset V V idF S HS)
                  (ex_intro _ (@PossOk F V tt []) (conj H0 (fun q => iff_refl _)))
                  (fun p Hp => Hp) Hex) as (run & v & pool & HI & Hc).
      rewrite <- Hc. exact (ri_lwf _ _ _ _ _ _ HI).
    Qed.

    Theorem s_not_rtrace : ~ RTraces V tt s.
    Proof.
      intros H. destruct (rtraces_wf s H) as (Hinv & _).
      assert (H02 : 0 = 2).
      { apply (Hinv 0 2 (t1, 0) u u); exists eI; split; reflexivity. }
      discriminate H02.
    Qed.


  End KeyReuse.

  (** *** [RsubP] and [RenClosed] do not give [CCSim]

      [V] is an LTS over [RelaxedSig.sc] with two operations: [opA]
      (result [unit]) and [opB] (result [bool]).  Its state is
      [option (option bool)]:
      - [None]: no [opA] response yet;
      - [Some None]: the next [opB] response fixes a boolean;
      - [Some (Some b)]: committed to [b], every [opB] response returns [b].
      The [opA] response from [None] goes to [Some None] when its handle
      is [0], and commits to an arbitrary [b] otherwise.  Invocations
      never change the state.
      - [sep_rsubp]: every copy-cat trace is a realizer trace.  The path
        language of [V] is the path language of the handle-blind [W],
        whose [opA] response always goes to [Some None].
      - [sep_renclosed]: the path language of [V] is renaming-closed.
      - [sep_not_ccsim]: no single-possibility simulation of the copy-cat
        exists.  The copy-cat calls [opA] with underlay handle [0] and
        overlay handle [1]; the possibility commits to a boolean [b] at
        the overlay return of [opA]; the copy-cat then returns [negb b]
        from [opB].
      - [sep_not_keyren]: so [V] is not [KeyRen].
      - [sep_w_ccsim]: [W] has the path language of [V] from [None], is
        handle-blind, and is copy-cat simulable from [None]. *)
  Module Separation.
    Import LinCCALBase RelaxedSig RelaxedLTSSpec RelaxedLang RelaxedSemantics.
    Import RelaxedPossibility RelaxedModuleSemantics RelaxedGSim RelaxedHoareCompLin RelaxedGSimSet.
    Import RelaxedHoareLayer.

    Inductive opT : Type := opA | opB.
    Definition opR (o : opT) : Type := match o with opA => unit | opB => bool end.
    Definition UEff : Sig.t := {| Sig.op := opT; Sig.ar := opR |}.
    Definition F : RelaxedSig.t := RelaxedSig.sc UEff nat.

    Definition St : Type := option (option bool).

    Definition resB (r : bool) (v v' : St) : Prop :=
      match v with
      | None => False
      | Some None => v' = Some (Some r)
      | Some (Some b) => r = b /\ v' = v
      end.

    Definition res_step (h : nat) (o : opT) : opR o -> St -> St -> Prop :=
      match o with
      | opA => fun _ v v' => v = None /\ (h = 0 -> v' = Some None) /\ (h <> 0 -> exists b, v' = Some (Some b))
      | opB => fun r v v' => resB r v v'
      end.

    Definition vstep (ev : ThreadEvent F) (v v' : St) : Prop :=
      match te_ev F ev with
      | InvEv _ _ => v' = v
      | ResEv h o r => res_step h o r v v'
      end.

    Definition V : LTS F := {| State := St; Step := vstep; Error := fun _ _ => False |}.

    (** The handle-blind companion. *)
    Definition wres (o : opT) : opR o -> St -> St -> Prop :=
      match o with
      | opA => fun _ v v' => v = None /\ v' = Some None
      | opB => fun r v v' => resB r v v'
      end.

    Definition wstep (ev : ThreadEvent F) (v v' : St) : Prop :=
      match te_ev F ev with
      | InvEv _ _ => v' = v
      | ResEv _ o r => wres o r v v'
      end.

    Definition W : LTS F := {| State := St; Step := wstep; Error := fun _ _ => False |}.

    Lemma w_handleblind : HandleBlind W.
    Proof. split; intros; assumption. Qed.

    (** **** The path languages of [V] and [W] agree *)

    Definition R (v w : St) : Prop := v = w \/ (exists b, v = Some (Some b) /\ w = Some None).

    Lemma vw_path v u v' : vf_path V v u v' -> forall w, R v w -> exists w', vf_path W w u w'.
    Proof.
      induction 1 as [v | v e v1 u v'' Hst Hp IH]; intros w HR.
      - exists w. constructor.
      - destruct e as [t [h o | h o r]]; cbn in Hst.
        + subst v1. destruct (IH w HR) as (w' & Hw). exists w'. econstructor; [| exact Hw]. reflexivity.
        + destruct o; cbn in Hst.
          * destruct Hst as (-> & H0 & H1).
            assert (Hw : w = None) by (destruct HR as [<- | (b & Hb & _)]; [reflexivity | discriminate Hb]).
            subst w.
            destruct (IH (Some None)) as (w' & Hw').
            { destruct h as [| h].
              - left. exact (H0 eq_refl).
              - destruct (H1 ltac:(discriminate)) as (b & ->). right. exists b. split; reflexivity. }
            exists w'. econstructor; [| exact Hw']. cbn. split; reflexivity.
          * destruct v as [[b |] |]; cbn in Hst; [| | contradiction].
            -- destruct Hst as (-> & ->).
               destruct HR as [<- | (b' & Hb & ->)].
               ++ destruct (IH (Some (Some b))) as (w' & Hw'); [left; reflexivity |].
                  exists w'. econstructor; [| exact Hw']. cbn. split; reflexivity.
               ++ injection Hb as <-.
                  destruct (IH (Some (Some b))) as (w' & Hw'); [left; reflexivity |].
                  exists w'. econstructor; [| exact Hw']. cbn. reflexivity.
            -- subst v1.
               assert (Hw : w = Some None) by (destruct HR as [<- | (b & Hb & _)]; [reflexivity | discriminate Hb]).
               subst w.
               destruct (IH (Some (Some r))) as (w' & Hw'); [left; reflexivity |].
               exists w'. econstructor; [| exact Hw']. cbn. reflexivity.
    Qed.

    Lemma wv_committed v u w' : vf_path W v u w' -> forall b, v = Some (Some b) -> vf_path V v u w'.
    Proof.
      induction 1 as [v | v e v1 u v'' Hst Hp IH]; intros b Hv.
      - constructor.
      - subst v. destruct e as [t [h o | h o r]]; cbn in Hst.
        + subst v1. econstructor; [reflexivity | exact (IH b eq_refl)].
        + destruct o; cbn in Hst.
          * destruct Hst as (Habs & _). discriminate Habs.
          * destruct Hst as (-> & ->). econstructor; [cbn; split; reflexivity | exact (IH b eq_refl)].
    Qed.

    Lemma wv_lazy v u w' : vf_path W v u w' -> v = Some None -> exists b v', vf_path V (Some (Some b)) u v'.
    Proof.
      induction 1 as [v | v e v1 u v'' Hst Hp IH]; intros Hv.
      - exists true, (Some (Some true)). constructor.
      - subst v. destruct e as [t [h o | h o r]]; cbn in Hst.
        + subst v1. destruct (IH eq_refl) as (b & v' & Hv').
          exists b, v'. econstructor; [reflexivity | exact Hv'].
        + destruct o; cbn in Hst.
          * destruct Hst as (Habs & _). discriminate Habs.
          * subst v1. exists r, v''. econstructor; [cbn; split; reflexivity |].
            exact (wv_committed _ _ _ Hp r eq_refl).
    Qed.

    Lemma wv_path v u w' : vf_path W v u w' -> exists v', vf_path V v u v'.
    Proof.
      induction 1 as [v | v e v1 u v'' Hst Hp IH].
      - exists v. constructor.
      - destruct e as [t [h o | h o r]]; cbn in Hst.
        + subst v1. destruct IH as (v' & Hv'). exists v'. econstructor; [reflexivity | exact Hv'].
        + destruct o; cbn in Hst.
          * destruct Hst as (-> & ->). destruct h as [| h].
            -- destruct IH as (v' & Hv'). exists v'. econstructor; [| exact Hv'].
               cbn. split; [reflexivity | split; [intros _; reflexivity | intros Hn; exfalso; apply Hn; reflexivity]].
            -- destruct (wv_lazy _ _ _ Hp eq_refl) as (b & v' & Hv'). exists v'. econstructor; [| exact Hv'].
               cbn. split; [reflexivity | split; [intros Hn; discriminate Hn | intros _; exists b; reflexivity]].
          * destruct IH as (v' & Hv'). exists v'. econstructor; [exact Hst | exact Hv'].
    Qed.

    Lemma lpaths_vw u : LPaths V None u -> LPaths W None u.
    Proof. intros (v' & Hp). exact (vw_path _ _ _ Hp None (or_introl eq_refl)). Qed.

    Lemma lpaths_wv u : LPaths W None u -> LPaths V None u.
    Proof. intros (w' & Hp). exact (wv_path _ _ _ Hp). Qed.

    (** **** Every copy-cat trace is a realizer trace *)

    Theorem sep_rsubp : RsubP V None.
    Proof.
      intros s Hs.
      apply (ptraces_mono W V None None lpaths_wv).
      apply (ccsim_rtraces W None (handleblind_ccsim W None w_handleblind)).
      exact (rtraces_mono V W None None lpaths_vw s Hs).
    Qed.

    (** **** The path language of [V] is renaming-closed *)

    Lemma w_renclosed_path ρ u w : Forall2 (renev ρ) u w -> forall v v', vf_path W v u v' -> vf_path W v w v'.
    Proof.
      induction 1 as [| e e' u w (_ & He) Hf IH]; intros v v' Hp; [exact Hp |].
      inversion Hp as [| ? ? v1 ? ? Hst Hp']; subst.
      econstructor; [| exact (IH _ _ Hp')].
      rewrite He. destruct e as [t [h o | h o r]]; exact Hst.
    Qed.

    Theorem sep_renclosed : RenClosed (LPaths V None).
    Proof.
      intros ρ u w _ Hf Hu. apply lpaths_wv.
      destruct (lpaths_vw u Hu) as (w' & Hp). exists w'. exact (w_renclosed_path ρ u w Hf _ _ Hp).
    Qed.

    (** **** No single-possibility simulation of the copy-cat *)

    Definition t1 : tid := 1%positive.
    Definition k1 : CallKey F := (t1, 1).
    Definition k2 : CallKey F := (t1, 2).

    Definition not_linr (e : LinEntry F) : Prop :=
      match lin_state F e with ls_linr _ _ => False | _ => True end.

    Definition K1 (p : Poss V) : Prop :=
      exists v pool, p = @PossOk F V v pool /\ v <> Some None /\
        (forall k, In k (lin_domain pool) -> k = k1) /\ lin_pool_well_formed pool /\
        (v = None -> Forall not_linr pool).

    Lemma not_linr_invoke t h o pool pool' :
      lin_invoke_update t h o pool pool' -> Forall not_linr pool -> Forall not_linr pool'.
    Proof.
      induction 1 as [older Hr | entry pl pl' Hne Hu IH]; intros HF.
      - apply Forall_cons_iff in HF as [_ HF]. constructor; [exact Logic.I | exact HF].
      - apply Forall_cons_iff in HF as [H1 HF]. constructor; [exact H1 | exact (IH HF)].
    Qed.

    Lemma lookup_domain key st (pool : LinPool F) : lin_lookup key st pool -> In key (lin_domain pool).
    Proof.
      intros H. unfold lin_domain. rewrite <- (lin_key_make_lin_entry key st). apply in_map. exact H.
    Qed.

    Lemma k1_step p p' : K1 p -> poss_step V p p' -> K1 p'.
    Proof.
      intros (v & pool & -> & Hv & Hk & Hwf & Hn) (owner & Hst).
      inversion Hst as [t h o st st' pl pl' Hlin Hlts | t h o ret st st' pl pl' Hlin Hlts
                       | t h o st pl Hlin Herr | t h o ret st pl Hlin Herr]; subst.
      - cbn in Hlts. subst st'. exists v, pl'. split; [reflexivity |]. split; [exact Hv |]. split.
        + intros k Hin. apply Hk. rewrite (lin_invoke_update_keys _ _ _ _ _ Hlin). exact Hin.
        + split; [exact (lin_invoke_update_well_formed _ _ _ _ _ Hlin Hwf) |].
          intros Hnone. exact (not_linr_invoke _ _ _ _ _ Hlin (Hn Hnone)).
      - assert (Hth : (t, h) = k1) by exact (Hk _ (lookup_domain _ _ _ (lin_update_source _ _ _ _ _ Hlin))).
        injection Hth as -> ->.
        assert (Hv' : st' <> Some None /\ st' <> None).
        { destruct o; cbn in Hlts.
          - destruct Hlts as (_ & _ & H1). destruct (H1 ltac:(discriminate)) as (b & ->). split; discriminate.
          - destruct v as [[b |] |]; cbn in Hlts; [| exfalso; exact (Hv eq_refl) | contradiction].
            destruct Hlts as (_ & ->). split; discriminate. }
        exists st', pl'. split; [reflexivity |]. split; [exact (proj1 Hv') |]. split.
        + intros k Hin. apply Hk. rewrite (lin_update_keys _ _ _ _ _ Hlin). exact Hin.
        + split; [exact (lin_update_well_formed _ _ _ _ _ Hlin Hwf) |].
          intros Hnone. exfalso. exact (proj2 Hv' Hnone).
      - contradiction.
      - contradiction.
    Qed.

    Lemma k1_steps p p' : K1 p -> poss_steps V p p' -> K1 p'.
    Proof.
      intros Hp H. induction H as [p p' Hs | p | p q r Hpq IHpq Hqr IHqr]; [exact (k1_step _ _ Hp Hs) | exact Hp |].
      exact (IHqr (IHpq Hp)).
    Qed.

    Lemma k1_init p : poss_invoke V t1 1 opA (@PossOk F V None []) p -> K1 p.
    Proof.
      intros H. inversion H as [st pl pl' Hins]; subst. inversion Hins; subst.
      eexists None, _. split; [reflexivity |]. split; [discriminate |]. split.
      - intros k [<- | []]. reflexivity.
      - split; [constructor; [intros [] | constructor] |].
        intros _. constructor; [exact Logic.I | constructor].
    Qed.

    Lemma k1_return p p' (r : unit) : K1 p -> poss_return V t1 1 opA r p p' -> exists b, p' = @PossOk F V (Some (Some b)) [].
    Proof.
      intros (v & pool & -> & Hv & Hk & Hwf & Hn) Hret.
      inversion Hret as [st pl pl' Hrem]; subst.
      pose proof (lin_remove_source _ _ _ _ Hrem) as Hsrc.
      destruct v as [[b |] |]; [| exfalso; exact (Hv eq_refl) |].
      - exists b. destruct pl' as [| e pl'']; [reflexivity | exfalso].
        assert (He : In (lin_key e) (lin_domain (e :: pl''))) by (left; reflexivity).
        pose proof (Hk _ (lin_remove_domain_subset _ _ _ _ Hrem _ He)) as Hke.
        apply (lin_remove_absent _ _ _ _ Hrem Hwf). rewrite Hke in He. exact He.
      - exfalso. pose proof (Hn eq_refl) as HF. rewrite Forall_forall in HF. exact (HF _ Hsrc).
    Qed.

    Definition okB (b : bool) (e : LinEntry F) : Prop :=
      match lin_state F e with
      | ls_linr o r => match o return opR o -> Prop with opA => fun _ => True | opB => fun r => r = b end r
      | _ => True
      end.

    Definition K2 (b : bool) (p : Poss V) : Prop :=
      exists pool, p = @PossOk F V (Some (Some b)) pool /\ Forall (okB b) pool.

    Lemma forall_invoke (P : LinEntry F -> Prop) t h o pool pool' :
      lin_invoke_update t h o pool pool' -> Forall P pool -> P (make_lin_entry (t, h) (ls_lini o)) -> Forall P pool'.
    Proof.
      induction 1 as [older Hr | entry pl pl' Hne Hu IH]; intros HF HP.
      - apply Forall_cons_iff in HF as [_ HF]. constructor; [exact HP | exact HF].
      - apply Forall_cons_iff in HF as [H1 HF]. constructor; [exact H1 | exact (IH HF HP)].
    Qed.

    Lemma forall_update (P : LinEntry F -> Prop) key before after pool pool' :
      lin_update key before after pool pool' -> Forall P pool -> P (make_lin_entry key after) -> Forall P pool'.
    Proof.
      induction 1 as [tail | entry pl pl' Hne Hu IH]; intros HF HP.
      - apply Forall_cons_iff in HF as [_ HF]. constructor; [exact HP | exact HF].
      - apply Forall_cons_iff in HF as [H1 HF]. constructor; [exact H1 | exact (IH HF HP)].
    Qed.

    Lemma k2_step b p p' : K2 b p -> poss_step V p p' -> K2 b p'.
    Proof.
      intros (pool & -> & HF) (owner & Hst).
      inversion Hst as [t h o st st' pl pl' Hlin Hlts | t h o ret st st' pl pl' Hlin Hlts
                       | t h o st pl Hlin Herr | t h o ret st pl Hlin Herr]; subst.
      - cbn in Hlts. subst st'. exists pl'. split; [reflexivity |].
        exact (forall_invoke _ _ _ _ _ _ Hlin HF Logic.I).
      - destruct o; cbn in Hlts.
        + destruct Hlts as (Habs & _). discriminate Habs.
        + destruct Hlts as (Hr & ->). exists pl'. split; [reflexivity |].
          exact (forall_update _ _ _ _ _ _ Hlin HF Hr).
      - contradiction.
      - contradiction.
    Qed.

    Lemma k2_steps b p p' : K2 b p -> poss_steps V p p' -> K2 b p'.
    Proof.
      intros Hp H. induction H as [p p' Hs | p | p q r Hpq IHpq Hqr IHqr]; [exact (k2_step _ _ _ Hp Hs) | exact Hp |].
      exact (IHqr (IHpq Hp)).
    Qed.

    Lemma k2_invoke b t h o p p' : K2 b p -> poss_invoke V t h o p p' -> K2 b p'.
    Proof.
      intros (pool & -> & HF) H. inversion H as [st pl pl' Hins]; subst. inversion Hins; subst.
      exists (make_lin_entry (t, h) (ls_inv o) :: pool). split; [reflexivity |]. constructor; [exact Logic.I | exact HF].
    Qed.

    Lemma k2_return b t h (r : bool) p p' : K2 b p -> poss_return V t h opB r p p' -> r = b.
    Proof.
      intros (pool & -> & HF) H. inversion H as [st pl pl' Hrem]; subst.
      pose proof (lin_remove_source _ _ _ _ Hrem) as Hsrc. rewrite Forall_forall in HF. exact (HF _ Hsrc).
    Qed.

    (** **** The copy-cat execution *)

    Definition Cfg : Type := @TaggedModuleConfig F F V.

    Definition iA : TaggedScheduledEvent F F := Build_TaggedScheduledEvent k1 (@cc_inv_ev F t1 0 opA).
    Definition rA : TaggedScheduledEvent F F := Build_TaggedScheduledEvent k1 (@cc_res_ev F t1 0 opA tt).
    Definition iB : TaggedScheduledEvent F F := Build_TaggedScheduledEvent k2 (@cc_inv_ev F t1 1 opB).
    Definition rB (r : bool) : TaggedScheduledEvent F F := Build_TaggedScheduledEvent k2 (@cc_res_ev F t1 1 opB r).

    Definition callsA : CallPool F := [@Build_CallEntry F t1 1 (@ActiveCall F opA tt)].
    Definition callsD : CallPool F := [@Build_CallEntry F t1 1 (@DeadCall F)].
    Definition callsB (r : bool) : CallPool F := [@Build_CallEntry F t1 2 (@ActiveCall F opB r); @Build_CallEntry F t1 1 (@DeadCall F)].
    Definition usedA : list (CallKey F) := [(t1, 0)].
    Definition usedB : list (CallKey F) := [(t1, 0); (t1, 1)].

    Definition c0 : Cfg := @Build_TaggedModuleConfig F F V None [] [] [].
    Definition c1 : Cfg := @Build_TaggedModuleConfig F F V None callsA [iA; rA] usedA.
    Definition c2 : Cfg := @Build_TaggedModuleConfig F F V None callsA [rA] usedA.
    Definition c3 : Cfg := @Build_TaggedModuleConfig F F V (Some None) callsA [] usedA.
    Definition c4 : Cfg := @Build_TaggedModuleConfig F F V (Some None) callsD [] usedA.
    Definition c5 r : Cfg := @Build_TaggedModuleConfig F F V (Some None) (callsB r) [iB; rB r] usedB.
    Definition c6 r : Cfg := @Build_TaggedModuleConfig F F V (Some None) (callsB r) [rB r] usedB.
    Definition c7 r : Cfg := @Build_TaggedModuleConfig F F V (Some (Some r)) (callsB r) [] usedB.
    Definition c8 r : Cfg :=
      @Build_TaggedModuleConfig F F V (Some (Some r)) [@Build_CallEntry F t1 2 (@DeadCall F); @Build_CallEntry F t1 1 (@DeadCall F)] [] usedB.

    Lemma st1 : module_step_tagged V idF (OverlayEvent (Build_ThreadEvent t1 (@InvEv F 1 opA))) c0 c1.
    Proof.
      apply (@tagged_invoke F F V idF t1 1 opA None [] [] [] [@cc_inv_ev F t1 0 opA; @cc_res_ev F t1 0 opA tt] tt).
      - intros [].
      - apply idF_produces.
      - split; [cbn; constructor; [intros [] | constructor] | intros k [<- | []] []].
    Qed.

    Lemma st2 : module_step_tagged V idF (UnderlayEvent (untag (ts_event iA))) c1 c2.
    Proof. apply (tagged_underlay V idF iA None None callsA [iA; rA] [rA] usedA); [apply tagged_select_here | reflexivity]. Qed.

    Lemma st3 : module_step_tagged V idF (UnderlayEvent (untag (ts_event rA))) c2 c3.
    Proof.
      apply (tagged_underlay V idF rA None (Some None) callsA [rA] [] usedA); [apply tagged_select_here |].
      cbn. split; [reflexivity | split; [intros _; reflexivity | intros Hn; exfalso; apply Hn; reflexivity]].
    Qed.

    Lemma st4 : module_step_tagged V idF (OverlayEvent (Build_ThreadEvent t1 (@ResEv F 1 opA tt))) c3 c4.
    Proof. apply (@tagged_return F F V idF t1 1 opA tt (Some None) callsA callsD [] usedA); [apply finish_here | intros []]. Qed.

    Lemma st5 r : module_step_tagged V idF (OverlayEvent (Build_ThreadEvent t1 (@InvEv F 2 opB))) c4 (c5 r).
    Proof.
      apply (@tagged_invoke F F V idF t1 2 opB (Some None) callsD [] usedA [@cc_inv_ev F t1 1 opB; @cc_res_ev F t1 1 opB r] r).
      - intros [H | []]. discriminate H.
      - apply idF_produces.
      - split; [cbn; constructor; [intros [] | constructor] |].
        intros k [<- | []] [H | []]. discriminate H.
    Qed.

    Lemma st6 r : module_step_tagged V idF (UnderlayEvent (untag (ts_event iB))) (c5 r) (c6 r).
    Proof. apply (tagged_underlay V idF iB (Some None) (Some None) (callsB r) [iB; rB r] [rB r] usedB); [apply tagged_select_here | reflexivity]. Qed.

    Lemma st7 r : module_step_tagged V idF (UnderlayEvent (untag (ts_event (rB r)))) (c6 r) (c7 r).
    Proof. apply (tagged_underlay V idF (rB r) (Some None) (Some (Some r)) (callsB r) [rB r] [] usedB); [apply tagged_select_here | reflexivity]. Qed.

    Lemma st8 r : module_step_tagged V idF (OverlayEvent (Build_ThreadEvent t1 (@ResEv F 2 opB r))) (c7 r) (c8 r).
    Proof.
      apply (@tagged_return F F V idF t1 2 opB r (Some (Some r)) (callsB r) _ [] usedB); [apply finish_here | intros []].
    Qed.

    Theorem sep_not_ccsim : ~ CCSim V None.
    Proof.
      intros (S & HS & H0).
      destruct (HS _ _ H0) as (_ & Hi0 & _ & _).
      destruct (Hi0 _ _ _ _ st1) as (p1 & Hp1 & HS1).
      destruct (HS _ _ HS1) as (_ & _ & Hu1 & _).
      destruct (Hu1 _ _ st2) as (p2 & Hp2 & HS2).
      destruct (HS _ _ HS2) as (_ & _ & Hu2 & _).
      destruct (Hu2 _ _ st3) as (p3 & Hp3 & HS3).
      destruct (HS _ _ HS3) as (_ & _ & _ & Hr3).
      destruct (Hr3 _ _ _ _ _ st4) as (p3' & p4 & Hp3' & Hret4 & HS4).
      pose proof (k1_steps _ _ (k1_steps _ _ (k1_steps _ _ (k1_init _ Hp1) Hp2) Hp3) Hp3') as HK.
      destruct (k1_return _ _ _ HK Hret4) as (b & ->).
      set (r := negb b).
      destruct (HS _ _ HS4) as (_ & Hi4 & _ & _).
      destruct (Hi4 _ _ _ _ (st5 r)) as (p5 & Hp5 & HS5).
      assert (HK5 : K2 b p5) by (apply (k2_invoke _ _ _ _ _ _ (ex_intro _ [] (conj eq_refl (Forall_nil _))) Hp5)).
      destruct (HS _ _ HS5) as (_ & _ & Hu5 & _).
      destruct (Hu5 _ _ (st6 r)) as (p6 & Hp6 & HS6).
      destruct (HS _ _ HS6) as (_ & _ & Hu6 & _).
      destruct (Hu6 _ _ (st7 r)) as (p7 & Hp7 & HS7).
      destruct (HS _ _ HS7) as (_ & _ & _ & Hr7).
      destruct (Hr7 _ _ _ _ _ (st8 r)) as (p7' & p8 & Hp7' & Hret8 & _).
      pose proof (k2_return _ _ _ _ _ _ (k2_steps _ _ _ (k2_steps _ _ _ (k2_steps _ _ _ HK5 Hp6) Hp7) Hp7') Hret8) as Hrb.
      unfold r in Hrb. destruct b; discriminate Hrb.
    Qed.

    Corollary sep_not_keyren : ~ KeyRen V None.
    Proof. intros H. exact (sep_not_ccsim (keyren_ccsim V None H)). Qed.

    (** **** The handle-blind presentation [W] of the same path language *)

    (** [W] has the path language of [V] from [None], ignores handles,
        and admits a single-possibility simulation of its copy-cat. *)
    Theorem sep_w_ccsim :
      (forall u, LPaths V None u <-> LPaths W None u) /\ HandleBlind W /\ CCSim W None.
    Proof.
      split; [intros u; split; [exact (lpaths_vw u) | exact (lpaths_wv u)] |].
      split; [exact w_handleblind | exact (handleblind_ccsim W None w_handleblind)].
    Qed.

  End Separation.

  (** *** The boundary theorems *)

  (** [RsubP] is needed: the equivalence between the set simulation and
      copy-cat inclusion holds for some, and not every, specification over
      a well-formed signature. *)
  Theorem gsimset_iff_complin_fails :
    ~ (forall (E F : RelaxedSig.t) (VE : LTS E) (VF : LTS F) (M : RelaxedModuleImpl E F)
         (σ0 : State VE) (v0 : State VF),
         RelaxedSig.well_formed F ->
         ((exists S, GSimSetRel VE VF M S /\ S (initial_tagged_module VE σ0) (fun p => p = PossOk v0 [])) <->
          RCompLin M VE σ0 VF v0)).
  Proof.
    intros H. apply HandleCounterexample.copycat_iff_complin_fails.
    exact (H _ _ HandleCounterexample.V0 HandleCounterexample.V0 idF tt tt HandleCounterexample.F_wf).
  Qed.

  (** A copy-cat trace that is not a realizer trace. *)
  Theorem rtraces_not_ptraces :
    exists (F : RelaxedSig.t) (VF : LTS F) (v0 : State VF) s,
      RelaxedSig.well_formed F /\ RTraces VF v0 s /\ ~ PTraces VF v0 s.
  Proof.
    exists HandleCounterexample.F, HandleCounterexample.V0, tt, HandleCounterexample.s.
    split; [exact HandleCounterexample.F_wf |].
    split; [exact HandleCounterexample.s_rtrace | exact HandleCounterexample.s_not_ptrace].
  Qed.

  (** [CCSim] holds for some, and not every, specification over a
      well-formed signature. *)
  Theorem ccsim_not_universal :
    ~ (forall (F : RelaxedSig.t) (VF : LTS F) (v0 : State VF), RelaxedSig.well_formed F -> CCSim VF v0).
  Proof.
    intros H. exact (HandleCounterexample.not_ccsim (H _ HandleCounterexample.V0 tt HandleCounterexample.F_wf)).
  Qed.

  (** The converse inclusion [PTraces ⊆ RTraces] does not hold for every
      specification, even a handle-blind one: a realizer trace may reuse
      a returned call key. *)
  Theorem ptraces_not_rtraces :
    exists (F : RelaxedSig.t) (VF : LTS F) (v0 : State VF) s,
      RelaxedSig.well_formed F /\ HandleBlind VF /\ PTraces VF v0 s /\ ~ RTraces VF v0 s.
  Proof.
    exists KeyReuse.F, KeyReuse.V, tt, KeyReuse.s.
    split; [apply RelaxedSig.sc_well_formed |]. split; [exact KeyReuse.v_handleblind |].
    split; [exact KeyReuse.s_ptrace | exact KeyReuse.s_not_rtrace].
  Qed.

  (** [RsubP] is strictly weaker than [CCSim], also for a renaming-closed
      path language. *)
  Theorem rsubp_not_ccsim :
    exists (F : RelaxedSig.t) (VF : LTS F) (v0 : State VF),
      RelaxedSig.well_formed F /\ RenClosed (LPaths VF v0) /\ RsubP VF v0 /\ ~ CCSim VF v0.
  Proof.
    exists Separation.F, Separation.V, None. split; [apply RelaxedSig.sc_well_formed |].
    split; [exact Separation.sep_renclosed |].
    split; [exact Separation.sep_rsubp | exact Separation.sep_not_ccsim].
  Qed.

  (** A renaming-closed path language does not give [KeyRen]. *)
  Theorem renclosed_not_keyren :
    exists (F : RelaxedSig.t) (VF : LTS F) (v0 : State VF),
      RelaxedSig.well_formed F /\ RenClosed (LPaths VF v0) /\ ~ KeyRen VF v0.
  Proof.
    exists Separation.F, Separation.V, None. split; [apply RelaxedSig.sc_well_formed |].
    split; [exact Separation.sep_renclosed | exact Separation.sep_not_keyren].
  Qed.

  (** For a fixed presentation, the set simulation is complete where the
      single-possibility simulation is not.  The copy-cat over a
      renaming-closed specification over a well-formed signature is in
      [RCompLin] and has a set simulation from [{PossOk v0 []}], and no
      single-possibility simulation relates its initial configuration to
      [PossOk v0 []].  The witness is [Separation.V] from [None]; the
      handle-blind [Separation.W] has the same path language and admits a
      single-possibility simulation ([Separation.sep_w_ccsim]). *)
  Theorem single_poss_incomplete :
    exists (F : RelaxedSig.t) (VF : LTS F) (v0 : State VF),
      RelaxedSig.well_formed F /\ RenClosed (LPaths VF v0) /\ RCompLin idF VF v0 VF v0 /\
      (exists S, GSimSetRel VF VF idF S /\ S (initial_tagged_module VF v0) (fun p => p = PossOk v0 [])) /\
      ~ (exists S, GSimRel VF VF idF S /\ S (initial_tagged_module VF v0) (PossOk v0 [])).
  Proof.
    exists Separation.F, Separation.V, None. split; [apply RelaxedSig.sc_well_formed |].
    split; [exact Separation.sep_renclosed |].
    split; [intros s Hs; exact Hs |].
    split.
    - apply (proj2 (rsubp_iff_complin Separation.V Separation.V idF None None Separation.sep_rsubp)).
      intros s Hs. exact Hs.
    - exact Separation.sep_not_ccsim.
  Qed.
End RelaxedGSimSetComplete.
