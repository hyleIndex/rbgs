(** * Possibility-set simulation: completeness for copy-cat inclusion into the example specifications

    Instances of [RelaxedGSimSetComplete] for specification LTSs of the
    examples.  Each is defined directly by its step relation, not as an
    instance of [RelaxedHoareSpec.EI].  Each ignores handles
    ([RelaxedHoareAbsorbProof.HandleBlind], which
    [RelaxedGSimSetComplete] reuses), so it is copy-cat simulable
    ([RelaxedGSimSet.CCSim]) from every state, and the set simulation
    [RelaxedGSimSet.GSimSetRel] is sound and complete for copy-cat
    inclusion [RelaxedHoareCompLin.RCompLin] into it, for every underlay
    [VE], module [M], initial underlay state [σ0] and initial
    specification state [v0].

    - [vf_ws_handleblind], [vf_ws_ccsim], [vf_ws_iff_complin]: the
      write-snapshot specification [RelaxedHoareWSLRAProg.VF_WS si],
      from every published list [pub] (the initial state of the examples
      is [vws_init = []]).  Its invocation publishes the value; its
      response chooses the returned view when it is taken.
    - [vf_ws_strong_handleblind], [vf_ws_strong_ccsim],
      [vf_ws_strong_iff_complin]: the strong write-snapshot specification
      [RelaxedHoareWSLRAComp.VF_WS_strong si], from every published list
      [pub], whose response returns exactly the published set.
    - [poqr_handleblind], [poqr_ccsim], [poqr_iff_complin],
      [poqrd_handleblind], [poqrd_ccsim], [poqrd_iff_complin]: the
      partial-order presentations [POQueueR.POQueueR A] and
      [POQueueRD.POQueueRD A] of the weak Herlihy-Wing queue
      specification, in which an enqueue takes effect in two steps, at
      its invocation and at its response, from every state [v0].

    ** A module with a set simulation against [POQueueRD]

    - [whw_gsimset_poqrd]: the weak Herlihy-Wing queue [WHWQProg.Mwhw]
      over [RelaxedHoareSpec.EI δRC] from the zero memory [(mem0, [])]
      has a set simulation against [POQueueRD.POQueueRD positive] that
      relates its initial configuration to [{PossOk poqr_init []}].  It
      follows from the copy-cat inclusion [WHWQTop.whw_complin] by
      [poqrd_iff_complin].
    - [whw_rlinp_poqrd]: every overlay trace of [Mwhw] over [EI δRC]
      from [(mem0, [])], complete or not, is a realizer trace of
      [POQueueRD positive] from [poqr_init] ([RelaxedGSimSet.RLinP]).
    [WHWQSet.whw_gsimset_ei] is the set simulation of the same module
    against the FIFO queue [POQueueRLin.VFQ positive].

    ** K / S

    - K ([Print Assumptions]): the [*_handleblind] lemmas are closed;
      the [*_ccsim] and [*_iff_complin] theorems use [classic], through
      [RelaxedGSimSetComplete.cc_gsim_ren] and
      [RelaxedGSimSet.rlinp_complin]; [whw_gsimset_poqrd] and
      [whw_rlinp_poqrd] use [classic], through these and
      [WHWQTop.whw_complin].
    - S: the [*_ccsim] and [*_iff_complin] theorems hold for every [si],
      every element type [A], every initial specification state, every
      underlay, module and initial underlay state, and every execution,
      complete or not.  [whw_gsimset_poqrd] and [whw_rlinp_poqrd] are
      about the module [Mwhw] over [EI δRC] from [(mem0, [])] against
      [POQueueRD positive] from [poqr_init], for every execution,
      complete or not. *)

Require Import Stdlib.Lists.List.
Require Import Stdlib.PArith.PArith.

Require Import models.EffectSignatures.
Require Import models.RelaxedSignature.
Require Import models.LinCCAL.
Require Import models.simlin.RelaxedLTS.
Require Import models.simlin.RelaxedLang.
Require Import models.simlin.RelaxedPossibility.
Require Import models.simlin.RelaxedModuleSemantics.
Require Import models.simlin.RelaxedHoareSpec.
Require Import models.simlin.RelaxedHoareCompLin.
Require Import models.simlin.RelaxedGSimSet.
Require Import models.simlin.RelaxedGSimSetComplete.
Require Import examples.Relaxed.RelaxedHoareWSLRAProg.
Require Import examples.Relaxed.RelaxedHoareWSLRAComp.
Require Import examples.Relaxed.WHWQ.WHWQSpec.
Require Import examples.Relaxed.WHWQ.POQueueR.
Require Import examples.Relaxed.WHWQ.POQueueRD.
Require Import examples.Relaxed.WHWQ.WHWQProg.
Require Import examples.Relaxed.WHWQ.WHWQTop.

Import ListNotations.

Module RelaxedGSimSetInstances.
  Import RelaxedSig RelaxedLTSSpec RelaxedPossibility RelaxedModuleSemantics.
  Import RelaxedHoareCompLin RelaxedGSimSet RelaxedGSimSetComplete.
  Import RelaxedHoareWSLRAProg.

  (** ** The write-snapshot specification *)

  Lemma vf_ws_handleblind si : HandleBlind (VF_WS si).
  Proof. split; intros; assumption. Qed.

  Theorem vf_ws_ccsim si (pub : list nat) : CCSim (VF_WS si) pub.
  Proof. exact (handleblind_ccsim (VF_WS si) pub (vf_ws_handleblind si)). Qed.

  (** The set simulation is sound and complete for copy-cat inclusion
      into the write-snapshot specification, for every module, every
      underlay, every initial underlay state and every published list
      [pub]. *)
  Theorem vf_ws_iff_complin {E : RelaxedSig.t} (VE : LTS E) si (M : RelaxedModuleImpl E (F_WS si)) (σ0 : State VE)
      (pub : list nat) :
    (exists S, GSimSetRel VE (VF_WS si) M S /\
       S (initial_tagged_module VE σ0) (fun p => p = @PossOk (F_WS si) (VF_WS si) pub [])) <->
    RCompLin M VE σ0 (VF_WS si) pub.
  Proof. exact (handleblind_iff_complin VE (VF_WS si) M σ0 pub (vf_ws_handleblind si)). Qed.

  (** ** The strong write-snapshot specification *)

  Lemma vf_ws_strong_handleblind si : HandleBlind (RelaxedHoareWSLRAComp.VF_WS_strong si).
  Proof. split; intros; assumption. Qed.

  Theorem vf_ws_strong_ccsim si (pub : list nat) : CCSim (RelaxedHoareWSLRAComp.VF_WS_strong si) pub.
  Proof. exact (handleblind_ccsim (RelaxedHoareWSLRAComp.VF_WS_strong si) pub (vf_ws_strong_handleblind si)). Qed.

  Theorem vf_ws_strong_iff_complin {E : RelaxedSig.t} (VE : LTS E) si (M : RelaxedModuleImpl E (F_WS si))
      (σ0 : State VE) (pub : list nat) :
    (exists S, GSimSetRel VE (RelaxedHoareWSLRAComp.VF_WS_strong si) M S /\
       S (initial_tagged_module VE σ0)
         (fun p => p = @PossOk (F_WS si) (RelaxedHoareWSLRAComp.VF_WS_strong si) pub [])) <->
    RCompLin M VE σ0 (RelaxedHoareWSLRAComp.VF_WS_strong si) pub.
  Proof.
    exact (handleblind_iff_complin VE (RelaxedHoareWSLRAComp.VF_WS_strong si) M σ0 pub
             (vf_ws_strong_handleblind si)).
  Qed.

  (** ** The partial-order presentations of the weak Herlihy-Wing queue *)

  Lemma poqr_handleblind (A : Type) : HandleBlind (@POQueueR.POQueueR A).
  Proof. split; intros; assumption. Qed.

  Lemma poqrd_handleblind (A : Type) : HandleBlind (@POQueueRD.POQueueRD A).
  Proof. split; intros; assumption. Qed.

  Theorem poqr_ccsim (A : Type) v0 : CCSim (@POQueueR.POQueueR A) v0.
  Proof. exact (handleblind_ccsim _ v0 (poqr_handleblind A)). Qed.

  Theorem poqrd_ccsim (A : Type) v0 : CCSim (@POQueueRD.POQueueRD A) v0.
  Proof. exact (handleblind_ccsim _ v0 (poqrd_handleblind A)). Qed.

  Theorem poqr_iff_complin {E : RelaxedSig.t} (A : Type) (VE : LTS E) (M : RelaxedModuleImpl E (WHWQSpec.FQ A))
      (σ0 : State VE) (v0 : State (@POQueueR.POQueueR A)) :
    (exists S, GSimSetRel VE (@POQueueR.POQueueR A) M S /\
       S (initial_tagged_module VE σ0) (fun p => p = PossOk v0 [])) <->
    RCompLin M VE σ0 (@POQueueR.POQueueR A) v0.
  Proof. exact (handleblind_iff_complin VE _ M σ0 v0 (poqr_handleblind A)). Qed.

  Theorem poqrd_iff_complin {E : RelaxedSig.t} (A : Type) (VE : LTS E) (M : RelaxedModuleImpl E (WHWQSpec.FQ A))
      (σ0 : State VE) (v0 : State (@POQueueRD.POQueueRD A)) :
    (exists S, GSimSetRel VE (@POQueueRD.POQueueRD A) M S /\
       S (initial_tagged_module VE σ0) (fun p => p = PossOk v0 [])) <->
    RCompLin M VE σ0 (@POQueueRD.POQueueRD A) v0.
  Proof. exact (handleblind_iff_complin VE _ M σ0 v0 (poqrd_handleblind A)). Qed.

  (** ** The weak Herlihy-Wing queue against [POQueueRD] *)

  (** A set simulation of [Mwhw] over [EI δRC] from the zero memory
      against [POQueueRD positive] from [poqr_init], obtained from the
      copy-cat inclusion [WHWQTop.whw_complin]. *)
  Theorem whw_gsimset_poqrd :
    exists S, GSimSetRel (RelaxedHoareSpec.EI WHWQSpec.δRC) (@POQueueRD.POQueueRD positive) WHWQProg.Mwhw S /\
      S (initial_tagged_module (RelaxedHoareSpec.EI WHWQSpec.δRC) (WHWQSpec.mem0, []))
        (fun p => p = @PossOk (WHWQSpec.FQ positive) (@POQueueRD.POQueueRD positive) (@POQueueR.poqr_init positive) []).
  Proof.
    exact (proj2 (poqrd_iff_complin positive (RelaxedHoareSpec.EI WHWQSpec.δRC) WHWQProg.Mwhw
                    (WHWQSpec.mem0, []) (@POQueueR.poqr_init positive))
             WHWQTop.WHWQTop.whw_complin).
  Qed.

  (** Every overlay trace of [Mwhw] over [EI δRC] from the zero memory,
      complete or not, is a realizer trace of [POQueueRD positive] from
      [poqr_init]. *)
  Corollary whw_rlinp_poqrd :
    RLinP (RelaxedHoareSpec.EI WHWQSpec.δRC) (@POQueueRD.POQueueRD positive) WHWQProg.Mwhw
      (WHWQSpec.mem0, []) (@POQueueR.poqr_init positive).
  Proof.
    exact (proj1 (gsimset_iff_rlinp (RelaxedHoareSpec.EI WHWQSpec.δRC) (@POQueueRD.POQueueRD positive)
                    WHWQProg.Mwhw (WHWQSpec.mem0, []) (@POQueueR.poqr_init positive))
             whw_gsimset_poqrd).
  Qed.
End RelaxedGSimSetInstances.
