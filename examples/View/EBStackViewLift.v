(** * The EB stack components over the atomic SC product (collapse)

    [components_correct_sc]: the component layer of the
    elimination-backoff stack is correct ([cal]) from the atomic SC
    product [SC Pall] of the stack top, the owned memory and the
    exchanger's offer register to [Fmid].  Every appended operation of
    [Pall] synchronizes ([Pall_sync]) and every retroactive one preserves
    the state ([Pall_pres]), so the collapse theorem
    ([ViewLift.cal_view_to_sc]) gives this result from the view-based
    proof.

    The view-based proof is [EBStackTSO.components_correct]: the
    components run on the derived shared-clock underlay
    [Pall = (Ptop ⊗ Pmem) ⊗ Pex], lifted with [ViewLift] ([EShared]): one
    clock and one atomic phase for the three objects.  XXXXXXX's
    [VComboTSO], the target of the 980-line bridge, let calls on different
    objects overlap and raised an error for a write racing another
    thread's pending write (§[app:vlhl-eb-stack] of the TR).  The
    transfer from
    the tensor of the per-object view specifications is a composition of
    generic simulations (T1 twice, the per-object simulations, [us_tens],
    [us_trans], [cal_refine]), about 50 lines, in place of the
    hand-written bridge of about 980 lines from XXXXXXX's global view
    [VComboTSO]. *)

Require Import Stdlib.PArith.PArith.
Require Import models.EffectSignatures.
Require Import LinCCAL.
Require Import LTS.
Require Import Lang.
Require Import TPSimulation.
Require Import examples.Common.AtomicLTS.
Require Import examples.View.ViewSpecs.
Require Import examples.View.TryStackTSO.
Require Import examples.View.ExchangerTSO.
Require Import examples.View.EBStackTSO.
Require Import models.view.UnderlayRefinement.
Require Import models.view.ViewLift.
Require Import models.view.ViewLiftTensor.
Require Import examples.View.ViewLiftCAS.
Require Import examples.View.ViewLiftMem.

Module EBStackViewLift.
  Import Reg LinCCALBase LTSSpec AtomicLTS TPSimulation UnderlayRefinement ViewLift ViewLiftTensor.
  Import CASRegTSOSpec OwnedMemTSOSpec HeapSpec EBStackTSOImpl.

  (** ** Collapse: the same proof against the atomic SC product *)

  Lemma Pall_sync : forall m, vl_retro Pall m = false -> vl_sync Pall m = true.
  Proof.
    apply PT_sync; [apply PT_sync|].
    - apply ViewLiftCAS.CASP_sync.
    - apply ViewLiftMem.MemP_sync.
    - apply ViewLiftCAS.CASP_sync.
  Qed.

  Lemma Pall_pres : forall s t m r s', vl_retro Pall m = true -> vl_spec Pall s t m r s' -> s' = s.
  Proof.
    apply PT_pres; [apply PT_pres|].
    - apply ViewLiftCAS.CASP_pres.
    - apply ViewLiftMem.MemP_pres.
    - apply ViewLiftCAS.CASP_pres.
  Qed.

  Theorem components_correct_sc :
    cal (VE := SC Pall) (VF := li_lts Fmid) components_impl (Idle s0) (li_init Fmid).
  Proof.
    apply (cal_view_to_sc Pall Pall_sync Pall_pres (li_lts Fmid) components_impl).
    exact components_correct.
  Qed.
End EBStackViewLift.
