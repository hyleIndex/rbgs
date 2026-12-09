(** * Containment in ARMv8 (Prop. mem:prop:arm)

    On the common fragment (reads and writes with modes rlx/rel and
    rlx/acq, no RMWs, no fences), the ARMv8 axiomatic model is

      obs = rfe ∪ rbe ∪ moe
      dob = addr ∪ data ∪ ctrl;[W] ∪ addr;po;[W] ∪ (ctrl ∪ data);moi ∪ (addr ∪ data);rfi
      bob = [rel];po;[acq] ∪ [acq];po ∪ po;[rel] ∪ po;[rel];moi
      ob  = (obs ∪ dob ∪ bob)⁺

    subject to INTERNAL: acyclic(po_loc ∪ rf ∪ rb ∪ mo) and EXTERNAL:
    acyclic(ob).

    The dependency relations [addr], [data], [ctrl] are data of the
    candidate; each relates a read to a [po]-later operation.  The
    theorems assume of them that every dependency starts at a read
    ([Hdep_read]) and hold for every such [ctrl], in particular for
    ARMv8's, which is closed under [po] to the right.  The one hypothesis
    on the relaxed happens-before [pre], beyond admissibility, is the
    wait placement (W) of the paper (eq. mem:eq:wait),

      addr ∪ data ∪ ctrl;[W] ∪ addr;po;[W] ⊆ pre
          ([HW_addr], [HW_data], [HW_ctrlW], [HW_addr_po_W]):

    [pre] preserves data and address dependencies and control
    dependencies into writes, and orders each address-producing read
    before every write [po]-after the dependent access.  With
    [S = [rel];po;[acq]] and [bob_0 = bob \ S] we show

      obs ∪ dob ∪ bob_0 ⊆ Dc⁺   and hence   ob ⊆ (Dc ∪ S)⁺,

    so (D1) together with acyclic(Dc ∪ S) implies ARM consistency
    ([arm_containment]).  The clause [(addr ∪ data);rfi] of [dob] is
    covered by the [[rd];pre⁺] part of [ppo]: the internal [rf] edge is
    same-location program order, which lies in [pre_0 ⊆ pre].

    The uniform placement [dep ; po? ⊆ pre] for [dep = addr ∪ data ∪ ctrl]
    implies (W) ([dep_po_W]), so the containment holds under it as well
    ([arm_containment_dep]).  (W) is strictly weaker, on each of the two
    clauses [dep ⊆ pre] and [dep ; po ⊆ pre]: for Ex. mem:ex:mpctrl and
    Ex. mem:ex:datastore ([Litmus.MPCtrl], [Litmus.DataStore]), an
    admissible [pre] satisfies (W) and not the clause
    ([Litmus.MPCtrl.not_dep], [Litmus.DataStore.not_dep_po]), the witness of
    the outcome is consistent for it and ARMv8-consistent by
    [arm_containment] ([Litmus.MPCtrl.arm_allow],
    [Litmus.DataStore.arm_allow]), and every admissible [pre] with the
    uniform placement makes every well-formed witness of the candidate
    inconsistent ([Litmus.MPCtrl.uniform_forbid],
    [Litmus.DataStore.uniform_forbid]); an admissible [pre] with the
    uniform placement exists ([Litmus.MPCtrl.uniform_admissible],
    [Litmus.DataStore.uniform_admissible]). *)

Require Import Stdlib.Lists.List.
Require Import Stdlib.Relations.Relation_Definitions.
Require Import Stdlib.Relations.Relation_Operators.
Require Import Stdlib.Logic.Classical.

Require Import models.RelaxedSignature.
Require Import memory.Prelude.
Require Import memory.Cell.
Require Import memory.Declarative.
Require Import memory.Consequences.

Import ListNotations.

Module ARM.

  Import Cell Cell.Instances Decl Consequences.

  Section ARM.
    Context (Loc : Type) (dec : forall x y : Loc, {x = y} + {x <> y}).
    Abbreviation C := (RC_cfg dec).
    Abbreviation block := (block C).
    Abbreviation I := (mode_indep (C := C)).
    Abbreviation is_rel := (Consequences.is_rel Loc dec).
    Abbreviation is_acq := (Consequences.is_acq Loc dec).

    Variable X : cand C.
    Hypothesis HX : wf_cand X.
    Variable w : witness C.
    Hypothesis Hw : wf_witness X w.
    Hypothesis HD1 : D1 X w.

    (** ** Dependencies of the candidate *)

    Variables addr data ctrl : relation block.

    Definition dep : relation block := addr ∪ data ∪ ctrl.

    (** Each dependency relates a read to a [po]-later operation.  The
        theorems below use the first half ([Hdep_read]) and hold without
        [Hdep_po]. *)
    Hypothesis Hdep_read : forall a b, dep a b -> is_read a.
    Hypothesis Hdep_po : forall a b, dep a b -> po X a b.

    (** ** The relaxed happens-before and the wait placement (W) *)

    Variable pre : relation block.
    Hypothesis Hadm : admissible X I pre.

    (** (W), eq. mem:eq:wait: [addr ∪ data ∪ ctrl;[W] ∪ addr;po;[W] ⊆ pre]. *)
    Hypothesis HW_addr : forall a b, addr a b -> pre a b.
    Hypothesis HW_data : forall a b, data a b -> pre a b.
    Hypothesis HW_ctrlW : forall a b, ctrl a b -> is_write b -> pre a b.
    Hypothesis HW_addr_po_W : forall a b c, addr a b -> po X b c -> is_write c -> pre a c.

    Abbreviation Dc := (Dc X I w pre).

    Abbreviation pre0_pre := (Consequences.pre0_pre Loc dec X HX pre Hadm w).
    Abbreviation acq_po_Dc := (Consequences.acq_po_Dc Loc dec X HX pre Hadm w).
    Abbreviation po_rel_Dc := (Consequences.po_rel_Dc Loc dec X HX pre Hadm w).
    Abbreviation rfe_Dc := (Consequences.rfe_Dc Loc dec X HX pre Hadm w).
    Abbreviation mo_Dc := (Consequences.mo_Dc Loc dec X HX pre Hadm w).
    Abbreviation rb_Dc := (Consequences.rb_Dc Loc dec X HX pre Hadm w).
    Abbreviation read_pre_Dc := (Consequences.read_pre_Dc Loc dec X HX pre Hadm w).

    (** ** The ARMv8 relations on the fragment *)

    Definition obs : relation block := rfe X w ∪ rbe X w ∪ moe w.

    Definition dob : relation block :=
      addr ∪ data ∪ (ctrl ;; ⦗ is_write ⦘) ∪ (addr ;; po X ;; ⦗ is_write ⦘)
      ∪ ((ctrl ∪ data) ;; moi w) ∪ ((addr ∪ data) ;; rfi X w).

    (** [S = [rel];po;[acq]], the one barrier-ordered pair that (D2) does
        not see. *)
    Definition S : relation block := ⦗ is_rel ⦘ ;; po X ;; ⦗ is_acq ⦘.

    (** [bob_0 = bob \ S]: the remaining three clauses. *)
    Definition bob0 : relation block :=
      (⦗ is_acq ⦘ ;; po X) ∪ (po X ;; ⦗ is_rel ⦘) ∪ (po X ;; ⦗ is_rel ⦘ ;; moi w).

    Definition bob : relation block := S ∪ bob0.

    Definition ob : relation block := (obs ∪ dob ∪ bob)⁺.

    Definition internal : Prop := acyclic (po_loc X ∪ rf w ∪ rb X w ∪ mo w).
    Definition external : Prop := acyclic ob.
    Definition arm_consistent : Prop := internal /\ external.

    (** ** The clauses of (W) are [Dc] edges

        Every source on the left of (W) is a read, so
        [addr ∪ data ∪ ctrl;[W] ∪ addr;po;[W] ⊆ [rd];pre ⊆ ppo ⊆ Dc]. *)

    Lemma addr_Dc a b : addr a b -> Dc a b.
    Proof.
      intros H. apply read_pre_Dc; [apply (Hdep_read a b); left; left; exact H | auto].
    Qed.

    Lemma data_Dc a b : data a b -> Dc a b.
    Proof.
      intros H. apply read_pre_Dc; [apply (Hdep_read a b); left; right; exact H | auto].
    Qed.

    Lemma ctrl_W_Dc a b : ctrl a b -> is_write b -> Dc a b.
    Proof.
      intros H Hwb. apply read_pre_Dc; [apply (Hdep_read a b); right; exact H | auto].
    Qed.

    Lemma addr_po_W_Dc a b c : addr a b -> po X b c -> is_write c -> Dc a c.
    Proof.
      intros H Hpo Hwc. apply read_pre_Dc; [apply (Hdep_read a b); left; left; exact H | eauto].
    Qed.

    (** Same-location program order lies in [pre_0 ⊆ pre]. *)
    Lemma po_loc_pre a b : po_loc X a b -> pre a b.
    Proof.
      intros H. apply pre0_pre.
      eapply pre0_same_loc_po; [apply mode_indep_cross | exact H].
    Qed.

    (** [(addr ∪ data);rfi]: the source read is [pre]-before the write
        and the internal [rf] edge is [po_loc ⊆ pre], so the pair lies in
        [[rd];pre⁺]. *)
    Lemma addr_data_rfi_Dc a y b : (addr ∪ data) a y -> rfi X w y b -> Dc a b.
    Proof.
      intros Had [Hrf Ht].
      assert (Hpo : po_loc X y b) by (eapply rfi_po_loc; eauto).
      left. left. left. left. split.
      - destruct Had as [H | H]; apply (Hdep_read a y); [left; left | left; right]; exact H.
      - eapply t_trans with (y := y); apply t_step.
        + destruct Had as [H | H]; auto.
        + apply po_loc_pre. exact Hpo.
    Qed.

    (** ** The generators *)

    Lemma obs_Dc : obs ⊆ Dc.
    Proof.
      intros a b [[[Hrf Ht] | [Hrb _]] | [Hmo _]].
      - apply rfe_Dc; auto.
      - apply rb_Dc; auto.
      - apply mo_Dc; auto.
    Qed.

    Lemma dob_Dc : dob ⊆ Dc⁺.
    Proof.
      intros a b H.
      destruct H as [[[[[Haddr | Hdata] | [Hctrl Hwb]] | (y & Haddr & Hpo & Hwb)]
                     | (y & Hcd & Hmoi)] | (y & Had & Hrfi)].
      - apply t_step. apply addr_Dc. exact Haddr.
      - apply t_step. apply data_Dc. exact Hdata.
      - apply t_step. apply ctrl_W_Dc; assumption.
      - apply t_step. eapply addr_po_W_Dc; eassumption.
      - (* [(ctrl ∪ data) ; moi]: the middle operation is a write; a path
           of length two *)
        destruct Hmoi as [Hmo Ht].
        assert (Hwy : is_write y) by (eapply (Consequences.mo_src_write C X w Hw); eauto).
        eapply t_trans with (y := y); apply t_step; [| apply mo_Dc; exact Hmo].
        destruct Hcd as [Hc | Hd]; [apply ctrl_W_Dc; assumption | apply data_Dc; exact Hd].
      - (* [(addr ∪ data) ; rfi]: a single [[rd];pre⁺] edge *)
        apply t_step. eapply addr_data_rfi_Dc; eassumption.
    Qed.

    Lemma bob0_Dc : bob0 ⊆ Dc⁺.
    Proof.
      intros a b H.
      destruct H as [[[Hacq Hpo] | [Hpo Hrel]] | (y & [Hpo Hrel] & [Hmo Ht])].
      - apply t_step. apply acq_po_Dc; auto.
      - apply t_step. apply po_rel_Dc; auto.
      - eapply t_trans with (y := y); apply t_step; [apply po_rel_Dc; auto | apply mo_Dc; exact Hmo].
    Qed.

    (** ** Prop. mem:prop:arm *)

    Theorem obs_dob_bob0_Dc : obs ∪ dob ∪ bob0 ⊆ Dc⁺.
    Proof.
      intros a b [[H | H] | H].
      - apply t_step. apply obs_Dc. exact H.
      - apply dob_Dc. exact H.
      - apply bob0_Dc. exact H.
    Qed.

    Theorem ob_Dc_S : ob ⊆ (Dc ∪ S)⁺.
    Proof.
      intros a b H.
      apply tc_idem.
      revert a b H. apply tc_incl.
      intros a b H.
      destruct H as [[H | H] | [H | H]].
      - eapply tc_incl; [apply rel_union_incl_l |]. apply obs_dob_bob0_Dc. left. left. exact H.
      - eapply tc_incl; [apply rel_union_incl_l |]. apply obs_dob_bob0_Dc. left. right. exact H.
      - apply t_step. right. exact H.
      - eapply tc_incl; [apply rel_union_incl_l |]. apply obs_dob_bob0_Dc. right. exact H.
    Qed.

    (** (D1) is INTERNAL verbatim, and acyclicity of [Dc ∪ S] gives
        EXTERNAL. *)
    Theorem arm_containment : acyclic (Dc ∪ S) -> arm_consistent.
    Proof.
      intros Hac. split.
      - intros a Ha. apply (HD1 a). refine (tc_incl _ Ha).
        intros x y [[[H | H] | H] | H].
        + left. left. left. exact H.
        + left. left. right. exact H.
        + right. exact H.
        + left. right. exact H.
      - eapply acyclic_incl; [apply ob_Dc_S |]. apply acyclic_tc. exact Hac.
    Qed.

  End ARM.

  (** ** The uniform placement [dep ; po? ⊆ pre]

      Requiring the source read of every dependency to precede the
      dependent operation and everything [po]-after it implies (W)
      ([dep_po_W]); [arm_containment_dep] is [arm_containment] under this
      placement. *)

  Section ARMDep.
    Context (Loc : Type) (dec : forall x y : Loc, {x = y} + {x <> y}).
    Abbreviation C := (RC_cfg dec).
    Abbreviation block := (block C).
    Abbreviation I := (mode_indep (C := C)).

    Variable X : cand C.
    Hypothesis HX : wf_cand X.
    Variable w : witness C.
    Hypothesis Hw : wf_witness X w.
    Hypothesis HD1 : D1 X w.

    Variables addr data ctrl : relation block.
    Hypothesis Hdep_read : forall a b, dep Loc dec addr data ctrl a b -> is_read a.

    Variable pre : relation block.
    Hypothesis Hadm : admissible X I pre.

    (** [dep ; po? ⊆ pre]. *)
    Hypothesis HW_dep : forall a b, dep Loc dec addr data ctrl a b -> pre a b.
    Hypothesis HW_dep_po : forall a b c, dep Loc dec addr data ctrl a b -> po X b c -> pre a c.

    Abbreviation Dc := (Dc X I w pre).
    Abbreviation read_pre_Dc := (Consequences.read_pre_Dc Loc dec X HX pre Hadm w).

    Lemma dep_po_W :
      (forall a b, addr a b -> pre a b) /\
      (forall a b, data a b -> pre a b) /\
      (forall a b, ctrl a b -> is_write b -> pre a b) /\
      (forall a b c, addr a b -> po X b c -> is_write c -> pre a c).
    Proof.
      split; [| split; [| split]].
      - intros a b H. apply HW_dep. left. left. exact H.
      - intros a b H. apply HW_dep. left. right. exact H.
      - intros a b H _. apply HW_dep. right. exact H.
      - intros a b c H Hpo _. eapply HW_dep_po; [left; left; exact H | exact Hpo].
    Qed.

    (** Every source of [dep] is a read, so
        [dep ; po? ⊆ [rd];pre ⊆ ppo ⊆ Dc]. *)

    Lemma dep_Dc a b : dep Loc dec addr data ctrl a b -> Dc a b.
    Proof.
      intros H. apply read_pre_Dc; eauto.
    Qed.

    Lemma dep_po_Dc a b c : dep Loc dec addr data ctrl a b -> po X b c -> Dc a c.
    Proof.
      intros H Hpo. apply read_pre_Dc; eauto.
    Qed.

    Corollary arm_containment_dep :
      acyclic (Dc ∪ S Loc dec X) -> arm_consistent Loc dec X w addr data ctrl.
    Proof.
      destruct dep_po_W as (HW_addr & HW_data & HW_ctrlW & HW_addr_po_W).
      exact (arm_containment Loc dec X HX w Hw HD1 addr data ctrl Hdep_read pre Hadm
               HW_addr HW_data HW_ctrlW HW_addr_po_W).
    Qed.

  End ARMDep.

End ARM.
