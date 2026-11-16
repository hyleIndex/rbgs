Require Import Stdlib.FSets.FMapPositive.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Lists.ListSet.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.PArith.PArith.
Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Program.Equality.
Require Import Stdlib.Logic.Eqdep.
Require Import Stdlib.Relations.Relation_Operators.
Require Import Stdlib.Logic.Classical.

Require Import models.EffectSignatures.
Require Import LinCCAL.
Require Import LTS.
Require Import Lang.
Require Import Semantics.
Require Import Logics.
Require Import Assertion.
Require Import TPSimulationSet.
Require Import RGILogicSet.
Require Import CompLinLayer.
Require Import models.simlin.AtomicLTS.
Require Import models.view.ViewLift.
Require Import models.view.ViewLiftRG.

Require Import examples.Common.ThreadDomain.
Require Import examples.Common.IndexedFamilySpec.
Require Import examples.WriteSnapshot.WriteSnapshotSpec.
Require Import examples.WriteSnapshot.WeakWriteSnapshotSpec.
Require Import examples.View.TicketTowerSpecs.
Require Import examples.View.WSSeqLock.


(** * The write-snapshot over view-based SeqLocks meets the weak specification

    [MWSSeqLock : layer_implementation_simulation E F]: the double collect
    of [WSSeqLockImpl] over one view-based SeqLock record per thread
    implements [WeakWriteSnapshotSpec], for every thread domain [D]: the
    response contains the caller's own value and only written values.
    [WSSeqLockNotStrong] shows, for the two-thread domain [D2], that this
    module separates the weak specification from the strong one.

    The proof follows the skeleton of [WriteSnapshotProof] on upstream
    master: the set-of-possibilities logic ([RGILogicSet]), the same
    rely/guarantee structure ([other_view], [G_core]), and assertions with
    the same names and roles for the method, the scan and the loop.  It
    needs none of master's branching: every update maps each possibility
    to exactly one, so the invariant needs no product clause (master's
    [inv_closed], [inv_lini], [inv_linr]):

    - the invocation of [α] is linearized at the response of its cell
      write, in every possibility ([lin_image], master's [write_image]
      without response branches);
    - the response is linearized at the loop exit, in every possibility,
      with the collected set ([lin_res_update]).  The weak response
      requires that the set contain the caller's value and only written
      values; both are loop invariants, so the linearization holds at
      every loop exit, independently of the test [new = old].

    The view-based parts are the cell invariant [row_ok] (every value on a
    cell's timeline is ⊥ or the cell's current value) and the thread-local
    [OwnCell] (the actor's write is in its own past on its own cell, and
    the cell holds [(1, v)] from that timestamp on).  A read of another
    cell may return an older record, at worst ⊥, which adds nothing; a
    read of one's own cell is ordered after one's write ([dep_ok]) and
    returns [(1, v)].

    Abstract state: as in master, every possibility carries the same state
    [ρc], which mirrors the current values of the cells ([inv_cells]).
    Rely ([G_core] of another thread): it changes no other thread's
    linearization entries, no other cell's current value, timeline, or
    owner's past on it, and the current value of every cell, once set,
    stays ([gc_mono]). *)
Module WSSeqLockProof.
  Import Reg LinCCALBase LTSSpec Lang Semantics.
  Import AssertionsSet.
  Import TPSimulationSet.TPSimulation CompLinLayer.
  Import AtomicLTS ViewLift ViewLiftRG TicketTowerSpecs.
  Import IndexedFamilySpec WriteSnapshotSpec WeakWriteSnapshotSpec WSSeqLockImpl.
  Import (coercions, canonicals, notations) Sig.
  Import (notations) LinCCAL.
  Module SetLogic := RGILogicSet.RGILogic.
  Import SetLogic.

  Open Scope prog_scope.
  Open Scope assertion_scope.
  Open Scope rg_relation_scope.

  Section Proof.
    Context (D : ThreadDomain.t).

    Definition E : layer_interface := WSSeqLockImpl.E D.
    Definition F : layer_interface := WSSeqLockImpl.F D.

    Notation concrete_state := (State (li_lts E)).
    Notation abstract_state := (State (li_lts F)).
    Notation lin_state := (@LinState (li_sig F)).
    Definition assertion := @Assertion (@ProofState _ _ (li_lts E) (li_lts F)).
    Definition rg_relation := @RGRelation _ _ (li_lts E) (li_lts F).
    Definition cell_row := @AState ERec (VState RecP).

    Definition ws_op (v : nat) : Sig.op (li_sig F) := write_snapshot v.
    Definition inv_token (v : nat) : lin_state := ls_inv (ws_op v).
    Definition lini_token (v : nat) : lin_state := ls_lini (ws_op v).
    Definition linr_token (v : nat) (l : list nat) : lin_state := ls_linr (ws_op v) l.

    Definition cell_write' (α : tid) (v : nat) : Sig.op (li_sig E) := cell_write D α v.
    Definition cell_read' (β : tid) : Sig.op (li_sig E) := cell_read D β.

    (** * Views of the concrete state *)

    Definition cell_state (σ0 : concrete_state) (t : tid) : option (VState RecP) :=
      match @TMap.find cell_row t σ0 with
      | Some row => Some (AtomicLTS.state row)
      | None => None
      end.

    (** The value a cell currently holds. *)
    Definition cell_val (σ0 : concrete_state) (t : tid) : option nat :=
      match cell_state σ0 t with
      | Some s => rec_val (cur RecP s)
      | None => None
      end.

    Definition row_exists (σ0 : concrete_state) (t : tid) : Prop :=
      @TMap.find cell_row t σ0 <> None.

    (** What thread [t] relies on in its own cell: the timeline, and its
        own past on that cell. *)
    Definition own_view (σ0 : concrete_state) (t : tid) :
        option ((Time -> nat * nat) * list (ROp * Time)) :=
      match cell_state σ0 t with
      | Some s => Some (pair (vs_tl RecP s) (vs_past RecP s t))
      | None => None
      end.

    Lemma cell_state_add_same σ0 t row :
      cell_state (TMap.add t row σ0) t = Some (AtomicLTS.state row).
    Proof. unfold cell_state. rewrite TMap.gss. reflexivity. Qed.

    Lemma cell_state_add_other σ0 t t' row :
      t' <> t -> cell_state (TMap.add t row σ0) t' = cell_state σ0 t'.
    Proof. intros Hne. unfold cell_state. rewrite TMap.gso by exact Hne. reflexivity. Qed.

    Lemma cell_state_find σ0 t row :
      @TMap.find cell_row t σ0 = Some row -> cell_state σ0 t = Some (AtomicLTS.state row).
    Proof. intros H. unfold cell_state. rewrite H. reflexivity. Qed.

    Lemma row_exists_cell_state σ0 t :
      row_exists σ0 t <-> cell_state σ0 t <> None.
    Proof.
      unfold row_exists, cell_state. destruct (@TMap.find cell_row t σ0); split; congruence.
    Qed.

    (** * The cell invariant *)

    (** Every record of the timeline is ⊥ or the current one. *)
    Definition row_ok (s : VState RecP) : Prop :=
      Inv RecP s /\
      forall h, rec_val (vs_tl RecP s h) = None \/
                rec_val (vs_tl RecP s h) = rec_val (cur RecP s).

    Lemma row_ok_init : row_ok (vinit RecP rec_init).
    Proof. split; [apply Inv_init | intros h; left; reflexivity]. Qed.

    (** * Shapes of the concrete steps *)

    Lemma family_step ev σ0 σ1 :
      Step (li_lts E) ev σ0 σ1 ->
      exists row row',
        ThreadDomain.contains D (indexed_owner (indexed_event_op (te_ev ev))) /\
        @TMap.find cell_row (indexed_owner (indexed_event_op (te_ev ev))) σ0 = Some row /\
        Step (VL RecP) (project_thread_event ev) row row' /\
        σ1 = TMap.add (indexed_owner (indexed_event_op (te_ev ev))) row' σ0.
    Proof.
      intros Hstep. change (StepIndexedFamily D CellObject ev σ0 σ1) in Hstep.
      destruct Hstep as [ev0 rows row row' Hin Hfind Hcomp]. exists row, row'. auto.
    Qed.

    Lemma step_inv_shape α owner (m : ROp) σ0 σ1 :
      Step (li_lts E) {| te_tid := α; te_ev := InvEv (@indexed_call ERec owner m) |} σ0 σ1 ->
      ThreadDomain.contains D owner /\
      exists s, @TMap.find cell_row owner σ0 = Some (Idle s) /\
        σ1 = TMap.add owner (Pending s α m) σ0.
    Proof.
      intros Hstep. destruct (family_step _ _ _ Hstep) as (row & row' & Hin & Hfind & Hcomp & ->).
      cbn [te_ev te_tid indexed_event_op indexed_owner project_thread_event project_event] in *.
      apply (astep_inv_cases RecP) in Hcomp. destruct Hcomp as (s & -> & ->).
      split; [exact Hin |]. exists s. auto.
    Qed.

    Lemma step_read_res_shape α β (r : nat * nat) σ0 σ1 :
      Step (li_lts E) {| te_tid := α; te_ev := ResEv (cell_read' β) r |} σ0 σ1 ->
      ThreadDomain.contains D β /\
      exists s h, @TMap.find cell_row β σ0 = Some (Pending s α rread) /\
        σ1 = TMap.add β (Idle (upd_retro RecP s α rread h)) σ0 /\
        VStep RecP {| te_tid := α; te_ev := ResEv rread r |} s (upd_retro RecP s α rread h) /\
        dep_ok RecP s α rread h /\ r = vs_tl RecP s h.
    Proof.
      intros Hstep. destruct (family_step _ _ _ Hstep) as (row & row' & Hin & Hfind & Hcomp & ->).
      cbn [te_ev te_tid indexed_event_op indexed_owner project_thread_event project_event
           cell_read' cell_read] in *.
      apply (astep_res_cases RecP) in Hcomp. destruct Hcomp as (s & s' & -> & -> & Hv).
      pose proof Hv as Hv'.
      apply (vstep_res_cases RecP) in Hv'.
      destruct Hv' as [ (_ & h & Hfl & Hdep & Hspec & ->) | (Hretro & _) ]; [| discriminate Hretro].
      split; [exact Hin |]. exists s, h. split; [exact Hfind |]. split; [reflexivity |].
      split; [exact Hv |]. split; [exact Hdep |]. exact (proj1 Hspec).
    Qed.

    Lemma step_write_res_shape α v σ0 σ1 :
      Step (li_lts E) {| te_tid := α; te_ev := ResEv (cell_write' α v) tt |} σ0 σ1 ->
      ThreadDomain.contains D α /\
      exists s h, @TMap.find cell_row α σ0 = Some (Pending s α (rwrite 1 v)) /\
        σ1 = TMap.add α (Idle (upd_app RecP s α (rwrite 1 v) h (pair 1%nat v))) σ0 /\
        VStep RecP {| te_tid := α; te_ev := ResEv (rwrite 1 v) tt |} s
          (upd_app RecP s α (rwrite 1 v) h (pair 1%nat v)).
    Proof.
      intros Hstep. destruct (family_step _ _ _ Hstep) as (row & row' & Hin & Hfind & Hcomp & ->).
      cbn [te_ev te_tid indexed_event_op indexed_owner project_thread_event project_event
           cell_write' cell_write] in *.
      apply (astep_res_cases RecP) in Hcomp. destruct Hcomp as (s & s' & -> & -> & Hv).
      pose proof Hv as Hv'.
      apply (vstep_res_cases RecP) in Hv'.
      destruct Hv' as [ (Hretro & _) | (_ & h & st & Hhor & Hdep & Hspec & -> ) ]; [discriminate Hretro |].
      simpl in Hspec. subst st.
      split; [exact Hin |]. exists s, h. auto.
    Qed.

    Lemma no_error_family α (op : ROp) owner σ0 :
      ThreadDomain.contains D owner ->
      row_exists σ0 owner ->
      ~ Error (li_lts E) {| te_tid := α; te_ev := InvEv (@indexed_call ERec owner op) |} σ0.
    Proof.
      intros Hin Hrow Herr.
      change (ErrorIndexedFamily D CellObject
        {| te_tid := α; te_ev := InvEv (indexed_call owner op) |} σ0) in Herr.
      inversion Herr; subst; simpl in *.
      - match goal with H : VError _ _ _ |- _ => unfold VError in H; inversion H; subst end.
        match goal with H : err_at _ _ _ |- _ => exact H end.
      - contradiction.
      - apply Hrow. assumption.
    Qed.

    (** * The invariant *)

    (** Every possibility carries the state [ρc], which mirrors the current
        values of the cells; the rows exist exactly for the domain, and
        every row is [row_ok]. *)
    Record inv_facts (σ0 : concrete_state) (Δ1 : AbstractConfig (li_lts F))
        (ρc : abstract_state) : Prop := {
      inv_common : forall ρ π, Δ1 ρ π -> ρ = ρc;
      inv_cells : forall t, @TMap.find nat t ρc = cell_val σ0 t;
      inv_dom : forall t, row_exists σ0 t <-> ThreadDomain.contains D t;
      inv_rows : forall t s, cell_state σ0 t = Some s -> row_ok s
    }.

    Definition I : assertion := fun s => exists ρc, inv_facts (σ s) (Δ s) ρc.

    (** The only abstract errors: a thread invoked outside the domain, or
        invoked twice. *)
    Definition ErrW_self (t : tid) : assertion := fun s =>
      exists ρ π v, Δ s ρ π /\ TMap.find t π = Some (inv_token v) /\
        (~ ThreadDomain.contains D t \/ @TMap.find nat t ρ <> None).

    Definition ErrW : assertion := fun s => exists t, ErrW_self t s.

    Lemma ErrW_APError : forall s, ErrW s -> APError s.
    Proof.
      intros s (t & ρ & π & v & Hposs & Hfind & Herr).
      apply APErrorSome with (ρ := ρ) (π := π); [exact Hposs |].
      apply rt_step. apply (ps_error t (ws_op v) ρ π); [| exact Hfind].
      destruct Herr as [Hout | Hdouble].
      - apply error_ws_actor_outside with (actor := t) (op := ws_op v); auto.
      - apply error_ws_double_inv with (actor := t) (op := ws_op v); auto.
    Qed.

    (** * Rely and guarantee *)

    Definition proof_state := @ProofState _ _ (li_lts E) (li_lts F).

    (** Explicitly typed proof-state builder. *)
    Definition mk (σ0 : concrete_state) (Δ1 : AbstractConfig (li_lts F)) : proof_state :=
      @Build_ProofStateSet _ _ (li_lts E) (li_lts F) σ0 Δ1.

    (** The choices of thread [t] in a configuration. *)
    Definition proj (s : proof_state) (t : tid) (ols : option lin_state) : Prop :=
      exists ρ π, Δ s ρ π /\ TMap.find t π = ols.

    (** What another thread's step leaves unchanged for [t]. *)
    Record other_view (t : tid) (s s' : proof_state) : Prop := {
      ov_keep : forall ols, proj s t ols -> proj s' t ols;
      ov_back : forall ols, proj s' t ols -> proj s t ols;
      ov_cell : cell_val (σ s') t = cell_val (σ s) t;
      ov_own : own_view (σ s') t = own_view (σ s) t
    }.

    Record G_core (actor : tid) (s s' : proof_state) : Prop := {
      gc_others : forall t, t <> actor -> other_view t s s';
      gc_mono : forall t x, cell_val (σ s) t = Some x -> cell_val (σ s') t = Some x;
      gc_err : ErrW_self actor s -> ErrW_self actor s'
    }.

    Definition G (actor : tid) : rg_relation := G_core actor.
    Definition R (t : tid) : rg_relation :=
      fun s s' => exists actor, actor <> t /\ G_core actor s s'.

    (** * Thread-local assertions *)

    Definition CellNone (α : tid) : assertion :=
      fun s => cell_val (σ s) α = None.

    (** [α]'s write of [v] is in its own past on its own cell, at [hw], and
        the cell holds [(1, v)] from [hw] on. *)
    Definition OwnCell (α : tid) (v : nat) : assertion :=
      fun s => exists hw tl past,
        own_view (σ s) α = Some (pair tl past) /\
        In (pair (rwrite 1 v) hw) past /\
        forall h, Pos.le hw h -> tl h = pair 1%nat v.

    (** Every collected value is the current value of some cell. *)
    Definition Collected (l : list nat) : assertion :=
      fun s => forall x, In x l -> exists γ, cell_val (σ s) γ = Some x.

    Definition Pgood (α : tid) (v : nat) : assertion :=
      I //\\ ALin α (inv_token v) //\\ ⌜ThreadDomain.contains D α⌝ //\\ CellNone α.
    Definition Perr : assertion := I //\\ ErrW.
    Definition P (α : tid) (v : nat) : assertion := Pgood α v \\// Perr.
    Definition Written (α : tid) (v : nat) : assertion :=
      I //\\ ALin α (lini_token v) //\\ ⌜ThreadDomain.contains D α⌝ //\\ OwnCell α v.
    Definition LoopInv (α : tid) (v : nat) (st : set nat * set nat) : assertion :=
      Written α v //\\ Collected (fst st) //\\ ⌜In v (fst st)⌝.
    Definition ScanInv (α : tid) (v : nat) (remaining : list tid) (acc : set nat) : assertion :=
      Written α v //\\ Collected acc //\\
      ⌜exists done, ThreadDomain.threads D = done ++ remaining /\ (In α done -> In v acc)⌝.
    Definition Qpost (α : tid) (v : nat) (l : list nat) : assertion :=
      I //\\ ALin α (linr_token v l).

    (** * Small facts *)

    Lemma proj_elements (s : proof_state) ρ π t :
      Δ s ρ π -> proj s t (TMap.find t π).
    Proof. intros Hposs. exists ρ, π. auto. Qed.

    Lemma rec_val_pair1 v : rec_val (pair 1%nat v) = Some v.
    Proof. reflexivity. Qed.

    (** A cell's current value is that of any record above its writer's
        write. *)
    Lemma OwnCell_val α v s : I s -> OwnCell α v s -> cell_val (σ s) α = Some v.
    Proof.
      intros [ρc Hf] (hw & tl & past & Hown & Hin & Habove).
      unfold own_view in Hown. unfold cell_val.
      destruct (cell_state (σ s) α) as [sα |] eqn:Hcs; [| discriminate].
      injection Hown as <- <-.
      destruct (inv_rows _ _ _ Hf _ _ Hcs) as [HInv _].
      unfold cur. rewrite Habove; [reflexivity |].
      exact (past_le_hor RecP sα α _ _ HInv Hin).
    Qed.

    (** * Stability *)

    Lemma R_other_view α s s' : R α s s' -> other_view α s s'.
    Proof. intros (actor & Hne & HG). apply (gc_others _ _ _ HG). auto. Qed.

    Lemma R_mono α s s' :
      R α s s' -> forall t x, cell_val (σ s) t = Some x -> cell_val (σ s') t = Some x.
    Proof. intros (actor & Hne & HG). apply (gc_mono _ _ _ HG). Qed.

    Lemma stable_I α : Stable (R α) I I.
    Proof. apply Stable_invariant. Qed.

    Lemma stable_ALin α ls : Stable (R α) I (ALin α ls).
    Proof.
      intros s' [[s [Hpre HR]] _]. apply R_other_view in HR.
      intros ρ' π' Hposs'.
      destruct (ov_back _ _ _ HR _ (proj_elements _ _ _ α Hposs')) as (ρ & π & Hposs & Hfind).
      rewrite <- Hfind. exact (Hpre _ _ Hposs).
    Qed.

    Lemma stable_CellNone α : Stable (R α) I (CellNone α).
    Proof.
      intros s' [[s [Hpre HR]] _]. apply R_other_view in HR.
      unfold CellNone in *. rewrite (ov_cell _ _ _ HR). exact Hpre.
    Qed.

    Lemma stable_OwnCell α v : Stable (R α) I (OwnCell α v).
    Proof.
      intros s' [[s [Hpre HR]] _]. apply R_other_view in HR.
      unfold OwnCell in *. rewrite (ov_own _ _ _ HR). exact Hpre.
    Qed.

    Lemma stable_Collected α l : Stable (R α) I (Collected l).
    Proof.
      intros s' [[s [Hpre HR]] _]. intros x Hx.
      destruct (Hpre x Hx) as [γ Hγ]. exists γ. eapply R_mono; eauto.
    Qed.

    Lemma stable_Perr α : Stable (R α) I Perr.
    Proof.
      intros s' [[s [[HI (t & ρ & π & v & Hposs & Hfind & Herr) ] HR ] ] HI' ].
      split; [exact HI' |].
      destruct HR as (actor & Hne & HG).
      destruct (Pos.eq_dec t actor) as [-> | Hneq].
      - exists actor. apply (gc_err _ _ _ HG). exists ρ, π, v. auto.
      - destruct (ov_keep _ _ _ (gc_others _ _ _ HG t Hneq) (Some (inv_token v)))
          as (ρ' & π' & Hposs' & Hfind'); [exists ρ, π; auto |].
        exists t, ρ', π', v. split; [exact Hposs' |]. split; [exact Hfind' |].
        destruct Herr as [Hout | Hdouble]; [left; exact Hout |]. right.
        destruct HI as [ρc Hfacts]. destruct HI' as [ρc' Hfacts'].
        rewrite (inv_common _ _ _ Hfacts _ _ Hposs) in Hdouble.
        rewrite (inv_cells _ _ _ Hfacts) in Hdouble.
        rewrite (inv_common _ _ _ Hfacts' _ _ Hposs').
        rewrite (inv_cells _ _ _ Hfacts').
        destruct (cell_val (σ s) t) eqn:Hc; [| congruence].
        rewrite (gc_mono _ _ _ HG _ _ Hc). discriminate.
    Qed.

    Create HintDb wsDB.
    #[local] Hint Resolve stable_I stable_ALin stable_CellNone stable_OwnCell
      stable_Collected stable_Perr APureStable : wsDB.

    Lemma stable_Pgood α v : Stable (R α) I (Pgood α v).
    Proof. unfold Pgood. solve_stable wsDB. Qed.

    Lemma stable_P α v : Stable (R α) I (P α v).
    Proof. unfold P. apply DisjStable; [apply stable_Pgood | apply stable_Perr]. Qed.

    Lemma stable_Written α v : Stable (R α) I (Written α v).
    Proof. unfold Written. solve_stable wsDB. Qed.

    #[local] Hint Resolve stable_Pgood stable_P stable_Written : wsDB.

    Lemma stable_LoopInv α v st : Stable (R α) I (LoopInv α v st).
    Proof.
      unfold LoopInv. apply ConjStable; [auto with wsDB |].
      apply ConjStable; [auto with wsDB | apply APureStable].
    Qed.

    Lemma stable_ScanInv α v remaining acc :
      Stable (R α) I (ScanInv α v remaining acc).
    Proof.
      unfold ScanInv. apply ConjStable; [auto with wsDB |].
      apply ConjStable; [auto with wsDB | apply APureStable].
    Qed.

    Lemma stable_Qpost α v l : Stable (R α) I (Qpost α v l).
    Proof. unfold Qpost. solve_stable wsDB. Qed.

    #[local] Hint Resolve stable_LoopInv stable_ScanInv stable_Qpost : wsDB.

    (** * Entailments into the invariant *)

    Lemma Pgood_I α v : ⊨ Pgood α v ==>> I.
    Proof. intros s [HI _]. exact HI. Qed.
    Lemma P_I α v : ⊨ P α v ==>> I.
    Proof. intros s [[HI _] | [HI _]]; exact HI. Qed.
    Lemma Written_I α v : ⊨ Written α v ==>> I.
    Proof. intros s [HI _]. exact HI. Qed.
    Lemma LoopInv_I α v st : ⊨ LoopInv α v st ==>> I.
    Proof. intros s [[HI _] _]. exact HI. Qed.
    Lemma ScanInv_I α v remaining acc : ⊨ ScanInv α v remaining acc ==>> I.
    Proof. intros s [[HI _] _]. exact HI. Qed.
    Lemma Qpost_I α v l : ⊨ Qpost α v l ==>> I.
    Proof. intros s [HI _]. exact HI. Qed.

    (** * Concrete steps that write no cell *)

    (** The effect of an invocation, or of a read by [α], on the cells: the
        current values, the rows and their invariant are unchanged, the
        other threads' views of their own cells are unchanged, and [α]'s
        past on its own cell only grows. *)
    Record quiet (α : tid) (σ0 σ1 : concrete_state) : Prop := {
      q_val : forall t, cell_val σ1 t = cell_val σ0 t;
      q_rows : forall t, row_exists σ1 t <-> row_exists σ0 t;
      q_ok : (forall t s, cell_state σ0 t = Some s -> row_ok s) ->
             forall t s, cell_state σ1 t = Some s -> row_ok s;
      q_other : forall t, t <> α -> own_view σ1 t = own_view σ0 t;
      q_self : forall tl past, own_view σ0 α = Some (pair tl past) ->
        exists past', own_view σ1 α = Some (pair tl past') /\ incl past past'
    }.

    Lemma quiet_same α σ0 σ1 :
      (forall t, cell_state σ1 t = cell_state σ0 t) -> quiet α σ0 σ1.
    Proof.
      intros Hsame. constructor.
      - intros t. unfold cell_val. rewrite Hsame. reflexivity.
      - intros t. rewrite !row_exists_cell_state, Hsame. reflexivity.
      - intros Hok t s Hs. rewrite Hsame in Hs. exact (Hok t s Hs).
      - intros t _. unfold own_view. rewrite Hsame. reflexivity.
      - intros tl past Hown. exists past. unfold own_view in *. rewrite Hsame.
        split; [exact Hown | apply incl_refl].
    Qed.

    Lemma inv_step_quiet α owner (m : ROp) σ0 σ1 :
      Step (li_lts E) {| te_tid := α; te_ev := InvEv (@indexed_call ERec owner m) |} σ0 σ1 ->
      quiet α σ0 σ1.
    Proof.
      intros Hstep. destruct (step_inv_shape _ _ _ _ _ Hstep) as [_ (s & Hrow & ->) ].
      apply quiet_same. intros t. destruct (Pos.eq_dec t owner) as [-> | Hne].
      - rewrite cell_state_add_same. rewrite (cell_state_find _ _ _ Hrow). reflexivity.
      - apply cell_state_add_other. exact Hne.
    Qed.

    (** What a read by [α] of [β]'s cell returns: a record of the timeline
        above [α]'s own earlier operations on that cell. *)
    Definition read_result (σ0 : concrete_state) (α β : tid) (r : nat * nat) : Prop :=
      exists s h, cell_state σ0 β = Some s /\ dep_ok RecP s α rread h /\ r = vs_tl RecP s h.

    Lemma read_res_quiet α β r σ0 σ1 Δ0 :
      I (mk σ0 Δ0) ->
      Step (li_lts E) {| te_tid := α; te_ev := ResEv (cell_read' β) r |} σ0 σ1 ->
      quiet α σ0 σ1 /\ read_result σ0 α β r.
    Proof.
      intros [ρc Hf] Hstep. simpl in Hf.
      destruct (step_read_res_shape _ _ _ _ _ Hstep) as [_ (s & h & Hrow & -> & Hv & Hdep & Hr) ].
      pose proof (cell_state_find _ _ _ Hrow) as Hcs. simpl in Hcs.
      destruct (inv_rows _ _ _ Hf _ _ Hcs) as [HInv Htl].
      split; [| exists s, h; auto].
      constructor.
      - intros t. destruct (Pos.eq_dec t β) as [-> | Hne].
        + unfold cell_val. rewrite cell_state_add_same, Hcs. cbn [AtomicLTS.state].
          rewrite (cur_retro RecP s α rread h HInv). reflexivity.
        + unfold cell_val. rewrite cell_state_add_other by exact Hne. reflexivity.
      - intros t. rewrite !row_exists_cell_state. destruct (Pos.eq_dec t β) as [-> | Hne].
        + rewrite cell_state_add_same, Hcs. split; discriminate.
        + rewrite cell_state_add_other by exact Hne. reflexivity.
      - intros Hok t s' Hs'. destruct (Pos.eq_dec t β) as [-> | Hne].
        + rewrite cell_state_add_same in Hs'. injection Hs' as <-. cbn [AtomicLTS.state].
          split; [exact (VStep_Inv RecP _ _ _ Hv HInv) |].
          intros h'. rewrite (cur_retro RecP s α rread h HInv). exact (Htl h').
        + rewrite cell_state_add_other in Hs' by exact Hne. exact (Hok t s' Hs').
      - intros t Hne. unfold own_view. destruct (Pos.eq_dec t β) as [-> | Hneβ].
        + rewrite cell_state_add_same, Hcs. simpl.
          rewrite (push_past_other (vs_past RecP s) α rread h β (not_eq_sym Hne)). reflexivity.
        + rewrite cell_state_add_other by exact Hneβ. reflexivity.
      - intros tl past Hown. unfold own_view in *. destruct (Pos.eq_dec α β) as [<- | Hneβ].
        + rewrite Hcs in Hown. injection Hown as <- <-.
          exists (vs_past RecP (upd_retro RecP s α rread h) α).
          rewrite cell_state_add_same. split; [reflexivity |]. simpl.
          rewrite (push_past_self (vs_past RecP s) α rread h).
          intros x Hx. right. exact Hx.
        + exists past. rewrite cell_state_add_other by exact Hneβ.
          split; [exact Hown | apply incl_refl].
    Qed.

    (** A non-⊥ record read is the cell's current value. *)
    Lemma read_result_val σ0 Δ0 α β r x :
      I (mk σ0 Δ0) -> read_result σ0 α β r -> rec_val r = Some x -> cell_val σ0 β = Some x.
    Proof.
      intros [ρc Hf] (s & h & Hcs & _ & ->) Hx. simpl in Hf.
      destruct (inv_rows _ _ _ Hf _ _ Hcs) as [_ Htl].
      unfold cell_val. rewrite Hcs.
      destruct (Htl h) as [Hnone | Heq]; [congruence |]. rewrite <- Heq. exact Hx.
    Qed.

    (** A read of one's own cell after one's write returns the write. *)
    Lemma read_result_own σ0 Δ0 α v r :
      OwnCell α v (mk σ0 Δ0) -> read_result σ0 α α r -> r = pair 1%nat v.
    Proof.
      intros (hw & tl & past & Hown & Hin & Habove) (s & h & Hcs & Hdep & ->).
      simpl in Hown. unfold own_view in Hown. rewrite Hcs in Hown.
      injection Hown as <- <-.
      apply Habove. apply Pos.lt_le_incl. exact (Hdep _ _ Hin eq_refl).
    Qed.

    Lemma quiet_I α σ0 σ1 Δ0 : quiet α σ0 σ1 -> I (mk σ0 Δ0) -> I (mk σ1 Δ0).
    Proof.
      intros Hq [ρc Hf]. exists ρc. simpl in *. constructor.
      - exact (inv_common _ _ _ Hf).
      - intros t. rewrite (q_val _ _ _ Hq). exact (inv_cells _ _ _ Hf t).
      - intros t. rewrite (q_rows _ _ _ Hq). exact (inv_dom _ _ _ Hf t).
      - exact (q_ok _ _ _ Hq (inv_rows _ _ _ Hf)).
    Qed.

    Lemma quiet_G α σ0 σ1 Δ0 : quiet α σ0 σ1 -> G_core α (mk σ0 Δ0) (mk σ1 Δ0).
    Proof.
      intros Hq. constructor.
      - intros t Hne. constructor; simpl.
        + intros ols Hp. exact Hp.
        + intros ols Hp. exact Hp.
        + exact (q_val _ _ _ Hq t).
        + exact (q_other _ _ _ Hq t Hne).
      - intros t x Hx. simpl in *. rewrite (q_val _ _ _ Hq). exact Hx.
      - intros (ρ & π & w & Hposs & Hfind & Herr). exists ρ, π, w. auto.
    Qed.

    Lemma quiet_OwnCell α v σ0 σ1 Δ0 :
      quiet α σ0 σ1 -> OwnCell α v (mk σ0 Δ0) -> OwnCell α v (mk σ1 Δ0).
    Proof.
      intros Hq (hw & tl & past & Hown & Hin & Habove).
      destruct (q_self _ _ _ Hq _ _ Hown) as (past' & Hown' & Hincl).
      exists hw, tl, past'. split; [exact Hown' |]. split; [apply Hincl; exact Hin | exact Habove].
    Qed.

    Lemma quiet_Collected α l σ0 σ1 Δ0 :
      quiet α σ0 σ1 -> Collected l (mk σ0 Δ0) -> Collected l (mk σ1 Δ0).
    Proof.
      intros Hq Hc x Hx. destruct (Hc x Hx) as [γ Hγ]. exists γ. simpl in *.
      rewrite (q_val _ _ _ Hq). exact Hγ.
    Qed.

    Lemma quiet_Written α v σ0 σ1 Δ0 :
      quiet α σ0 σ1 -> Written α v (mk σ0 Δ0) -> Written α v (mk σ1 Δ0).
    Proof.
      intros Hq [HI [Hlin [Hin Hown]]].
      split; [eapply quiet_I; eauto |]. split; [exact Hlin |]. split; [exact Hin |].
      eapply quiet_OwnCell; eauto.
    Qed.

    Lemma quiet_ScanInv α v remaining acc σ0 σ1 Δ0 :
      quiet α σ0 σ1 -> ScanInv α v remaining acc (mk σ0 Δ0) -> ScanInv α v remaining acc (mk σ1 Δ0).
    Proof.
      intros Hq [Hw [Hc Hpure]].
      split; [eapply quiet_Written; eauto |]. split; [eapply quiet_Collected; eauto | exact Hpure].
    Qed.

    Lemma quiet_Pgood α v σ0 σ1 Δ0 :
      quiet α σ0 σ1 -> Pgood α v (mk σ0 Δ0) -> Pgood α v (mk σ1 Δ0).
    Proof.
      intros Hq [HI [Hlin [Hin Hnone]]].
      split; [eapply quiet_I; eauto |]. split; [exact Hlin |]. split; [exact Hin |].
      unfold CellNone in *. simpl in *. rewrite (q_val _ _ _ Hq). exact Hnone.
    Qed.

    (** * Updates at quiet steps *)

    Lemma quiet_inv_update α owner (m : ROp) (Pre : assertion) :
      (forall σ0 σ1 Δ0, quiet α σ0 σ1 -> Pre (mk σ0 Δ0) -> Pre (mk σ1 Δ0)) ->
      PUpdate (G α) {| te_tid := α; te_ev := InvEv (@indexed_call ERec owner m) |} Pre Pre.
    Proof.
      intros Hpre σ0 Δ0 HP σ1 Hstep.
      pose proof (inv_step_quiet _ _ _ _ _ Hstep) as Hq.
      exists Δ0. split; [apply ac_steps_refl |].
      split; [exact (Hpre _ _ _ Hq HP) | exact (quiet_G _ _ _ Δ0 Hq) ].
    Qed.

    Lemma read_res_update α β (Pre : assertion) (Post : nat * nat -> assertion) :
      (⊨ Pre ==>> I) ->
      (forall σ0 σ1 Δ0 r, quiet α σ0 σ1 -> read_result σ0 α β r ->
        Pre (mk σ0 Δ0) -> Post r (mk σ1 Δ0)) ->
      forall r, PUpdate (G α) {| te_tid := α; te_ev := ResEv (cell_read' β) r |} Pre (Post r).
    Proof.
      intros HPI Hpost r σ0 Δ0 HP σ1 Hstep.
      destruct (read_res_quiet _ _ _ _ _ Δ0 (HPI _ HP) Hstep) as [Hq Hr].
      exists Δ0. split; [apply ac_steps_refl |].
      split; [exact (Hpost _ _ _ _ Hq Hr HP) | exact (quiet_G _ _ _ Δ0 Hq) ].
    Qed.

    Lemma write_inv_update α v :
      PUpdate (G α) {| te_tid := α; te_ev := InvEv (cell_write' α v) |}
        (Pgood α v) (Pgood α v).
    Proof.
      apply quiet_inv_update. intros σ0 σ1 Δ0 Hq Hpre. eapply quiet_Pgood; eauto.
    Qed.

    (** * The abstract updates *)

    (** Every possibility [(ρ, π)] becomes [(ρf ρ, π[t ↦ ls])]. *)
    Variant lin_image_prop (Δ1 : AbstractConfig (li_lts F)) (t : tid) (ls : lin_state)
        (ρf : abstract_state -> abstract_state) : AbstractConfigProp (li_lts F) :=
    | LinImage ρ π (Hposs : Δ1 ρ π) : lin_image_prop Δ1 t ls ρf (ρf ρ) (TMap.add t ls π).

    Lemma lin_image_domain (Δ1 : AbstractConfig (li_lts F)) t ls ρf ρ' π' :
      lin_image_prop Δ1 t ls ρf ρ' π' ->
      domain_equiv (map_domain π') (domain_add t (ac_active Δ1)).
    Proof.
      intros H. inversion H as [ρ π Hposs Hρ Hπ]; subst.
      eapply domain_equiv_trans; [apply map_domain_add |].
      unfold domain_add. intros t1. rewrite (ac_domain Δ1 _ _ Hposs t1). reflexivity.
    Qed.

    Program Definition lin_image (Δ1 : AbstractConfig (li_lts F)) (t : tid) (ls : lin_state)
        (ρf : abstract_state -> abstract_state) : AbstractConfig (li_lts F) :=
      {| ac_active := domain_add t (ac_active Δ1);
         ac_prop := lin_image_prop Δ1 t ls ρf |}.
    Next Obligation.
      destruct (ac_nonempty Δ1) as (ρ & π & Hposs).
      do 2 eexists. constructor. exact Hposs.
    Qed.
    Next Obligation.
      intros. match goal with H : lin_image_prop _ _ _ _ _ _ |- _ =>
        exact (lin_image_domain _ _ _ _ _ _ H) end.
    Qed.

    Lemma lin_image_member (Δ1 : AbstractConfig (li_lts F)) t ls ρf ρ' π' :
      lin_image Δ1 t ls ρf ρ' π' <->
      exists ρ π, Δ1 ρ π /\ ρ' = ρf ρ /\ π' = TMap.add t ls π.
    Proof.
      split.
      - intros H. inversion H as [ρ π Hposs Hρ Hπ]; subst. exists ρ, π. auto.
      - intros (ρ & π & Hposs & -> & ->). constructor. exact Hposs.
    Qed.

    Lemma lin_image_subset_steps (Δ1 : AbstractConfig (li_lts F)) t ls ρf :
      (forall ρ π, Δ1 ρ π ->
        @poss_step _ (li_lts F) (PossOk ρ π) (PossOk (ρf ρ) (TMap.add t ls π))) ->
      (lin_image Δ1 t ls ρf ⊆ ac_steps Δ1)%AbstractConfig.
    Proof.
      intros Hstep ρ' π' Hposs'. apply lin_image_member in Hposs'.
      destruct Hposs' as (ρ & π & Hposs & -> & ->).
      econstructor; [exact Hposs | apply rt_step; apply Hstep; exact Hposs].
    Qed.

    Lemma lin_image_proj_other (Δ1 : AbstractConfig (li_lts F)) t ls ρf t' ols :
      t' <> t ->
      (exists ρ π, lin_image Δ1 t ls ρf ρ π /\ TMap.find t' π = ols) <->
      (exists ρ π, Δ1 ρ π /\ TMap.find t' π = ols).
    Proof.
      intros Hne. split.
      - intros (ρ' & π' & Hposs' & Hfind). apply lin_image_member in Hposs'.
        destruct Hposs' as (ρ & π & Hposs & -> & ->). exists ρ, π. split; [exact Hposs |].
        rewrite TMap.gso in Hfind by exact Hne. exact Hfind.
      - intros (ρ & π & Hposs & Hfind). exists (ρf ρ), (TMap.add t ls π). split.
        + apply lin_image_member. exists ρ, π. auto.
        + rewrite TMap.gso by exact Hne. exact Hfind.
    Qed.

    Lemma lin_image_find_self (Δ1 : AbstractConfig (li_lts F)) t ls ρf ρ' π' :
      lin_image Δ1 t ls ρf ρ' π' -> TMap.find t π' = Some ls.
    Proof.
      intros H. apply lin_image_member in H. destruct H as (ρ & π & _ & _ & ->). apply TMap.gss.
    Qed.

    Lemma row_exists_add_existing σ0 t0 row t :
      row_exists σ0 t0 -> (row_exists (TMap.add t0 row σ0) t <-> row_exists σ0 t).
    Proof.
      intros H0. unfold row_exists. destruct (Pos.eq_dec t t0) as [-> | Hne].
      - rewrite TMap.gss. split; [intros _; exact H0 | discriminate].
      - rewrite TMap.gso by exact Hne. reflexivity.
    Qed.

    (** ** The invocation is linearized at the response of the cell write *)

    Lemma write_res_update α v :
      PUpdate (G α) {| te_tid := α; te_ev := ResEv (cell_write' α v) tt |}
        (Pgood α v) (Written α v).
    Proof.
      intros σ0 Δ0 [[ρc Hf] [Hinv [HinD Hnone] ] ] σ1 Hstep. simpl in *.
      unfold CellNone in Hnone. simpl in Hnone.
      destruct (step_write_res_shape _ _ _ _ Hstep) as [_ (s & h & Hrow & -> & Hv) ].
      pose proof (cell_state_find _ _ _ Hrow) as Hcs. cbn [AtomicLTS.state] in Hcs.
      destruct (inv_rows _ _ _ Hf _ _ Hcs) as [HInv Htl].
      assert (Hcur0 : rec_val (cur RecP s) = None).
      { unfold cell_val in Hnone. rewrite Hcs in Hnone. exact Hnone. }
      set (s1 := upd_app RecP s α (rwrite 1 v) h (pair 1%nat v)) in *.
      set (σ1 := TMap.add α (Idle s1) σ0).
      assert (Hval1 : cell_val σ1 α = Some v).
      { unfold cell_val, σ1. rewrite cell_state_add_same. cbn [AtomicLTS.state].
        unfold s1. rewrite cur_app. reflexivity. }
      assert (Hval_other : forall t, t <> α -> cell_val σ1 t = cell_val σ0 t).
      { intros t Hne. unfold cell_val, σ1. rewrite cell_state_add_other by exact Hne. reflexivity. }
      assert (Hrow0 : row_exists σ0 α) by (unfold row_exists; rewrite Hrow; discriminate).
      exists (lin_image Δ0 α (lini_token v) (TMap.add α v)). split; [| split].
      - apply lin_image_subset_steps. intros ρ π Hposs.
        apply (ps_inv α (ws_op v) ρ (TMap.add α v ρ) π).
        + apply step_wws_inv with (t := α) (v := v) (s := ρ); [reflexivity |].
          rewrite (inv_common _ _ _ Hf _ _ Hposs), (inv_cells _ _ _ Hf). exact Hnone.
        + exact (Hinv _ _ Hposs).
      - split; [| split; [| split] ].
        + exists (TMap.add α v ρc). constructor; cbn [σ Δ].
          * intros ρ' π' Hposs'. apply lin_image_member in Hposs'.
            destruct Hposs' as (ρ & π & Hposs & -> & ->).
            rewrite (inv_common _ _ _ Hf _ _ Hposs). reflexivity.
          * intros t. destruct (Pos.eq_dec t α) as [-> | Hne].
            -- rewrite TMap.gss. symmetry. exact Hval1.
            -- rewrite TMap.gso by exact Hne. rewrite (Hval_other t Hne).
               apply (inv_cells _ _ _ Hf).
          * intros t. unfold σ1. rewrite (row_exists_add_existing _ _ _ _ Hrow0).
            apply (inv_dom _ _ _ Hf).
          * intros t s' Hs'. unfold σ1 in Hs'. destruct (Pos.eq_dec t α) as [-> | Hne].
            -- rewrite cell_state_add_same in Hs'. injection Hs' as <-. cbn [AtomicLTS.state].
               split; [exact (VStep_Inv RecP _ _ _ Hv HInv) |].
               intros h'. unfold s1. rewrite cur_app. cbn [upd_app vs_tl]. unfold tl_write.
               destruct (Pos.leb h h'); [right; reflexivity |].
               destruct (Htl h') as [Hn | Hc]; [left; exact Hn | left; rewrite Hc; exact Hcur0].
            -- rewrite cell_state_add_other in Hs' by exact Hne. exact (inv_rows _ _ _ Hf _ _ Hs').
        + intros ρ' π' Hposs'. exact (lin_image_find_self _ _ _ _ _ _ Hposs').
        + exact HinD.
        + exists h, (vs_tl RecP s1), (vs_past RecP s1 α). split; [| split].
          * cbn [σ]. unfold own_view, σ1. rewrite cell_state_add_same. reflexivity.
          * unfold s1. cbn [upd_app vs_past]. rewrite (push_past_self (vs_past RecP s) α (rwrite 1 v) h).
            left. reflexivity.
          * intros h' Hle. unfold s1. cbn [upd_app vs_tl]. exact (tl_write_ge RecP _ _ _ _ Hle).
      - constructor.
        + intros t Hne. constructor; unfold proj; cbn [σ Δ].
          * intros ols Hp. exact (proj2 (lin_image_proj_other Δ0 α (lini_token v) (TMap.add α v) t ols Hne) Hp).
          * intros ols Hp. exact (proj1 (lin_image_proj_other Δ0 α (lini_token v) (TMap.add α v) t ols Hne) Hp).
          * exact (Hval_other t Hne).
          * unfold own_view, σ1. rewrite cell_state_add_other by exact Hne. reflexivity.
        + intros t x Hx. cbn [σ] in Hx |- *. destruct (Pos.eq_dec t α) as [-> | Hne].
          * rewrite Hnone in Hx. discriminate.
          * rewrite (Hval_other t Hne). exact Hx.
        + intros (ρ & π & w & Hposs & Hfind & Herr). exfalso. cbn [Δ] in *.
          destruct Herr as [Hout | Hdouble]; [exact (Hout HinD) |].
          apply Hdouble. rewrite (inv_common _ _ _ Hf _ _ Hposs), (inv_cells _ _ _ Hf). exact Hnone.
    Qed.

    (** ** The response is linearized at the loop exit *)

    Lemma lin_res_update α v st :
      PUpdateId (G α) (LoopInv α v st) (Qpost α v (fst st)).
    Proof.
      intros σ0 Δ0 [[[ρc Hf] [Hlini [HinD Hown] ] ] [Hcol Hin] ]. simpl in *.
      exists (lin_image Δ0 α (linr_token v (fst st)) (fun ρ => ρ)).
      split; [| split].
      - apply lin_image_subset_steps. intros ρ π Hposs.
        apply (ps_ret α (ws_op v) (fst st) ρ ρ π).
        + apply step_wws_res with (t := α) (v := v) (s := ρ) (l := fst st); [reflexivity |].
          rewrite (inv_common _ _ _ Hf _ _ Hposs). split; [exact Hin |].
          intros x Hx. destruct (Hcol x Hx) as [γ Hγ]. exists γ.
          rewrite (inv_cells _ _ _ Hf). exact Hγ.
        + exact (Hlini _ _ Hposs).
      - split.
        + exists ρc. constructor; cbn [σ Δ].
          * intros ρ' π' Hposs'. apply lin_image_member in Hposs'.
            destruct Hposs' as (ρ & π & Hposs & -> & ->). exact (inv_common _ _ _ Hf _ _ Hposs).
          * exact (inv_cells _ _ _ Hf).
          * exact (inv_dom _ _ _ Hf).
          * exact (inv_rows _ _ _ Hf).
        + intros ρ' π' Hposs'. exact (lin_image_find_self _ _ _ _ _ _ Hposs').
      - constructor.
        + intros t Hne. constructor; unfold proj; cbn [σ Δ].
          * intros ols Hp.
            exact (proj2 (lin_image_proj_other Δ0 α (linr_token v (fst st)) (fun ρ => ρ) t ols Hne) Hp).
          * intros ols Hp.
            exact (proj1 (lin_image_proj_other Δ0 α (linr_token v (fst st)) (fun ρ => ρ) t ols Hne) Hp).
          * reflexivity.
          * reflexivity.
        + intros t x Hx. exact Hx.
        + intros (ρ & π & w & Hposs & Hfind & _). exfalso. cbn [Δ] in *.
          assert (H2 : TMap.find α π = Some (lini_token v)) by exact (Hlini _ _ Hposs).
          rewrite H2 in Hfind. discriminate.
    Qed.

    (** * Invocation and return bookkeeping *)

    Lemma ginv_I t f : ⊨ Ginv t f ⊚ I ==>> I.
    Proof.
      intros s' [s [[ρc Hf] [Hσ [Hnone HΔ] ] ] ].
      exists ρc. constructor.
      - intros ρ π Hposs. apply HΔ in Hposs. inversion Hposs as [ρ0 π0 Hposs0 Hρ Hπ]; subst.
        exact (inv_common _ _ _ Hf _ _ Hposs0).
      - intros t'. rewrite <- Hσ. apply (inv_cells _ _ _ Hf).
      - intros t'. rewrite <- Hσ. apply (inv_dom _ _ _ Hf).
      - rewrite <- Hσ. apply (inv_rows _ _ _ Hf).
    Qed.

    Lemma gret_I t f ret : ⊨ Gret t f ret ⊚ (I //\\ ALin t (ls_linr f ret)) ==>> I.
    Proof.
      intros s' [s [[[ρc Hf] _] [Hσ [_ HΔ] ] ] ].
      exists ρc. constructor.
      - intros ρ π Hposs. apply HΔ in Hposs. inversion Hposs as [ρ0 π0 Hposs0 Hρ Hπ]; subst.
        exact (inv_common _ _ _ Hf _ _ Hposs0).
      - intros t'. rewrite <- Hσ. apply (inv_cells _ _ _ Hf).
      - intros t'. rewrite <- Hσ. apply (inv_dom _ _ _ Hf).
      - rewrite <- Hσ. apply (inv_rows _ _ _ Hf).
    Qed.

    Lemma ginv_P α v : ⊨ Ginv α (ws_op v) ⊚ I ==>> P α v.
    Proof.
      intros s' Hc. pose proof (ginv_I _ _ _ Hc) as HI'.
      destruct Hc as [s [[ρc Hf] [Hσ [Hnone HΔ] ] ] ].
      assert (HALin : ALin α (inv_token v) s').
      { intros ρ π Hposs. apply HΔ in Hposs. eapply ac_inv_find_eq. exact Hposs. }
      destruct (classic (ThreadDomain.contains D α /\ cell_val (σ s') α = None))
        as [[HinD Hc] | Hbad].
      - left. split; [exact HI' |]. split; [exact HALin |]. split; [exact HinD | exact Hc].
      - right. split; [exact HI' |].
        destruct (ac_nonempty (Δ s')) as (ρ & π & Hposs).
        exists α, ρ, π, v. split; [exact Hposs |]. split; [exact (HALin _ _ Hposs) |].
        destruct HI' as [ρc' Hf']. rewrite (inv_common _ _ _ Hf' _ _ Hposs).
        rewrite (inv_cells _ _ _ Hf').
        destruct (classic (ThreadDomain.contains D α)) as [HinD | Hout]; [right | left; exact Hout].
        intros Hc. apply Hbad. split; [exact HinD | exact Hc].
    Qed.

    (** * Rely/guarantee side conditions *)

    Lemma G_core_refl actor s : G_core actor s s.
    Proof.
      constructor.
      - intros t _. constructor; auto.
      - auto.
      - auto.
    Qed.

    Lemma ginv_G actor f s s' : Ginv actor f s s' -> G_core actor s s'.
    Proof.
      intros [Hσ [Hnone HΔ] ]. constructor.
      - intros t Hne. constructor; unfold proj.
        + intros ols (ρ & π & Hposs & Hfind). exists ρ, (TMap.add actor (ls_inv f) π).
          split; [apply HΔ; constructor; exact Hposs |]. rewrite TMap.gso by exact Hne. exact Hfind.
        + intros ols (ρ & π & Hposs & Hfind). apply HΔ in Hposs. revert Hfind.
          inversion Hposs as [ρ0 π0 Hposs0 Hρ Hπ]; subst. intros Hfind.
          exists ρ, π0. split; [exact Hposs0 |].
          rewrite <- Hfind, TMap.gso by exact Hne. reflexivity.
        + rewrite Hσ. reflexivity.
        + rewrite Hσ. reflexivity.
      - intros t x. rewrite Hσ. auto.
      - intros (ρ & π & w & Hposs & Hfind & _). exfalso.
        rewrite (Hnone _ _ Hposs) in Hfind. discriminate.
    Qed.

    Lemma gret_G actor f ret s s' : Gret actor f ret s s' -> G_core actor s s'.
    Proof.
      intros [Hσ [Hall HΔ] ]. constructor.
      - intros t Hne. constructor; unfold proj.
        + intros ols (ρ & π & Hposs & Hfind). exists ρ, (TMap.remove actor π).
          split; [apply HΔ; constructor; exact Hposs |]. rewrite TMap.gro by exact Hne. exact Hfind.
        + intros ols (ρ & π & Hposs & Hfind). apply HΔ in Hposs. revert Hfind.
          inversion Hposs as [ρ0 π0 Hposs0 Hρ Hπ]; subst. intros Hfind.
          exists ρ, π0. split; [exact Hposs0 |].
          rewrite <- Hfind, TMap.gro by exact Hne. reflexivity.
        + rewrite Hσ. reflexivity.
        + rewrite Hσ. reflexivity.
      - intros t x. rewrite Hσ. auto.
      - intros (ρ & π & w & Hposs & Hfind & _). exfalso.
        rewrite (Hall _ _ Hposs) in Hfind. discriminate.
    Qed.

    Lemma rg_compatible t1 t2 :
      t1 <> t2 -> (I ⊓ (G t1 ∪ (GINV t1 ∪ GRET t1 ∪ GId)) ⊆ R t2)%RGRelation.
    Proof.
      intros Hne s s' [[HG | [[Hinv | Hret] | Hid] ] _]; exists t1; (split; [exact Hne |]).
      - exact HG.
      - destruct Hinv as [f Hinv]. eapply ginv_G. exact Hinv.
      - destruct Hret as [f [ret Hret] ]. eapply gret_G. exact Hret.
      - unfold GId in Hid. subst s'. apply G_core_refl.
    Qed.

    Lemma valid_rg t : RGISimulationSet.RGISimulation.ValidRGI (R t) (G t) I t.
    Proof.
      constructor. intros s s' HR HI'. apply R_other_view in HR. split.
      - intros Hall ρ' π' Hposs'.
        destruct (ov_back _ _ _ HR _ (proj_elements _ _ _ t Hposs')) as (ρ & π & Hposs & Hfind).
        rewrite <- Hfind. exact (Hall _ _ Hposs).
      - intros Hall ρ π Hposs.
        destruct (ov_keep _ _ _ HR _ (proj_elements _ _ _ t Hposs)) as (ρ' & π' & Hposs' & Hfind).
        rewrite <- Hfind. exact (Hall _ _ Hposs').
    Qed.

    (** * The method triple *)

    Lemma no_error_write α v :
      ⊨ Pgood α v ==>> ANoError {| te_tid := α; te_ev := InvEv (cell_write' α v) |}.
    Proof.
      intros [σ0 Δ0] [[ρc Hf] [_ [Hin _] ] ]. simpl in *.
      apply no_error_family; [exact Hin |]. apply (inv_dom _ _ _ Hf). exact Hin.
    Qed.

    Lemma no_error_read α β Pre :
      ThreadDomain.contains D β ->
      (⊨ Pre ==>> I) ->
      ⊨ Pre ==>> ANoError {| te_tid := α; te_ev := InvEv (cell_read' β) |}.
    Proof.
      intros Hin HPI [σ0 Δ0] Hpre. destruct (HPI _ Hpre) as [ρc Hf]. simpl in *.
      apply no_error_family; [exact Hin |]. apply (inv_dom _ _ _ Hf). exact Hin.
    Qed.

    Lemma scanned_in_domain α v β remaining acc :
      ⊨ ScanInv α v (β :: remaining) acc ==>> ⌜ThreadDomain.contains D β⌝.
    Proof.
      intros s [_ [_ (done & Hsplit & _) ] ].
      unfold ThreadDomain.contains. rewrite Hsplit. apply in_or_app. right. left. reflexivity.
    Qed.

    Lemma scan_step_triple α v β remaining acc :
      [li_lts E, li_lts F, R α, G α, I, α] ⊢
        {{ ScanInv α v (β :: remaining) acc }}
        scan_step D acc β
        {{ fun acc' => ScanInv α v remaining acc' }}.
    Proof.
      unfold scan_step.
      eapply provable_vis_safe with
        (P' := ScanInv α v (β :: remaining) acc)
        (Q' := fun r => ScanInv α v remaining
                 (match rec_val r with Some x => set_add Nat.eq_dec x acc | None => acc end)).
      - intros s Hs. apply (no_error_read α β (ScanInv α v (β :: remaining) acc));
          [exact (scanned_in_domain _ _ _ _ _ _ Hs) | apply ScanInv_I | exact Hs].
      - apply ScanInv_I.
      - intros r. apply ScanInv_I.
      - apply stable_ScanInv.
      - intros r. apply stable_ScanInv.
      - apply quiet_inv_update. intros σ0 σ1 Δ0 Hq Hpre. eapply quiet_ScanInv; eauto.
      - intros r.
        apply (read_res_update α β (ScanInv α v (β :: remaining) acc)
          (fun r => ScanInv α v remaining
             (match rec_val r with Some x => set_add Nat.eq_dec x acc | None => acc end)));
          [apply ScanInv_I |].
        intros σ0 σ1 Δ0 r' Hq Hr Hpre.
        apply (quiet_ScanInv _ _ _ _ σ0 σ1 Δ0 Hq).
        pose proof (ScanInv_I _ _ _ _ _ Hpre) as HI.
        destruct Hpre as [Hw [Hcol (done & Hsplit & Hcov) ] ].
        split; [exact Hw |]. split.
        + intros x Hx. destruct (rec_val r') as [y |] eqn:Hry; [| apply Hcol; exact Hx].
          apply set_add_iff in Hx. destruct Hx as [-> | Hx]; [| apply Hcol; exact Hx].
          exists β. exact (read_result_val _ _ _ _ _ _ HI Hr Hry).
        + exists (done ++ β :: nil). split; [rewrite <- app_assoc; exact Hsplit |].
          intros Hin. apply in_app_or in Hin. destruct Hin as [Hin | [Heq | [] ] ].
          * specialize (Hcov Hin).
            destruct (rec_val r'); [apply set_add_iff; right |]; exact Hcov.
          * subst β. destruct Hw as [_ [_ [_ Hown] ] ].
            rewrite (read_result_own _ _ _ _ _ Hown Hr). simpl.
            apply set_add_iff. left. reflexivity.
      - intros r. apply provable_ret_safe; [apply ImplRefl | apply ScanInv_I | apply stable_ScanInv].
    Qed.

    Lemma scan_triple α v :
      [li_lts E, li_lts F, R α, G α, I, α] ⊢
        {{ ScanInv α v (ThreadDomain.threads D) (empty_set nat) }}
        scan D
        {{ fun acc => ScanInv α v nil acc }}.
    Proof.
      unfold scan.
      apply provable_foreach with (Inv := fun remaining acc => ScanInv α v remaining acc).
      - intros acc. apply provable_ret_safe; [apply ImplRefl | apply ScanInv_I | apply stable_ScanInv].
      - intros β remaining acc. apply scan_step_triple.
    Qed.

    Lemma start_scan α v st :
      ⊨ LoopInv α v st ==>> ScanInv α v (ThreadDomain.threads D) (empty_set nat).
    Proof.
      intros s [Hw _]. split; [exact Hw |]. split; [intros x [] |].
      exists nil. split; [reflexivity | intros [] ].
    Qed.

    Lemma scan_exit α v old acc :
      ⊨ ScanInv α v nil acc ==>> LoopInv α v (pair acc old).
    Proof.
      intros s [Hw [Hcol (done & Hsplit & Hcov) ] ].
      split; [exact Hw |]. split; [exact Hcol |]. simpl.
      apply Hcov. rewrite app_nil_r in Hsplit. rewrite <- Hsplit.
      destruct Hw as [_ [_ [HinD _] ] ]. exact HinD.
    Qed.

    Lemma loop_body_triple α v st :
      [li_lts E, li_lts F, R α, G α, I, α] ⊢
        {{ LoopInv α v st }}
        (if set_eqb (fst st) (snd st) then Break (fst st)
         else scan D p>= new => Continue (pair new (fst st)))
        {{ fun r => match r with
                    | inl st' => LoopInv α v st'
                    | inr l => Qpost α v l
                    end }}.
    Proof.
      destruct (set_eqb (fst st) (snd st)).
      - eapply provable_linstep with (P' := Qpost α v (fst st)).
        + apply Qpost_I.
        + apply stable_Qpost.
        + apply lin_res_update.
        + apply provable_ret_safe; [intros s Hs; exact Hs | apply Qpost_I | apply stable_Qpost].
      - eapply provable_seq with (Q' := fun acc => ScanInv α v nil acc).
        + eapply provable_conseq_weak_pre; [apply start_scan | apply scan_triple].
        + intros acc. apply provable_ret_safe;
            [apply scan_exit | apply LoopInv_I | apply stable_LoopInv].
    Qed.

    Lemma method_triple α v :
      [li_lts E, li_lts F, R α, G α, I, α] ⊢
        {{ P α v }} write_snapshot_impl D v α {{ Qpost α v }}.
    Proof.
      unfold write_snapshot_impl.
      eapply provable_vis with (P := Pgood α v) (P' := Pgood α v) (Q' := fun _ => Written α v).
      - intros s [Hg | Herr]; [left; exact Hg | right; apply ErrW_APError; exact (proj2 Herr) ].
      - apply no_error_write.
      - apply Pgood_I.
      - intros _. apply Written_I.
      - apply stable_Pgood.
      - intros _. apply stable_Written.
      - apply write_inv_update.
      - intros ret. destruct ret. apply write_res_update.
      - intros _.
        eapply provable_conseq_weak_pre with
          (P' := LoopInv α v (pair (set_add Nat.eq_dec v (empty_set nat)) (empty_set nat))).
        { intros s Hw. split; [exact Hw |]. split.
          - intros x Hx. simpl in Hx. destruct Hx as [-> | [] ]. exists α.
            exact (OwnCell_val _ _ _ (Written_I _ _ _ Hw) (proj2 (proj2 (proj2 Hw)))).
          - simpl. left. reflexivity. }
        apply provable_doloop_data with (Iloop := LoopInv α v) (Q := Qpost α v).
        + apply Qpost_I.
        + apply stable_Qpost.
        + intros st. apply loop_body_triple.
    Qed.

    (** * The initial state *)

    Lemma initial_rows_find (l : list tid) t :
      @TMap.find cell_row t (initial_rows CellObject l) =
      if in_dec Pos.eq_dec t l then Some (Idle (vinit RecP rec_init)) else None.
    Proof.
      induction l as [| t' l IH].
      - apply TMap.gempty.
      - destruct (Pos.eq_dec t' t) as [-> | Hne].
        + destruct (in_dec Pos.eq_dec t (t :: l)) as [_ | Habs];
            [| exfalso; apply Habs; left; reflexivity].
          exact (TMap.gss _ _ _).
        + assert (Hne' : t <> t') by (intros Heq; apply Hne; symmetry; exact Heq).
          refine (eq_trans (TMap.gso _ _ Hne') (eq_trans IH _)).
          destruct (in_dec Pos.eq_dec t l) as [Hin | Hnin];
            destruct (in_dec Pos.eq_dec t (t' :: l)) as [Hin' | Hnin']; try reflexivity.
          * exfalso. apply Hnin'. right. exact Hin.
          * exfalso. destruct Hin' as [Heq | Hin']; [exact (Hne Heq) | exact (Hnin Hin') ].
    Qed.

    Lemma initial_I : I (li_init E, li_init F, @TMap.empty lin_state).
    Proof.
      exists (@TMap.empty nat). constructor; cbn [σ Δ].
      - intros ρ π Hposs. inversion Hposs; subst. reflexivity.
      - intros t. rewrite TMap.gempty. unfold cell_val, cell_state.
        change (li_init E) with (initial_rows CellObject (ThreadDomain.threads D)).
        rewrite initial_rows_find. destruct (in_dec Pos.eq_dec t (ThreadDomain.threads D)); reflexivity.
      - intros t. unfold row_exists.
        change (li_init E) with (initial_rows CellObject (ThreadDomain.threads D)).
        rewrite initial_rows_find. unfold ThreadDomain.contains.
        destruct (in_dec Pos.eq_dec t (ThreadDomain.threads D)) as [Hin | Hnin].
        + split; [intros _; exact Hin | discriminate].
        + split; [intros Habs; exfalso; apply Habs; reflexivity | intros Hin; exfalso; exact (Hnin Hin) ].
      - intros t s. unfold cell_state.
        change (li_init E) with (initial_rows CellObject (ThreadDomain.threads D)).
        rewrite initial_rows_find. destruct (in_dec Pos.eq_dec t (ThreadDomain.threads D)).
        + intros H. injection H as <-. exact row_ok_init.
        + discriminate.
    Qed.

    (** * The layer *)

    Program Definition MWSSeqLock : layer_implementation_simulation E F :=
      {| li_impl := ws_impl D |}.
    Next Obligation.
      eapply SetLogic.soundness with (R := R) (G := G) (I := I).
      - exact valid_rg.
      - exact rg_compatible.
      - intros t f. destruct f as [v].
        exists (P t v), (Qpost t v). constructor.
        + apply ginv_P.
        + apply P_I.
        + apply stable_P.
        + intros ret. apply gret_I.
        + intros ret σ0 Δ0 Hq ρ π Hposs. exact (proj2 Hq _ _ Hposs).
        + apply method_triple.
      - apply initial_I.
    Defined.

    Definition MWSSeqLockLinearizable : layer_implementation_linearizability E F :=
      LISim2LILin MWSSeqLock.

  End Proof.
End WSSeqLockProof.
