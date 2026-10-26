(** * Two presentations of the ticket lock, and a record with a read-modify-write

    The lock of [TicketTowerSpecs] has two presentations here, both
    view-based and both with the sequential specification [tl_spec]:

    - [VLP TLC tl_probe] (presentation A): the lock with the dependency
      table induced by the TSO memory ([tl_dep]), where every [tacq] at
      [w] also records a probe: an earlier timestamp [e] such that the
      timeline is constant on [[e, w)], equal to the current state
      ([ViewLiftProbe.window]).  A later data read of the same thread need
      only be above the probe ([tl_probe tacq = tgt], and [tgt] orders data
      reads).  The ticket lock's proof uses it, with the probe at the
      acquirer's last spin read ([TicketTowerLockProbe]).
    - [VL TLCp] (presentation B): the lock without probes, where a data
      read is ordered after the reader's own [tacq] (acquire visibility).
      The SeqLock's proof uses it ([TicketTowerSeqLockRMW]).

    The two are one object: each simulates the other ([lock_A_sim_by_B],
    [lock_B_sim_by_A], instances of [ViewLiftProbeSim.probe_sim] and
    [plus_sim]).  The conditions of [ViewLiftProbeSim] hold because the
    only reads that the probe relaxes are data reads, which [tacq] does
    not change ([tl_comm]).

    [TLC] itself admits more: a holder may read data from before the last
    release, even a torn state, a trace that neither A nor B admits
    ([TicketTowerRMW.torn_TLC], [torn_not_B], [torn_not_A]).

    [RecT] is [TicketTowerSpecs.RecP] with one more appended operation,
    [ctick], which increments both fields: the record that a SeqLock with
    a read-modify-write writer implements (the writer reads the data under
    the lock and writes it back incremented).
    [TLCpm] is [TLCp] with the data of the last release as a ghost
    ([ViewLiftGhost.PG]), the presentation used inside the SeqLock proof. *)

Require Import Stdlib.PArith.PArith.
Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Lists.List.
Require Import models.EffectSignatures.
Require Import LinCCAL.
Require Import LTS.
Require Import models.simlin.AtomicLTS.
Require Import models.view.UnderlayRefinement.
Require Import models.view.ViewLift.
Require Import models.view.ViewLiftGhost.
Require Import models.view.ViewLiftProbe.
Require Import models.view.ViewLiftProbeSim.
Require Import examples.View.TicketTowerSpecs.

Module TicketTowerProbeSpecs.
  Import Reg LinCCALBase AtomicLTS ViewLift ViewLiftProbe ViewLiftProbeSim TicketTowerSpecs.

  (** ** The probe of an acquire is a read of the version *)

  Definition tl_probe (m : TOp) : option TOp :=
    match m with tacq => Some tgt | _ => None end.

  (** Presentation B: the probes folded into the dependency table. *)
  Definition TLCp : @Params ETL := Pplus TLC tl_probe.

  Lemma TLCp_dep o m : vl_dep TLCp o m = tl_dep o m || match o with tacq => tl_dep tgt m | _ => false end.
  Proof. destruct o; reflexivity. Qed.

  (** The only difference with [TLC]: a data read is ordered after an
      acquire. *)
  Lemma TLCp_dep_acq_dr l : vl_dep TLCp tacq (tdr l) = true.
  Proof. reflexivity. Qed.

  Lemma TLC_dep_acq_dr l : vl_dep TLC tacq (tdr l) = false.
  Proof. reflexivity. Qed.

  Lemma TLCp_nosync m : vl_sync TLCp m = false.
  Proof. reflexivity. Qed.

  (** ** The conditions of [ViewLiftProbeSim] *)

  Lemma tl_relaxed o m : relaxed TLC tl_probe o m = true -> o = tacq /\ exists l, m = tdr l.
  Proof.
    unfold relaxed. destruct o; simpl; try discriminate.
    destruct m; simpl; try discriminate. intros _. split; [reflexivity | eexists; reflexivity].
  Qed.

  Lemma tl_probe_app o q : tl_probe o = Some q -> vl_retro TLC o = false.
  Proof. destruct o; simpl; try discriminate. reflexivity. Qed.

  Lemma tl_comm o m : relaxed TLC tl_probe o m = true -> vl_retro TLC m = true /\
    forall s t0 r0 st t r, vl_spec TLC s t0 o r0 st -> vl_spec TLC s t m r s -> vl_spec TLC st t m r st.
  Proof.
    intros Hr. destruct (tl_relaxed _ _ Hr) as (-> & l & ->). split; [reflexivity|].
    intros s t0 r0 st t r Hacq Hdr. simpl in Hacq, Hdr |- *. destruct Hacq as (_ & ->).
    destruct Hdr as (-> & _). split; [|reflexivity]. destruct l; reflexivity.
  Qed.

  Lemma tl_closed o q m m2 : tl_probe o = Some q -> relaxed TLC tl_probe o m = true ->
    vl_dep TLC m m2 = true -> vl_retro TLC m2 = true -> vl_dep TLC o m2 = true \/ vl_dep TLC q m2 = true.
  Proof.
    intros Hq Hr _ Hm2. destruct (tl_relaxed _ _ Hr) as (-> & l & ->). simpl in Hq. injection Hq as <-.
    destruct m2; simpl in Hm2; try discriminate; [left | right]; reflexivity.
  Qed.

  (** ** The two presentations are one object *)

  (** Presentation A is simulated by presentation B: a client proved
      against [VL TLCp] runs over [VLP TLC tl_probe]. *)
  Theorem lock_A_sim_by_B :
    UnderlayRefinement.UnderlaySim (VL TLCp) (VLP TLC tl_probe) (ARel TLC tl_probe).
  Proof.
    apply probe_sim; [exact TLC_nosync | exact tl_probe_app | exact tl_comm | exact tl_closed].
  Qed.

  Theorem lock_B_sim_by_A :
    UnderlayRefinement.UnderlaySim (VLP TLC tl_probe) (VL TLCp) (ARel' TLC tl_probe).
  Proof. apply plus_sim. Qed.

  Lemma lock_init_AB : ARel TLC tl_probe (Idle (pinit TLC tl_init)) (Idle (vinit TLCp tl_init)).
  Proof. apply SRel_init. Qed.

  Lemma lock_init_BA : ARel' TLC tl_probe (Idle (vinit TLCp tl_init)) (Idle (pinit TLC tl_init)).
  Proof. apply PRel_init. Qed.

  (** ** The record with a tick *)

  Variant COp : Type := cwrite (a b : nat) | ctick | cread.

  Definition CAr (m : COp) : Type :=
    match m with cread => (nat * nat)%type | _ => unit end.

  Canonical Structure ECRec := {| Sig.op := COp; Sig.ar := CAr |}.

  Definition crec_spec (s : nat * nat) (t : tid) (m : COp) : CAr m -> nat * nat -> Prop :=
    match m as m0 return CAr m0 -> nat * nat -> Prop with
    | cwrite a b => fun _ s' => s' = (a, b)
    | ctick => fun _ s' => s' = (S (fst s), S (snd s))
    | cread => fun r s' => r = s /\ s' = s
    end.

  Definition RecT : @Params ECRec := {|
    vl_state := (nat * nat)%type;
    vl_spec := crec_spec;
    vl_err := fun _ _ _ => False;
    vl_retro := fun m => match m with cread => true | _ => false end;
    vl_dep := fun _ _ => true;
    vl_sync := fun _ => false;
  |}.

  Definition crec_init : nat * nat := (O, O).

  Lemma RecT_nosync m : vl_sync RecT m = false.
  Proof. reflexivity. Qed.

  (** Presentation B with the data of the last release as a ghost. *)
  Definition TLCpm : @Params ETL := ViewLiftGhost.PG TLCp rel_up.

  Lemma TLCpm_nosync m : vl_sync TLCpm m = false.
  Proof. reflexivity. Qed.
End TicketTowerProbeSpecs.
