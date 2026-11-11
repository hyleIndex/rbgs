Require Import Stdlib.FSets.FMapPositive.
Require Import Stdlib.Relations.Relation_Operators Stdlib.Relations.Operators_Properties.
Require Import Stdlib.PArith.PArith.
Require Import Stdlib.Program.Equality.
Require Import Stdlib.Arith.PeanoNat.

Require Import coqrel.LogicalRelations.
Require Import models.EffectSignatures.
Require Import LinCCAL.
Require Import LTS.

(* IMPORTANT *)
(*    
    Convention for the transition relations of LTSs.

    When a single thread event can have several transitions,
    define the transitions in the following way:
    Variant Step : ... :=
    | rule_name params e:
        e = {| te_tid := t; te_ev := ev |} ->
        Step e s1 s2
    ...
    The event does not appear in the conclusion, so that
    inversion on the relation works, and the current
    automation applies to the relation.
*)

Module AtomicLTS.
  Import Reg.
  Import LinCCALBase.
  Import LTSSpec.
  
  Section AtomicLTS.
    Context {E : Op.t}.
    Context {StateE : Type}.
    Context (StepE : @ThreadEvent E -> StateE -> StateE -> Prop).

    Variant AState : Type :=
    | Idle (s : StateE) | Pending (s : StateE) (t : tid) (op : Sig.op E).

    Definition state (s : AState) : StateE := 
      match s with
      | Idle s => s
      | Pending s _ _ => s
      end.

    Variant AStep : ThreadEvent -> AState -> AState -> Prop :=
    | step_inv t op s1 s2
        (Hstep : StepE {| te_tid := t; te_ev := InvEv op |} s1 s2):
        AStep {| te_tid := t; te_ev := InvEv op |} (Idle s1) (Pending s2 t op)
    | step_res t op r s1 s2
        (Hstep : StepE {| te_tid := t; te_ev := ResEv op r |} s1 s2):
        AStep {| te_tid := t; te_ev := ResEv op r |} (Pending s1 t op) (Idle s2).

    (* atomic error *)
    Variant AError (error : @ThreadEvent E -> StateE -> Prop) : ThreadEvent -> AState -> Prop :=
    | aerror ev s
        (Herror : error ev s):
        AError error ev (Idle s).

    Definition VAE (error : ThreadEvent -> AState -> Prop) : @LTS E := {|
      State := AState;
      Step := AStep;
      Error := error;
    |}.
    
  End AtomicLTS.
  
End AtomicLTS.


