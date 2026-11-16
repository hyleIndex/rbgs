Require Import Stdlib.Lists.List.
Require Import Stdlib.Lists.ListSet.
Require Import Stdlib.Arith.PeanoNat.

Require Import models.EffectSignatures.
Require Import LinCCAL.
Require Import LTS.
Require Import Lang.
Require Import TPSimulationSet.
Require Import models.simlin.AtomicLTS.
Require Import models.view.ViewLift.

Require Import examples.Common.ThreadDomain.
Require Import examples.Common.IndexedFamilySpec.
Require Import examples.WriteSnapshot.WriteSnapshotSpec.
Require Import examples.WriteSnapshot.WeakWriteSnapshotSpec.
Require Import examples.View.TicketTowerSpecs.


(** * The write-snapshot object over one view-based SeqLock per thread

    The program is the double collect of [WriteSnapshotImpl]
    ([examples/WriteSnapshot/WriteSnapshot.v] on upstream master), with
    different cells; it is the write-snapshot client of
    Fig. [fig:overview-composition] of the paper.

      write_snapshot(v):
        M[α].write(1, v);
        new <- {v}; old <- ∅;
        while (new ≠ old) {
          old <- new; new <- ∅;
          for each thread α_i in Υ:
            (f, x) <- M[α_i].read();
            if f ≠ 0 then new <- new ∪ {x}
        };
        return new

    Cells.  [M[α]] is a SeqLock record ([TicketTowerSpecs.RecP] lifted by
    [ViewLift]): [rwrite a b] is appended to the cell's timeline, [rread]
    is retroactive and may return any record of the timeline above the
    reader's own earlier operations on that cell, and nothing
    synchronises.  One record per thread comes from [IndexedFamilySpec];
    the records are independent [ViewLift] instances, with no order
    between one thread's operations on two different cells.  So a read of
    another thread's cell may return a record older than the last write,
    in particular the initial one, even when that write responded before
    the reader invoked.  [TicketTower.tower_CompLin] implements each record
    by a ticket-lock SeqLock over its own copy of the TSO timeline memory
    ([WSSeqLockTower]).

    Encoding.  The record holds a flag and a value.  The initial record
    [(0, 0)] is the paper's ⊥; [write(v)] writes [(1, v)]; a record read
    with flag [0] adds nothing ([rec_val]).  Values are [nat] because the
    record is.  Only the owner writes its cell, once per invocation.  As
    long as no thread invokes twice (a second invocation is an error of
    the specification), a cell holds at most one value besides ⊥.

    Specification.  Over these cells the module is linearizable
    ([CompLin]) against the weak specification [F] ([WSSeqLockProof]):
    the response contains the caller's own value and no unwritten value.
    The proof linearizes the response at the loop exit with the
    collected set, independently of the test [new = old].  The cells
    separate the two specifications: for the two-thread domain [D2] and
    two different values, the module is not linearizable against the
    strong specification [F_strong], already on a sequential history ([WSSeqLockNotStrong.ws_seqlock_not_strong],
    [ws_seqlock_not_strong_seq]). *)
Module WSSeqLockImpl.
  Import LinCCALBase.
  Import LTSSpec.
  Import Lang.
  Import TPSimulationSet.TPSimulation.
  Import AtomicLTS.
  Import ViewLift.
  Import TicketTowerSpecs.
  Import IndexedFamilySpec.
  Import WriteSnapshotSpec.
  Import WeakWriteSnapshotSpec.
  Import (coercions, canonicals, notations) Sig.

  Open Scope prog_scope.

  (** One view-based SeqLock record per thread, all starting at [(0, 0)]. *)
  Definition CellObject : IndexedObject ERec :=
    {|
      component_state := State (VL RecP);
      component_step := fun _ => Step (VL RecP);
      component_error := fun _ => Error (VL RecP);
      component_init := fun _ => Idle (vinit RecP rec_init)
    |}.

  (** The value a record stands for: [None] for ⊥. *)
  Definition rec_val (r : nat * nat) : option nat :=
    match r with
    | (O, _) => None
    | (S _, x) => Some x
    end.

  Section Impl.
    Context (D : ThreadDomain.t).

    Definition E : layer_interface := IndexedFamilyLayer D CellObject.

    (** The weak specification, and the strong one for comparison. *)
    Definition F : layer_interface := @WeakWriteSnapshotLayer.L nat D.
    Definition F_strong : layer_interface := @WriteSnapshotLayer.L nat D.

    (** [M[owner].read()] and [M[owner].write(1, v)]. *)
    Definition cell_read (owner : tid) : Sig.op (li_sig E) :=
      @indexed_call ERec owner rread.

    Definition cell_write (owner : tid) (v : nat) : Sig.op (li_sig E) :=
      @indexed_call ERec owner (rwrite 1 v).

    Definition subset_b (s1 s2 : set nat) : bool :=
      forallb (fun x => set_mem Nat.eq_dec x s2) s1.

    Definition set_eqb (s1 s2 : set nat) : bool :=
      subset_b s1 s2 && subset_b s2 s1.

    (** One step of the scan: read the record of [owner] and add its value,
        if any, to the set collected so far. *)
    Definition scan_step (acc : set nat) (owner : tid) :
        Prog (li_sig E) (set nat) :=
      cell_read owner >= r =>
      Ret (match rec_val r with
           | Some x => set_add Nat.eq_dec x acc
           | None => acc
           end).

    Definition scan : Prog (li_sig E) (set nat) :=
      ForEach ThreadDomain.threads D From (empty_set nat) Using scan_step.

    (** The loop state is [(new, old)]. *)
    Definition write_snapshot_impl (v : nat) (actor : tid) :
        Prog (li_sig E) (list nat) :=
      cell_write actor v >= _ =>
      From (pair (set_add Nat.eq_dec v (empty_set nat)) (empty_set nat))
      Do { st =>
        if set_eqb (fst st) (snd st) then
          Break (fst st)
        else
          scan p>= new =>
          Continue (pair new (fst st))
      } Loop.

    Definition ws_impl : ModuleImpl (li_sig E) (li_sig F) :=
      fun op =>
        match op with
        | write_snapshot v => write_snapshot_impl v
        end.

  End Impl.

End WSSeqLockImpl.
