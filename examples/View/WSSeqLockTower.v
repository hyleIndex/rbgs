Require Import models.EffectSignatures.
Require Import LinCCAL.
Require Import LTS.
Require Import Lang.
Require Import TPSimulationSet.
Require Import CompLin.
Require Import CompLinVComp.
Require Import CompLinLayer.
Require Import models.simlin.AtomicLTS.
Require Import models.view.ViewLift.

Require Import examples.Common.ThreadDomain.
Require Import examples.Common.IndexedFamilySpec.
Require Import examples.Common.IndexedFamily.
Require Import examples.Common.IndexedFamilyProof.
Require Import examples.WriteSnapshot.WriteSnapshotSpec.
Require Import examples.WriteSnapshot.WeakWriteSnapshotSpec.
Require Import examples.View.TicketTowerSpecs.
Require Import examples.View.TicketTowerLock.
Require Import examples.View.TicketTowerSeqLock.
Require Import examples.View.TicketTower.
Require Import examples.View.WSSeqLock.
Require Import examples.View.WSSeqLockProof.


(** * The write-snapshot over one ticket-lock SeqLock per thread, down to per-thread TSO timeline memories

    [ws_over_tso D]: compositional linearizability ([CompLin]) of

      write-snapshot (double collect)        WSSeqLockProof.MWSSeqLockLinearizable
        ▲ one view-based record per thread   IndexedFamilyProof.MPackIndexedFamily
        ▲ per thread: M_TL ▶ M_SL            TicketTower.tower_CompLin
      the tensor, over [D], of one TSO timeline memory per thread

    against the weak specification [WeakWriteSnapshotSpec] (which
    guarantees only the caller's own value and no unwritten value).  The
    three proofs meet at the interfaces [SetComponentLayer CellObject owner]
    (the record [VL RecP]) and [IndexedFamilyLayer D CellObject], and
    compose by [IndexedFamilyProof.compose_verified_indexed_family]
    (horizontal) and [LIVComp] (vertical).

    Axioms.  [ws_over_tso_CompLin] assumes, besides [eq_rect_eq] and
    [classic], [relational_choice] and [dependent_unique_choice] (from
    [IndexedFamilyProof.MPackIndexedFamily]) and
    [functional_extensionality_dep] (from the horizontal composition
    [LIHComp]); these come with the existing composition infrastructure.
    [MWSSeqLock] and [tower_CompLin] assume only [eq_rect_eq] and
    [classic].

    Memory model.  Each thread's SeqLock has its own memory, a separate
    copy of [MemHW]: its own [l_nxt], [l_own], [l_x], [l_y] on its own
    timeline.  The tensor relates no two copies, so the underlay is the
    TSO timeline model per object, with no ordering between the objects
    (in particular none between one thread's accesses to two SeqLocks).
    A run on one timeline holding all the locations only adds
    constraints, and should project to a run of the tensor.  Neither
    this projection nor the transfer of [ws_over_tso_CompLin] to such a
    shared memory is mechanized.  The transfer would also need a renaming
    from the tensor's tagged calls to per-owner locations, and a [CompLin]
    version of [UnderlayRefinement.cal_refine], which exists only for
    [cal].  The limitations of [MemHW] as a model of x86-TSO are those
    listed in [TicketTowerSpecs]. *)
Module WSSeqLockTower.
  Import LinCCALBase.
  Import TPSimulationSet.TPSimulation CompLinLayer.
  Import AtomicLTS ViewLift TicketTowerSpecs.
  Import IndexedFamilySpec IndexedFamilyImpl IndexedFamilyProof.
  Import WriteSnapshotSpec WeakWriteSnapshotSpec WSSeqLockImpl.

  (** The TSO timeline memory of one SeqLock. *)
  Definition L_mem : layer_interface :=
    {| li_sig := EHW; li_lts := VL MemHW; li_init := Idle (vinit MemHW hw_init) |}.

  (** The tower of one thread's record: [M_TL ▶ M_SL]. *)
  Definition cell_tower (owner : tid) :
      layer_implementation_linearizability L_mem (SetComponentLayer CellObject owner) :=
    @CompLin.Build_layer_implementation_linearizability L_mem (SetComponentLayer CellObject owner)
      (CompLinVComp.implVComp TicketTowerLock.M_TL TicketTowerSeqLock.M_SL)
      TicketTower.tower_CompLin.

  Section Compose.
    Context (D : ThreadDomain.t).

    Definition mem_tensor : layer_interface := TensorUnderlay (fun _ => L_mem) D.

    (** One record per thread, each implemented by its own tower. *)
    Definition cells_over_tso :
        layer_implementation_linearizability mem_tensor (IndexedFamilyLayer D CellObject) :=
      compose_verified_indexed_family D CellObject (fun _ => L_mem) cell_tower.

    Definition ws_over_tso :
        layer_implementation_linearizability mem_tensor (@WeakWriteSnapshotLayer.L nat D) :=
      LIVComp cells_over_tso (WSSeqLockProof.MWSSeqLockLinearizable D).

    Theorem ws_over_tso_CompLin :
      CompLin.CompLin (CompLin.li_impl ws_over_tso) (li_init mem_tensor)
        (li_init (@WeakWriteSnapshotLayer.L nat D)).
    Proof. exact (CompLin.li_correct ws_over_tso). Qed.

  End Compose.

End WSSeqLockTower.
