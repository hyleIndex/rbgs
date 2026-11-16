# View-based (timestamped) specifications and proofs

Ported from XXXXXXX: the Rocq proofs of the exchanger, the try-stack, the elimination-backoff stack and the ticket SeqLock over TSO-style view specifications. The TR presents the exchanger in §[sec:vlhl-exchanger], the try-stack and the elimination-backoff stack in §[app:vlhl-eb-stack], and the ticket SeqLock in §[app:vlhl-ticket-seqlock].

## Files

| rbgs file | XXXXXXX source | Content |
|---|---|---|
| `ViewSpecs.v` | `examples/Specs.v` (only the modules below) | `CASRegTSOSpec`, a CAS register with a timeline `cas_mem : Time → A` and per-thread views `cas_view : tid → Time`. `TryStackSpec` and `StackSpec`. `SeqLockUnderlaySpec`: x, y and a ticket lock in one LTS, with per-thread, per-location views and a ghost owner. `SeqLock`, the overlay, with a scalar per-thread frontier. |
| `LegacyNotations.v` | (new) | XXXXXXX's assertion notations, see below |
| `ExchangerTSO.v` | `examples/Exchanger.v` | Exchanger over `VCASRegTSO` → `VExch` (SC), with the `Tail` adapter |
| `TryStackTSO.v` | `examples/TryStackTSO.v` | `OwnedMemTSOSpec`; try-stack over `VCASRegTSO ⊗ VMemTSO` → `VTryStack` (SC) |
| `SeqLockTSO.v` | `examples/seqlock.v` | SeqLock over `VSeqLockUL` → `VSeqLock` |
| `EBStackTSO.v` | `examples/EBStackTSO.v` | The EB stack tower: `E = EShared` → `Fmid = VTryStack ⊗ VExch` → `VStack`. **Changed from XXXXXXX:** the bottom was `ECombo` (`VComboTSO`, a hand-built global view over the three objects), with a hand-written bridge of about 980 lines to the tensor of the per-object views. It is now `EShared`, the three objects on one shared clock derived with `ViewLift` (`Pall`), and the bridge is a composition of generic simulations (about 50 lines; see `ViewLiftTensor.v`). Differences of the new bottom: one atomic phase for all three objects, where `VComboTSO` let calls on different objects overlap; and no counterpart of `VMemTSO`'s pending-state error. The proofs of the component and stack layers are unchanged. |

Not ported: XXXXXXX's `Exchangersc.v`, `TryStack.v` and `EBStackSC.v` (rbgs has its own SC proofs of these objects in `examples/Exchanger` and `examples/Stacks`), and the non-view modules of `Specs.v` (FAI, Lock, Reg, Ticket). `ViewSpecs.TryStackSpec` and `StackSpec` keep XXXXXXX's constructor shapes, which differ from those of `examples/Stacks/StackSpec.v`.

## Proof framework

The proofs use rbgs's unchanged SC simlin logic: `AssertionsSingle`, `RGILogic.soundness`, `TPSimulation.cal`. The view lives entirely in the LTS specifications of the underlays. Possibility states carry no timestamps.

## Changes from the XXXXXXX sources

Each ported file starts with a header comment that names its source. Apart from comments, the changes are limited to the following.

- **Imports:**
  - `Stdlib.*` paths;
  - `examples.Common.AtomicLTS`, which is identical to XXXXXXX's `AtomicLTS`;
  - `examples.Exchanger.ExchangerSpec`, which differs from XXXXXXX's only in its imports.
- **Assertion API:**
  - `Assertions` → `AssertionsSingle`;
  - `@Assertion _ _ VE VF` → `@Assertion (@ProofState _ _ VE VF)`;
  - `Build_ProofState` → `Build_ProofStateSingle`;
  - `Assertions.Conj` → `Logics.Conj`.
- **`ModuleImpl` argument order:** `li_impl t m` / `fun t m` → `li_impl m t` / `fun m t` (rbgs: `forall m, tid -> Prog`).
- **Notations:** `TryStackTSO.v`, `SeqLockTSO.v` and `EBStackTSO.v` import `LegacyAssertionNotations` instead of `Logics`. It restores XXXXXXX's parsing of `//\\` (level 40, left associative), `\\//`, `==>>` and `⊨`, over the same rbgs constants. rbgs makes `//\\` right associative, and the proof scripts destruct conjunction chains in the left-nested shape. `ExchangerTSO.v` builds with rbgs's notations unchanged.
- **Rocq 9.2:**
  - `Context {A : Type}` outside a section → `#[local] Parameter A : Type` (`EBStackTSO.v`). This is what Coq 8 did implicitly.
  - Two `replace … by exact Hfind` → `by exact (eq_sym Hfind)` (`EBStackTSO.v`).
  - One `apply ImplRefl` → `all: apply ImplRefl` (`SeqLockTSO.v`), because rbgs's `solve_conj_impl` already closes that goal.

- **Bottom of the EB stack** (`EBStackTSO.v`): `ECombo` / `VComboTSO` and its 980-line bridge are replaced by the derived `EShared` and generic simulations. This is a change of specification, not of proof scripts; see the table above.

`ViewSpecs.v`'s modules are identical in code to the corresponding modules of XXXXXXX's `Specs.v`.

## Assumptions

No `Admitted`, `admit` or `Axiom`. `Print Assumptions` on `ExchangerImpl.Mexchanger`, `TryStackTSOImpl.Mtrystack`, `SeqLockImpl.Mseqlock` and `EBStackTSOImpl.{components_correct_tensor, components_correct, ebstack_mid_correct, Mcomponents, MebstackMid}` shows three things:

- `eq_rect_eq` and `classic`, which come from the simlin framework;
- the abstract element type `A : Type`, declared as a `Parameter`: `ExchangerImplParam.A`, `TryStackTSOImplParam.A`, `EBStackTSOImpl.A`.

`SeqLockImpl.Mseqlock` has only the first two.

## ViewLift: views derived from a sequential specification (new)

The generic part lives in `models/view/` (and `models/simlin/RelaxedStamping.v`). It does not depend on `examples/`.

| File | Content |
|---|---|
| `models/simlin/AtomicLTS.v` | Moved from `examples/Common/AtomicLTS.v`, unchanged. The old file re-exports it, so existing imports keep working. |
| `models/view/UnderlayRefinement.v` | `cal_refine`: a forward simulation between underlay LTSs (steps, plus errors reflected) transfers any `TPSimulation` / `cal` proof to the refined underlay. `EBStackTSO.v` uses it, with T1, for its bottom layer. Simulations compose: `us_refl`, `us_trans`, and `us_tens` for tensors. `us_reach` transfers finite executions. |
| `models/view/ViewLift.v` | `ViewLift.VL P`: the timestamped LTS derived from `P = (spec, err, retro, dep, sync)` (definition below). Collapse (Thm. [thm:collapse] of the TR, see below): `vl_sim_by_sc` / `sc_sim_by_vl`, `cal_sc_to_view` / `cal_view_to_sc`. |
| `models/view/ViewLiftTensor.v` | T1, `shared_sim_by_tensor`: the shared-clock view of `P1 ⊗ P2` (with arbitrary cross-component dependencies) is simulated by `VL P1 ⊗ VL P2`. Corollary `cal_tensor_to_shared`. `PT_sync` / `PT_pres`: the collapse conditions carry over to the product. |
| `models/simlin/RelaxedStamping.v` | `rel_lin_iff_rhb_stamping`: `rel_lin` holds iff the operations can be stamped so that a legal witness is sorted by stamp and stamps increase along every `rhb` edge. The proof takes the stamp of an operation to be its position in the witness, so the stamps are chosen with the whole trace known, unlike those of `ViewLift`, which are fixed when an operation responds. The load-buffering futures trace of `ViewLiftOMCA.v` is relaxed linearizable for the instance `TPA` (`lb_rel_lin`), so it has such a stamping, and no blocking run of `ViewLift` over SC memory has the load-buffering outcome, for any tables (`no_lb`). Only the order of stamps matters (`stamped_witness_retime`, P2). |
| `models/view/PrefixView.v` | Prefix views (Def. [def:prefix-view] of the TR) on complete relaxed traces: program order `po_ok`, real time `rt_ok` and prefix witnesses `lin_h`; `view` has the first and the last, `view_rt` all three. `rel_lin_iff_view_rt` is Thm. [thm:view-rt]: for decidable call keys and a prefix-closed specification, a complete well-formed trace satisfies `rel_lin` iff it has a prefix view. `rel_lin_view_rt_chain`: the prefix witnesses form a chain of prefixes of one witness, so no operation is ever inserted below a justified one, and the direction from `rel_lin` needs no insertion property of the specification (view-based compatibility). `thm_I11_rt`: an implementation whose overlays have prefix views whenever its underlays do maps relaxed-linearizable underlays to relaxed-linearizable overlays, on complete executions. `counterexample_I11`, `s0_no_view_rt`: the real-time condition is essential, see below. `reg_not_compat_printed` / `reg_compat_fixed`: the register lacks the unrestricted insertion property `compat_printed` and has the own-thread one `compat_fixed`, which requires the inserted operation to overtake an operation of its own thread. |
| `models/view/ViewLiftAdequacy.v` | T2, Thm. [thm:viewlift-adequacy] of the TR, see below. |
| `models/view/ViewPossibility.v` | Thm. [thm:poss-sound] of the TR, see below. `poss_view_rt` / `poss_rel_lin`: a possibility run (concrete events interleaved with VT-Invoke / VT-Return steps) whose steps meet the premises RT, PO and Legal of Fig. [fig:vlhl-stamps] gives its complete well-formed concrete trace a prefix view, for any `ν` with `ν []`; the proof uses no insertion property of `ν`. `timeline_valid` / `timeline_view_rt` / `timeline_rel_lin`: for `ν = nu_P`, the `ViewLift` timeline rule discharges Legal. |
| `models/view/ViewLHL.v` | Prop. [prop:presentation-choice] of the TR, and VLHL over stamped traces, as the global simulation of `models/simlin/RelaxedGSim.v` with `VT` on both sides. `VT nu`: the LTS of stamped traces, the semantic counterpart of the VT rules of Fig. [fig:vlhl-stamps]; its state is a stamped trace, and a step appends one event (VT-Invoke / VT-Return) and keeps the stamping a prefix view. `vt_sound`, `vt_complete`: it is a sound presentation (complete traces are relaxed linearizable) and a complete one (every prefix of a complete relaxed linearizable trace is a trace). **P1**, `presentation_choice`: a global simulation over any complete underlay presentation and any sound overlay presentation proves relaxed linearizability over every underlay that implements `(νE, IE)`; neither presentation appears in the statement. `vlhl_sound`: the instance with `VT` on both sides. `VT0` (`VT` with `PrefixView.view` in place of `view_rt`, that is, without the real-time condition): complete (`vt0_complete`) and not sound (`vt0_not_sound`), so it serves as an underlay presentation. `complete_pres_enlarge`, `sound_pres_shrink`, `fsim_traces`: swapping presentations along trace inclusion. |
| `examples/View/ViewLiftCAS.v` | `VCASRegTSO` is bisimilar to `VL CASP`. Together with the collapse theorem, `cas_tso_to_sc` / `cas_sc_to_tso`: `cal` proofs over the hand-written TSO register and over the atomic SC CAS register transfer in both directions. |
| `examples/View/ViewLiftMem.v` | `VMemTSO` as `VL MemP`, where `mread` is retroactive and `malloc` / `mwrite` are appended and synchronizing. `sc_sim_by_tso`, `vl_sim_by_tso`: the SC memory and `VL MemP` are simulated by `VMemTSO`. `mem_tso_to_sc`, `mem_tso_to_vl`: `cal` transfer. The simulations run from the atomic memories to `VMemTSO`, which raises `error_mwrite_racy` on an invocation of `mwrite` while another thread's `mwrite` to the same location is pending; the errors of `SC MemP` and `VL MemP` (`AtomicLTS.AError`) arise in idle states. |
| `examples/View/EBStackViewLift.v` | `components_correct_sc`: the EB stack components over the atomic SC product, from `EBStackTSOImpl.components_correct` by the collapse theorem: every appended operation of `Pall` synchronizes (`Pall_sync`) and every retroactive one preserves the state (`Pall_pres`). |
| `examples/View/ViewLiftMultiWriter.v` | Two writers under TSO (`TP`: two locations, writes appended and not synchronizing, reads retroactive, only write→read of the other location unordered). Thread 1 writes `x`, thread 2 writes `y`, thread 3 reads `y = 1` then `x = 0`. `no_issue_order_run`: no run of `VL TP` has the writes in issue order. `reorder_run`, `reorder_canon`, `reorder_rel_lin`: the run with thread 2's write first exists, and its canonical trace, where thread 1's write overlaps thread 3's read of `x`, is relaxed linearizable. `issue_trace_not_rel_lin`: the trace where thread 1's write responds before thread 2's is invoked is not. `poss_run_rel_lin`: the overlapping trace via `ViewPossibility.timeline_rel_lin`, from a possibility run whose abstract responses form the run `reorder_R` of `VL TP`, in which the read of `x` returns 0 after the write of `x` has responded. |
| `examples/View/ViewLiftOMCA.v` | Prop. [prop:view-limits] of the TR: the runs of `ViewLift` over SC memory with two locations, reads retroactive and writes appended, in which each thread's operations respond in program order (`Merge`). `no_lb`: load buffering is not a run, for any dependency and synchronization tables (`TPd`). `no_2p2w`: 2+2W never ends in `x = 1, y = 1`, for any tables. Both are allowed by ARMv8. `n6_mp_inseparable`: when nothing synchronizes (`TPn d`), for every dependency table, if the x86-TSO test n6 is a run, so is message passing (forbidden by x86-TSO); `tso_no_n6`: the TSO table `tdep` rules n6 out. The cause is store forwarding. `lb_rel_lin`: for the instance `TPA`, whose table `cdep` orders exactly the same-location pairs and in which nothing synchronizes, load buffering as a futures trace is relaxed linearizable, verified by a timeline possibility run (`ViewPossibility.timeline_rel_lin`) with every write appended. |
| `examples/View/ViewLiftSeqLock.v` | `VSeqLockUL` is bisimilar to `VL SLP` (`tso_sim_by_vl`, `vl_sim_by_tso`). `seqlock_tso_to_vl` / `seqlock_vl_to_tso`, and `Mseqlock_vl` (the SeqLock proof over the derived underlay). `vl_stale_read`, `sc_no_stale_read`, `tso_stale_read`: the object is not SC (the stale read of Fig. [fig:viewlift-stale] of the TR). `stale_run`, `stale_canon`, `stale_rel_lin`: the run of the stale read and its canonical trace. |

**How `ViewLift.VL P` works.**

- The state is a timeline `Time → state`, each thread's past operations with their timestamps, a visibility floor and a horizon.
- A response of `m` by thread `t` at timestamp `h` requires `h > floor` and `h >` every earlier operation `o` of `t` with `dep o m`.
- **Retroactive operations** (`retro m = true`) read the timeline at `h` and must leave the state unchanged.
- **All other operations** are appended: `h > horizon`, and the timeline is overwritten from `h` on.
- **Synchronizing operations** (`sync m = true`) raise the floor to `h`.

Since state-changing operations are only ever appended, no view-based-compatibility side condition is needed.

**Collapse** (Thm. [thm:collapse] of the TR). If every appended operation synchronizes (`Hsync`) and every retroactive step of the specification leaves the state unchanged (`Hpres`), then `VL P` is bisimilar to the atomic SC LTS `SC P` (`vl_sim_by_sc`, `sc_sim_by_vl`): the floor always sits at or above the last state change, so every operation observes the current state. This covers `CASP` and `MemP`, but not `SLP`.

**T2 (`ViewLiftAdequacy.v`, Thm. [thm:viewlift-adequacy] of the TR).** A run of `VL P` is the sequence of its operations, each with the timestamp chosen at its response (`Run`).

- `run_rel_lin`: let `L` be any complete relaxed trace of the run's operations (`Del`) in which:
  - same-thread invocations keep the run order;
  - every response that precedes an invocation belongs to an operation that is smaller in (timestamp, run index) order.

  Then `L` is relaxed linearizable for the sequential specification `nu_P` of `P` and the semi-independence relation `dep = false`. The witness lists the operations in (timestamp, run index) order.
- `canon`, `canon_rel_lin`: every run has such a trace. Operations are invoked in run order, and each response immediately follows its invocation. The exception: if a later operation is timestamped strictly before it, the response is delayed to the end (`canon_prompt`).
- `canon_sync_prompt`: synchronizing operations are never delayed.
- `vl_exec_rel_lin`: every execution of `VL P` determines such a run, with the execution's responses in run order.

**SeqLock (`SLP`).**

- `rd` is retroactive. Every other operation is appended. Only `rel` synchronizes.
- `dep o (rd l)` holds exactly when `o` advances the thread's view of `l`. That excludes `wrt l'` for `l' ≠ l` (TSO's write-read reordering) and excludes `acq`.
- `acq` and `rel` read the lock at the thread's own view rather than at the current state. The invariant `k_stale` shows the two coincide whenever the step is enabled.
- `get_ticket` / `test_ticket` read above every view, so they are appended operations that leave the state unchanged.

**Assumptions.**

- Every theorem in these files, except the layer-level results of the last item, depends on `eq_rect_eq` at most, through `LTSSpec.ResEvInversion`, `inj_pair2` or `dependent destruction`.
- `cal_refine`, `rel_lin_iff_rhb_stamping`, `run_rel_lin`, `canon_rel_lin`, `canon_sync_prompt` and `ViewLiftSeqLock.tso_sim_by_vl` are closed. `PrefixView` and `ViewPossibility` depend on `eq_rect_eq` only.
- In `ViewLiftMultiWriter`, `no_issue_order_run`, `reorder_rel_lin` and `overlap_is_canon` are closed; `issue_trace_not_rel_lin` and `poss_run_rel_lin` depend on `eq_rect_eq` only.
- In `ViewLiftOMCA`, `no_lb`, `no_2p2w`, `n6_mp_inseparable` and `tso_no_n6` are closed; `lb_rel_lin` depends on `eq_rect_eq` only.
- The layer-level results over derived underlays also depend on the framework's `classic`: `EBStackTSOImpl.components_correct` and `Mcomponents` (over `VL Pall`), `EBStackViewLift.components_correct_sc` (over `SC Pall`) and `ViewLiftSeqLock.Mseqlock_vl` (over `VL SLP`). The first three also depend on the opaque element type `EBStackTSOImpl.A`.

**The real-time condition is essential (`PrefixView.v`, Part 2).** Condition (ii) of Def. [def:prefix-view] (`rt_ok`) gives an operation invoked after another has responded a larger stamp. Without it, a stamping may place an operation below an operation of another thread that has already responded. Counterexample to the transfer `thm_I11_rt` with `view` in place of `view_rt`:

- Take `M = {write(v) = E.wrt(v); read() = return 0}` over a register `E = F` whose reads may overtake earlier writes of the same thread.
- Every well-formed trace whose reads return 0 has a `view`, which meets conditions (i) and (iii) (`zero_reads_view`): stamp the reads below all writes. So the premise of `thm_I11_rt` holds with `view` in place of `view_rt`.
- The execution "thread 1 writes 1 and returns; afterwards thread 2 reads 0" has a relaxed linearizable underlay and an overlay `s0` that is not relaxed linearizable (`counterexample_I11`, `s0_not_rel_lin`), and condition (ii) rules out every stamping of `s0` (`s0_no_view_rt`).

With `rt_ok`, the transfer holds (`thm_I11_rt`), and the direction from `rel_lin` of Thm. [thm:view-rt] needs no view-based compatibility: its prefix witnesses grow at the end (`rel_lin_view_rt_chain`).

**Soundness of stamped possibilities (`ViewPossibility.v`, Thm. [thm:poss-sound] of the TR).** The proof uses no insertion property of `ν` (view-based compatibility).

- Part 1: if every step meets the local conditions (`ok`: premises RT and PO of Fig. [fig:vlhl-stamps], and the order of abstract and concrete events) and the side condition (`side`, premise Legal: the extended abstract trace has a timestamp-ordered witness), the complete well-formed concrete trace has a `view_rt` (`poss_view_rt`). Premise RT gives an abstract invocation a stamp above every operation that responded before its concrete invocation. Several pending operations per thread are allowed. The one hypothesis on `ν` is `ν []`.
- Part 2: if the abstract responses, with their stamps, form a run of `VL P`, the side condition holds at every step (`timeline_valid`). The witness is T2's incremental witness. So for every `ViewLift` parameter set the timeline rule discharges Legal: an operation is appended above every existing stamp unless it is retroactive, and a retroactive operation leaves the state unchanged.

**VLHL.** `models/view/ViewLHL.v` states VLHL semantically: `vlhl_sound` is the global simulation of `models/simlin/RelaxedGSim.v` with `VT` on both sides, an instance of `presentation_choice` (Prop. [prop:presentation-choice] of the TR). The ported XXXXXXX proofs are LHL derivations over blocking code (`RGILogic.soundness`).

## Underlays and overlays of the ported proofs

- **Hand-written and derived underlays.** `VCASRegTSO` and `VSeqLockUL` are bisimilar to `VL CASP` and `VL SLP`, and `VMemTSO` simulates `VL MemP`. The ported proofs are written against the hand-written specifications; `EBStackTSOImpl.Mcomponents` restates the component layer over `VL Pall`, `EBStackViewLift.components_correct_sc` over `SC Pall`, and `ViewLiftSeqLock.Mseqlock_vl` restates the SeqLock over `VL SLP`.
- **Observationally SC underlays.** `CASP` and `MemP` satisfy the hypotheses of the collapse theorem, so `cal` proofs over `VCASRegTSO` and `VMemTSO` transfer to the atomic SC register and memory (`cas_tso_to_sc`, `mem_tso_to_sc`).
- **A weak underlay.** `VL SLP` and `VSeqLockUL` reach a stale read that `SC SLP` excludes (`vl_stale_read`, `tso_stale_read`, `sc_no_stale_read`); the SeqLock proof holds over both (`Mseqlock`, `Mseqlock_vl`).
- **Overlays.** `VTryStack` and `VStack` are atomic specifications without timestamps, and `VExch` is the overlap-sensitive exchanger specification of `examples/Exchanger`. `VSeqLock` keeps a timestamp per thread; its stored pair and its results do not depend on these timestamps (`StepSeqLock`).
