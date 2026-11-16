# Relaxed Linearizability: Artifact Guide

This repository contains the Rocq development of the paper *Relaxed Linearizability: A Correctness Condition for Concurrent Objects under Relaxed Consistency* and of its technical report (TR).
The claim map at the end of this guide maps 258 results of the paper and the TR, in paper order, to their files, theorem names and axioms.
One build, `make examples/ArtifactChecks.vo`, checks that every theorem in the map exists and prints the axioms of each.
The development contains no admitted proof.

## What the development proves

RLHL, the relaxed linearizability Hoare logic, is sound.
Take RLHL derivations for the methods of a module, and the remaining RLHL hypotheses on the invariant, rely and guarantee (the Rocq form of Thm. G.2).
Together they yield the thread-pool simulation.
Let the module run over EI(ν_E), the effect-at-invocation presentation of any generated sequential specification ν_E.
Then every overlay trace is a trace of the forwarding implementation over EI(ν_F), and every complete trace is relaxed-linearizable to ν_F under the overlay relation I_F (Cor. G.4).

With RLHL, Rocq verifies the SeqLocks of Fig. 4 as one module.
Each SeqLock runs the ticket lock inline, over its own local release-acquire (LRA) memory with fetch-and-add, and has one writer thread.
Every complete trace is relaxed-linearizable to the atomic pair specification under every overlay relation I_F ⊇ I_×, where I_× relates every pair of calls on different SeqLocks.
Each LRA memory forbids load buffering, yet two such SeqLocks admit it in a complete module execution.
The guarded LB client never yields the out-of-thin-air outcome over the SeqLock module.
The write-snapshot client of Fig. 4 composes vertically with the SeqLock module, given one inclusion that the TR proves on paper (§6.5, App. K).
RLHL also verifies three more case studies: the two-location counter, which admits load buffering (§6.4, App. H); the seqcount SeqLock over coherent memory with barriers (App. G); and the weak Herlihy–Wing queue over registers with read-modify-write operations (App. I).

VLHL proofs compose the ticket lock, the SeqLock and the write-snapshot client of Fig. 4 into a compositionally linearizable implementation of the weak write-snapshot specification, for every thread domain.
They run down to one timeline memory per thread with the store-to-load relaxation of TSO (§6.2, §6.3, App. N).
Over view-based specifications, VLHL also verifies the exchanger, the try-stack, both certified layers of the elimination-backoff stack, and the ticket SeqLock (App. O).

The theory includes the window-composition theorem for every underlay transition system (Thm. C.4) and the dependency soundness of the module semantics (Prop. 4.4, Lemmas D.2 and D.3).
It characterizes relaxed linearizability of complete traces by prefix views, and it proves ViewLift adequacy and collapse (App. O).
For buffered memory with store forwarding, it proves the declarative characterization (Thm. F.32), the trace equality with the read/write x86-TSO machine (Prop. F.16), the containment in ARMv8 under the strengthened global test (Prop. F.40), and the containment in RC11's coherence axiom (Prop. F.41).

The Rocq kernel checks every result in the claim map, and `Print Assumptions` lists its axioms.
The baseline axioms are `classic` and `eq_rect_eq`.
141 of the 258 checked results are closed; the checked results are theorems and the definitions that the TR cites.

## Building

The development builds with Rocq 9.2.0 and Stdlib 9.2.0; `rocq-rbgs.opam` lists the opam packages.
From the root of the development, the steps of `README.mdwn` are:

```bash
opam switch create . --repositories=default,rocq-released=https://rocq-prover.org/opam/released
eval $(opam env)
./configure    # configures and builds coqrel, then generates the Makefile
make -j8       # builds the whole development, examples/ArtifactChecks.v included
```

With eight jobs, `./configure` and `make` take about three minutes.

## Checking everything at once

`examples/ArtifactChecks.v` requires the files of every result in the claim map and checks each result in paper order.
It runs 300 checks of 258 results, because a result cited in several places in the paper and the TR is checked at each of them.
`make -j8` builds it with the rest of the development.
To check the claim map without the full build, run:

```bash
make examples/ArtifactChecks.vo
```

Building it checks that every theorem named in the claim map exists under its fully qualified name.
For each check, the output prints `Constant` and the fully qualified name, then a line with the shorter name, and then the output of `Print Assumptions`: either `Closed under the global context` or the list of axioms.
After a build, `make` has nothing left to do, and this command prints the report:

```bash
coqc -R coqrel coqrel -R structures structures -R models models -R examples examples \
     -R interfaces interfaces -R memory memory examples/ArtifactChecks.v
```

**Axiom baseline.** The baseline axioms are `Classical_Prop.classic` and `Eqdep.Eq_rect_eq.eq_rect_eq`.
Of the 258 results, 141 are closed, 38 use `eq_rect_eq` alone, 36 use `classic` alone, and 35 use both.
Two groups of results list more:

- the exchanger, the try-stack and the elimination-backoff stack are proved over an abstract element type `A : Type`, declared as a `Parameter` (`ExchangerTSO.ExchangerImplParam.A`, `TryStackTSO.TryStackTSOImplParam.A`, `EBStackTSO.EBStackTSOImpl.A`); seven results list it, five of them together with `classic` and `eq_rect_eq`;
- `WSSeqLockTower.ws_over_tso_CompLin`, the composed write-snapshot tower, also uses `RelationalChoice.relational_choice`, `ClassicalUniqueChoice.dependent_unique_choice` and `FunctionalExtensionality.functional_extensionality_dep`, which the family and composition libraries use.

Every axiom that any result uses is in this list.

## Layout

| Directory | Contents |
| --- | --- |
| `models/simlin/` | module semantics, the Rocq thread-pool simulation, RLHL and its soundness, LHL |
| `models/view/` | prefix views, ViewLift, stamped possibilities, presentation choice |
| `examples/Relaxed/` | horizontal composition and the RLHL case studies (counter, SeqLocks, write-snapshot client); `RelaxedHoareSLTK*.v` holds the SeqLocks of Fig. 4; `WHWQ/` holds the weak Herlihy–Wing queue |
| `examples/View/` | the VLHL case studies: ticket lock, SeqLock and write-snapshot towers, exchanger, stacks, ticket SeqLock, ViewLift instances |
| `memory/` | buffered memory cells with store forwarding, the declarative characterization, x86-TSO, RC11 and ARMv8 |
| `examples/ArtifactChecks.v` | the axiom report for every result below |

## Claim map

Entries follow the paper: the main text first, then the appendices of the TR.
Each entry gives the result's place in the paper (the section heading, and the TR number and LaTeX label of the result where it has them), the file, the theorem names in that file, and the axioms printed by `examples/ArtifactChecks.v`.
*Prefix inclusion* means that every overlay trace, complete or not, is an overlay trace of the forwarding implementation run over the abstract transition system of the Rocq form (EI(ν_F) unless the entry names another); for EI(ν_F), Cor. B.35 of the TR places these traces in ν_F;copycat.
In the Axioms column, `none` means `Closed under the global context`; when the theorems of an entry use different axioms, the axiom sets follow the order of the theorems, separated by semicolons.
`classic` is `Classical_Prop.classic`, `eq_rect_eq` is `Eqdep.Eq_rect_eq.eq_rect_eq`, and `A` is the element type named above.
Theorem names are given inside their file: the file's main module, named like the file, is left out, and a prefix such as `Instances.`, `CounterXYZ.` or `ExchangerImpl.` names a module inside the file.
`examples/ArtifactChecks.v` gives every fully qualified name.

### Main paper

#### §2.3 Compositionality (`sec:overview:composition`)

| Paper | File | Theorems | Axioms |
| --- | --- | --- | --- |
| SeqLocks over local memories: the SeqLocks of Fig. 4, with the ticket lock inlined, verified as one RLHL module; each runs over its own LRA memory with fetch-and-add and has one writer thread; every complete trace is relaxed-linearizable to the atomic pair specification under every I_F ⊇ I_× (details in §6.5, App. K) | `examples/Relaxed/RelaxedHoareSLTKRead.v` | `sltk_main`, `sltk_rel_lin` | none; `classic`, `eq_rect_eq` |
| Two SeqLocks side by side admit LB (Fig. 1) in a complete module execution | `examples/Relaxed/RelaxedHoareSLTKExec.v` | `lbx_exec` | none |
| The guarded LB client never yields the OOTA outcome over the SeqLock module | `examples/Relaxed/RelaxedHoareSLTKOOTA.v` | `oota_client_no_oota_tk` | `classic` |
| The write-snapshot client of Fig. 4 composes vertically with the SeqLock module, with thread i writing SeqLock i: for every number of threads and every overlay relation, every trace of the composite, complete or not, is a trace of the forwarding implementation over the weak specification; the composition has one hypothesis, an inclusion that matches the first inclusion in the proof of Thm. B.34 of the TR, which the TR proves | `examples/Relaxed/RelaxedHoareSLTKOOTA.v` | `ws_over_sltk_of_absorb` | `classic` |
| The VLHL layers of Fig. 4 compose over timeline memory with the store-to-load relaxation of TSO: the ticket lock and the SeqLock, and the write-snapshot client on top, for every thread domain (§6.2, §6.3) | `examples/View/TicketTower.v` | `tower_CompLin` | `classic`, `eq_rect_eq` |
|  | `examples/View/WSSeqLockTower.v` | `ws_over_tso_CompLin` | `classic`, `eq_rect_eq`, `relational_choice`, `dependent_unique_choice`, `functional_extensionality_dep` |

#### §3 Relaxed Object Specifications (`sec:trace`)

| Paper | File | Theorems | Axioms |
| --- | --- | --- | --- |
| Ex. 3.12 (`example:weaker-queue-spec`): every complete trace of the WHW queue over RC registers has a FIFO witness under I_Q (Thm. I.1) | `examples/Relaxed/WHWQ/WHWQTop.v` | `whw_rel_lin` | `eq_rect_eq` |
| Ex. 3.15 (`ex:local-ra`): the tensor of LRA memories, one per SeqLock, extended with fetch-and-add (§K.1) and encoded as one signature; its relation is I_RA within each SeqLock and relates every pair of calls on different SeqLocks | `examples/Relaxed/RelaxedHoareSLTKProg.v` | `sindep_lra_tensor` | none |
| §3.6 (`sec:trace:general-memory`): Rocq checks the declarative characterization of buffered memory (Thm. F.32), the trace equality of its TSO instance with the read/write x86-TSO machine (Prop. F.16), the containment in ARMv8 under the strengthened global test (Prop. F.40) and the containment in RC11's coherence axiom (Prop. F.41) | `memory/Equivalence.v` | `declarative_characterization` | `classic` |
|  | `memory/TSO.v` | `tso_traces` | none |
|  | `memory/ARM.v` | `arm_containment` | `classic` |
|  | `memory/RC11.v` | `rc11_containment` | `classic` |

#### §4 Relaxed Object Implementations (`sec:imp`)

| Paper | File | Theorems | Axioms |
| --- | --- | --- | --- |
| Prop. 4.4 (`prop:impl-dependencies`): every emitted invocation follows the responses named in its tag, and no earlier invocation of its thread that it overtakes forms with it a pair outside I (Lemmas D.2, D.3) | `models/simlin/RelaxedModuleSemantics.v` | `module_dependency_soundness`, `select_frontier_tagged_split` | none |

#### §5 Implementation Composition (`sec:rlx-lin`)

| Paper | File | Theorems | Axioms |
| --- | --- | --- | --- |
| Horizontal composition by windows, for components with sequential specifications, over every underlay transition system (Thm. C.4) | `examples/Relaxed/WindowLink.v` | `window_link` | none |

#### §6 Verifying Implementations (`sec:impl-veri`)

| Paper | File | Theorems | Axioms |
| --- | --- | --- | --- |
| §6.1 (`sec:view-models`): each ViewLift run yields a relaxed trace with the same completed operations and results, relaxed-linearizable under I (Thm. O.3) | `models/view/ViewLiftAdequacy.v` | `vl_exec_rel_lin` | `eq_rect_eq` |
| §6.2 (`sec:vlhl-writesnapshot`): LHL soundness (Thm. N.1), and its form over sets of possibilities, which the client proof uses; the write-snapshot client is compositionally linearizable to the weak specification, and Rocq separates it from the strong specification over independent SeqLocks | `models/simlin/RGILogic.v` | `soundness` | `classic`, `eq_rect_eq` |
|  | `models/simlin/RGILogicSet.v` | `RGILogic.soundness` | `classic`, `eq_rect_eq` |
|  | `examples/View/WSSeqLockProof.v` | `MWSSeqLockLinearizable` | `classic`, `eq_rect_eq` |
|  | `examples/View/WSSeqLockNotStrong.v` | `ws_seqlock_not_strong` | `eq_rect_eq` |
| §6.3 (`sec:logic-cases`): the SeqLock and the ticket lock, and their composition from timeline memory to the view-based SeqLock record | `examples/View/TicketTowerSeqLock.v` | `M_SL_plain` | `classic`, `eq_rect_eq` |
|  | `examples/View/TicketTowerLock.v` | `M_TL_plain` | `classic`, `eq_rect_eq` |
|  | `examples/View/TicketTower.v` | `tower_CompLin` | `classic`, `eq_rect_eq` |
| §6.4 (`sec:rlhl-summary`): the two-location counter over coherent memory with fetch-and-add has RLHL derivations, from the generic derivation of forwarding modules; every complete trace is relaxed-linearizable under I_xy, which lets calls on different counters reorder; both reads return 1 in a complete execution (Thm. H.2, Prop. H.1) | `models/simlin/RelaxedHoareInherit.v` | `ren_provable` | none |
|  | `examples/Relaxed/RelaxedHoareCounterXY.v` | `cxy_rlhl2`, `cxy_rel_lin`, `lb_exec` | none; `classic`, `eq_rect_eq`; none |
| §6.5 (`sec:rlhl-lra`): the SeqLocks of Fig. 4, with the ticket lock inlined, over local release-acquire memory with fetch-and-add; for every I_F ⊇ I_×: the RLHL hypotheses, prefix inclusion, and relaxed linearizability of every complete trace to ν_SL under I_F; when SeqLocks 1 and 2 have different writer threads, LB is a complete module execution, relaxed-linearizable under I_×, and the untagged copy of the guarded LB client yields the OOTA outcome over the module; the guarded client never yields it; the write-snapshot client over EI(ν_SL), for every number of threads and every overlay relation: RLHL hypotheses and prefix inclusion into the weak specification; with two threads, a complete trace in which two overlapping callers return {a} and {b}, which the strong specification forbids; the same prefix inclusion over the SeqLock module, given one inclusion that matches the first inclusion in the proof of Thm. B.34 of the TR, which the TR proves (App. K) | `examples/Relaxed/RelaxedHoareSLTKRead.v` | `sltk_main`, `sltk_complin`, `sltk_rel_lin` | none; `classic`; `classic`, `eq_rect_eq` |
|  | `examples/Relaxed/RelaxedHoareSLTKExec.v` | `lbx_exec`, `lbx_rel_lin_slx` | none |
|  | `examples/Relaxed/RelaxedHoareSLTKOOTA.v` | `oota_client_no_oota_tk`, `cond_client_oota_tk` | `classic`; none |
|  | `examples/Relaxed/RelaxedHoareWSLRAProof.v` | `ws_main`, `ws_complin` | none; `classic` |
|  | `examples/Relaxed/RelaxedHoareSLTKOOTA.v` | `ws_over_sltk_of_absorb` | `classic` |
|  | `examples/Relaxed/RelaxedHoareWSLRAComp.v` | `ws_not_strong` | none |

### Technical report

#### App. B Copycat, Relaxed Linearizability, and Possibilities (`app:copycat`)

| Paper | File | Theorems | Axioms |
| --- | --- | --- | --- |
| Thm. B.7 (`thm:copycat-char`), direction ⇒: every complete trace of the forwarding implementation over EI(ν) is relaxed-linearizable to ν | `models/simlin/RelaxedHoareCompLinSpec.v` | `cc_rel_lin` | `classic`, `eq_rect_eq` |
| §B.4 (`app:composition-proofs`): semantic layering, and every trace of a module over V is a trace of the module over the copycat run over V, for every underlay transition system V | `models/simlin/RelaxedHoareLayer.v` | `modlts_trlts` | none |
|  | `models/simlin/RelaxedHoareAbsorb.v` | `unabsorb` | none |
| §B.5.1 (`app:possibility-rocq`): the Rocq thread-pool simulation and its soundness | `models/simlin/RelaxedHoareCompLinSpec.v` | `cc_gsim` | `classic` |
|  | `models/simlin/RelaxedGSim.v` | `gsim_rel_lin`, `TValid`, `transfer` | `eq_rect_eq`; none; `eq_rect_eq` |
|  | `models/simlin/RelaxedHoareSpec.v` | `ei_hvf` | none |
|  | `models/simlin/RelaxedHoareCompLinSpec.v` | `gsim_rel_lin_traces` | `eq_rect_eq` |
| §B.6 (`app:future-sim`): EI(ν) is a sound presentation of ν on complete traces | `models/simlin/RelaxedHoareSpec.v` | `ei_sound_pres` | none |

#### App. C Implementation Composition (`app:composition-details`)

| Paper | File | Theorems | Axioms |
| --- | --- | --- | --- |
| Thm. C.4 (`thm:window-composition`): window composition, for every underlay transition system V_E; its ordering-table form | `examples/Relaxed/WindowLink.v` | `window_link` | none |
|  | `examples/Relaxed/WindowLinkTable.v` | `window_link_table` | none |
| §C.2 (`app:horizontal-rule`): mode inheritance is necessary (store buffering, every other hypothesis holds) | `examples/Relaxed/WindowComposition.v` | `Necessity.fence_claim_fails` | none |
| §C.2: lock-bracketed components, at the witness level and at the module level; SB and IRIW are impossible on two lock-protected registers, with a non-vacuity witness; lock-bracketed components do not meet the compatibility condition of Def. 5.4 when their acquires have mode at most rfence, the first exactly rfence, and their release has mode at most lfence; for two lock-protected registers, no overlay relation and no choice of overlay modes meets it | `examples/Relaxed/BracketedComposition.v` | `bracketed_composition` | none |
|  | `examples/Relaxed/BracketedLink.v` | `bracketed_link` | none |
|  | `examples/Relaxed/BracketedComposition.v` | `SB.sb_forbidden`, `IRIW.iriw_forbidden`, `SB.sb_hypotheses_satisfiable`, `bracketed_not_compatible`, `lock_registers_not_compatible` | none |
| §C.2: the COH SeqLock module, composed with a register, an instance of the ordering-table form, for every underlay V_E | `examples/Relaxed/SeqLockModule.v` | `seqlock_module_rel_lin` | none |

#### App. D Details of the Annotated Implementation Semantics (`app:implementation-details`)

| Paper | File | Theorems | Axioms |
| --- | --- | --- | --- |
| Lemmas D.2 (`lem:wsc-dep`), D.3 (`lem:wsc-indep`), §D.6: every execution of the tagged module semantics respects the dependencies, for every underlay transition system | `models/simlin/RelaxedModuleSemantics.v` | `module_dependency_soundness`, `select_frontier_tagged_split` | none |

#### App. F Memory Cells with Store Forwarding (`sec:mem`)

| Paper | File | Theorems | Axioms |
| --- | --- | --- | --- |
| Lemma F.3 (`mem:lem:shape`), Cor. F.4 (`mem:cor:pre`); the instance relations of Def. F.2 | `memory/Cell.v` | `Instances.RC_shape_WR`, `Instances.RC_shape_RR`, `Instances.RC_shape_RW`, `Instances.RC_shape_WW`, `Instances.RC_shape_same_loc` | none |
|  | `memory/Consequences.v` | `pre0_iff` | `classic` |
|  | `memory/Cell.v` | `Instances.TSO_indep_iff`, `Instances.PSO_indep_iff` | none |
| Lemma F.8 (`mem:lem:book`), Prop. F.10 (`mem:prop:contract`) | `memory/Cell.v` | `bookkeeping`, `flush_enabled_iff`, `contract_prefix` | none |
| Prop. F.11(b) (`mem:prop:instances`): under the TSO contract, when each thread issues its writes in increasing handle order, a flush publishes the head of the pending queue; the backward simulation step matches each flush of the machine with a flush of the cell | `memory/TSO.v` | `flush_head`, `TSO_no_WW`, `step_backward`, `pend_sorted` | none |
| Defs. F.13 (`mem:def:tensor`), F.14 (`mem:def:model`): the memory tensor, its projection heredity and grouping independence; V[Locs] is the complete, globally atomic part of the tensor | `memory/Tensor.v` | `tens`, `contract_proj_closed`, `tens_assoc`, `V_big`, `memory_tensor` | none |
|  | `memory/Litmus.v` | `MP.hidden_tensor_is_not_a_product` | `classic` |
| Prop. F.16 (`mem:prop:tso`): trace equality: the traces of the TSO instance of buffered memory in which each thread issues its writes in increasing handle order, with handles erased, are exactly the traces of the read/write x86-TSO machine | `memory/TSO.v` | `tso_traces` | none |
| Lemmas F.24 (`mem:lem:handleorder`), F.25 (`mem:lem:complete`) | `memory/Extraction.v` | `handle_ordered`, `completion` | none |
| Lemma F.27 (`mem:lem:extract`): extraction of an oMCA-consistent witness | `memory/Extraction.v` | `wx_wf`, `wx_consistent`, `extraction` | `classic` |
| Lemma F.28 (`mem:lem:realize`): every consistent witness yields a trace of buffered memory that presents the candidate and respects the required order | `memory/Realization.v` | `realization` | `classic` |
| §F.7 (`sec:mem:decl`): consequences (C1)-(C3) of (D1); (D1) as one acyclicity condition | `memory/Consequences.v` | `po_loc_mo`, `rfi_po_loc`, `moi_po_loc`, `po_loc_read_src`, `rbi_po_loc` | none; none; none; `classic`; `classic` |
|  | `memory/Declarative.v` | `Decl.D1_per_loc` | none |
| Thm. F.32 (`mem:thm:decl`): the declarative characterization, for every candidate and admissible pre, with its RC, TSO and PSO instances | `memory/Equivalence.v` | `declarative_characterization`, `declarative_RC`, `declarative_TSO`, `declarative_PSO` | `classic` |
| §F.8 (`sec:mem:compare`): the starred cells of the litmus table | `memory/Litmus.v` | `LB.ours_allow`, `ISA2.ours_forbid`, `SB.ours_allow`, `RSW.ours_forbid`, `MP.ours_forbid`, `LB.rc11_forbid`, `ISA2.rc11_allow`, `SB.arm_forbid`, `RSW.arm_allow` | `classic`; `classic`; `classic`; `classic`; `classic`; `classic`; none; none; none |
| §F.8: the ARMv8 row of the shapes table: when data targets writes, INTERNAL and EXTERNAL hold iff (D1) and acyclic(dob ∪ bob ∪ rfe ∪ mo ∪ rb) hold | `memory/ARMDecl.v` | `arm_declarative` | `classic` |
| Prop. F.40 (`mem:prop:arm`): every witness with (D1) and the strengthened global test is ARMv8-consistent, for dependencies that start at reads and every admissible pre with (addr ∪ data ∪ ctrl);po? ⊆ pre | `memory/ARM.v` | `arm_containment` | `classic` |
| Prop. F.41 (`mem:prop:rc11`): every witness with (D1) and (D2) satisfies RC11 coherence, on the read/write fragment | `memory/RC11.v` | `rc11_containment` | `classic` |

#### App. G RLHL Rules and Case Studies (`app:rlhl-presentation`)

| Paper | File | Theorems | Axioms |
| --- | --- | --- | --- |
| §G.1.2 (`app:rlhl-execution-records`): EIhl(ν_E) and EIhlv(ν_E) have exactly the overlay traces of EI(ν_E), for every module | `models/simlin/RelaxedHoareCompLinSpec.v` | `hlift_ei` | none |
|  | `models/simlin/RelaxedHoareLog.v` | `loglift_ei` | none |
| §G.1.5 (`sec:rlhl-rules`): the dependency graph of a run is exactly (F1)-(F3) | `models/simlin/RelaxedHoareRun.v` | `dprec_run` | none |
| Cor. G.4 (`cor:rlhl-sound-ei`) (a): RLHL derivations, together with the remaining RLHL hypotheses on the invariant, rely and guarantee (the Rocq form of Thm. G.2), give the thread-pool simulation, and every overlay trace, complete or not, is an overlay trace of the forwarding implementation over EI(ν_F) (with Cor. B.35 of the TR, statement (a)); over EI(ν_E) for every generated sequential ν_E and every I_E | `models/simlin/RelaxedHoareSound.v` | `method_sound` | none |
|  | `models/simlin/RelaxedHoareGSim.v` | `rlhl2_of_provable` | none |
|  | `models/simlin/RelaxedHoareCompLin.v` | `rlhl_sound_complin` | `classic` |
|  | `models/simlin/RelaxedHoareGSim.v` | `rlhl_gsim`, `rlhl_rsim` | none |
|  | `models/simlin/RelaxedHoareCompLinSpec.v` | `rlhl_complin_eihl` | `classic` |
|  | `models/simlin/RelaxedHoareLog.v` | `rlhl_sound_complin_eihlv` | `classic` |
| Cor. G.4 (b): every complete trace is relaxed-linearizable | `models/simlin/RelaxedHoareCompLinSpec.v` | `cc_rel_lin`, `complin_ei_rel_lin` | `classic`, `eq_rect_eq` |
|  | `models/simlin/RelaxedHoareLog.v` | `rlhl_sound_rel_lin_eihlv` | `classic`, `eq_rect_eq` |
| §G.2 (`sec:rlhl-seqlock`): for every two distinct SeqLocks, the SB execution of the seqcount SeqLock is relaxed-linearizable under every relation that contains I_SL, and the empty relation rejects it | `examples/Relaxed/RelaxedHoareSL2Exec.v` | `sb2_exec_rd_ij`, `sb2_rel_lin_ij`, `sb2_not_rel_lin_ij` | none |
| §G.2.5 (`sec:rlhl-seqlock-reader`): method derivations lift to the logged underlay | `models/simlin/RelaxedHoareLog.v` | `methodprovable_lift` | none |
| Thm. G.13 (`thm:seqlock`): the seqcount SeqLock over EI(ν_COH^b), for every I_F ⊇ I_SL and every writer assignment: RLHL derivations for both methods; prefix inclusion of every guarded trace (each write_i invoked by writer(i)), and relaxed linearizability of every complete guarded trace to ν_SL under I_F | `examples/Relaxed/RelaxedHoareSL2Read.v` | `sl2_main`, `read_provable_v` | none |
|  | `examples/Relaxed/RelaxedHoareSL2Write.v` | `write_provable` | none |
|  | `examples/Relaxed/RelaxedHoareSL2Read.v` | `sl2_complin_unguarded`, `sl2_rel_lin_unguarded` | `classic`; `classic`, `eq_rect_eq` |
| Prop. G.14 (`prop:seqlock-tight`): the semi-independence relation is tight, for every writer assignment: for (a,b) ≠ (0,0), a complete module trace that every relation without the pair (write_i(a,b), read_j) rejects; under the empty relation, no invariant, rely and guarantee satisfy the RLHL hypotheses, over EIhl and over the logged EIhlv | `examples/Relaxed/RelaxedHoareSL2Exec.v` | `sl2rd_no_complin_pair`, `sw_exec_ij`, `sw_not_rel_lin_ij`, `sl2rd_no_rlhl2_empty_any`, `sl2rd_no_rlhl2v_empty` | `classic`, `eq_rect_eq`; none; none; `classic`, `eq_rect_eq`; `classic`, `eq_rect_eq` |
| §G.2, after Prop. G.14: the checked exclusions: every complete trace of the message-passing shape, and the LB and SB-with-own-reads traces | `examples/Relaxed/RelaxedHoareSL2Read.v` | `lb2_not_trace_rd`, `sl2_no_mp`, `sbo_not_trace_rd` | `classic`, `eq_rect_eq` |

#### App. H Further RLHL Examples and Results on Semi-Independence Relations (`app:rlhl-details`)

| Paper | File | Theorems | Axioms |
| --- | --- | --- | --- |
| Prop. H.1 (`prop:cxy-exec`, Fig. 17): the SB and LB executions of the counter over EI(ν_COH^faa) | `examples/Relaxed/RelaxedHoareCounterXY.v` | `sb_exec`, `lb_exec`, `sb_si_decides`, `lb_si_decides`, `sb_rel_lin_cb` | none |
| Thm. H.2 (`thm:cxy`) (1): with underlay relation I_COH^faa and overlay relation I_xy: RLHL derivations, from the generic derivation of forwarding modules; the RLHL hypotheses, prefix inclusion and relaxed linearizability of every complete trace under I_xy | `models/simlin/RelaxedHoareInherit.v` | `ren_provable` | none |
|  | `examples/Relaxed/RelaxedHoareCounterXY.v` | `cxy_rlhl2`, `cxy_complin_ei`, `cxy_rel_lin` | none; `classic`; `classic`, `eq_rect_eq` |
| Thm. H.2 (2): with underlay relation I_COH^faa and overlay relation ∅ or I_inc,get, no invariant, rely and guarantee satisfy the RLHL hypotheses | `examples/Relaxed/RelaxedHoareCounterXY.v` | `cxy0_no_rlhl2`, `cxy_mixed_no_rlhl2` | `classic`, `eq_rect_eq` |
| Thm. H.2 (3): with underlay relation I_faa,rd and overlay relation I_inc,get: RLHL hypotheses, prefix inclusion and relaxed linearizability of every complete trace under I_inc,get; the SB overlay trace is a module trace, and the LB overlay trace is not | `examples/Relaxed/RelaxedHoareCounterXY.v` | `cxyb_rlhl2`, `cxyb_complin_ei`, `cxyb_rel_lin`, `sb_mtraces_b`, `lb_not_trace_b` | none; `classic`; `classic`, `eq_rect_eq`; none; `classic`, `eq_rect_eq` |
| Prop. H.3 (`prop:cxy-table`): all nine pairs of semi-independence relations of the provability table; the general "if" direction for every pair of relations, with the inheritance premise in double-negated form | `examples/Relaxed/RelaxedHoareCounterXY.v` | `cxy_si_char`, `mgen_rlhl2` | `classic`, `eq_rect_eq`; none |
| Prop. H.4 (`prop:cxy-client`): the SB client, for every trace of its specification | `examples/Relaxed/RelaxedHoareClientSB.v` | `sb_client_spec`, `sb_wait_decides`, `sb_nowait_si_decides`, `sb_spec_live_gen` | none |
| §H.2 (`app:rlhl-private-increment`): the private increment | `examples/Relaxed/RelaxedHoareCounterXY.v` | `CounterXYZ.cxyz_rlhl2`, `CounterXYZ.z_reorder_exec`, `CounterXYZ.Gz_breaks_KInv` | none |
| §H.3 (`app:rlhl-proof-state-checks`): why the proof state records order and freshness: without the ghost, the counter's increment has no triple; with the ghost, RLHL verifies the counter; with an obligation that also covers overwriting, no invariant, rely and guarantee satisfy the RLHL hypotheses | `examples/Relaxed/RelaxedHoareChecks.v` | `Counter.counter_methodsem_unsat`, `CounterHL.counter_hl_rlhl2`, `CounterHL.counter_ow_unsat` | none |

#### App. I Relaxed Linearizability of the Weak Herlihy–Wing Queue (`app:whwqueue`)

| Paper | File | Theorems | Axioms |
| --- | --- | --- | --- |
| App. I, with the calls of Ex. 3.12 (`example:weaker-queue-spec`): a four-thread complete execution of the queue whose trace is relaxed-linearizable under I_Q and not under the empty relation, so Thm. I.1 fails with ∅ in place of I_Q; a well-formed trace without overlapping calls of one thread is relaxed-linearizable under a relation iff it is under ∅ | `examples/Relaxed/WHWQ/WHWQExec.v` | `whw_needs_qsi`, `whw_not_rel_lin_empty_all`, `rel_lin_no_self_overlap` | none |
|  | `examples/Relaxed/WHWQ/WHWQTop.v` | `whw_rel_lin_sharp` | `eq_rect_eq` |
| Thm. I.1 (`thm:whw-checked`): both method derivations, the RLHL hypotheses over the POQueueRD presentation, its soundness, and relaxed linearizability of every complete trace, over the register model EI(ν_E_Q) of §I.1 with relation I_E_Q (RMWs included) | `examples/Relaxed/WHWQ/WHWQProof.v` | `enq_provable` | none |
|  | `examples/Relaxed/WHWQ/WHWQDeq.v` | `deq_provable`, `whw_rlhl2` | none |
|  | `examples/Relaxed/WHWQ/POQueueRD.v` | `poqrd_sound` | none |
|  | `examples/Relaxed/WHWQ/WHWQTop.v` | `whw_rel_lin` | `eq_rect_eq` |

#### App. J RLHL Case Studies over Every Underlay Implementation (`app:rlhl-case-paper`)

| Paper | File | Theorems | Axioms |
| --- | --- | --- | --- |
| App. J: the weak Herlihy–Wing queue, prefix inclusion of every trace, complete or not, with POQueueRD as the abstract transition system | `examples/Relaxed/WHWQ/WHWQTop.v` | `whw_complin` | `classic` |

#### App. K SeqLocks over Local Release-Acquire Memory (`app:rlhl-lra`)

The SeqLocks are those of Fig. 4, with the ticket lock inlined.
The memory is the tensor ⊗_i LRA[{next_i, owner_i, x_i, y_i}] (Ex. 3.15), extended with fetch-and-add and encoded as one signature.
All registers start at zero, and each SeqLock has one writer thread.
The main theorems hold for every overlay relation I_F ⊇ I_× and every choice of writer threads, and the writer derivation covers every number of spins.

| Paper | File | Theorems | Axioms |
| --- | --- | --- | --- |
| §K.1 (`app:rlhl-lra-object`): the memory relation is I_RA within each SeqLock and relates every pair of calls on different SeqLocks; fetch-and-add is ordered with every call of its SeqLock, both ways; the guarded module has exactly the traces of the unguarded module in which each SeqLock is written by its writer thread; the operation and tag of every writer call | `examples/Relaxed/RelaxedHoareSLTKProg.v` | `sindep_lra_tensor`, `faa_not_sindep_l`, `faa_not_sindep_r`, `mtraces_guard`, `mtraces_unguard`, `mtraces_guard_P1`, `wnext_tags` | none |
| §K.2 (`app:rlhl-lra-proof`): one holder per SeqLock; readiness from direct blocks; the writer derivation for every number of spins; the reader derivation | `examples/Relaxed/RelaxedHoareSLTKInv.v` | `holder_unique`, `ready_lp` | none |
|  | `examples/Relaxed/RelaxedHoareSLTKWrite.v` | `write_provable`, `write_provable_v` | none |
|  | `examples/Relaxed/RelaxedHoareSLTKRead.v` | `read_provable_v` | none |
| §K.2: both retry paths of the reader, the early continue on an odd version and the failed validation, occur in complete module executions | `examples/Relaxed/RelaxedHoareSLTKExec.v` | `skip_exec`, `skip_exec_mtraces`, `retry_exec`, `retry_exec_mtraces` | none |
| §K.2, main theorem: RLHL hypotheses over EIhlv; every overlay trace, complete or not, is a trace of the forwarding implementation over EI(ν_SL); every complete trace is relaxed-linearizable to ν_SL under I_F; the same for the unguarded module on every trace in which each SeqLock is written by its writer thread | `examples/Relaxed/RelaxedHoareSLTKRead.v` | `sltk_main`, `sltk_complin`, `sltk_rel_lin`, `sltk_complin_unguarded`, `sltk_rel_lin_unguarded` | none; `classic`; `classic`, `eq_rect_eq`; `classic`; `classic`, `eq_rect_eq` |
| §K.2: the family uses reorderings outside I_SL: for every I ⊆ I_SL, no invariant, rely and guarantee satisfy the RLHL hypotheses under I (by LB when SeqLocks 1 and 2 have different writer threads; by LB or MP for every choice of writer threads); with different writer threads for SeqLocks 1 and 2, one theorem states the contrast: the hypotheses hold under I_× and fail under I_SL | `examples/Relaxed/RelaxedHoareSLTKRead.v` | `sltk_no_rlhl2v_slRA` | `classic`, `eq_rect_eq` |
|  | `examples/Relaxed/RelaxedHoareSLTKMP.v` | `sltk_no_rlhl2v_slRA_any` | `classic`, `eq_rect_eq` |
|  | `examples/Relaxed/RelaxedHoareSLTKRead.v` | `sltk_slx_vs_slRA` | `classic`, `eq_rect_eq` |
| §K.3 (`app:rlhl-lra-litmus`): when SeqLocks 1 and 2 have different writer threads, load buffering is a complete module execution (the 14 events of one thread's write of SeqLock 1 are emitted before the 8 underlay events of that thread's older read of SeqLock 2), relaxed-linearizable under I_× and, by the derivations, under every I_F ⊇ I_×; over the shared COH^b memory of §G.2, the same trace is not a module trace | `examples/Relaxed/RelaxedHoareSLTKExec.v` | `lbx_exec`, `lbx_rel_lin_slx` | none |
|  | `examples/Relaxed/RelaxedHoareSLTKRead.v` | `sltk_lb_trace_rel_lin` | `classic`, `eq_rect_eq` |
|  | `examples/Relaxed/RelaxedHoareSL2Read.v` | `lb2_not_trace_rd` | `classic`, `eq_rect_eq` |
| §K.3: message passing for overlapping calls (writer-side and reader-side), relaxed-linearizable under I_× and under no relation of cross-SeqLock read/write pairs; with real-time order it is relaxed-linearizable under no relation and is not a complete trace of the module | `examples/Relaxed/RelaxedHoareSLTKMP.v` | `mpx_exec`, `mpr_exec`, `mpx_summary`, `mpr_summary` | none; none; `classic`, `eq_rect_eq`; `classic`, `eq_rect_eq` |
|  | `examples/Relaxed/RelaxedHoareSLLRAMP.v` | `mp_rt_not_rel_lin` | none |
|  | `examples/Relaxed/RelaxedHoareSLTKMP.v` | `sltk_no_waiting_mp` | `classic`, `eq_rect_eq` |
| §K.3: out-of-thin-air, over the SeqLock specification: both calls of the LB client return (1,1) in a complete execution; no call of the guarded client ever returns (1,1), so no execution has the OOTA outcome; without the tag, both calls return (1,1) | `examples/Relaxed/RelaxedHoareSLLRAOOTA.v` | `lb_client_lb`, `oota_client_no_11`, `oota_client_no_oota`, `cond_client_oota` | none |
| §K.3: the same over the SeqLock module with relation I_×, by semantic layering; no read returns (1,1) along a path without write invocations; the LB client over a module trace without overlapping SeqLock calls; an execution of the guarded client in which both calls return (0,0) | `examples/Relaxed/RelaxedHoareSLTKOOTA.v` | `lb_client_lb_tk`, `oota_client_no_11_tk`, `oota_client_no_oota_tk`, `cond_client_oota_tk`, `tk_no_thin_air`, `lb_under_tk`, `oota_client_nonvac_tk` | none; `classic`; `classic`; none; `classic`; none; none |
| §K.3: the OOTA trace shape is relaxed-linearizable under no relation, so no complete trace of the module has it | `examples/Relaxed/RelaxedHoareSLLRAOOTA.v` | `oota_not_rel_lin` | none |
|  | `examples/Relaxed/RelaxedHoareSLTKOOTA.v` | `sltk_no_oota` | `classic`, `eq_rect_eq` |
| §K.4 (`app:rlhl-lra-ws`): the write-snapshot client, for every number of threads and every overlay relation: RLHL hypotheses and prefix inclusion into the weak specification; with two threads, two overlapping callers return {a} and {b}, which the strong specification forbids; the same prefix inclusion over the SeqLock module, with thread i writing SeqLock i, by semantic layering, given one inclusion that matches the first inclusion in the proof of Thm. B.34 of the TR for ν_SL and the client module, which the TR proves | `examples/Relaxed/RelaxedHoareWSLRAProof.v` | `ws_main`, `ws_complin` | none; `classic` |
|  | `examples/Relaxed/RelaxedHoareWSLRAComp.v` | `ws_not_strong` | none |
|  | `examples/Relaxed/RelaxedHoareSLTKOOTA.v` | `ws_over_sltk_of_absorb` | `classic` |

#### App. N Details of the View-Based Proofs (`app:vlhl-presentation`)

| Paper | File | Theorems | Axioms |
| --- | --- | --- | --- |
| Thm. N.1 (`thm:lhl-sound`): LHL soundness, for every underlay LTS | `models/simlin/RGILogic.v` | `soundness` | `classic`, `eq_rect_eq` |
| §N.6 (`app:vlhl-presentation:ticket-lock`), §N.7 (`app:vlhl-presentation:seqlock`): the ticket lock and the record SeqLock, and compositional linearizability of their composition from the timeline memory to the view-based record | `examples/View/TicketTowerLock.v` | `M_TL_plain` | `classic`, `eq_rect_eq` |
|  | `examples/View/TicketTowerSeqLock.v` | `M_SL_plain` | `classic`, `eq_rect_eq` |
|  | `examples/View/TicketTower.v` | `tower_CompLin` | `classic`, `eq_rect_eq` |
| §N.8 (`sec:vlhl-presentations`): the two lock presentations simulate each other; the tower with the incrementing SeqLock; the torn holder read of the weaker interface | `examples/View/TicketTowerProbeSpecs.v` | `lock_A_sim_by_B`, `lock_B_sim_by_A` | `eq_rect_eq` |
|  | `examples/View/TicketTowerRMW.v` | `tower_RMW_CompLin`, `torn_TLC` | `classic`, `eq_rect_eq`; none |
| §N.9 (`app:vlhl-presentation:writesnapshot`): LHL soundness over sets of possibilities; the weak write-snapshot over independent records, and over independent timeline memory instances, for every thread domain; Rocq separates the implementation from the strong specification, for overlapping and for sequential calls | `models/simlin/RGILogicSet.v` | `RGILogic.soundness` | `classic`, `eq_rect_eq` |
|  | `examples/View/WSSeqLockProof.v` | `MWSSeqLockLinearizable` | `classic`, `eq_rect_eq` |
|  | `examples/View/WSSeqLockTower.v` | `ws_over_tso_CompLin` | `classic`, `eq_rect_eq`, `relational_choice`, `dependent_unique_choice`, `functional_extensionality_dep` |
|  | `examples/View/WSSeqLockNotStrong.v` | `ws_seqlock_not_strong`, `ws_seqlock_not_strong_seq` | `eq_rect_eq` |

#### App. O View-Based Models and Additional Verification Results (`app:vlhl-details`)

| Paper | File | Theorems | Axioms |
| --- | --- | --- | --- |
| Thm. O.2 (`thm:view-rt`): views characterize relaxed linearizability of complete traces; the real-time clause is needed | `models/view/PrefixView.v` | `rel_lin_iff_view_rt`, `counterexample_I11`, `s0_no_view_rt`, `rel_lin_view_rt_chain` | `eq_rect_eq` |
| Fig. 22 (`fig:viewlift-stale`): a stale read in VL(Π_tkt), its run, its canonical trace and its witness | `examples/View/ViewLiftSeqLock.v` | `vl_stale_read`, `sc_no_stale_read`, `stale_run`, `stale_canon`, `stale_rel_lin` | none; `eq_rect_eq`; `eq_rect_eq`; none; `eq_rect_eq` |
| Thm. O.3 (`thm:viewlift-adequacy`): ViewLift adequacy, over VL(Π) for every Π: every execution determines a run with its stamps, and the canonical trace of a run is relaxed-linearizable | `models/view/ViewLiftAdequacy.v` | `exec_run`, `vl_exec_rel_lin`, `canon_rel_lin`, `canon_sync_prompt` | `eq_rect_eq`; `eq_rect_eq`; none; none |
| §O.1 (`app:view-models`): two writers on a two-location cell | `examples/View/ViewLiftMultiWriter.v` | `no_issue_order_run`, `reorder_rel_lin`, `issue_trace_not_rel_lin` | none; none; `eq_rect_eq` |
| Thm. O.4 (`thm:collapse`): collapse, over SC(Π) and VL(Π) | `models/view/ViewLift.v` | `vl_sim_by_sc`, `sc_sim_by_vl`, `cal_sc_to_view`, `cal_view_to_sc` | `eq_rect_eq` |
|  | `models/view/UnderlayRefinement.v` | `cal_refine` | none |
| §O.3 (`sec:vlhl-exchanger`): the exchanger, over an abstract element type A | `examples/View/ExchangerTSO.v` | `ExchangerImpl.Mexchanger` | `classic`, `eq_rect_eq`, `A` |
|  | `examples/View/ViewLiftCAS.v` | `cas_tso_to_sc` | `eq_rect_eq` |
| §O.4 (`app:vlhl-eb-stack`): the try-stack and both certified layers of the elimination-backoff stack, over an abstract element type A | `examples/View/TryStackTSO.v` | `TryStackTSOImpl.Mtrystack` | `classic`, `eq_rect_eq`, `A` |
|  | `examples/View/ViewLiftMem.v` | `mem_tso_to_sc` | `eq_rect_eq` |
|  | `examples/View/EBStackTSO.v` | `EBStackTSOImpl.components_correct` | `classic`, `eq_rect_eq`, `A` |
|  | `models/view/ViewLiftTensor.v` | `shared_sim_by_tensor` | `eq_rect_eq` |
|  | `examples/View/EBStackTSO.v` | `EBStackTSOImpl.MebstackMid` | `classic`, `eq_rect_eq`, `A` |
|  | `examples/View/EBStackViewLift.v` | `components_correct_sc` | `classic`, `eq_rect_eq`, `A` |
| §O.5 (`app:vlhl-ticket-seqlock`): the ticket SeqLock over VL(Π_tkt) | `examples/View/SeqLockTSO.v` | `SeqLockImpl.Mseqlock` | `classic`, `eq_rect_eq` |
|  | `examples/View/ViewLiftSeqLock.v` | `seqlock_tso_to_vl`, `Mseqlock_vl` | `eq_rect_eq`; `classic`, `eq_rect_eq` |
| §O.1 (`app:view-models`), §O.2 (`app:view-collapse`), §O.8 (`sec:view-limits`): the ViewLift instances Π_tkt and Π_cell (§O.1), Π_cas, Π_Mem and Π_EB (§O.2), and Π_d,s (§O.8) | `examples/View/ViewLiftCAS.v` | `CASP` | none |
|  | `examples/View/ViewLiftMem.v` | `MemP` | none |
|  | `examples/View/EBStackTSO.v` | `EBStackTSOImpl.Pall` | `A` |
|  | `examples/View/EBStackViewLift.v` | `Pall_sync` | `A` |
|  | `examples/View/ViewLiftSeqLock.v` | `SLP` | none |
|  | `examples/View/ViewLiftMultiWriter.v` | `TP` | none |
|  | `examples/View/ViewLiftOMCA.v` | `TPd` | none |
| Thm. O.6 (`thm:poss-sound`): soundness of stamped possibilities, for every ν_F, for timelines and for ViewLift runs; VT_0, without the real-time condition, is unsound | `models/view/ViewPossibility.v` | `poss_view_rt`, `poss_rel_lin`, `timeline_valid`, `timeline_rel_lin` | `eq_rect_eq` |
|  | `examples/View/ViewLiftMultiWriter.v` | `poss_run_rel_lin` | `eq_rect_eq` |
|  | `examples/View/ViewLiftOMCA.v` | `lb_rel_lin` | `eq_rect_eq` |
|  | `models/view/ViewLHL.v` | `vt0_not_sound` | `eq_rect_eq` |
| Prop. O.8 (`prop:presentation-choice`): presentation choice for complete executions; VT is a sound and complete presentation, VT_0 a complete one | `models/view/ViewLHL.v` | `presentation_choice`, `vlhl_sound`, `vt_sound`, `vt_complete`, `vt0_complete` | `eq_rect_eq`; `eq_rect_eq`; none; `eq_rect_eq`; `eq_rect_eq` |
| Prop. O.9 (`prop:view-limits`): the behaviors beyond blocking ViewLift runs, over VL(Π_d,s) | `examples/View/ViewLiftOMCA.v` | `no_lb`, `no_2p2w`, `n6_mp_inseparable`, `tso_no_n6`, `lb_rel_lin` | none; none; none; none; `eq_rect_eq` |
