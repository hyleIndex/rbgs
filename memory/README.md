# `memory/` — the buffered memory and its declarative characterization

Rocq development of App. F of the technical report of the Relaxed
Linearizability paper ("Memory Cells with Store Forwarding", `sec:mem`): the
buffered memory cell and the publication contract, the composite memory
(`sec:mem:composite`), the correspondence with the x86-TSO machine
(Prop. mem:prop:tso), the oMCA declarative form and its equivalence with the
buffered memory, both for a fixed value witness (Thm. thm:mem-main of the
main text, Cor. mem:cor:mem-main) and for the existence of a witness
(Thm. mem:thm:decl), the identification of the TSO instance with the
read/write TSO model of Alglave, Maranget and Tautschnig (the first sentence
of the TSO clause of Thm. thm:memory-model-relations, and
Cor. mem:cor:tso-graph-trace), and the comparison with RC11 and ARMv8
(`sec:mem:compare`).  Paper references are LaTeX labels of App. F: a short
form such as `Def. cell` stands for `mem:def:cell`, and a label from another
appendix or from the main text is given in full.

This directory is self-contained apart from `models/RelaxedSignature.v`
(fence modes, `RelaxedSig.t`) and its dependency cone (`models/EffectSignatures.v`,
`models/Sets.v`, `interfaces/{Category,Functor,FunctorCategory,MonoidalCategory,Limits}.v`).
It does not depend on `models/simlin/`.  Logical root: `memory`.

## Files (in dependency order)

| File | Contents | Paper |
| --- | --- | --- |
| `Prelude.v` | relation algebra (`∪`, `;;`, `⦗P⦘;;R`, `R⁺`, `acyclic`), positions in lists (`before`), pigeonhole, **linear extension of a finite acyclic relation**, acyclicity from a strictly increasing potential, finite maxima | conventions |
| `Cell.v` | `Cell_M[Loc]` as an effect signature and as a relaxed effect signature whose semi-independence relation `mode_indep` is induced by the fence modes; blocks and traces; the cell `Buf_x` (`cell_step`, `VBuf`) and its functional presentation (`enabled`/`next`/`state_after`); pending writes `pend`; the bookkeeping lemma; the publication contract `contract I`; the memory `V I` and the hidden specification `nu I`; the instances `TSO_modes`, `PSO_modes`, `RC_modes` and the shape lemma | Def. cellsig, Def. instances, Lem. shape, Def. cell, Def. pend, Lem. book, Def. contract, Prop. contract, Def. model |
| `Tensor.v` | location sets, `proj_set` (`s↾A`), traces `over` a set; the **contract tensor** `tens Pc A B νA νB` of Def. mem:def:tensor (`ν_A ⊗ ν_B = {s | Pc(s) ∧ s↾A ∈ ν_A ∧ s↾B ∈ ν_B}`), its algebra (commutative; associative and unital when `Pc` is closed under projection; `Pc = True` gives Def. def:tensor-spec), the iterated tensor `big Pc fam ls` with its bracketing-free characterization `big_iff` (hence `big_perm`, `big_app`); `pend` commutes with projection, **`contract_proj_closed`**; `V_on I A` (= `V_I[A]`), **`memory_tensor : V_I[A ∪ B] = V_I[A] ⊗ V_I[B]`**, **`memory_is_tensor_of_cells : V_I[ls] = ⊗_{ℓ∈ls} VBuf_ℓ`**, `V_big`, `nu_big`; `ContractMatters` (a trace of `VBuf_x ⊗_True VBuf_y` outside `V_RC[{x,y}]`) | Def. tensor, Def. model, the projection heredity of `P_I` stated after Def. tensor, Prop. prop:contract-tensor |
| `Declarative.v` | candidates (`cand`, `wf_cand` incl. the handle discipline), witnesses `(mo, rf)` as relations, `rb`, `rfe`/`rfi`, `pre0 = po \ I`, `admissible`, `ppo`, `coh`/`D1`, `Dc`/`D2`, `consistent`, `presents`, `respects`; `D1` is stated once and shown equivalent to the per-location form; well-formedness and consistency of a witness are invariant under extensional equality of `mo` and `rf` (`wf_witness_ext`, `consistent_ext`) | Ass. handles, Def. cand, Def. ppo, Def. cons, Def. present |
| `Pending.v` | bookkeeping along a fixed trace by index: `pending_iff` (a write is pending iff issued and unpublished), uniqueness of the publishing flush, head/last characterizations, the global value after a trace, effectiveness of flushes and the value read by a read block; **the witness a drained trace realizes**: `drained` (nothing is pending), `pub_before` (the publication order: writes at one location, ordered by the flush blocks that publish them), `src` (the source of a read: the youngest pending write of its thread at the location, [RdF], or the write published by the last flush at the location, [RdM]), `realizes s w` (`mo w` is `pub_before s` and `rf w` is `src s`); a read has at most one source on a trace whose read and write blocks are pairwise distinct (`src_unique`) and, on a trace whose blocks are all enabled, returns the value of its source, or `0` if it has none (`src_val`, `src_none_val`); renaming the handles of flush blocks (`flush_renaming`) preserves `V I`, `hide`, `drained`, `pub_before`, `src` and `realizes`, and `freshen` gives the flush blocks pairwise distinct handles outside those of a candidate (`freshen_fresh`) | Def. realize; proof infrastructure for `sec:mem:decl` |
| `Extraction.v` | handle order, completion, the witness extracted from a completed trace, its well-formedness, (D1) via a lexicographic rank potential, (D2) via a position potential; `Extraction.extraction`; the extracted witness of a drained trace is the witness the trace realizes (`wx_realizes`), so every witness realized by a drained trace of `V` whose hiding presents `X` and respects `pre` is well-formed and consistent (`extraction_witness_wf`, `extraction_witness`) | Lem. handleorder, Lem. complete, Lem. extract, Def. realize |
| `Realization.v` | consequences (C1)–(C3) of (D1); the clock; the scheduling graph `𝔄` (`node`, `E` = (E1)–(E6)); Claim 1 (acyclicity) by an explicit potential on nodes; the trace as a topological order; Claim 2 (every block enabled, the contract holds); Claim 3 (the trace is drained and realizes the witness: `sh_drained`, `sh_pub`, `sh_src`, `sh_realizes`); `Realization.realization_witness` (a drained trace of `V` whose hiding presents `X` and respects `pre`, and which realizes the given consistent witness), `realization_witness_fresh` (the same trace with fresh flush handles), `Realization.realization` (its hiding is a trace of `ν`) | Lem. realize |
| `Equivalence.v` | `Equivalence.declarative_characterization` and its instances `declarative_RC`, `declarative_TSO`, `declarative_PSO`; the **fixed-witness characterization** `Equivalence.witness_characterization`, with `witness_characterization_wf` (well-formedness of the witness on the left), `witness_characterization_fresh` (fresh flush handles), `witness_characterization_dep` (`pre = P_{I,dep} = (po \ I) ∪ dep`), `witness_characterization_dep_fresh` (fresh flush handles), `witness_characterization_dep_handles` (handles unique within each thread, `thread_unique_handles`, when the candidate's are) and the instances `witness_characterization_RC`, `_TSO`, `_PSO`; every `pre` between `pre_0` and `po` is admissible (`admissible_sub_po`); the hypothesis that `I` relates no two invocations at one location is necessary (`Examples.SameLoc.counterexample`, `witness_characterization_needs_HI`), also for the relation of a relaxed effect signature `cell_rsig C I`, for candidates with handles unique within each thread and for realizing traces that issue each thread's writes in increasing handle order (`Examples.SameLocWR.counterexample`, `witness_characterization_needs_HI_ordered`, `witness_characterization_needs_HI_wf`); drained traces realize the load-buffering witness of `RC` (`Examples.LB`), the store-buffering witness of `TSO` (`Examples.SB`), and the store-buffering witness of `TSO` in which each thread first reads its own write, by store forwarding, with a trace that respects `po` (`Examples.SBF`) | Thm. decl; Thm. thm:mem-main, Cor. mem-main, clauses (1) and (4) of Thm. graph-witness |
| `Consequences.v` | consequences of (D1): `rfi ∪ moi ∪ rbi ⊆ po_loc`, same-location program order between writes is `mo`; for the release/acquire instance, `mode_indep_iff` and Cor. pre (`pre0_iff`: `po \ RC.I = po_loc ∪ [acq];po ∪ po;[rel]`); the `Dc` generators `[acq];po`, `po;[rel]`, `rfe`, `mo`, `rb`, `[rd];pre` | (C1)–(C3), Cor. pre |
| `RC11.v` | RC11 on the fragment: `rs`, `sw`, `hb`, `eco`, `coherence`, `no_thin_air`, `rc11_consistent = coherence ∧ no_thin_air` (ATOMICITY and SC are vacuous); shape of an `hb` path (program order, or `Dc⁺` between a release and an acquire); normal form of `eco`; `RC11.rc11_coherence` / `RC11.rc11_containment`: (D1) ∧ (D2) ⇒ COHERENCE | Prop. rc11 |
| `ARM.v` | ARMv8's `obs`, `dob`, `bob`, `ob` on the fragment, with dependency relations `addr`, `data`, `ctrl` as parameters and, as hypothesis, the wait placement (W) of eq. wait, `addr ∪ data ∪ ctrl;[W] ∪ addr;po;[W] ⊆ pre`; `ARM.obs_dob_bob0_Dc : obs ∪ dob ∪ bob_0 ⊆ Dc⁺`, `ARM.ob_Dc_S : ob ⊆ (Dc ∪ S)⁺`, `ARM.arm_containment`; the uniform placement `dep ; po? ⊆ pre` implies (W) (`ARM.dep_po_W`), and `ARM.arm_containment_dep` is the containment under it; (W) is strictly weaker (`Litmus.MPCtrl`, `Litmus.DataStore`) | Prop. arm, eq. wait |
| `TSO.v` | the x86-TSO machine (read/write fragment) as an LTS, `V↑_TSO` (witnesses issuing writes in handle order), `erase`; the simulation `μ`; `TSO.tso_traces : erase(V↑_TSO) = Tr(TSO_Locs)` | Def. tsomachine, Prop. tso |
| `TSOAMT.v` | the four axioms of Alglave, Maranget and Tautschnig ("Herding cats", §4.2, Fig. 5) over an arbitrary event type (`amt`) and their TSO instance (§4.8, Fig. 21) on the read/write fragment, with the initial writes implicit (`amt_tso`) and as events (`amt_tso_init`, `amt_tso_init_iff`); `ppo_pre0_tso : ppo_{P_TSO} = po \ WR`, and `ppo_pre_tso` for every `pre` with `P_TSO ⊆ pre ⊆ po`; `TSOAMT.tso_amt : consistent X I_TSO w P_TSO ⟺ amt_tso X w`, for every well-formed candidate and every witness; `consistent_pre_tso`, `tso_amt_pre`: the same consistency for every `pre` with `P_TSO ⊆ pre ⊆ po`; `amt_tso_T1_T2b` ((T1) and (T2b)); `tso_amt_witness` (the TSO instance of Cor. mem-main) and `tso_amt_witness_po` (the same with realizing traces that respect `po`); FIFO traces (`fifo`, `flush_heads`) and `tso_V_fifo` (a drained trace whose hiding presents `X` and respects `P_TSO` is in `V_TSO` iff it is a FIFO trace of the cells); `TSOAMT.tso_graph_trace`; the store-forwarding witness `Examples.SBF` satisfies AMT's TSO (`sbf_amt_tso`, `sbf_amt_tso_init`), is consistent for every `pre` with `P_TSO ⊆ pre ⊆ po` (`sbf_consistent_pre`), and its realizing trace is, with handles erased, a trace of the x86-TSO machine (`sbf_machine`) | Thm. thm:memory-model-relations (first sentence of the TSO clause), (T1), (T2b), Cor. tso-graph-trace |
| `Litmus.v` | the four decisive litmus witnesses as concrete candidates (`cand_of`, `witness_of`): LB (ours allow, RC11 forbid), ISA2+rel+acq (ours forbid, RC11 allow), SB+rel+acq (ours allow, ARM forbid), RSW+rel (ours forbid, ARM allow); "forbid" quantifies over all well-formed witnesses (and, for us, all admissible `pre`); **MP+rel+acq** (`MP.ours_forbid`, and through Thm. decl the trace-level `MP.nu_forbid`): the trace `wy·wx·rx·ry` is in `ν_RC[{x}] ⊗_True ν_RC[{y}]` but not in `ν_RC[{x,y}]` (`MP.hidden_tensor_is_not_a_product`); **MP+rel+ctrl to a load** (`MPCtrl`) and **data, then an unrelated store** (`DataStore`): an admissible `pre` satisfies (W) and not the uniform placement `dep ; po? ⊆ pre` (`MPCtrl.not_dep`, `DataStore.not_dep_po`), the witness of the outcome is consistent for it and ARMv8-consistent by `ARM.arm_containment` (`MPCtrl.arm_allow`, `DataStore.arm_allow`), and every admissible `pre` with the uniform placement forbids the outcome (`MPCtrl.uniform_forbid`, `DataStore.uniform_forbid`), for instance `pre_u = pre_0 ∪ dep;po?` (`MPCtrl.uniform_admissible`, `DataStore.uniform_admissible`, `MPCtrl.forbid_pre_u`, `DataStore.forbid_pre_u`); `ctrl` of `MPCtrl` is closed under `po` to the right (`MPCtrl.ctrl_po_closed`), and `pre_0 ∪ data` of `DataStore` is admissible (`DataStore.adm`) | Ex. sbrelacq, isa2, rsw, mpctrl, datastore; the LB and MP rows of the litmus table of `sec:mem:compare`; Δ1–Δ4; Def. tensor |
| `ARMDecl.v` | the ARM-shaped global axiom: `ppo_ARM = dob ∪ bob`, `Dc_ARM = ppo_ARM ∪ rfe ∪ mo ∪ rb`, `consistent_ARM = D1 ∧ acyclic Dc_ARM`; the generators of `ob` as an inductive `gen`; redirection of `ob` edges around internal `moi`/`rbi` edges (`gen_rbi`, `gen_moi`); `ARMDecl.arm_declarative : consistent_ARM ⟺ arm_consistent`; `Dc_ARM ⊆ (Dc_pre ∪ S)⁺` under the hypotheses of `ARM.v`, with (W) (`Dc_ARM_Dc_S`, `Dc_S_consistent_ARM`), and under the uniform placement (`Dc_ARM_Dc_S_dep`, `Dc_S_consistent_ARM_dep`) | the ARMv8 row of the shapes table of `sec:mem:compare`; the exact-ARM version of (D2) |

## Main statement

```coq
(* Equivalence.v; drained and realizes are Pending.drained and Pending.realizes *)
Theorem witness_characterization
    (C : Cfg) (I : cell_op C -> cell_op C -> Prop)
    (HI : forall m m', I m m' -> op_loc m <> op_loc m')
    (X : cand C) (HX : wf_cand X)
    (pre : relation (block C)) (Hadm : admissible X I pre)
    (w : witness C) (Hw : wf_witness X w) :
  consistent X I w pre <->
  exists sb, V I sb /\ drained sb /\ presents (hide sb) X /\
             respects (hide sb) pre /\ realizes sb w.

Theorem witness_characterization_dep
    (C : Cfg) (I : cell_op C -> cell_op C -> Prop)
    (HI : forall m m', I m m' -> op_loc m <> op_loc m')
    (X : cand C) (HX : wf_cand X) (dep : relation (block C))
    (Hdep : forall a b, dep a b -> In a (ops X) /\ In b (ops X))
    (Hacyc : acyclic (pre0 X I ∪ dep))
    (w : witness C) (Hw : wf_witness X w) :
  consistent X I w (pre0 X I ∪ dep) <->
  exists sb, V I sb /\ drained sb /\ presents (hide sb) X /\
             respects (hide sb) (pre0 X I ∪ dep) /\ realizes sb w.

Theorem declarative_characterization
    (C : Cfg) (I : cell_op C -> cell_op C -> Prop)
    (HI : forall m m', I m m' -> op_loc m <> op_loc m')
    (X : cand C) (HX : wf_cand X)
    (pre : relation (block C)) (Hadm : admissible X I pre) :
  (exists w, wf_witness X w /\ consistent X I w pre) <->
  (exists s, nu I s /\ presents s X /\ respects s pre).
```

`consistent` is (D1) ∧ (D2); `V I` is `V_I[Locs]` and `nu I` is
`hide(V_I[Locs])`.  `drained sb` says that no write is pending after `sb`,
so every write has its publishing flush block; `realizes sb w`
(Def. realize) says that `mo w` is the publication order of `sb` at each
location and that `rf w` is its source relation, so the reads of `sb` use
the sources `rf w` (a read without source reads the initial value `0`).

* `witness_characterization` is Thm. thm:mem-main and Cor. mem-main for a
  fixed value witness, and the equivalence of clauses (1) and (4) of
  Thm. graph-witness, for every admissible `pre`.
  `witness_characterization_dep` is the statement for the required order
  `P_{I,dep} = (po \ I) ∪ dep` of Thm. thm:mem-main, for every relation
  `dep` on the operations of `X` with `P_{I,dep}` acyclic;
  `witness_characterization_dep_fresh` is the same statement with fresh
  flush handles, and `witness_characterization_dep_handles` chooses the
  realizing trace with handles unique within each thread
  (`thread_unique_handles`, as in the traces of Def. model) when the
  operations of `X` have handles unique within each thread.
* `witness_characterization_wf` states the same for every pair of
  relations `w`, with `wf_witness X w` on the left: a drained trace of
  `V I` whose hiding presents `X` and respects `pre`, and which realizes
  `w`, makes `w` well-formed.  `witness_characterization_fresh`
  chooses the realizing trace with flush blocks that carry pairwise distinct
  handles outside those of `X`, as in the proof of Lem. realize.
* The hypothesis `HI` holds for the mode-induced relations of TSO, PSO and
  RC (`witness_characterization_RC`, `_TSO`, `_PSO`), and the fixed-witness
  characterization needs it: for the relation `I` that relates the write
  invocations `wrt(x,1)` and `wrt(x,2)` at one location `x`, a drained trace
  of `V_I` with two writes of one thread realizes a well-formed witness that
  is not consistent (`Examples.SameLoc.counterexample`), so the statement
  without `HI` is false (`witness_characterization_needs_HI`).  This `I`
  is the semi-independence relation of the relaxed effect signature
  `cell_rsig C I` of the `RC` instance (`RelaxedSig.well_formed`), and the
  trace has flush handles `3` and `4`, outside the handles `1` and `2` of
  the writes, and handles unique within its thread.
* The same failure for a write and a read of its location
  (`Examples.SameLocWR`): `Iwr` relates `wrt(x,1)` to `rd(x)`, the
  candidate is `wrt(x,1); rd(x)//0` of one thread, and the drained trace
  `rd(x)·wrt(x,1)·flush_x` of `V_Iwr` realizes the witness in which the
  read has no source; `po_loc ; rb` is a (D1) cycle.  `cell_rsig C Iwr` is a
  relaxed effect signature, the candidate has handles unique within its
  thread, and the trace has a fresh flush handle, handles unique within
  its thread and one write, so it issues each thread's writes in increasing
  handle order (`writes_in_handle_order`).  So Thm. thm:mem-main, read for
  the relation `I = E.I` of an arbitrary relaxed effect signature `E` on
  the cell signature, is false, already in its "if" direction, for
  `P_{I,dep}`, and under all of these conditions
  (`witness_characterization_needs_HI_ordered`,
  `witness_characterization_needs_HI_wf`).
* `Examples.LB` and `Examples.SB` realize weak witnesses by drained traces:
  the load-buffering witness of `RC`, whose `po ∪ rf` is cyclic, and the
  store-buffering witness of `TSO`, whose `po ∪ rf ∪ mo ∪ rb` is cyclic;
  both are consistent (`consistent_w`).
* `Examples.SBF` is store buffering in which each thread first reads its
  own write (`wrt(x,1); rd(x)//1; rd(y)//0` and symmetrically).  For every
  well-formed witness, `pre_0 ∪ rf ∪ mo ∪ rb` is cyclic, with
  `pre_0 = po \ I_TSO` (`weak`), and (D2) with `rf` in place of `rfe`
  rejects the witness of the outcome (`global_rf_cyclic`).  The drained
  trace `wx·rx1·wy·ry2·ry1·rx2·flush_x·flush_y` of `V_TSO` realizes it:
  `rx1` and `ry2` read the youngest pending write of their own thread
  (`forwarding`, rule `RdF`), and `ry1` and `rx2` read the initial values
  while the writes are pending.  The witness is consistent (`consistent_w`)
  and satisfies AMT's TSO (`TSOAMT.sbf_amt_tso`), and the trace, with
  handles erased, is a trace of the x86-TSO machine (`TSOAMT.sbf_machine`).
  The trace issues each thread's operations in program order, so it
  respects all of `po` (`respects_po`, `realized_po`), and the witness is
  consistent for `pre = po` (`consistent_po`) and for every `pre` with
  `pre_0 ⊆ pre ⊆ po` (`TSOAMT.sbf_consistent_pre`).  Its observation is a
  trace of `ν_TSO` (`in_nu`), and its flush blocks carry the fresh
  handles `4` and `5` (`sb_fresh`, `sb_handles`).

### Comparison with the reference models (`sec:mem:tso`, `sec:mem:compare`)

The RC11, ARMv8 and litmus results are for the release/acquire instance
`RC_cfg dec` (`Consequences.v` provides the shape facts), and the
containments are stated for an admissible `pre`; `tso_traces` and the
results of `TSOAMT.v` are for the instance `TSO_cfg dec`, with
`I = mode_indep` and `P_TSO = pre0 X I`.

```coq
(* RC11.v *)
Theorem rc11_coherence : coherence.          (* under D1 X w, D2 X I w pre *)
(* ARM.v; under D1 X w, dependencies that start at reads, and (W) *)
Theorem obs_dob_bob0_Dc : obs ∪ dob ∪ bob0 ⊆ Dc⁺.
Theorem ob_Dc_S : ob ⊆ (Dc ∪ S)⁺.
Theorem arm_containment : acyclic (Dc ∪ S) -> arm_consistent.
(* TSO.v *)
Theorem tso_traces l : (exists s, V_up s /\ erase s = l) <-> Tr l.
(* TSOAMT.v; for every well-formed candidate X *)
Theorem tso_amt : consistent X I w P_TSO <-> amt_tso X w.                     (* every witness w *)
Theorem amt_tso_T1_T2b : amt_tso X w <->                                      (* wf_witness X w *)
  (forall x, acyclic (coh_at X w x)) /\ acyclic (ppo_tso X ∪ rfe X w ∪ mo w ∪ rb X w).
Theorem tso_graph_trace :                                                     (* wf_witness X w *)
  (forall x, acyclic (coh_at X w x)) /\ acyclic (ppo_tso X ∪ rfe X w ∪ mo w ∪ rb X w) <->
  exists sb, (forall x, VBuf x (proj x sb)) /\ fifo sb /\ drained sb /\
             presents (hide sb) X /\ respects (hide sb) P_TSO /\ realizes sb w.
(* Litmus.v *)
Theorem LB.ours_allow    : exists w pre, wf_witness X w /\ admissible X I pre /\ consistent X I w pre.
Theorem LB.rc11_forbid   : forall w, wf_witness X w -> ~ rc11_consistent X w.
Theorem ISA2.ours_forbid : forall w pre, wf_witness X w -> admissible X I pre -> ~ consistent X I w pre.
Theorem ISA2.rc11_allow  : exists w, wf_witness X w /\ rc11_consistent X w.
Theorem SB.ours_allow / SB.arm_forbid / RSW.ours_forbid / RSW.arm_allow   (likewise, against arm_consistent)
(* ARMDecl.v *)
Theorem arm_declarative : consistent_ARM <-> arm_consistent.   (* D1 ∧ acyclic(Dc_ARM) ⟺ INTERNAL ∧ EXTERNAL *)
Theorem Dc_ARM_Dc_S : Dc_ARM ⊆ (Dc ∪ S)⁺.
```

### Composite memory (Def. mem:def:tensor)

```coq
(* Tensor.v; C : Cfg, I : cell_op C -> cell_op C -> Prop, A B : Loc C -> bool *)
Definition tens Pc A B nuA nuB s := over (lunion A B) s /\ Pc s /\ nuA (proj_set A s) /\ nuB (proj_set B s).
Lemma tens_true    : tens (fun _ => True) A B nuA nuB s <-> spec_tens A B nuA nuB s.   (* Def. def:tensor-spec *)
Lemma tens_comm    : tens Pc A B nuA nuB s <-> tens Pc B A nuB nuA s.
Lemma tens_assoc   : proj_closed Pc -> tens Pc (A ∪ B) D (tens Pc A B nuA nuB) nuD s <-> tens Pc A (B ∪ D) nuA (tens Pc B D nuB nuD) s.
Theorem big_iff    : proj_closed Pc -> Pc [] -> big Pc fam ls s <-> over (lset_of ls) s /\ Pc s /\ forall x, In x ls -> fam x (proj x s).
Theorem contract_proj_closed I : proj_closed (contract I).
Theorem memory_tensor : V_on I (A ∪ B) s <-> tens (contract I) A B (V_on I A) (V_on I B) s.        (* V_I[A ∪ B] = V_I[A] ⊗ V_I[B] *)
Theorem memory_is_tensor_of_cells : V_on I (lset_of ls) s <-> big (contract I) (fun x => VBuf x) ls s.  (* V_I[ls] = ⊗_{ℓ∈ls} VBuf_ℓ *)
Theorem V_big  : (forall x, In x ls) -> V I s <-> big (contract I) (fun x => VBuf x) ls s.
Corollary nu_big : (forall x, In x ls) -> nu I s <-> exists s', big (contract I) (fun x => VBuf x) ls s' /\ hide s' = s.
Theorem ContractMatters.contract_matters : spec_tens {x} {y} (VBuf x) (VBuf y) s /\ ~ tens (contract I) {x} {y} (VBuf x) (VBuf y) s.
(* Litmus.v *)
Theorem MP.hidden_tensor_is_not_a_product : spec_tens {x} {y} (nu_on I {x}) (nu_on I {y}) l /\ ~ nu_on I ({x} ∪ {y}) l.
```

* `V_on I A` is `V_I[A]` (traces over `A` satisfying the contract whose
  projection at every `ℓ ∈ A` is in `VBuf_ℓ`); `V_on I lfull = V I`.
  `big` folds the binary tensor along an enumeration of the locations,
  `big_iff` shows the result is independent of bracketing and order
  (`big_perm`, `big_app`) whenever `Pc` is closed under projection, and
  `contract_proj_closed` shows the publication contract is, for every `I`
  (the published write at a flush of `s↾A` is the one of `s`, and the
  pending writes quantified over form a subset).  This is the projection
  heredity of `P_I` stated after Def. tensor; with `big_iff` it gives the
  grouping independence of Prop. prop:contract-tensor for the memory
  tensor.
* The contract is what makes `⊗` differ from the product of its
  factors, before and after hiding: `contract_matters` (a release write
  flushed before an earlier relaxed write at another location) and
  `MP.hidden_tensor_is_not_a_product` (message passing with
  release/acquire: both single-cell projections are hidden-cell
  behaviours, the composite trace is not in `ν_RC[{x,y}]`, by
  `MP.ours_forbid` transported through Thm. decl).  So the hidden
  memory is `hide(⊗_{Pc} VBuf_ℓ)` (`nu_big`), and
  `ν_RC[{x}] ⊗_True ν_RC[{y}]` contains a trace outside `ν_RC[{x,y}]`.
* `Tensor.v` is axiom-free; the `MP` results use `classic` through
  `read_source` and Thm. decl.

* `RC11.v` and `ARM.v` take (D1) as a hypothesis (both use
  `rfi ∪ moi ∪ rbi ⊆ po_loc`); `RC11.v` also takes (D2).  `ARM.v` takes the
  dependency relations `addr data ctrl : relation block`, the assumption that
  every dependency starts at a read, and the wait placement (W) of
  eq. wait as four clauses: `addr ⊆ pre`, `data ⊆ pre`, `ctrl;[W] ⊆ pre`
  and `addr;po;[W] ⊆ pre`.  Its theorems hold without `dep ⊆ po`.  The
  clause `(addr ∪ data);rfi` of `dob` is covered by `[rd];pre⁺`, since an
  internal `rf` edge is same-location program order, which lies in
  `pre_0 ⊆ pre`.  The uniform placement `dep ⊆ pre`, `dep ; po ⊆ pre`
  implies (W) (`dep_po_W`), and `arm_containment_dep` is the containment
  under it.  (W) is strictly weaker, on each clause: for Ex. mpctrl
  (`Litmus.MPCtrl`, a control dependency into a read) `pre_0` satisfies (W)
  and not `dep ⊆ pre`, and for Ex. datastore (`Litmus.DataStore`, a data
  dependency followed by an unrelated store) `pre_0 ∪ data` satisfies (W)
  and not `dep ; po ⊆ pre`.  In both, the witness of the outcome is
  consistent for that `pre` and ARMv8-consistent by `arm_containment`
  (`Litmus.MPCtrl.arm_allow`, `Litmus.DataStore.arm_allow`), and every
  admissible `pre` with the uniform placement makes every well-formed
  witness inconsistent (`Litmus.MPCtrl.uniform_forbid`,
  `Litmus.DataStore.uniform_forbid`); the admissible order
  `pre_u = pre_0 ∪ dep;po?` has the uniform placement
  (`Litmus.MPCtrl.uniform_admissible`, `Litmus.DataStore.uniform_admissible`,
  and `forbid_pre_u` in each module).
* `TSOAMT.v` transcribes the four axioms of Alglave, Maranget and
  Tautschnig (AMT: SC PER LOCATION, NO THIN AIR, OBSERVATION, PROPAGATION)
  and their TSO instance (`ppo = po \ WR`, `prop = ppo ∪ fences ∪ rfe ∪ fr`)
  on the read/write fragment, where `mfence` is empty and `co` is `mo`.
  For every well-formed TSO candidate and every witness, (D1) is SC PER
  LOCATION and (D2) with `pre = P_TSO` is PROPAGATION, which implies the
  other two axioms (`tso_amt`).  `I_TSO` relates no pair whose first
  operation is a read, so `[rd];pre⁺ = [rd];po` for every `pre` with
  `P_TSO ⊆ pre ⊆ po`: `ppo_pre = ppo_TSO` (`ppo_pre_tso`), and consistency
  is the same for all such `pre` (`consistent_pre_tso`, `tso_amt_pre`).
  A well-formed witness satisfies AMT's TSO iff a drained trace of
  `V_TSO` that respects all of `po` realizes it (`tso_amt_witness_po`).  With AMT's
  explicit initial writes the model is the same for every well-formed
  witness (`amt_tso_init_iff`, `tso_amt_init`).  `tso_graph_trace` is Cor. tso-graph-trace for
  candidates with the handle convention (`wf_cand`, Def. cand): a drained
  trace whose hiding presents `X` and respects `P_TSO` is in `V_TSO` iff it
  is a FIFO trace of the cells (`tso_V_fifo`; `fifo`: of two writes of one
  thread, the one issued first is published first).  Such a trace issues
  each thread's writes in increasing handle order (`tso_wr_handle_order`),
  the side condition of `V↑_TSO` in `TSO.v`.
* `ARMDecl.v` replaces `ppo_pre` by ARM's own intra-thread generators and
  keeps the communication part of (D2).  `Dc_ARM` differs from the
  generators of `ob` only by the internal edges `moi ∪ rbi`; under (D1)
  every `ob` edge into the source of such an edge can be redirected to its
  target, so the two acyclicity conditions agree.  `arm_declarative`
  assumes of the dependency relations that `data ⊆ _ × W`, and
  `Dc_ARM_Dc_S` assumes the hypotheses of `ARM.v`.  By `arm_declarative`,
  ARMv8 consistency on the fragment is (D1) together with the acyclicity
  of `Dc_ARM`, the shape of the ARMv8 row of the shapes table of
  `sec:mem:compare`.
* Together: ours ⇒ COHERENCE (`rc11_containment`) but not NO-THIN-AIR
  (`LB`), and RC11 ⇏ ours (`ISA2`); ours + `S` ⇒ ARM (`arm_containment`),
  ours ⇏ ARM (`SB`), ARM ⇏ ours (`RSW`).  Ours is incomparable with RC11
  and with ARM, and `ARMDecl.v` is the exact ARM axiom in our shape;
  `sec:mem:compare` separates RC11 from ARM as well, by LB and
  Ex. sbrelacq.  The TSO instance with `pre = P_TSO` is exactly AMT's TSO
  (`tso_amt`).
* `TSO.v` is stated over the `TSO_cfg` instance, where no two writes are
  semi-independent, so the contract at a flush says the published write has
  the least handle among the thread's pending writes.  The machine's
  successor states are specified pointwise (memory and buffers are
  functions), which avoids functional extensionality; `tstep_det` shows the
  machine is deterministic up to extensional equality.  `tso_traces` is
  axiom-free.

Axioms: `Classical_Prop.classic` is the one axiom (check with `Print Assumptions`).
No `Admitted`.

## Design decisions (differences in presentation from the paper)

* **Traces are lists of blocks**, not of events. The transition labels of
  Def. cell are blocks, and every block of `V`, flushes included, is
  atomic, as in the complete, globally atomic traces of Def. model.
* **`I` is a parameter.** The theorems are proved for every relation `I` on
  invocations that relates no two invocations at the same location; every
  mode-induced relation is one (`Cell.mode_indep_cross`; Lemma shape for
  RC), and the theorems are instantiated to the relations of TSO, PSO and
  RC.  This is the shape property `po_loc ⊆ po \ I` that `sec:mem:decl`
  uses, and the fixed-witness characterization needs it
  (`witness_characterization_needs_HI`).
* **Flush handles.** The realizing trace that `realization_witness` builds
  gives every flush block handle `0`, whereas the proof of Lemma realize
  gives the flush pairs distinct fresh handles.  Every notion of the
  characterization (`V I`, `hide`, `drained`, `pub_before`, `src`,
  `realizes`) is invariant under renaming flush handles
  (`Pending.flush_renaming`), and `Pending.freshen` renames them to
  pairwise distinct handles outside those of the candidate
  (`realization_witness_fresh`, `witness_characterization_fresh`,
  `witness_characterization_dep_fresh`).  When the candidate's handles are
  unique within each thread, the renamed trace has handles unique within
  each thread (`fresh_thread_unique_handles`,
  `witness_characterization_dep_handles`).
* **Operations are blocks.** A candidate's operations carry thread,
  location, mode, value and handle, so `presents` is a permutation and the
  bijection of Def. present is the identity.
* **Witnesses are relations** (`mo`, `rf`), with the initial write implicit:
  `mo` is a strict total order on the writes of each location, `rf` is
  functional, a read without source reads `0`, and `rb r u` holds iff every
  source of `r` is `mo`-before `u` (vacuously, for the initial write).
* **Program order is a field of the candidate** (`po`), total per thread,
  with Assumption handles as the well-formedness condition `po_handles`.
* **Potentials instead of induction on cycles.** Both acyclicity claims of
  Lemma extract and Claim 1 of Lemma realize are proved by exhibiting a
  strictly increasing potential (`Prelude.acyclic_by_rel_potential`); the
  potential for Claim 1 gives issue nodes a value from the reads reaching
  them by `pre`, which replaces the "detour" argument of the paper.
* **Classical logic** is assumed (`Stdlib.Logic.Classical`) so that
  potentials and maxima can be specified rather than computed.

## Building

The files are listed in `_CoqProject` (root `-R memory memory`); the usual
`./configure && make` builds them with the rest of the development.  To
build only this directory against an already compiled `models/RelaxedSignature.vo`:

```sh
for f in Prelude Cell Tensor Declarative Pending Extraction Realization Equivalence \
         Consequences RC11 ARM TSO TSOAMT ARMDecl Litmus; do
  rocq compile -R interfaces interfaces -R models models -R memory memory memory/$f.v
done
```

Verified with Rocq 9.3.0.
