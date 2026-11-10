(** * RelaxedHoareWSLRAProg: the program layer of the write-snapshot (WS)
      client over the LRA SeqLock specification

    Plan: [.rocq-review/tasks/RLHL-ws-lra.md], step 1 (author request
    2026-11-10: the WS client of the paper, Fig. fig:overview-composition,
    on top of the LRA SeqLock of [RelaxedHoareSLLRAProg]).  This file holds
    definitions and execution-level facts only.  It proves no RLHL triple
    and no copy-cat or relaxed-linearizability result.

    ** The objects
    - Overlay [F_WS si]: one operation [ws v] with result [list nat] (the
      collected values); handles [nat]; semi-independence relation [si], a
      parameter ([si_none] is the empty one); all modes [Local]
      ([F_WS_well_formed] for every irreflexive [si]).
    - Weak specification [VF_WS si : LTS (F_WS si)], from [vws_init = []].
      The state is the list of published values.  The invocation of
      [ws v] publishes [v] ([v :: pub]).  The response of [ws v] with
      result [S] is enabled iff [In v S] and [incl S pub]; it keeps the
      state.  It has no error transition and ignores handles and threads,
      like [WHWQ/POQueueRD].  [vws_step_mono]: [pub] only grows.
    - Participants: for a bound [n], thread [t] participates iff
      [Pos.to_nat t <= n] ([participant]); its instance is [Pos.to_nat t];
      the writer map is [twn i = Pos.of_nat i] ([twn_inst], [inst_twn]).
    - Underlay: the overlay of the LRA SeqLock, [F2 usi] (operations
      [fW i vx vy] and [fR i]), for every relation [usi]; the executions
      use [usi = slx] and the LTS [RelaxedHoareSpec.EI (F := F2 slx) δF]
      from [(A0, [])], the interface that
      [RelaxedHoareSLLRARead.sllra_main] exports.
    - Program ([wsnext], under [RelaxedHoareRun.run]); [ws v] by a
      participant [t] with [i = Pos.to_nat t]:
      {[
        fW i 1 v; prev := [v];
        repeat { S := [];
                 for j = 1..n: (f, u) := fR j; if f <> 0 then S := add u S;
                 if S = prev then return S else prev := S }
      ]}
      The paper's set [S] is a duplicate-free list in instance order:
      [add_new u S] appends [u] only if it is not in [S] ([add_new_nodup],
      [in_add_new]).  The test [S = prev] is list equality ([nl_eqb]).
      This is stricter than set equality: two scans may collect the same
      set in a different order (when values repeat across instances, or
      when a thread writes again), and then the loop scans once more.
      Once the memory is quiescent, this costs at most one extra scan.  It
      affects termination only, not safety: the derivation does not
      constrain [prev] ([RelaxedHoareWSLRAProof.winv]).  No call carries a
      dependency tag ([wsnext_shape]); calls on different instances may
      reorder at the module frontier ([slx]), calls on the own instance
      stay ordered.
    - Module [Mws usi si n : RelaxedModuleImpl (F2 usi) (F_WS si)]; a
      call of a non-participant runs [RelaxedHoareSLLRAProg.div] and has
      no trace ([ws_nonpart]).

    ** The step machine (for the proof step)
    - States: [WsWr] (before the write); [WsRd j acc prev] (before the
      read of instance [j]; [acc] is the set collected so far in this
      scan, [prev] the set of the previous scan, initially [[v]]);
      [WsDone r].
    - Call 0 is [fW i 1 v], continuing with [WsRd 1 [] [v]].  Scan [m]
      (from 0) reads instance [j] (from 1) at call [1 + m * n + (j - 1)].
      The response [p] of [fR j] continues with [after_rd n j acc prev p]:
      [WsRd (S j) (scan_step acc p) prev] if [j < n], otherwise
      [scan_end (scan_step acc p) prev] = [WsDone _] if the scan equals
      [prev], else [WsRd 1 [] _].

    ** Main results
    - Productions: [scan_exec] (one scan from any [WsRd j acc prev],
      generic in [n]), [scans_exec] (any number of scans until the test
      succeeds, [scans_ok]), [ws_prod] (the whole method:
      [wr_evs ++ scans_evs]), [ws_prod1] (one scan).  All generic in
      [n], the handles and the read results.
    - Executions over [EI δF] from [(A0, [])], with completeness:
      - [ws_exec_a]: [n = 1]; thread 1 calls [ws v] and returns [[v]].
      - [ws_exec_b]: [n = 2]; threads 1 and 2 call [ws a] and [ws b],
        overlapping; they return [[a]] and [[b]].  With [a <> b] the
        results are incomparable ([ws_b_incomparable]): the weak, not the
        strong, outcome (paper Sec. 6.2; the trace is not a copy-cat trace
        over the strong specification,
        [RelaxedHoareWSLRAComp.ws_b_not_strong]).  Thread 1's read of
        instance 2 is emitted before its own write of instance 1 (an
        [slx] crossing against program order; [ws_exec_c], via
        [ws_exec_b_full], which gives the whole underlay word
        [ws_b_under]).  Without such a
        crossing the outcome is impossible over the sequential [EI δF]
        (argued in the comment before [ws_b_trace], not mechanized).
    - Sanity of [VF_WS]: [ws_a_rtraces], [ws_b_rtraces]: both overlay
      traces are traces of the copy-cat over [VF_WS si] from [[]].

    ** Scope and limitations
    - Execution level only.  The invariant is [RelaxedHoareWSLRAInv]; the
      RLHL derivation and the conclusion
      [RCompLin (Mws slx si n) (EI δF) (A0, []) (VF_WS si) []] are
      [RelaxedHoareWSLRAProof.ws_main] and [ws_complin].
      [RelaxedHoareLog.rlhl_complin_eihlv]
      fixes [VF := EI δF]; for [VF_WS] the same chain is
      [RelaxedHoareCompLin.rlhl_complin] (any [VF]), then
      [RelaxedHoareLog.complin_log_under] and
      [RelaxedHoareCompLinSpec.complin_hlift_under].
    - [VF_WS] constrains each response by the published values only; it
      does not relate the results of different calls.  The strong
      specification [VF_WS_strong] and the negative [ws_not_strong] are in
      [RelaxedHoareWSLRAComp], with the composition with the SeqLock
      module (conditional on the pending absorption).
    - Dependency policy (an assumption of the model).  The source branches
      on the flag of every read ([if f <> 0]), but the step machine issues
      every call untagged ([wsnext_shape]).  This models the compiled
      source only if the dependency policy of the SeqLock interface makes
      no read control-ordered: [ctrlops_SL ⊆ {fW}].  This is the analogue
      of the paper's [ctrlops_Mem = {wrt}] (Appendix app:impl-sources,
      implementation-details.tex:106).  The write is the first call of a
      method, so its control dependency is empty and it is untagged
      either way.  If reads were control-ordered, every read after the
      first one of a method would carry the handles of the earlier reads
      and wait for their responses.  Then thread 1's [fR 2] in [ws_exec_b]
      would wait for its [fR 1], which follows its own [fW 1] (same
      instance); so [ws_exec_b] would not be an execution of the compiled
      source.  The weak outcome itself would stay reachable: thread 2's
      first read [fR 1] has no control dependency and may still overtake
      its own [fW 2] (argued, not mechanized).
    - The underlay [EI δF] is one atomic pair register per instance, with
      the effect at the invocation: a read returns the pair that is
      current at its invocation.  So the weak outcome of [ws_exec_b]
      comes from a read passing the caller's own write (a store-buffering
      reordering, [ws_exec_c]), not from stale reads as in the paper's
      view-based SeqLock (Sec. sec:vlhl-writesnapshot;
      [examples/View/WSSeqLockNotStrong]).
    - The executions fix [n] and the threads; values and [si] are
      generic.
    - P1 for the underlay (only [twn i] writes instance [i]) is not
      stated as a trace lemma here; [wsnext_shape] gives its machine-level
      form (every write is [fW i 1 v] on the caller's instance), and
      [RelaxedHoareWSLRAComp.ws_write_guard] adds that such a write passes
      the guard of [M2w slx twn] ([twn i = t]).

    ** K / S / P / R
    - K: every [Lemma]/[Theorem]/[Corollary] of this file (41 results)
      is closed under the global context ([Print Assumptions], Rocq
      9.2.0, 2026-11-10).
    - S: as listed above.
    - P: paper Fig. fig:overview-composition (WS client), Sec. 6.2 (the
      weak-not-strong outcome).
    - R: task RLHL-ws-lra (author request); no reviewer concern by
      itself. *)

From Stdlib Require Import List Bool Arith.PeanoNat PArith.PArith micromega.Lia.
Require Import models.EffectSignatures.
Require Import models.RelaxedSignature.
Require Import models.LinCCAL.
Require Import models.simlin.RelaxedLTS.
Require Import models.simlin.RelaxedLang.
Require Import models.simlin.RelaxedSemantics.
Require Import models.simlin.RelaxedModuleSemantics.
Require Import models.simlin.RelaxedTraceLin.
Require Import models.simlin.RelaxedGSim.
Require Import models.simlin.RelaxedHoareSpec.
Require Import models.simlin.RelaxedHoareCompLin.
Require Import models.simlin.RelaxedHoareRun.
Require Import models.view.PrefixView.
Require Import examples.Relaxed.RelaxedHoareSL2Prog.
Require Import examples.Relaxed.RelaxedHoareSLLRAProg.

Import ListNotations.

Module RelaxedHoareWSLRAProg.
  Import LinCCALBase.
  Import RelaxedSig.
  Import RelaxedLTSSpec.
  Import RelaxedLang.
  Import RelaxedSemantics.
  Import RelaxedHoareRun.
  Import RelaxedHoareSLLRAProg.RelaxedHoareSLLRAProg.

  Local Abbreviation FSig := RelaxedHoareSL2Prog.RelaxedHoareSL2Prog.FSig.

  (** ** Part 1. The overlay interface [F_WS] *)

  Inductive WSOp : Type := ws (v : nat).

  Definition ws_arg (o : WSOp) : nat := match o with ws v => v end.

  Definition ws_ar (o : WSOp) : Type := list nat.

  Definition WSSig : Sig.t := {| Sig.op := WSOp; Sig.ar := ws_ar |}.

  Definition F_WS (si : WSOp -> WSOp -> Prop) : RelaxedSig.t :=
    {| effect := WSSig; handle := nat; semi_independent := si; mode := fun _ => Local |}.

  Lemma F_WS_well_formed (si : WSOp -> WSOp -> Prop) :
    (forall o, ~ si o o) -> RelaxedSig.well_formed (F_WS si).
  Proof.
    intros Hirr. constructor; cbn.
    - intros o H. exact (Hirr o H).
    - intros; exact I.
    - intros; exact I.
  Qed.

  (** The empty relation. *)
  Definition si_none : WSOp -> WSOp -> Prop := fun _ _ => False.

  Lemma F_WS_none_well_formed : RelaxedSig.well_formed (F_WS si_none).
  Proof. apply F_WS_well_formed. intros o []. Qed.

  (** Overlay call keys. *)
  Definition wk (si : WSOp -> WSOp -> Prop) (t : tid) (h : nat) : CallKey (F_WS si) := (t, h).

  (** ** Part 2. The weak specification [VF_WS] *)

  Definition vws_step {si : WSOp -> WSOp -> Prop} (ev : ThreadEvent (F_WS si)) (pub pub' : list nat) : Prop :=
    match te_ev _ ev with
    | InvEv _ o => pub' = ws_arg o :: pub
    | ResEv _ o r => In (ws_arg o) r /\ incl r pub /\ pub' = pub
    end.

  Definition VF_WS (si : WSOp -> WSOp -> Prop) : LTS (F_WS si) :=
    {| State := list nat; Step := @vws_step si; Error := fun _ _ => False |}.

  Definition vws_init : list nat := [].

  Lemma vws_inv_iff si t h v (pub pub' : list nat) :
    Step (VF_WS si) (Build_ThreadEvent t (@InvEv (F_WS si) h (ws v))) pub pub' <-> pub' = v :: pub.
  Proof. reflexivity. Qed.

  Lemma vws_res_iff si t h v (r pub pub' : list nat) :
    Step (VF_WS si) (Build_ThreadEvent t (@ResEv (F_WS si) h (ws v) r)) pub pub' <->
    In v r /\ incl r pub /\ pub' = pub.
  Proof. reflexivity. Qed.

  (** The published values only grow. *)
  Lemma vws_step_mono si ev (pub pub' : list nat) : Step (VF_WS si) ev pub pub' -> incl pub pub'.
  Proof.
    destruct ev as [t [h o | h o r]]; cbn.
    - intros -> x Hx. right. exact Hx.
    - intros (_ & _ & ->) x Hx. exact Hx.
  Qed.

  (** ** Part 3. Participants *)

  Definition participant (n : nat) (t : tid) : Prop := Pos.to_nat t <= n.

  Definition twn (i : nat) : tid := Pos.of_nat i.

  Lemma twn_inst t : twn (Pos.to_nat t) = t.
  Proof. unfold twn. apply Pos2Nat.id. Qed.

  Lemma inst_twn i : 1 <= i -> Pos.to_nat (twn i) = i.
  Proof. intros Hi. unfold twn. apply Nat2Pos.id. lia. Qed.

  Lemma participant_inst n t : participant n t -> 1 <= Pos.to_nat t <= n.
  Proof. unfold participant. pose proof (Pos2Nat.is_pos t). lia. Qed.

  Lemma participant_dec n t : {participant n t} + {~ participant n t}.
  Proof.
    unfold participant. destruct (Nat.leb (Pos.to_nat t) n) eqn:E.
    - left. apply Nat.leb_le. exact E.
    - right. apply Nat.leb_gt in E. lia.
  Defined.

  (** ** Part 4. The program *)

  (** *** Collected sets *)

  (** [add_new u S]: append [u] unless it is already in [S]. *)
  Definition add_new (u : nat) (acc : list nat) : list nat :=
    if existsb (Nat.eqb u) acc then acc else acc ++ [u].

  (** One read [(f, u)] of a scan: collect [u] if [f <> 0]. *)
  Definition scan_step (acc : list nat) (p : nat * nat) : list nat :=
    if Nat.eqb (fst p) 0 then acc else add_new (snd p) acc.

  (** The set collected by a whole scan with read results [ps]. *)
  Definition scan_set (ps : list (nat * nat)) : list nat := fold_left scan_step ps [].

  Fixpoint nl_eqb (l l' : list nat) : bool :=
    match l, l' with
    | [], [] => true
    | x :: l, y :: l' => Nat.eqb x y && nl_eqb l l'
    | _, _ => false
    end.

  Lemma nl_eqb_spec l l' : nl_eqb l l' = true <-> l = l'.
  Proof.
    revert l'. induction l as [| x l IH]; intros [| y l']; cbn; split; intros H;
      try discriminate; try reflexivity.
    - apply andb_true_iff in H as [Hxy Hl]. apply Nat.eqb_eq in Hxy. apply IH in Hl. subst. reflexivity.
    - injection H as -> ->. rewrite Nat.eqb_refl. cbn. apply IH. reflexivity.
  Qed.

  Lemma nl_eqb_refl l : nl_eqb l l = true.
  Proof. apply nl_eqb_spec. reflexivity. Qed.

  Lemma in_add_new x u acc : In x (add_new u acc) <-> u = x \/ In x acc.
  Proof.
    unfold add_new. destruct (existsb (Nat.eqb u) acc) eqn:E.
    - apply existsb_exists in E as (y & Hy & Huy). apply Nat.eqb_eq in Huy. subst y.
      split; [intros H; right; exact H | intros [<- | H]; [exact Hy | exact H]].
    - rewrite in_app_iff. cbn. tauto.
  Qed.

  Lemma add_new_nodup u acc : NoDup acc -> NoDup (add_new u acc).
  Proof.
    intros Hnd. unfold add_new. destruct (existsb (Nat.eqb u) acc) eqn:E; [exact Hnd |].
    apply NoDup_app; [exact Hnd | repeat constructor; intros [] |].
    intros x Hx [Hux | []]. subst x.
    assert (Ht : existsb (Nat.eqb u) acc = true)
      by (apply existsb_exists; exists u; split; [exact Hx | apply Nat.eqb_refl]).
    congruence.
  Qed.

  Lemma in_scan_step x acc p : In x (scan_step acc p) <-> (fst p <> 0 /\ snd p = x) \/ In x acc.
  Proof.
    unfold scan_step. destruct (Nat.eqb_spec (fst p) 0) as [E | Hn].
    - split; [intros H; right; exact H | intros [[Hf _] | H]; [contradiction | exact H]].
    - rewrite in_add_new. tauto.
  Qed.

  Lemma scan_step_nodup acc p : NoDup acc -> NoDup (scan_step acc p).
  Proof. intros Hnd. unfold scan_step. destruct (Nat.eqb (fst p) 0); [exact Hnd | exact (add_new_nodup _ _ Hnd)]. Qed.

  (** A scan collects exactly the values of the reads with a non-zero
      flag, without duplicates. *)
  Lemma in_fold_scan x ps acc :
    In x (fold_left scan_step ps acc) <-> In x acc \/ exists p, In p ps /\ fst p <> 0 /\ snd p = x.
  Proof.
    revert acc. induction ps as [| p ps IH]; intros acc; cbn.
    - split; [intros H; left; exact H | intros [H | (p & [] & _)]; exact H].
    - rewrite IH, in_scan_step. split.
      + intros [[Hp | H] | (q & Hq & Hq')].
        * right. exists p. split; [left; reflexivity | exact Hp].
        * left. exact H.
        * right. exists q. split; [right; exact Hq | exact Hq'].
      + intros [H | (q & [<- | Hq] & Hq')].
        * left. right. exact H.
        * left. left. exact Hq'.
        * right. exists q. split; [exact Hq | exact Hq'].
  Qed.

  Lemma fold_scan_nodup ps acc : NoDup acc -> NoDup (fold_left scan_step ps acc).
  Proof.
    revert acc. induction ps as [| p ps IH]; intros acc Hnd; cbn; [exact Hnd |].
    apply IH. exact (scan_step_nodup _ _ Hnd).
  Qed.

  Lemma scan_set_nodup ps : NoDup (scan_set ps).
  Proof. apply fold_scan_nodup. constructor. Qed.

  (** *** The step machine *)

  Inductive WsSt : Type :=
  | WsWr
  | WsRd (j : nat) (acc prev : list nat)
  | WsDone (r : list nat).

  (** The termination test at the end of a scan. *)
  Definition scan_end (acc prev : list nat) : WsSt :=
    if nl_eqb acc prev then WsDone acc else WsRd 1 [] acc.

  (** The continuation of the read of instance [j] with result [p]. *)
  Definition after_rd (n j : nat) (acc prev : list nat) (p : nat * nat) : WsSt :=
    if Nat.ltb j n then WsRd (S j) (scan_step acc p) prev else scan_end (scan_step acc p) prev.

  (** [ws v] by the participant of instance [i], with [n] instances.  No
      call is tagged. *)
  Definition wsnext (n i v : nat) (st : WsSt) : SStep FSig WsSt (list nat) :=
    match st with
    | WsWr => SCall (fW i 1 v) [] (fun _ => WsRd 1 [] [v])
    | WsRd j acc prev => SCall (fR j) [] (fun p => after_rd n j acc prev p)
    | WsDone r => SDone r
    end.

  (** Every call is untagged; the only write is [fW i 1 v], on the
      caller's instance. *)
  Lemma wsnext_shape n i v st :
    match wsnext n i v st with
    | SCall op dix _ => dix = [] /\ (op = fW i 1 v \/ exists j, op = fR j)
    | SDone _ => True
    end.
  Proof.
    destruct st as [| j acc prev | r]; cbn.
    - split; [reflexivity | left; reflexivity].
    - split; [reflexivity | right; exists j; reflexivity].
    - exact I.
  Qed.

  Lemma scan_end_eq acc : scan_end acc acc = WsDone acc.
  Proof. unfold scan_end. rewrite nl_eqb_refl. reflexivity. Qed.

  Lemma scan_end_neq acc prev : acc <> prev -> scan_end acc prev = WsRd 1 [] acc.
  Proof.
    intros Hn. unfold scan_end. destruct (nl_eqb acc prev) eqn:E; [| reflexivity].
    apply nl_eqb_spec in E. contradiction.
  Qed.

  (** *** The module *)

  Definition Mws (usi : FOp -> FOp -> Prop) (si : WSOp -> WSOp -> Prop) (n : nat) :
      RelaxedModuleImpl (F2 usi) (F_WS si) :=
    fun op t =>
      match op as o return Prog (F2 usi) (ws_ar o) with
      | ws v =>
          if Nat.leb (Pos.to_nat t) n then run (G := F2 usi) (wsnext n (Pos.to_nat t) v) [] WsWr
          else div
      end.

  Lemma Mws_part usi si n t v :
    participant n t -> Mws usi si n (ws v) t = run (G := F2 usi) (wsnext n (Pos.to_nat t) v) [] WsWr.
  Proof.
    unfold participant. intros Hp. unfold Mws. cbv beta iota.
    apply Nat.leb_le in Hp. rewrite Hp. reflexivity.
  Qed.

  (** A non-participant's call has no trace. *)
  Lemma ws_nonpart usi si n t v tr (r : list nat) :
    ~ participant n t -> ~ program_produces_tagged t (Mws usi si n (ws v) t) tr r.
  Proof.
    unfold participant. intros Hp. unfold Mws. cbv beta iota.
    apply Nat.nle_gt, Nat.leb_gt in Hp. rewrite Hp. apply div_no_produce.
  Qed.

  (** ** Part 5. Method traces *)

  Lemma exec_tagged_app {E R} t (c1 c2 c3 : ProgramConfig E R) tr1 tr2 :
    program_execution_tagged t c1 tr1 c2 -> program_execution_tagged t c2 tr2 c3 ->
    program_execution_tagged t c1 (tr1 ++ tr2) c3.
  Proof.
    intros H1. induction H1 as [c | c1 c2 c2' tr Hs Hx IH | c1 c2 c2' m tr Hs Hx IH]; intros H2; cbn.
    - exact H2.
    - eapply tagged_execution_silent; [exact Hs | exact (IH H2)].
    - eapply tagged_execution_emit; [exact Hs | exact (IH H2)].
  Qed.

  Section RunSteps.
    Context {G : RelaxedSig.t} {St R : Type} (next : St -> SStep (effect G) St R) (t : tid).

    (** One call of a [run] machine: its invocation (tagged with the
        handles of [dix] resolved so far) and its response [r]. *)
    Lemma run_call_exec hs st op dix k h H (r : Sig.ar op) tr c' :
      next st = SCall op dix k -> handle_fresh h H ->
      program_execution_tagged t
        (Build_ProgramConfig (run next (hs ++ [h]) (k r)) (Build_FutureEntry h (Resolved op r) :: H)) tr c' ->
      program_execution_tagged t (Build_ProgramConfig (run next hs st) H)
        (Build_TaggedEvent (Build_ThreadEvent t (InvEv h op)) (fun q => dep_of hs dix q /\ resolved_in H q)
         :: Build_TaggedEvent (Build_ThreadEvent t (ResEv h op r)) no_deps :: tr) c'.
    Proof.
      intros Hn Hf Hx. rewrite run_unfold, Hn. cbv beta iota.
      eapply tagged_execution_emit; [apply tagged_futureD; exact Hf | cbv beta].
      eapply tagged_execution_emit; [apply tagged_wait_pending; apply resolve_here | cbv beta].
      exact Hx.
    Qed.
  End RunSteps.

  Lemma dep_of_nil {A : Type} (hs : list A) q : ~ dep_of hs [] q.
  Proof. intros (x & [] & _). Qed.

  Definition hbound {usi : FOp -> FOp -> Prop} (H : FutureStore (F2 usi)) (h : nat) : Prop :=
    forall q : nat, In q (map (fe_handle (F2 usi)) H) -> q < h.

  Section Productions.
    Context (usi : FOp -> FOp -> Prop) (t : tid) (n i v : nat).

    Local Abbreviation nx := (wsnext n i v).

    (** The untagged events of reads of instances [j, j+1, ...] with
        results [ps], on handles [h, h+1, ...]. *)
    Fixpoint rd_evs (h j : nat) (ps : list (nat * nat)) : list (ThreadEvent (F2 usi)) :=
      match ps with
      | [] => []
      | p :: ps' =>
          Build_ThreadEvent t (@InvEv (F2 usi) h (fR j)) ::
          Build_ThreadEvent t (@ResEv (F2 usi) h (fR j) p) :: rd_evs (S h) (S j) ps'
      end.

    (** The untagged events of the write, on handle [h]. *)
    Definition wr_evs (h : nat) : list (ThreadEvent (F2 usi)) :=
      [Build_ThreadEvent t (@InvEv (F2 usi) h (fW i 1 v));
       Build_ThreadEvent t (@ResEv (F2 usi) h (fW i 1 v) tt)].

    (** The untagged events of consecutive scans, from handle [h]. *)
    Fixpoint scans_evs (h : nat) (pss : list (list (nat * nat))) : list (ThreadEvent (F2 usi)) :=
      match pss with
      | [] => []
      | ps :: pss' => rd_evs h 1 ps ++ scans_evs (h + length ps) pss'
      end.

    (** The rest of a scan, from the read of instance [j], with results
        [p :: ps], reaches the termination test. *)
    Lemma scan_exec prev :
      forall ps j acc p hs (H : FutureStore (F2 usi)) h,
        j + length ps = n -> hbound H h ->
        exists tr hs' H',
          program_execution_tagged t (Build_ProgramConfig (run (G := F2 usi) nx hs (WsRd j acc prev)) H) tr
            (Build_ProgramConfig (run (G := F2 usi) nx hs' (scan_end (fold_left scan_step (p :: ps) acc) prev)) H') /\
          map untag tr = rd_evs h j (p :: ps) /\
          Forall (fun m : TaggedEvent (F2 usi) => forall q, ~ tev_deps m q) tr /\
          hbound H' (h + S (length ps)) /\ (all_resolved H -> all_resolved H').
    Proof.
      induction ps as [| p' ps IH]; intros j acc p hs H h Hlen Hb.
      - cbn in Hlen. rewrite Nat.add_0_r in Hlen. subst j.
        do 3 eexists. split; [| split; [| split; [| split]]].
        + apply (@run_call_exec (F2 usi) _ _ nx t hs (WsRd n acc prev) (fR n) [] (fun p0 => after_rd n n acc prev p0) h H p).
          * reflexivity.
          * intros Hin. apply Hb in Hin. lia.
          * cbv beta. unfold after_rd. rewrite Nat.ltb_irrefl. apply tagged_execution_refl.
        + reflexivity.
        + constructor; [intros q [Hq _]; exact (dep_of_nil _ _ Hq) | constructor; [intros q [] | constructor]].
        + intros q Hq. cbn in Hq. destruct Hq as [<- | Hq]; [lia | apply Hb in Hq; lia].
        + intros Hr. constructor; [exact I | exact Hr].
      - cbn in Hlen.
        destruct (IH (S j) (scan_step acc p) p' (hs ++ [h]) (@Build_FutureEntry (F2 usi) h (@Resolved (F2 usi) (fR j) p) :: H) (S h))
          as (tr & hs' & H' & Hx & Hm & Hd & Hb' & Hr').
        { lia. }
        { intros q Hq. cbn in Hq. destruct Hq as [<- | Hq]; [lia | apply Hb in Hq; lia]. }
        exists (Build_TaggedEvent (Build_ThreadEvent t (@InvEv (F2 usi) h (fR j))) (fun q => dep_of hs [] q /\ resolved_in H q)
                :: Build_TaggedEvent (Build_ThreadEvent t (@ResEv (F2 usi) h (fR j) p)) no_deps :: tr), hs', H'.
        split; [| split; [| split; [| split]]].
        + apply (@run_call_exec (F2 usi) _ _ nx t hs (WsRd j acc prev) (fR j) [] (fun p0 => after_rd n j acc prev p0) h H p).
          * reflexivity.
          * intros Hin. apply Hb in Hin. lia.
          * cbv beta. unfold after_rd. rewrite (proj2 (Nat.ltb_lt j n) ltac:(lia)). exact Hx.
        + cbn [map]. rewrite Hm. reflexivity.
        + constructor; [intros q [Hq _]; exact (dep_of_nil _ _ Hq) | constructor; [intros q [] | exact Hd]].
        + intros q Hq. apply Hb' in Hq. cbn. lia.
        + intros Hr. apply Hr'. constructor; [exact I | exact Hr].
    Qed.

    (** Consecutive scans [pss] from the set [prev]: each scan reads all
        [n] instances; the last scan, and only it, equals the previous
        set, and the result is that set. *)
    Fixpoint scans_ok (prev : list nat) (pss : list (list (nat * nat))) (r : list nat) : Prop :=
      match pss with
      | [] => False
      | ps :: pss' =>
          length ps = n /\
          ((scan_set ps = prev /\ pss' = [] /\ r = prev) \/
           (scan_set ps <> prev /\ scans_ok (scan_set ps) pss' r))
      end.

    Lemma scans_exec :
      forall pss prev r hs (H : FutureStore (F2 usi)) h,
        1 <= n -> scans_ok prev pss r -> hbound H h -> all_resolved H ->
        exists tr c',
          program_execution_tagged t (Build_ProgramConfig (run (G := F2 usi) nx hs (WsRd 1 [] prev)) H) tr c' /\
          program_terminal c' r /\ map untag tr = scans_evs h pss /\
          Forall (fun m : TaggedEvent (F2 usi) => forall q, ~ tev_deps m q) tr.
    Proof.
      induction pss as [| ps pss IH]; intros prev r hs H h Hn Hok Hb Hr; [destruct Hok |].
      destruct Hok as (Hlen & Hok).
      destruct ps as [| p ps]; [cbn in Hlen; lia |].
      destruct (scan_exec prev ps 1 [] p hs H h ltac:(cbn in Hlen; lia) Hb) as (tr1 & hs1 & H1 & Hx1 & Hm1 & Hd1 & Hb1 & Hr1).
      change (fold_left scan_step (p :: ps) []) with (scan_set (p :: ps)) in Hx1.
      destruct Hok as [(Heq & -> & ->) | (Hne & Hok)].
      - exists tr1, (Build_ProgramConfig (Ret prev) H1). split; [| split; [| split]].
        + rewrite <- (app_nil_r tr1). apply (exec_tagged_app t _ _ _ tr1 [] Hx1).
          rewrite Heq, scan_end_eq, run_unfold. cbn. apply tagged_execution_refl.
        + constructor. exact (Hr1 Hr).
        + cbn [scans_evs]. rewrite app_nil_r. exact Hm1.
        + exact Hd1.
      - destruct (IH (scan_set (p :: ps)) r hs1 H1 (h + length (p :: ps)) Hn Hok Hb1 (Hr1 Hr))
          as (tr2 & c' & Hx2 & Ht & Hm2 & Hd2).
        exists (tr1 ++ tr2), c'. split; [| split; [exact Ht | split]].
        + apply (exec_tagged_app t _ (Build_ProgramConfig (run (G := F2 usi) nx hs1 (WsRd 1 [] (scan_set (p :: ps)))) H1)
                   _ tr1 tr2); [| exact Hx2].
          rewrite <- (scan_end_neq _ _ Hne). exact Hx1.
        + rewrite map_app, Hm1, Hm2. reflexivity.
        + apply Forall_app. split; assumption.
    Qed.
  End Productions.

  (** The whole method of a participant: the write on handle [h], then
      the scans [pss] on handles [h + 1, ...], returning [r]. *)
  Theorem ws_prod usi si n t i v h pss r :
    Pos.to_nat t = i -> i <= n -> scans_ok n [v] pss r ->
    exists tr, program_produces_tagged t (Mws usi si n (ws v) t) tr r /\
      map untag tr = wr_evs usi t i v h ++ scans_evs usi t (S h) pss /\
      Forall (fun m : TaggedEvent (F2 usi) => forall q, ~ tev_deps m q) tr.
  Proof.
    intros Hi Hn Hok.
    assert (Hn1 : 1 <= n) by (pose proof (Pos2Nat.is_pos t); lia).
    destruct (scans_exec usi t n i v pss [v] r ([] ++ [h])
                [@Build_FutureEntry (F2 usi) h (@Resolved (F2 usi) (fW i 1 v) tt)] (S h) Hn1 Hok)
      as (tr & c' & Hx & Ht & Hm & Hd).
    { intros q Hq. cbn in Hq. destruct Hq as [<- | []]. lia. }
    { constructor; [exact I | constructor]. }
    eexists. split; [| split].
    - exists c'. split; [| exact Ht].
      unfold initial_program. rewrite (Mws_part usi si n t v ltac:(unfold participant; lia)), Hi.
      apply (@run_call_exec (F2 usi) _ _ (wsnext n i v) t [] WsWr (fW i 1 v) [] (fun _ => WsRd 1 [] [v]) h
               empty_store tt); [reflexivity | intros [] | exact Hx].
    - cbn [map]. rewrite Hm. reflexivity.
    - constructor; [intros q [Hq _]; exact (dep_of_nil _ _ Hq) | constructor; [intros q [] | exact Hd]].
  Qed.

  (** One scan that already equals [[v]]. *)
  Corollary ws_prod1 usi si n t i v h ps :
    Pos.to_nat t = i -> i <= n -> length ps = n -> scan_set ps = [v] ->
    exists tr, program_produces_tagged t (Mws usi si n (ws v) t) tr [v] /\
      map untag tr = wr_evs usi t i v h ++ rd_evs usi t (S h) 1 ps /\
      Forall (fun m : TaggedEvent (F2 usi) => forall q, ~ tev_deps m q) tr.
  Proof.
    intros Hi Hn Hl Hs.
    assert (Hok : scans_ok n [v] [ps] [v]) by (cbn [scans_ok]; split; [exact Hl | left; auto]).
    destruct (ws_prod usi si n t i v h [ps] [v] Hi Hn Hok) as (tr & Hp & Hm & Hd).
    exists tr. split; [exact Hp |]. split; [| exact Hd].
    rewrite Hm. cbn [scans_evs]. rewrite app_nil_r. reflexivity.
  Qed.

  (** ** Part 6. Tactics for module executions *)

  Local Ltac fresh_call := cbn; let H := fresh in intros H; repeat (destruct H as [H | H]; [discriminate H |]); exact H.

  Local Ltac fresh_used Hk Hu :=
    cbn [map app] in Hu; untag_rw_in Hu; cbn in Hk, Hu;
    repeat (destruct Hk as [<- | Hk]; [repeat (destruct Hu as [Hu | Hu]; [discriminate Hu |]); exact Hu |]); exact Hk.

  Local Ltac res0 := ei_res (@nil (RelaxedTraceLin.Op (F2 slx))).

  (** Two invocations on different instances are [slx]-related. *)
  Local Ltac slx_ok :=
    let Hn := fresh "Hn" in let He := fresh "He" in
    intros Hn; apply Hn; intros He; cbn in He; discriminate He.

  Local Ltac cross_ws :=
    first
      [ left; cbn [RelaxedModuleSemantics.ts_event]; untag_rw; cbn; first [discriminate | assumption | congruence]
      | right; split; [cbn [RelaxedModuleSemantics.ts_event]; untag_rw; reflexivity |];
        unfold RelaxedModuleSemantics.must_precede; cbn [RelaxedModuleSemantics.ts_event]; untag_rw; cbn;
        first
          [ solve [discriminate]
          | solve [let H := fresh in intros H; exact H]
          | solve [slx_ok]
          | solve [match goal with Hd : forall q, ~ tev_deps ?m q |- ~ tev_deps ?m _ => apply Hd end] ] ].

  Local Ltac w_next := apply RelaxedModuleSemantics.tagged_select_next; [cross_ws |].

  Local Ltac vws_inv := cbn; reflexivity.
  Local Ltac vws_res :=
    cbn; split; [left; reflexivity | split; [let x := fresh "x" in let Hx := fresh "Hx" in
                                             intros x Hx; cbn in Hx |- *; tauto | reflexivity]].

  Local Ltac inv_here := eexists; split; reflexivity.
  Local Ltac find_res :=
    first [ solve [exists 0; eexists; inv_here] | solve [exists 1; eexists; inv_here]
          | solve [exists 2; eexists; inv_here] | solve [exists 3; eexists; inv_here] ].
  (** For [PrefixView.complete]: after [intros i [kt kh] op (x & Hn & Hs)],
      one [complete_one] per trace position, then [complete_end]. *)
  Local Ltac complete_one i Hn Hs :=
    destruct i as [| i];
    [ cbn in Hn; injection Hn as <-; unfold PrefixView.sel in Hs;
      first [ discriminate Hs | injection Hs as <- <- <-; find_res ]
    | ].
  Local Ltac complete_end i Hn := destruct i; cbn in Hn; discriminate Hn.

  (** The underlay events of a module execution, in emission order. *)
  Definition under_events {E F : RelaxedSig.t} (evs : list (RelaxedModuleSemantics.ModuleEvent E F)) :
      list (ThreadEvent E) :=
    flat_map (fun ev => match ev with
                        | RelaxedModuleSemantics.UnderlayEvent e => [e]
                        | RelaxedModuleSemantics.OverlayEvent _ => []
                        end) evs.

  (** ** Part 7. Executions over [EI δF] (the go/no-go item) *)

  Local Abbreviation VE := (RelaxedHoareSpec.EI (F := F2 slx) δF).

  (** *** (a) One participant *)

  Definition ws_a_trace (si : WSOp -> WSOp -> Prop) (v : nat) : list (ThreadEvent (F_WS si)) :=
    [Build_ThreadEvent 1%positive (@InvEv (F_WS si) 0 (ws v));
     Build_ThreadEvent 1%positive (@ResEv (F_WS si) 0 (ws v) [v])].

  (** [n = 1]: thread 1 writes [(1, v)] into instance 1 (underlay handle
      0), reads it back (handle 1), and returns [[v]]. *)
  Theorem ws_exec_a_mtraces si v : RelaxedHoareCompLin.MTraces VE (Mws slx si 1) (A0, []) (ws_a_trace si v).
  Proof.
    destruct (ws_prod1 slx si 1 1%positive 1 v 0 [(1, v)] eq_refl (le_n 1) eq_refl eq_refl) as (tr & Hp & Hm & Hd).
    cbn in Hm.
    destruct tr as [|x0 [|x1 [|x2 [|x3 [|x4 tr]]]]]; try discriminate Hm.
    pose proof Hm as Hm'. injection Hm' as X0 X1 X2 X3.
    do 2 eexists. split.
    - eapply RelaxedModuleSemantics.tagged_module_execution_cons.
      { eapply RelaxedModuleSemantics.tagged_invoke with (t := 1%positive) (h := 0); [intros [] | exact Hp |].
        rewrite Hm. split; [cbn; repeat constructor; cbn; intuition discriminate | intros key _ []]. }
      cbn [app RelaxedModuleSemantics.schedule_trace_tagged map].
      m_step (wk si 1%positive 0) x0 m_here ei_inv. m_step (wk si 1%positive 0) x1 m_here res0.
      m_step (wk si 1%positive 0) x2 m_here ei_inv. m_step (wk si 1%positive 0) x3 m_here res0.
      m_return (ws v).
      apply RelaxedModuleSemantics.tagged_module_execution_refl.
    - reflexivity.
  Qed.

  Lemma ws_a_complete si v : PrefixView.complete (ws_a_trace si v).
  Proof.
    intros i [kt kh] op (x & Hn & Hs). do 2 complete_one i Hn Hs. complete_end i Hn.
  Qed.

  Theorem ws_exec_a si v :
    RelaxedHoareCompLin.MTraces VE (Mws slx si 1) (A0, []) (ws_a_trace si v) /\
    PrefixView.complete (ws_a_trace si v).
  Proof. split; [apply ws_exec_a_mtraces | apply ws_a_complete]. Qed.

  (** *** (b) Two participants, each returning only its own value

      Thread 1 (instance 1) calls [ws a]; thread 2 (instance 2) calls
      [ws b], while thread 1's call is pending; thread 2 returns [[b]],
      then thread 1 returns [[a]].  Over the sequential [EI δF] this needs
      a reordering, for [a <> b].  Only thread [k] writes instance [k],
      so thread 1's last scan reads instance 2 (call [r12]) before thread
      2's write [w2], and thread 2's last scan reads instance 1 ([r21])
      before thread 1's write [w1].  If both threads emitted their calls
      in program order, then [w1 < r12 < w2 < r21 < w1], a cycle.  In the
      execution, thread 1's read of instance 2 overtakes its own write of
      instance 1 (different instances: [slx]; the read is untagged).  This
      necessity is argued here, not mechanized. *)

  Definition ws_b_trace (si : WSOp -> WSOp -> Prop) (a b : nat) : list (ThreadEvent (F_WS si)) :=
    [Build_ThreadEvent 1%positive (@InvEv (F_WS si) 0 (ws a));
     Build_ThreadEvent 2%positive (@InvEv (F_WS si) 1 (ws b));
     Build_ThreadEvent 2%positive (@ResEv (F_WS si) 1 (ws b) [b]);
     Build_ThreadEvent 1%positive (@ResEv (F_WS si) 0 (ws a) [a])].

  (** The underlay word of the execution: thread 1's read of instance 2
      (handle 2) first, then thread 2's whole call (handles 10-12), then
      thread 1's write (handle 0) and its read of instance 1 (handle 1). *)
  Definition ws_b_under (a b : nat) : list (ThreadEvent (F2 slx)) :=
    [Build_ThreadEvent 1%positive (@InvEv (F2 slx) 2 (fR 2));
     Build_ThreadEvent 1%positive (@ResEv (F2 slx) 2 (fR 2) (0, 0));
     Build_ThreadEvent 2%positive (@InvEv (F2 slx) 10 (fW 2 1 b));
     Build_ThreadEvent 2%positive (@ResEv (F2 slx) 10 (fW 2 1 b) tt);
     Build_ThreadEvent 2%positive (@InvEv (F2 slx) 11 (fR 1));
     Build_ThreadEvent 2%positive (@ResEv (F2 slx) 11 (fR 1) (0, 0));
     Build_ThreadEvent 2%positive (@InvEv (F2 slx) 12 (fR 2));
     Build_ThreadEvent 2%positive (@ResEv (F2 slx) 12 (fR 2) (1, b));
     Build_ThreadEvent 1%positive (@InvEv (F2 slx) 0 (fW 1 1 a));
     Build_ThreadEvent 1%positive (@ResEv (F2 slx) 0 (fW 1 1 a) tt);
     Build_ThreadEvent 1%positive (@InvEv (F2 slx) 1 (fR 1));
     Build_ThreadEvent 1%positive (@ResEv (F2 slx) 1 (fR 1) (1, a))].

  Theorem ws_exec_b_full si a b :
    exists evs c,
      RelaxedModuleSemantics.module_execution_tagged VE (Mws slx si 2)
        (RelaxedModuleSemantics.initial_tagged_module VE (A0, [])) evs c /\
      RelaxedGSim.overlay_events evs = ws_b_trace si a b /\
      under_events evs = ws_b_under a b.
  Proof.
    destruct (ws_prod1 slx si 2 1%positive 1 a 0 [(1, a); (0, 0)] eq_refl ltac:(lia) eq_refl eq_refl)
      as (tr1 & Hp1 & Hm1 & Hd1).
    destruct (ws_prod1 slx si 2 2%positive 2 b 10 [(0, 0); (1, b)] eq_refl ltac:(lia) eq_refl eq_refl)
      as (tr2 & Hp2 & Hm2 & Hd2).
    cbn in Hm1, Hm2.
    destruct tr1 as [|x0 [|x1 [|x2 [|x3 [|x4 [|x5 [|x6 tr1]]]]]]]; try discriminate Hm1.
    pose proof Hm1 as Hm1'. injection Hm1' as X0 X1 X2 X3 X4 X5.
    destruct tr2 as [|y0 [|y1 [|y2 [|y3 [|y4 [|y5 [|y6 tr2]]]]]]]; try discriminate Hm2.
    pose proof Hm2 as Hm2'. injection Hm2' as Y0 Y1 Y2 Y3 Y4 Y5.
    unpack_forall Hd1.
    do 2 eexists. split; [| split].
    - (* thread 1 invokes ws a, thread 2 invokes ws b *)
      eapply RelaxedModuleSemantics.tagged_module_execution_cons.
      { eapply RelaxedModuleSemantics.tagged_invoke with (t := 1%positive) (h := 0); [intros [] | exact Hp1 |].
        rewrite Hm1. split; [cbn; repeat constructor; cbn; intuition discriminate | intros key _ []]. }
      eapply RelaxedModuleSemantics.tagged_module_execution_cons.
      { eapply RelaxedModuleSemantics.tagged_invoke with (t := 2%positive) (h := 1); [fresh_call | exact Hp2 |].
        rewrite Hm2. split; [cbn; repeat constructor; cbn; intuition discriminate |].
        intros key Hk Hu. fresh_used Hk Hu. }
      cbn [app RelaxedModuleSemantics.schedule_trace_tagged map].
      (* thread 1's read of instance 2 overtakes its own write and its read
         of instance 1 (4 queued events), and reads (0, 0) *)
      m_step (wk si 1%positive 0) x4 ltac:(do 4 w_next; m_here) ei_inv.
      m_step (wk si 1%positive 0) x5 ltac:(do 4 w_next; m_here) res0.
      (* thread 2 runs its whole call: write (1, b), read (0, 0) from
         instance 1, read (1, b) from instance 2 *)
      m_step (wk si 2%positive 1) y0 ltac:(do 4 w_next; m_here) ei_inv.
      m_step (wk si 2%positive 1) y1 ltac:(do 4 w_next; m_here) res0.
      m_step (wk si 2%positive 1) y2 ltac:(do 4 w_next; m_here) ei_inv.
      m_step (wk si 2%positive 1) y3 ltac:(do 4 w_next; m_here) res0.
      m_step (wk si 2%positive 1) y4 ltac:(do 4 w_next; m_here) ei_inv.
      m_step (wk si 2%positive 1) y5 ltac:(do 4 w_next; m_here) res0.
      m_return (ws b).
      (* thread 1 writes (1, a) and reads it back from instance 1 *)
      m_step (wk si 1%positive 0) x0 m_here ei_inv. m_step (wk si 1%positive 0) x1 m_here res0.
      m_step (wk si 1%positive 0) x2 m_here ei_inv. m_step (wk si 1%positive 0) x3 m_here res0.
      m_return (ws a).
      apply RelaxedModuleSemantics.tagged_module_execution_refl.
    - reflexivity.
    - cbn. untag_rw. reflexivity.
  Qed.

  Theorem ws_exec_b_mtraces si a b : RelaxedHoareCompLin.MTraces VE (Mws slx si 2) (A0, []) (ws_b_trace si a b).
  Proof.
    destruct (ws_exec_b_full si a b) as (evs & c & Hx & Ho & _). exists evs, c. split; assumption.
  Qed.

  Lemma ws_b_complete si a b : PrefixView.complete (ws_b_trace si a b).
  Proof.
    intros i [kt kh] op (x & Hn & Hs). do 4 complete_one i Hn Hs. complete_end i Hn.
  Qed.

  Theorem ws_exec_b si a b :
    RelaxedHoareCompLin.MTraces VE (Mws slx si 2) (A0, []) (ws_b_trace si a b) /\
    PrefixView.complete (ws_b_trace si a b).
  Proof. split; [apply ws_exec_b_mtraces | apply ws_b_complete]. Qed.

  (** With [a <> b] neither result contains the other: no atomic snapshot
      returns both (the weak-not-strong outcome). *)
  Lemma ws_b_incomparable (a b : nat) : a <> b -> ~ incl [a] [b] /\ ~ incl [b] [a].
  Proof.
    intros Hab. split; intros Hi.
    - destruct (Hi a (or_introl eq_refl)) as [E | []]. congruence.
    - destruct (Hi b (or_introl eq_refl)) as [E | []]. congruence.
  Qed.

  (** *** (c) The [slx] crossing

      In the execution of (b), thread 1's read of instance 2 is the first
      underlay event, and thread 1's write of instance 1, its first call in
      program order, is the ninth. *)
  Corollary ws_exec_c si a b :
    exists evs c,
      RelaxedModuleSemantics.module_execution_tagged VE (Mws slx si 2)
        (RelaxedModuleSemantics.initial_tagged_module VE (A0, [])) evs c /\
      RelaxedGSim.overlay_events evs = ws_b_trace si a b /\
      nth_error (under_events evs) 0 = Some (Build_ThreadEvent 1%positive (@InvEv (F2 slx) 2 (fR 2))) /\
      nth_error (under_events evs) 8 = Some (Build_ThreadEvent 1%positive (@InvEv (F2 slx) 0 (fW 1 1 a))).
  Proof.
    destruct (ws_exec_b_full si a b) as (evs & c & Hx & Ho & Hu).
    exists evs, c. rewrite Hu. split; [exact Hx |]. split; [exact Ho |]. split; reflexivity.
  Qed.

  (** ** Part 8. Sanity of [VF_WS]: the traces of (a) and (b) are
      copy-cat traces over [VF_WS] *)

  Theorem ws_a_rtraces si v : RelaxedHoareCompLin.RTraces (VF_WS si) vws_init (ws_a_trace si v).
  Proof.
    do 2 eexists. split.
    - eapply RelaxedModuleSemantics.tagged_module_execution_cons.
      { eapply RelaxedModuleSemantics.tagged_invoke with (t := 1%positive) (h := 0);
          [intros [] | exact (@RelaxedHoareCompLin.idF_produces (F_WS si) 1%positive 0 (ws v) [v]) |].
        split; [cbn; repeat constructor; cbn; intuition discriminate | intros key _ []]. }
      cbn [app RelaxedModuleSemantics.schedule_trace_tagged map].
      m_step (wk si 1%positive 0) (@RelaxedHoareCompLin.cc_inv_ev (F_WS si) 1%positive 0 (ws v)) m_here vws_inv.
      m_step (wk si 1%positive 0) (@RelaxedHoareCompLin.cc_res_ev (F_WS si) 1%positive 0 (ws v) [v]) m_here vws_res.
      m_return (ws v).
      apply RelaxedModuleSemantics.tagged_module_execution_refl.
    - reflexivity.
  Qed.

  Theorem ws_b_rtraces si a b : RelaxedHoareCompLin.RTraces (VF_WS si) vws_init (ws_b_trace si a b).
  Proof.
    do 2 eexists. split.
    - eapply RelaxedModuleSemantics.tagged_module_execution_cons.
      { eapply RelaxedModuleSemantics.tagged_invoke with (t := 1%positive) (h := 0);
          [intros [] | exact (@RelaxedHoareCompLin.idF_produces (F_WS si) 1%positive 0 (ws a) [a]) |].
        split; [cbn; repeat constructor; cbn; intuition discriminate | intros key _ []]. }
      eapply RelaxedModuleSemantics.tagged_module_execution_cons.
      { eapply RelaxedModuleSemantics.tagged_invoke with (t := 2%positive) (h := 1);
          [fresh_call | exact (@RelaxedHoareCompLin.idF_produces (F_WS si) 2%positive 1 (ws b) [b]) |].
        split; [cbn; repeat constructor; cbn; intuition discriminate |].
        intros key Hk Hu. cbn in Hk, Hu.
        destruct Hk as [<- | []]. destruct Hu as [Hu | []]. discriminate Hu. }
      cbn [app RelaxedModuleSemantics.schedule_trace_tagged map].
      m_step (wk si 1%positive 0) (@RelaxedHoareCompLin.cc_inv_ev (F_WS si) 1%positive 0 (ws a)) m_here vws_inv.
      m_step (wk si 1%positive 0) (@RelaxedHoareCompLin.cc_res_ev (F_WS si) 1%positive 0 (ws a) [a]) m_here vws_res.
      m_step (wk si 2%positive 1) (@RelaxedHoareCompLin.cc_inv_ev (F_WS si) 2%positive 1 (ws b)) m_here vws_inv.
      m_step (wk si 2%positive 1) (@RelaxedHoareCompLin.cc_res_ev (F_WS si) 2%positive 1 (ws b) [b]) m_here vws_res.
      m_return (ws b).
      m_return (ws a).
      apply RelaxedModuleSemantics.tagged_module_execution_refl.
    - reflexivity.
  Qed.

End RelaxedHoareWSLRAProg.
