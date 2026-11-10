(** * RelaxedHoareWSLRAProof: the RLHL derivation of the write-snapshot
      (WS) client over the LRA SeqLock specification, the main theorems,
      and their corollaries for the executions

    Plan: [.rocq-review/tasks/RLHL-ws-lra.md], step 3.  The program
    ([RelaxedHoareWSLRAProg]) and the invariant, relations, footprint,
    postcondition and kit ([RelaxedHoareWSLRAInv]) are used unchanged;
    this file only adds.  "RLHL in full": the method of every participant
    is a [MethodProvable] derivation through [run_method_provable] (hence
    [rp_run] and [RProvable_coind]), entered by
    [RelaxedHoareWSLRAInv.ws_run_provable].  There is no direct
    [MethodSem] proof.

    ** Main results
    - [ws_participant_provable si n t v]: for every participant [t] and
      every [v], a syntactic derivation
      [MethodProvable (Ivs si) (Rws si) (Gws si) (Mws slx si n) t (ws v)
       (fun h => Ows n t (ws v) h) (fun h r s => Qws si (t, h) v r s /\ True)]
      over [VE := EIhlv δF] and [VF := VF_WS si].  The machine invariant
      is [winv]; [wstep_ok] discharges every [RunStepOK].
      [ws_methods si n : WSMethods si n], for every [si] and [n].
    - [ws_main : ws_prov_target], through
      [RelaxedHoareWSLRAInv.ws_v_of_methods].  For every [si] and [n]
      there are [I], [R], [G] (namely [Ivs si], [Rws si], [Gws si]) with a
      [MethodProvable] derivation of every method, and [RLHL2Hyps] over
      [EIhlv δF] / [VF_WS si] from [((((A0, []), []), []))] and
      [vws_init], for [Mws slx si n].
    - [ws_complin : ws_complin_target], through
      [RelaxedHoareWSLRAInv.ws_complin_of_target].  For every [si] and
      [n]: [RCompLin (Mws slx si n) (EI δF) (A0, []) (VF_WS si) vws_init].
      Every overlay trace of the module over the plain [EI δF], complete
      or not, is a trace of the copy-cat over the weak specification
      [VF_WS si] from [[]].
    - Corollaries (Part 9).  [ws_exec_a_vf] and [ws_exec_b_vf]: the
      overlay traces of [RelaxedHoareWSLRAProg.ws_exec_a] and [ws_exec_b]
      are [VF_WS] traces, as consequences of [ws_complin] (Prog checks the
      same directly: [ws_a_rtraces], [ws_b_rtraces]).  [ws_weak_outcome]:
      for [a <> b], the weak, incomparable outcome of [ws_exec_b] is a
      complete module trace and a [VF_WS] trace.

    ** The derivation
    - Calls (Part 1).  Call 0 is [fW i 1 v], with [i = Pos.to_nat t];
      every later call is a read.  After [m] completed scans and [q] reads
      of the current scan, the operations of the calls are
      [wops n i v m q = fW i 1 v :: concat (repeat (rdops n) m) ++ rdops q],
      with [rdops q = map fR (seq 1 q)].  [WCalls cs]: [map rc_op cs] has
      this shape for some [m] and [q].
    - The own dag (Part 3), from [RelaxedHoareRun.dprec_run].  Only two
      kinds of edges are used.  The write's invocation (position 0)
      precedes every invocation of a read of [i] ([wdp_wr_rd]: two calls
      on one instance are not [slx]-related).  Every invocation precedes
      its response ([wdp_res]).  No fact about absent edges is needed.
    - Slots (Part 4).  The slot at position [N] with event [ev] is
      [wslot N ev].  Its start, in-edges and post depend only on [N] and
      on the event (its handle, operation and response value), never on
      earlier events:
      - start: [KLook k (ls_inv (ws v))] ([AInv]) at [N = 0], else [True];
      - in-edges: into a read invocation of [i], from position 0,
        [KLook k (ls_lini (ws v))] ([ALin]); into a response, from its
        invocation at [N - 1], the post of that invocation ([wlk]); every
        other in-edge is [True];
      - posts: the write's invocation and its response, [ALin]; a read
        invocation [(t, hu)] of instance [j],
        [ARd hu j = ∃ r, KRd (t, hu) j r ∧ KVal r ∧ (j = i → r = (1, v))];
        its response with value [p], [ARs hu j p] (the same fact for [p]);
      - guarantees: [Gws k] at position 0, [GwsFix k] at the other
        invocations, [GwsRes k] at the responses.
      [SlotsOK Γ]: every slot is canonical for its position.
    - Interference (Part 5).  One lemma, [rnew], gives every
      [NewSlotOK].  [KRd], [KVal] and pure facts are stable under every
      own guarantee; [KLook] is stable under [GwsFix], [GwsRes] and the
      rely.  The only slot with [Gws k] is position 0.  Every [KLook]
      in-edge starts at position 0, which precedes itself.  So every
      interference premise is a stability fact.
    - Updates (Part 6): [su_wr] ([upd_write]); [su_rd] ([upd_read], and
      [upd_read_own] for [j = i]); [su_rs] ([upd_res_keep] for the write's
      response, [upd_rd_res_val] for a read's response).
    - The loop (Part 7).  [winv st cs Γ H] holds iff [SlotsOK Γ] holds and
      the machine state matches the calls:
      - [WsWr]: there is no call;
      - [WsRd (S q) acc _]: [map rc_op cs = wops n i v m q] for some [m],
        [q < n], and [acc] is the [fold_left scan_step] of the response
        values ([pvat]) of the last [q] calls;
      - [WsDone r]: [map rc_op cs = wops n i v m n], and [r] is the fold
        of the response values of the last [n] calls.
      The parameter [m] covers any number of scans.  [prev] is not
      constrained: it only decides termination.  [wcall] gives
      [RunCallOK] from the two updates of a call; [wstep_ok] gives every
      [RunStepOK].
    - The return (Part 8, [wclose]).  [Close] by [close_done]; the final
      assertion of each slot is its post ([wfin]).  In [bw_sum], the
      write's response gives [ALin].  The [n] responses of the last scan
      give [KVal] of every collected value ([kincl_scan], [kincl_nil]),
      and the value [(1, v)] at instance [i] ([fold_scan_in]).
      [qws_intro] then gives [Qws].  The footprint [Ows] ([WsShape]) is
      [wshape_calls]: the calls after the write, cut into scans of [n]
      ([chunks_ok]).

    ** Use of the Inv kit
    - Every kit lemma is used as stated; no corrected variant is needed.
      [QwsO] and [qwso_ret] are not used: every return goes through
      [Qws], as the Inv header expected.  [ready_inst] and
      [no_other_prot] are used only inside the kit ([ivs_write]).
    - The slot layout and guarantees are those of the Inv header ("For
      the derivation").  One simplification: the in-edge into a read
      response is the post of its invocation.  The Inv header's open item
      (composition checked only for the write slot) is closed: [rnew]
      checks every slot.

    ** K / S / P / R
    - K: 59 of the 63 [Lemma]/[Theorem]/[Corollary] results of this file
      are closed under the global context ([Print Assumptions], Rocq
      9.2.0, 2026-11-10), among them [rnew], [wcall], [wclose],
      [wstep_ok], [ws_participant_provable], [ws_methods] and [ws_main].
      [ws_complin], [ws_exec_a_vf], [ws_exec_b_vf] and [ws_weak_outcome]
      use [Classical_Prop.classic], inherited from
      [RelaxedHoareCompLin.rlhl_complin] through
      [RelaxedHoareWSLRAInv.ws_complin_of_target].  No proof here uses an
      axiom directly; there is no [vm_compute] or [native_compute].
    - S: every statement holds for every overlay relation [si]
      (readiness needs none) and every bound [n].
      - "For every [si]" adds no strength over [si = si_none].  The
        module semantics never reads the overlay relation, so [Mws slx si
        n] has the same executions over [EI δF] for every [si].  The
        relation enters only the copy-cat over [VF_WS si] (and the
        readiness obligations of RLHL), where a larger [si] permits more
        reordering.  So [si_none] gives the strongest instance (argued,
        not mechanized: the event types [ThreadEvent (F_WS si)] differ
        with [si]).
      - The result is relative to the SeqLock *specification*.  The
        underlay is the LRA SeqLock's exported interface: [F2 slx] with
        the atomic pair specification [EI δF] from [(A0, [])] (the
        derivations use its history presentation [EIhlv δF]).
      - The composition with the SeqLock implementation over LRA is not
        in this file.  [RelaxedHoareSLLRARead.sllra_main] proves that
        implementation against the same [EI δF] at [si = slx].  Composing
        the two needs the transfer from "over [EI ν]" to "over every
        implementation of [ν]" (paper Thm thm:ei-absorb / Prop
        prop:rlhl-case-paper), then vertical composition (Prop
        prop:vertical-composition).
        [RelaxedHoareWSLRAComp.ws_over_sllra_of_absorb] mechanizes this
        composition with semantic layering ([RelaxedHoareLayer.ModLTS]),
        conditional on the absorption for [EI δF] (the first inclusion of
        thm:ei-absorb; the theorem [absorb] that [RelaxedHoareAbsorb]
        lists as pending).
      - The conclusion is copy-cat inclusion into the weak specification
        [VF_WS].  It is not relaxed linearizability with atomic witnesses:
        [RelaxedTraceLin.rel_lin] cannot express weak WS.  [VF_WS]
        constrains each response by the published values only.  The
        module does not meet the strong specification:
        [RelaxedHoareWSLRAComp.ws_not_strong] ([ws_exec_b] is not a
        copy-cat trace over [VF_WS_strong]).
    - P: paper Fig. fig:overview-composition (WS client), Sec. 6.2 (the
      weak-not-strong outcome).  The rules are the mechanized RLHL of
      [RelaxedHoare], in the run-interpreter form of [RelaxedHoareRun].
    - R: task RLHL-ws-lra (author request 2026-11-10).  It answers no
      reviewer concern by itself.

    ** Limitations
    - The plan's optional trace lemma [ws_p1] (the module's underlay
      traces write instance [i] only from thread [twn i]) is not proved.
      The "interface link" is proved at the level of the step machine
      only: [RelaxedHoareWSLRAComp.ws_write_guard] (every write of thread
      [t] is on instance [Pos.to_nat t] and passes the guard of
      [M2w slx twn]).
    - The order facts of Part 3 are proved for this call pattern only. *)

From Stdlib Require Import List Bool Arith.PeanoNat PArith.PArith micromega.Lia Relations.Relation_Operators.
Require Import models.EffectSignatures.
Require Import models.RelaxedSignature.
Require Import models.LinCCAL.
Require Import models.simlin.RelaxedLTS.
Require Import models.simlin.RelaxedLang.
Require Import models.simlin.RelaxedSemantics.
Require Import models.simlin.RelaxedModuleSemantics.
Require Import models.simlin.RelaxedPossibility.
Require Import models.simlin.RelaxedTraceLin.
Require Import models.view.PrefixView.
Require Import models.simlin.RelaxedHoareBase.
Require Import models.simlin.RelaxedHoareDag.
Require Import models.simlin.RelaxedHoare.
Require Import models.simlin.RelaxedHoareSound.
Require Import models.simlin.RelaxedHoareSpec.
Require Import models.simlin.RelaxedHoareGSim.
Require Import models.simlin.RelaxedHoareCompLin.
Require Import models.simlin.RelaxedHoareCompLinSpec.
Require Import models.simlin.RelaxedHoareRun.
Require Import models.simlin.RelaxedHoareLog.
Require Import examples.Relaxed.RelaxedHoareSL2Prog.
Require Import examples.Relaxed.RelaxedHoareSLLRAProg.
Require Import examples.Relaxed.RelaxedHoareWSLRAProg.
Require Import examples.Relaxed.RelaxedHoareWSLRAInv.

Import ListNotations.

Module RelaxedHoareWSLRAProof.
  Import LinCCALBase.
  Import RelaxedSig.
  Import RelaxedLTSSpec.
  Import RelaxedLang.
  Import RelaxedSemantics.
  Import RelaxedModuleSemantics.
  Import RelaxedPossibility.
  Import RelaxedHoareCompLinSpec.
  Import RelaxedHoareBase.
  Import RelaxedHoareDag.
  Import RelaxedHoare.
  Import RelaxedHoareSound.
  Import RelaxedHoareRun.
  Import RelaxedHoareLog.
  Import RelaxedHoareSLLRAProg.RelaxedHoareSLLRAProg.
  Import RelaxedHoareWSLRAProg.RelaxedHoareWSLRAProg.
  Import RelaxedHoareWSLRAInv.RelaxedHoareWSLRAInv.

  (** ** Part 0. Arithmetic modulo a constant *)

  (** [lia] does not reason about [x mod c]; [dlia] replaces each such
      term by a fresh variable constrained by [x = c * (x / c) + x mod c]
      and [x mod c < c] (as in [RelaxedHoareSLLRARead]).  Used with
      [c = 2] only. *)
  Ltac dm1 x c :=
    let r := fresh "r" in let q := fresh "q" in
    pose proof (Nat.div_mod_eq x c); pose proof (Nat.mod_upper_bound x c ltac:(discriminate));
    set (r := x mod c) in *; set (q := x / c) in *; clearbody r q.

  Ltac divmod := repeat match goal with
    | H : context [?x mod ?c] |- _ => dm1 x c
    | |- context [?x mod ?c] => dm1 x c
    | H : context [?x / ?c] |- _ => dm1 x c
    | |- context [?x / ?c] => dm1 x c
    end.

  Ltac dlia := divmod; lia.

  (** ** Part 1. The operations of the calls of a run *)

  (** The reads of instances [1 .. q]. *)
  Definition rdops (q : nat) : list FOp := map fR (seq 1 q).

  (** The operations after [m] completed scans and [q] reads of the
      current scan. *)
  Definition wops (n i v m q : nat) : list FOp := fW i 1 v :: concat (repeat (rdops n) m) ++ rdops q.

  (** The number of calls before scan [m]. *)
  Definition wpre (n m : nat) : nat := S (length (concat (repeat (rdops n) m))).

  Definition WOps (n i v : nat) (l : list FOp) : Prop := exists m q, l = wops n i v m q.

  Lemma rdops_rd q o : In o (rdops q) -> exists j, o = fR j.
  Proof. unfold rdops. intros Hin. apply in_map_iff in Hin as (j & <- & _). exists j. reflexivity. Qed.

  Lemma rdops_len q : length (rdops q) = q.
  Proof. unfold rdops. rewrite length_map, length_seq. reflexivity. Qed.

  Lemma rdops_nth q c : c < q -> nth_error (rdops q) c = Some (fR (S c)).
  Proof.
    unfold rdops. intros Hc. rewrite nth_error_map.
    rewrite (nth_error_nth' (seq 1 q) 0) by (rewrite length_seq; exact Hc).
    rewrite seq_nth by exact Hc. reflexivity.
  Qed.

  Lemma rdops_snoc q : rdops (S q) = rdops q ++ [fR (S q)].
  Proof. unfold rdops. rewrite seq_S, map_app. reflexivity. Qed.

  Lemma repeat_snoc {A : Type} (x : A) m : repeat x (S m) = repeat x m ++ [x].
  Proof.
    induction m as [| m IH]; [reflexivity |].
    cbn [repeat app] in *. rewrite IH. reflexivity.
  Qed.

  Lemma wops_rd n i v m q c o : nth_error (wops n i v m q) (S c) = Some o -> exists j, o = fR j.
  Proof.
    unfold wops. cbn [nth_error]. intros Hn. apply nth_error_In in Hn.
    apply in_app_or in Hn as [Hn | Hn]; [| exact (rdops_rd q o Hn)].
    apply in_concat in Hn as (l & Hl & Ho). apply repeat_spec in Hl. subst l. exact (rdops_rd n o Ho).
  Qed.

  Lemma wops_snoc n i v m q : wops n i v m q ++ [fR (S q)] = wops n i v m (S q).
  Proof. unfold wops. rewrite rdops_snoc. cbn [app]. rewrite <- !app_assoc. reflexivity. Qed.

  Lemma wops_wrap n i v m : wops n i v m n = wops n i v (S m) 0.
  Proof.
    unfold wops. rewrite repeat_snoc, concat_app. cbn [concat]. change (rdops 0) with (@nil FOp).
    rewrite !app_nil_r. reflexivity.
  Qed.

  Lemma wops_len n i v m q : length (wops n i v m q) = wpre n m + q.
  Proof. unfold wops, wpre. cbn [length]. rewrite length_app, rdops_len. reflexivity. Qed.

  (** The last [n] operations of [wops n i v m n] are the reads of
      instances [1 .. n]. *)
  Lemma wops_tail n i v m q : q < n -> nth_error (wops n i v m n) (wpre n m + q) = Some (fR (S q)).
  Proof.
    intros Hq. unfold wops, wpre.
    change (fW i 1 v :: concat (repeat (rdops n) m) ++ rdops n) with ((fW i 1 v :: concat (repeat (rdops n) m)) ++ rdops n).
    rewrite nth_error_app2 by (cbn [length]; lia). cbn [length].
    replace (S (length (concat (repeat (rdops n) m))) + q - S (length (concat (repeat (rdops n) m)))) with q by lia.
    exact (rdops_nth n q Hq).
  Qed.

  Lemma map_eq_app' {A B : Type} (f : A -> B) (l : list A) (l1 l2 : list B) :
    map f l = l1 ++ l2 -> exists a1 a2, l = a1 ++ a2 /\ map f a1 = l1 /\ map f a2 = l2.
  Proof.
    revert l. induction l1 as [| y l1 IH]; intros l Hl; cbn in Hl.
    - exists [], l. auto.
    - destruct l as [| x l]; [discriminate Hl |]. cbn in Hl. injection Hl as Hy Hl.
      destruct (IH l Hl) as (a1 & a2 & -> & H1 & H2). exists (x :: a1), a2. cbn. rewrite Hy, H1. auto.
  Qed.

  (** ** Part 2. Response values by call index *)

  Definition rv (o : FOp) : far o -> nat * nat :=
    match o as o0 return far o0 -> nat * nat with
    | fW _ _ _ => fun _ => (0, 0)
    | fR _ => fun r => r
    end.

  (** The value of a response event ([(0, 0)] for an invocation). *)
  Definition evp (e : TaggedEvent (F2 slx)) : nat * nat :=
    match te_ev (F2 slx) (untag e) with
    | InvEv _ _ => (0, 0)
    | ResEv _ o r => rv o r
    end.

  (** The response value of call [c], read at its response position
      [2 c + 1]. *)
  Definition pvat (L : list (TaggedEvent (F2 slx))) (c : nat) : nat * nat :=
    match nth_error L (S (2 * c)) with Some e => evp e | None => (0, 0) end.

  (** The response values of the calls [b .. b + q - 1]. *)
  Definition scanv (L : list (TaggedEvent (F2 slx))) (b q : nat) : list (nat * nat) := map (pvat L) (seq b q).

  Lemma pvat_app L L' c : S (2 * c) < length L -> pvat (L ++ L') c = pvat L c.
  Proof. intros Hc. unfold pvat. rewrite nth_error_app1 by exact Hc. reflexivity. Qed.

  Lemma scanv_app L L' b q : 2 * (b + q) <= length L -> scanv (L ++ L') b q = scanv L b q.
  Proof.
    intros Hb. unfold scanv. apply map_ext_in. intros c Hc. apply in_seq in Hc. apply pvat_app. lia.
  Qed.

  Lemma scanv_snoc L b q : scanv L b (S q) = scanv L b q ++ [pvat L (b + q)].
  Proof. unfold scanv. rewrite seq_S, map_app. reflexivity. Qed.

  (** ** Parts 3-8. The derivation of one call *)

  Section Call.
    Context (si : WSOp -> WSOp -> Prop) (n : nat) (t : tid) (v : nat) (h : nat).

    Local Abbreviation ES := (F2 slx).
    Local Abbreviation FS := (F_WS si).
    Local Abbreviation VE := (EIhlv (E := F2 slx) δF).
    Local Abbreviation VF := (VF_WS si).
    Local Abbreviation IV := (Ivs si).
    Local Abbreviation RV := (Rws si).
    Local Abbreviation GV := (Gws si).
    Local Abbreviation k := (@pair tid (handle FS) t h).
    Local Abbreviation i := (Pos.to_nat t).
    Local Abbreviation Pinit := (PostInvoke IV k (ws v) (Ows n t (ws v) h)).

    (** The calls of a run: call 0 is the write, the others are reads. *)
    Definition WCalls (cs : list (RCall ES)) : Prop := WOps n i v (map rc_op cs).

    Lemma wcalls_op0 cs x : WCalls cs -> nth_error cs 0 = Some x -> rc_op x = fW i 1 v.
    Proof.
      intros (m & q & Hm) Hx. pose proof (f_equal (fun l => nth_error l 0) Hm) as E. cbv beta in E.
      rewrite nth_error_map, Hx in E. unfold wops in E. cbn in E. injection E as E. exact E.
    Qed.

    Lemma wcalls_rd cs c x : WCalls cs -> nth_error cs c = Some x -> c <> 0 -> exists j, rc_op x = fR j.
    Proof.
      intros (m & q & Hm) Hx Hc. destruct c as [| c]; [contradiction |].
      pose proof (f_equal (fun l => nth_error l (S c)) Hm) as E. cbv beta in E.
      rewrite nth_error_map, Hx in E. cbn [option_map] in E.
      exact (wops_rd n i v m q c (rc_op x) (eq_sym E)).
    Qed.

    (** *** Part 3. The own dag: the two kinds of edges used *)

    Lemma wdp_res (Γ : list (Slot VE VF)) H cs c : RunCtx k Γ H cs -> c < length cs -> dprec (evs Γ) (2 * c) (S (2 * c)).
    Proof.
      intros Hc Hl. destruct (nth_error cs c) as [x |] eqn:Ex; [| apply nth_error_None in Ex; lia].
      apply (proj2 (dprec_run k Γ H cs (2 * c) (S (2 * c)) Hc)). exists c, x. split; [exact Ex |]. right. split; reflexivity.
    Qed.

    (** The write (call 0, on instance [i]) precedes every read of [i]: the
        two operations are on one instance, so they are not
        [slx]-related. *)
    Lemma wdp_wr_rd (Γ : list (Slot VE VF)) H cs c x :
      RunCtx k Γ H cs -> WCalls cs -> nth_error cs c = Some x -> c <> 0 -> rc_op x = fR i -> dprec (evs Γ) 0 (2 * c).
    Proof.
      intros Hc Hw Hx Hc0 Eo.
      assert (Hl : c < length cs) by (apply nth_error_Some; rewrite Hx; discriminate).
      destruct (nth_error cs 0) as [x0 |] eqn:E0; [| apply nth_error_None in E0; lia].
      apply (proj2 (dprec_run k Γ H cs 0 (2 * c) Hc)). exists c, x. split; [exact Hx |]. left. split; [reflexivity |].
      exists 0, x0. split; [exact E0 |]. split; [lia |]. left. split; [reflexivity |].
      rewrite (wcalls_op0 _ _ Hw E0), Eo. intros Hs. exact (Hs eq_refl).
    Qed.

    (** *** Part 4. The assertions and the slots *)

    Definition ALin : Assn VE VF := KLook si k (@ls_lini FS (ws v)).
    Definition AInv : Assn VE VF := KLook si k (@ls_inv FS (ws v)).

    (** A read of the own instance sees the own pair. *)
    Definition phv (j : nat) (p : nat * nat) : Prop := j = i -> p = (1, v).

    (** The post of a read invocation [(t, hu)] of instance [j]. *)
    Definition ARd (hu j : nat) : Assn VE VF :=
      fun s => exists r, KRd si (t, hu) j r s /\ (KVal si r s /\ phv j r).

    (** The post of its response with value [p]. *)
    Definition ARs (hu j : nat) (p : nat * nat) : Assn VE VF :=
      fun s => KRd si (t, hu) j p s /\ (KVal si p s /\ phv j p).

    (** The post of an invocation [hu] of [o]. *)
    Definition wlk (hu : nat) (o : FOp) : Assn VE VF :=
      match o with fW _ _ _ => ALin | fR j => ARd hu j end.

    (** The post of a response [hu] of [o] with value [r]. *)
    Definition wres (hu : nat) (o : FOp) : far o -> Assn VE VF :=
      match o as o0 return far o0 -> Assn VE VF with
      | fW _ _ _ => fun _ => ALin
      | fR j => fun p => ARs hu j p
      end.

    Definition wpost (ev : TaggedEvent ES) : Assn VE VF :=
      match te_ev ES (untag ev) with
      | InvEv hu o => wlk hu o
      | ResEv hu o r => wres hu o r
      end.

    (** The in-edge from [d] into an invocation of [o]. *)
    Definition win_i (o : FOp) (d : nat) : Assn VE VF :=
      match o with
      | fW _ _ _ => fun _ => True
      | fR j => if (j =? i) && (d =? 0) then ALin else fun _ => True
      end.

    (** The in-edge from [d] into the slot at position [N] with event
        [ev]: into a response, from its invocation [N - 1]. *)
    Definition win (N : nat) (ev : TaggedEvent ES) (d : nat) : Assn VE VF :=
      match te_ev ES (untag ev) with
      | InvEv _ o => win_i o d
      | ResEv hu o _ => if d =? N - 1 then wlk hu o else fun _ => True
      end.

    Definition wstart (N : nat) : Assn VE VF := if N =? 0 then AInv else fun _ => True.

    Definition wguar (N : nat) : PRel VE VF :=
      if N =? 0 then GV k else if N mod 2 =? 0 then GwsFix si k else GwsRes si k.

    Definition wslot (N : nat) (ev : TaggedEvent ES) : Slot VE VF :=
      mkSlot ev (wstart N) (win N ev) (wpost ev) (wguar N).

    Definition SlotsOK (Γ : list (Slot VE VF)) : Prop :=
      forall j sj, nth_error Γ j = Some sj -> sj = wslot j (sl_ev sj).

    Lemma slotsok_nil : SlotsOK [].
    Proof. intros j sj Hj. destruct j; discriminate. Qed.

    Lemma slotsok_snoc Γ ev : SlotsOK Γ -> SlotsOK (Γ ++ [wslot (length Γ) ev]).
    Proof.
      intros Hok j sj Hj. destruct (nth_error_snoc_cases _ _ _ _ Hj) as [(_ & Hj') | (-> & ->)];
        [exact (Hok j sj Hj') | reflexivity].
    Qed.

    Lemma wpost_inv ev hu o : untag ev = IEw t hu o -> wpost ev = wlk hu o.
    Proof. intros E. unfold wpost. rewrite E. reflexivity. Qed.

    Lemma wpost_res ev hu o (r : far o) : untag ev = REw t hu o r -> wpost ev = wres hu o r.
    Proof. intros E. unfold wpost. rewrite E. reflexivity. Qed.

    Lemma win_inv N ev hu o d : untag ev = IEw t hu o -> win N ev d = win_i o d.
    Proof. intros E. unfold win. rewrite E. reflexivity. Qed.

    Lemma win_res N ev hu o (r : far o) d :
      untag ev = REw t hu o r -> win N ev d = if d =? N - 1 then wlk hu o else fun _ => True.
    Proof. intros E. unfold win. rewrite E. reflexivity. Qed.

    (** *** Part 5. Stability and [rnew] *)

    Lemma wguar_nz N : N <> 0 -> wguar N = GwsFix si k \/ wguar N = GwsRes si k.
    Proof.
      intros HN. unfold wguar. destruct (Nat.eqb_spec N 0) as [E | _]; [contradiction |].
      destruct (N mod 2 =? 0); auto.
    Qed.

    Lemma wguar_gv N s s' : wguar N s s' -> GV k s s'.
    Proof.
      unfold wguar. destruct (N =? 0); [exact (fun H => H) |].
      destruct (N mod 2 =? 0); [intros [H _]; exact H | intros [[H _] _]; exact H].
    Qed.

    Lemma wguar_ml N : MemLog si (wguar N).
    Proof.
      unfold wguar. destruct (N =? 0); [exact (gws_memlog si k) |].
      destruct (N mod 2 =? 0); [exact (gwsfix_memlog si k) | exact (gwsres_memlog si k)].
    Qed.

    Lemma wguar_pg N : PubGrow si (wguar N).
    Proof.
      unfold wguar. destruct (N =? 0); [exact (gws_pubgrow si k) |].
      destruct (N mod 2 =? 0); [exact (gwsfix_pubgrow si k) | exact (gwsres_pubgrow si k)].
    Qed.

    Lemma ard_stable (r : PRel VE VF) hu j : MemLog si r -> PubGrow si r -> Stable IV r (ARd hu j).
    Proof.
      intros Hm Hpg s s' (p & H1 & H2 & H3) Hr HI. exists p.
      split; [exact (krd_stable si IV r _ j p Hm s s' H1 Hr HI) |].
      split; [exact (kval_stable si IV r p Hpg s s' H2 Hr HI) | exact H3].
    Qed.

    Lemma ars_stable (r : PRel VE VF) hu j p : MemLog si r -> PubGrow si r -> Stable IV r (ARs hu j p).
    Proof.
      intros Hm Hpg s s' (H1 & H2 & H3) Hr HI.
      split; [exact (krd_stable si IV r _ j p Hm s s' H1 Hr HI) |].
      split; [exact (kval_stable si IV r p Hpg s s' H2 Hr HI) | exact H3].
    Qed.

    Lemma alin_stable_nz N : N <> 0 -> Stable IV (wguar N) ALin.
    Proof.
      intros HN. unfold ALin. destruct (wguar_nz N HN) as [-> | ->];
        [exact (klook_stable_fix si k k _) | exact (klook_stable_res si k k _)].
    Qed.

    Lemma wlk_stable_nz N hu o : N <> 0 -> Stable IV (wguar N) (wlk hu o).
    Proof.
      intros HN. destruct o as [i' vx vy | j]; cbn [wlk];
        [exact (alin_stable_nz N HN) | exact (ard_stable _ hu j (wguar_ml N) (wguar_pg N))].
    Qed.

    Lemma wres_stable_nz N hu o (r : far o) : N <> 0 -> Stable IV (wguar N) (wres hu o r).
    Proof.
      intros HN. destruct o as [i' vx vy | j]; cbn [wres];
        [exact (alin_stable_nz N HN) | exact (ars_stable _ hu j r (wguar_ml N) (wguar_pg N))].
    Qed.

    Lemma wpost_stable_nz N ev : N <> 0 -> Stable IV (wguar N) (wpost ev).
    Proof.
      intros HN. unfold wpost. destruct (te_ev ES (untag ev)) as [hu o | hu o r];
        [exact (wlk_stable_nz N hu o HN) | exact (wres_stable_nz N hu o r HN)].
    Qed.

    Lemma win_stable_nz N' N ev d : N' <> 0 -> Stable IV (wguar N') (win N ev d).
    Proof.
      intros HN. unfold win. destruct (te_ev ES (untag ev)) as [hu o | hu o r].
      - destruct o as [i' vx vy | j]; cbn [win_i]; [exact (Stable_true IV _) |].
        destruct ((j =? i) && (d =? 0)); [exact (alin_stable_nz N' HN) | exact (Stable_true IV _)].
      - destruct (d =? N - 1); [exact (wlk_stable_nz N' hu o HN) | exact (Stable_true IV _)].
    Qed.

    Lemma wstart_stable_nz N' N : N' <> 0 -> Stable IV (wguar N') (wstart N).
    Proof.
      intros HN. unfold wstart. destruct (N =? 0); [| exact (Stable_true IV _)].
      unfold AInv. destruct (wguar_nz N' HN) as [-> | ->];
        [exact (klook_stable_fix si k k _) | exact (klook_stable_res si k k _)].
    Qed.

    Lemma wlk_stable_r hu o : Stable IV (RV k) (wlk hu o).
    Proof.
      destruct o as [i' vx vy | j]; cbn [wlk];
        [exact (klook_stable_r si k _) | exact (ard_stable _ hu j (rws_memlog si k) (rws_pubgrow si k))].
    Qed.

    Lemma wres_stable_r hu o (r : far o) : Stable IV (RV k) (wres hu o r).
    Proof.
      destruct o as [i' vx vy | j]; cbn [wres];
        [exact (klook_stable_r si k _) | exact (ars_stable _ hu j r (rws_memlog si k) (rws_pubgrow si k))].
    Qed.

    Lemma wpost_stable_r ev : Stable IV (RV k) (wpost ev).
    Proof.
      unfold wpost. destruct (te_ev ES (untag ev)) as [hu o | hu o r]; [apply wlk_stable_r | apply wres_stable_r].
    Qed.

    Lemma win_stable_r N ev d : Stable IV (RV k) (win N ev d).
    Proof.
      unfold win. destruct (te_ev ES (untag ev)) as [hu o | hu o r].
      - destruct o as [i' vx vy | j]; cbn [win_i]; [exact (Stable_true IV _) |].
        destruct ((j =? i) && (d =? 0)); [exact (klook_stable_r si k _) | exact (Stable_true IV _)].
      - destruct (d =? N - 1); [apply wlk_stable_r | exact (Stable_true IV _)].
    Qed.

    Lemma wstart_stable_r N : Stable IV (RV k) (wstart N).
    Proof. unfold wstart. destruct (N =? 0); [exact (klook_stable_r si k _) | exact (Stable_true IV _)]. Qed.

    (** The [ns_update] premise of [rnew]: the event's update from the
        start and all the in-edges. *)
    Definition SUpd (N : nat) (ev : TaggedEvent ES) : Prop :=
      EvUpdate IV (wguar N) k (untag ev) (fun s => wstart N s /\ forall d, win N ev d s) (wpost ev).

    (** One lemma for every [NewSlotOK]: a canonical slot appended at
        position [length Γ] of a context of canonical slots.  [Γx] is a
        run context that extends [Γ ++ [sl]]; the edges into the new slot
        are read off it. *)
    Lemma rnew (Γ : list (Slot VE VF)) (ev : TaggedEvent ES) (Γx : list (Slot VE VF)) (Hx : FutureStore ES)
        (csx : list (RCall ES)) (rest : list (Slot VE VF)) :
      RunCtx k Γx Hx csx -> WCalls csx -> Γx = (Γ ++ [wslot (length Γ) ev]) ++ rest ->
      SlotsOK Γ -> SUpd (length Γ) ev ->
      NewSlotOK IV RV GV k Pinit Γ (wslot (length Γ) ev).
    Proof.
      intros Hc Hw HΓx Hok Hupd.
      pose proof (runctx_len k Γx Hx csx Hc) as Hlen.
      assert (HlΓx : length Γx = S (length Γ + length rest)) by (rewrite HΓx, !length_app; cbn; lia).
      assert (Hsl : nth_error Γx (length Γ) = Some (wslot (length Γ) ev)).
      { rewrite HΓx, <- app_assoc, nth_error_app2, Nat.sub_diag by lia. reflexivity. }
      assert (Hpre : forall p, p < length Γ -> nth_error Γx p = nth_error Γ p).
      { intros p Hp'. rewrite HΓx, <- app_assoc, nth_error_app1 by exact Hp'. reflexivity. }
      assert (Hdx : forall a b, b <= length Γ -> dprec (evs Γx) a b -> dprec (evs (Γ ++ [wslot (length Γ) ev])) a b).
      { intros a b Hb Hd. rewrite HΓx, evs_app in Hd.
        apply (dprec_app_iff (evs (Γ ++ [wslot (length Γ) ev])) (evs rest) a b) in Hd; [exact Hd |].
        rewrite length_evs, length_app. cbn. lia. }
      assert (Hjn : forall j sj, nth_error Γ j = Some sj -> j < length Γ)
        by (intros j sj Hj; apply nth_error_Some; rewrite Hj; discriminate).
      (* the facts about the in-edges of the new slot *)
      assert (Hfacts :
        (forall d s, (dprec (evs (Γ ++ [wslot (length Γ) ev])) d (length Γ) -> win (length Γ) ev d s) ->
                     win (length Γ) ev d s) /\
        (forall d sd, nth_error Γ d = Some sd -> Impl IV (sl_post sd) (win (length Γ) ev d)) /\
        (forall d, d <> 0 -> Stable IV (GV k) (win (length Γ) ev d))).
      { destruct (runctx_slot k Γx Hx csx (length Γ) _ Hc Hsl) as (j & c & Hj & [(EN & Eu & _) | (EN & r & Eu)]);
          cbn [wslot sl_ev] in Eu.
        - (* an invocation *)
          destruct (Nat.eq_dec j 0) as [-> | Hj0].
          + (* the write: no fact in-edge *)
            pose proof (wcalls_op0 _ _ Hw Hj) as Eo.
            split; [| split].
            * intros d s _. rewrite (win_inv (length Γ) ev (rc_h c) (rc_op c) d Eu), Eo. exact I.
            * intros d sd _ s _ _. rewrite (win_inv (length Γ) ev (rc_h c) (rc_op c) d Eu), Eo. exact I.
            * intros d _. rewrite (win_inv (length Γ) ev (rc_h c) (rc_op c) d Eu), Eo. exact (Stable_true IV _).
          + (* a read *)
            destruct (wcalls_rd _ _ _ Hw Hj Hj0) as (j' & Eo).
            split; [| split].
            * intros d s Hd. rewrite (win_inv (length Γ) ev (rc_h c) (rc_op c) d Eu), Eo in Hd |- *.
              cbn [win_i] in Hd |- *.
              destruct (Nat.eq_dec j' i) as [Ej | Ej]; [destruct (Nat.eq_dec d 0) as [-> | Ed] |].
              -- apply Hd. apply Hdx; [lia |]. rewrite EN. apply (wdp_wr_rd Γx Hx csx j c Hc Hw Hj Hj0).
                 rewrite Eo, Ej. reflexivity.
              -- rewrite (proj2 (Nat.eqb_neq d 0) Ed), andb_false_r. exact I.
              -- rewrite (proj2 (Nat.eqb_neq j' i) Ej). exact I.
            * intros d sd Hsd s HI Hp. rewrite (win_inv (length Γ) ev (rc_h c) (rc_op c) d Eu), Eo. cbn [win_i].
              destruct (Nat.eq_dec j' i) as [Ej | Ej]; [destruct (Nat.eq_dec d 0) as [-> | Ed] |].
              -- destruct (nth_error csx 0) as [x0 |] eqn:E0; [| apply nth_error_None in E0; lia].
                 destruct (runctx_inv_at k Γx Hx csx 0 x0 Hc E0) as (s0 & Hs0 & Eu0 & _).
                 change (2 * 0) with 0 in Hs0. rewrite Hpre in Hs0 by lia. rewrite Hsd in Hs0. injection Hs0 as <-.
                 rewrite (Hok 0 sd Hsd) in Hp. cbn [wslot sl_post] in Hp.
                 rewrite (wpost_inv (sl_ev sd) (rc_h x0) (rc_op x0) Eu0), (wcalls_op0 _ _ Hw E0) in Hp. cbn [wlk] in Hp.
                 rewrite Ej, (Nat.eqb_refl i). exact Hp.
              -- rewrite (proj2 (Nat.eqb_neq d 0) Ed), andb_false_r. exact I.
              -- rewrite (proj2 (Nat.eqb_neq j' i) Ej). exact I.
            * intros d Hd0. rewrite (win_inv (length Γ) ev (rc_h c) (rc_op c) d Eu), Eo. cbn [win_i].
              rewrite (proj2 (Nat.eqb_neq d 0) Hd0), andb_false_r. exact (Stable_true IV _).
        - (* a response *)
          split; [| split].
          + intros d s Hd. destruct (Nat.eq_dec d (length Γ - 1)) as [-> | Ed].
            * apply Hd. apply Hdx; [lia |]. rewrite EN. replace (S (2 * j) - 1) with (2 * j) by lia.
              apply (wdp_res Γx Hx csx j Hc). apply nth_error_Some. rewrite Hj. discriminate.
            * rewrite (win_res (length Γ) ev (rc_h c) (rc_op c) r d Eu), (proj2 (Nat.eqb_neq _ _) Ed). exact I.
          + intros d sd Hsd s HI Hp. rewrite (win_res (length Γ) ev (rc_h c) (rc_op c) r d Eu).
            destruct (Nat.eq_dec d (length Γ - 1)) as [Ed | Ed].
            * destruct (runctx_inv_at k Γx Hx csx j c Hc Hj) as (s' & Hs' & Eu' & _).
              rewrite Hpre in Hs' by lia. assert (Edj : d = 2 * j) by lia. rewrite Edj in Hsd.
              rewrite Hsd in Hs'. injection Hs' as <-.
              rewrite (Hok _ sd Hsd) in Hp. cbn [wslot sl_post] in Hp.
              rewrite (wpost_inv (sl_ev sd) (rc_h c) (rc_op c) Eu') in Hp.
              rewrite (proj2 (Nat.eqb_eq d (length Γ - 1)) Ed). exact Hp.
            * rewrite (proj2 (Nat.eqb_neq _ _) Ed). exact I.
          + intros d Hd0. rewrite (win_res (length Γ) ev (rc_h c) (rc_op c) r d Eu).
            destruct (Nat.eqb_spec d (length Γ - 1)) as [Ed | Ed]; [| exact (Stable_true IV _)].
            assert (Hj0 : j <> 0) by lia. destruct (wcalls_rd _ _ _ Hw Hj Hj0) as (j' & Eo).
            rewrite Eo. cbn [wlk]. exact (ard_stable _ _ j' (gws_memlog si k) (gws_pubgrow si k)). }
      destruct Hfacts as (Hfact & Hest & Hgv).
      constructor.
      - (* ns_guar *) intros s s' Hg. exact (wguar_gv _ s s' Hg).
      - (* ns_update *)
        intros σ p γ γ' [Hst Hpre'] HI Hge σ' Hs. apply (Hupd σ p γ γ'); [| exact HI | exact Hge | exact Hs].
        split; [exact Hst |]. intros d. apply Hfact. intros Hd. exact (Hpre' d Hd).
      - (* ns_est_start *)
        cbn [wslot sl_start]. unfold wstart. destruct (Nat.eqb_spec (length Γ) 0).
        + intros s _ Hs. exact (proj1 (pinit_facts si n t h v s Hs)).
        + intros s _ _. exact I.
      - (* ns_est_in *) intros d sd _ Hsd. exact (Hest d sd Hsd).
      - (* ns_R_start *) cbn [wslot sl_start]. apply wstart_stable_r.
      - (* ns_R_in *) intros d _. cbn [wslot sl_in]. apply win_stable_r.
      - (* ns_if_new_start *)
        intros g sg Hg. cbn [wslot sl_start]. unfold wstart.
        destruct (Nat.eqb_spec (length Γ) 0) as [E | _]; [| exact (Stable_true IV _)].
        exfalso. pose proof (Hjn g sg Hg). lia.
      - (* ns_if_new_in *)
        intros d g sg Hd Hg Hnb. rewrite (Hok g sg Hg). cbn [wslot sl_guar sl_in].
        destruct (Nat.eq_dec g 0) as [-> | Hg0].
        + change (wguar 0) with (GV k).
          destruct (Nat.eq_dec d 0) as [-> | Hd0]; [exfalso; apply Hnb; apply before_refl |].
          exact (Hgv d Hd0).
        + exact (win_stable_nz g _ ev d Hg0).
      - (* ns_if_old_start *)
        intros y sy Hy Hnb. rewrite (Hok y sy Hy). cbn [wslot sl_start sl_guar].
        apply wstart_stable_nz. pose proof (Hjn y sy Hy). lia.
      - (* ns_if_old_in *)
        intros y sy d Hy Hnb Hd. rewrite (Hok y sy Hy). cbn [wslot sl_in sl_guar].
        apply win_stable_nz. pose proof (Hjn y sy Hy). lia.
    Qed.

    (** *** Part 6. The event updates *)

    (** The write [fW i 1 v] (position 0): the abstract invocation. *)
    Lemma su_wr ev hu : untag ev = IEw t hu (fW i 1 v) -> SUpd 0 ev.
    Proof.
      intros Eu. unfold SUpd. rewrite (wpost_inv ev hu _ Eu), Eu. change (wguar 0) with (GV k). cbn [wlk].
      eapply evupdate_conseq; [exact (upd_write si t h hu v (fun _ => True) (fun _ => True) (fun _ _ _ _ _ _ _ _ => I)) | |].
      - intros s [Hs _]. split; [exact Hs | exact I].
      - intros s [Hs _]. exact Hs.
    Qed.

    (** A read invocation of instance [j] (an even position [N > 0]); for
        [j = i] the read sees the own pair ([upd_read_own], from the
        in-edge of the write). *)
    Lemma su_rd N ev hu j : N <> 0 -> N mod 2 = 0 -> untag ev = IEw t hu (fR j) -> SUpd N ev.
    Proof.
      intros HN0 HN2 Eu. unfold SUpd.
      assert (Eg : wguar N = GwsFix si k).
      { unfold wguar. rewrite (proj2 (Nat.eqb_neq N 0) HN0), HN2. reflexivity. }
      assert (Ei : forall d, win N ev d = if (j =? i) && (d =? 0) then ALin else fun _ => True).
      { intros d. rewrite (win_inv N ev hu (fR j) d Eu). reflexivity. }
      rewrite Eg, (wpost_inv ev hu (fR j) Eu), Eu. cbn [wlk].
      destruct (Nat.eq_dec j i) as [-> | Hji].
      - eapply evupdate_conseq;
          [exact (upd_read_own si t h hu v (fun _ => True) (fun _ => True) (fun _ _ _ _ _ _ _ _ => I)) | |].
        + intros s [_ Hin]. specialize (Hin 0). rewrite Ei, (Nat.eqb_refl i) in Hin. split; [exact Hin | exact I].
        + intros s (_ & _ & Hr & Hv). exists (1, v). split; [exact Hr |]. split; [exact Hv | intros _; reflexivity].
      - eapply evupdate_conseq;
          [exact (upd_read si t h hu j (fun _ => True) (fun _ => True) (fun _ _ _ _ _ _ _ _ => I)) | |].
        + intros s _. exact I.
        + intros s (_ & r & Hr & Hv). exists r. split; [exact Hr |]. split; [exact Hv | intros E; contradiction].
    Qed.

    (** A response (an odd position): of the write ([upd_res_keep]) or of
        a read ([upd_rd_res_val]). *)
    Lemma su_rs N ev hu o (r : far o) : N mod 2 = 1 -> untag ev = REw t hu o r -> SUpd N ev.
    Proof.
      intros HN Eu. unfold SUpd.
      assert (HN0 : N <> 0) by (intros ->; discriminate HN).
      assert (Eg : wguar N = GwsRes si k).
      { unfold wguar. rewrite (proj2 (Nat.eqb_neq N 0) HN0). rewrite HN. reflexivity. }
      assert (Hin : forall s, (forall d, win N ev d s) -> wlk hu o s).
      { intros s Hs. specialize (Hs (N - 1)). rewrite (win_res N ev hu o r (N - 1) Eu), Nat.eqb_refl in Hs. exact Hs. }
      rewrite Eg, (wpost_res ev hu o r Eu), Eu. clear Eu.
      destruct o as [i' vx vy | j]; cbn [wres wlk] in Hin |- *.
      - eapply evupdate_conseq; [exact (upd_res_keep si k t hu (fW i' vx vy) r ALin (fun σ σ' p γ H => H)) | |].
        + intros s [_ Hs]. exact (Hin s Hs).
        + intros s Hs. exact Hs.
      - eapply evupdate_conseq; [exact (upd_rd_res_val si t h hu j r (phv j)) | |].
        + intros s [_ Hs]. exact (Hin s Hs).
        + intros s Hs. exact Hs.
    Qed.

    (** *** Part 7. One call; the machine invariant; the steps *)

    Definition wsi (Γ : list (Slot VE VF)) (H : FutureStore ES) (cs : list (RCall ES)) (op : FOp) (hu : nat) :
        Slot VE VF :=
      wslot (length Γ) (invD_tev (E := ES) k H (dep_of (map rc_h cs) []) hu op).

    Definition wsr (Γ : list (Slot VE VF)) (H : FutureStore ES) (cs : list (RCall ES)) (op : FOp) (hu : nat)
        (r : far op) : Slot VE VF :=
      wslot (length (Γ ++ [wsi Γ H cs op hu])) (res_tev (E := ES) k hu op r).

    Definition wfar_inh (o : FOp) : far o :=
      match o as o0 return far o0 with fW _ _ _ => tt | fR _ => (0, 0) end.

    (** [RunCallOK] for one call of the machine, from the two updates and
        the machine invariant after the call.  The invocation slot's
        [NewSlotOK] is checked in a run context completed by a dummy
        response ([wfar_inh]). *)
    Lemma wcall (Inv : WsSt -> list (RCall ES) -> list (Slot VE VF) -> FutureStore ES -> Prop) cs Γ H (op : FOp)
        (kc : far op -> WsSt) :
      RunCtx k Γ H cs -> SlotsOK Γ -> WOps n i v (map rc_op cs ++ [op]) ->
      (forall hu, SUpd (length Γ) (invD_tev (E := ES) k H (dep_of (map rc_h cs) []) hu op)) ->
      (forall hu (r : far op), SUpd (length (Γ ++ [wsi Γ H cs op hu])) (res_tev (E := ES) k hu op r)) ->
      (forall hu (r : far op) H', handle_fresh hu H -> resolve_store hu op r (add_pending hu op H) H' ->
         RunCtx k ((Γ ++ [wsi Γ H cs op hu]) ++ [wsr Γ H cs op hu r]) H' (cs ++ [@mkRCall ES hu op []]) ->
         Inv (kc r) (cs ++ [@mkRCall ES hu op []]) ((Γ ++ [wsi Γ H cs op hu]) ++ [wsr Γ H cs op hu r]) H') ->
      RunCallOK IV RV GV k Pinit Inv cs Γ H op [] kc (wsi Γ H cs op) (wsr Γ H cs op).
    Proof.
      intros Hc Hok Hw Hui Hur Hinv.
      assert (Hctx : forall hu (r : far op), handle_fresh hu H ->
                RunCtx k ((Γ ++ [wsi Γ H cs op hu]) ++ [wsr Γ H cs op hu r]) (Build_FutureEntry hu (@Resolved ES op r) :: H)
                  (cs ++ [@mkRCall ES hu op []])).
      { intros hu r Hf. apply (runctx_snoc k Γ H cs _ _ hu op [] r _ Hc Hf); [reflexivity | reflexivity | apply resolve_here]. }
      assert (Hw' : forall hu, WCalls (cs ++ [@mkRCall ES hu op []])) by (intros hu; unfold WCalls; rewrite map_app; exact Hw).
      assert (Hok' : forall hu, SlotsOK (Γ ++ [wsi Γ H cs op hu])) by (intros hu; apply slotsok_snoc; exact Hok).
      split; [| split; [| split; [| split]]].
      - intros hu. reflexivity.
      - intros hu Hf.
        exact (rnew Γ _ _ _ _ [wsr Γ H cs op hu (wfar_inh op)] (Hctx hu (wfar_inh op) Hf) (Hw' hu) eq_refl Hok (Hui hu)).
      - intros hu r. reflexivity.
      - intros hu r Hf.
        exact (rnew (Γ ++ [wsi Γ H cs op hu]) _ _ _ _ [] (Hctx hu r Hf) (Hw' hu) (eq_sym (app_nil_r _)) (Hok' hu) (Hur hu r)).
      - intros hu r H' Hf Hres Hc'. exact (Hinv hu r H' Hf Hres Hc').
    Qed.

    (** The machine invariant: canonical slots, and the machine state
        matches the calls.  At [WsRd (S q) acc _], [m] scans are complete
        and [q < n] reads of the current scan are done; [acc] is the set
        collected from their response values.  At [WsDone r], the last [n]
        calls form the last scan and [r] is its set.  Any number of
        scans. *)
    Definition winv (st : WsSt) (cs : list (RCall ES)) (Γ : list (Slot VE VF)) (H : FutureStore ES) : Prop :=
      SlotsOK Γ /\
      match st with
      | WsWr => cs = []
      | WsRd j acc _ =>
          exists q, j = S q /\ q < n /\ (exists m, map rc_op cs = wops n i v m q) /\
            acc = fold_left scan_step (scanv (evs Γ) (length cs - q) q) []
      | WsDone r =>
          exists m, map rc_op cs = wops n i v m n /\ r = fold_left scan_step (scanv (evs Γ) (length cs - n) n) []
      end.

    Lemma winv_init : winv WsWr [] [] empty_store.
    Proof. split; [exact slotsok_nil | reflexivity]. Qed.

    (** The response values after one more call [op] answered [r]. *)
    Lemma step_vals Γ H cs op hu (r : far op) b q q' :
      RunCtx k Γ H cs -> q' = S q -> b + q = length cs ->
      scanv (evs ((Γ ++ [wsi Γ H cs op hu]) ++ [wsr Γ H cs op hu r])) b q' = scanv (evs Γ) b q ++ [rv op r].
    Proof.
      intros Hc -> Hbq. pose proof (runctx_len k Γ H cs Hc) as HlΓ.
      assert (He : evs ((Γ ++ [wsi Γ H cs op hu]) ++ [wsr Γ H cs op hu r]) =
                   evs Γ ++ [sl_ev (wsi Γ H cs op hu); sl_ev (wsr Γ H cs op hu r)])
        by (rewrite !evs_app, <- app_assoc; reflexivity).
      rewrite He, scanv_snoc, scanv_app by (rewrite length_evs; lia). f_equal. f_equal.
      unfold pvat. rewrite nth_error_app2 by (rewrite length_evs; lia). rewrite length_evs.
      replace (S (2 * (b + q)) - length Γ) with 1 by lia. reflexivity.
    Qed.

    (** The response slot of a read call [c] of instance [j]: its post
        gives the logged, consistent value [pvat (evs Γ) c]. *)
    Lemma res_rd_post Γ H cs c x j :
      RunCtx k Γ H cs -> SlotsOK Γ -> nth_error cs c = Some x -> rc_op x = fR j ->
      exists sd, nth_error Γ (S (2 * c)) = Some sd /\ is_response (untag (sl_ev sd)) /\
        forall s, sl_post sd s -> ARs (rc_h x) j (pvat (evs Γ) c) s.
    Proof.
      intros Hc Hok Hx Eo. destruct x as [hx ox dx]. cbn [rc_op rc_h] in Eo |- *. subst ox.
      destruct (runctx_res_at k Γ H cs c _ Hc Hx) as (sr & r & Hsr & Eu).
      exists sr. split; [exact Hsr |]. split; [unfold is_response; rewrite Eu; exact I |].
      assert (Ep : pvat (evs Γ) c = r).
      { unfold pvat. rewrite nth_error_evs, Hsr. cbn [option_map]. unfold evp. rewrite Eu. reflexivity. }
      intros s Hs. rewrite (Hok _ sr Hsr) in Hs. cbn [wslot sl_post] in Hs.
      rewrite (wpost_res (sl_ev sr) hx (fR j) r Eu) in Hs. rewrite Ep. exact Hs.
    Qed.

    (** The response slot of the write: its post is [ALin]. *)
    Lemma res_wr_post Γ H cs :
      RunCtx k Γ H cs -> SlotsOK Γ -> WCalls cs -> 0 < length cs ->
      exists sd, nth_error Γ 1 = Some sd /\ is_response (untag (sl_ev sd)) /\ forall s, sl_post sd s -> ALin s.
    Proof.
      intros Hc Hok Hw Hl. destruct (nth_error cs 0) as [x |] eqn:Ex; [| apply nth_error_None in Ex; lia].
      pose proof (wcalls_op0 _ _ Hw Ex) as Eo. destruct x as [hx ox dx]. cbn [rc_op] in Eo. subst ox.
      destruct (runctx_res_at k Γ H cs 0 _ Hc Ex) as (sr & r & Hsr & Eu).
      exists sr. split; [exact Hsr |]. split; [unfold is_response; rewrite Eu; exact I |].
      intros s Hs. rewrite (Hok 1 sr Hsr) in Hs. cbn [wslot sl_post] in Hs.
      rewrite (wpost_res (sl_ev sr) hx (fW i 1 v) r Eu) in Hs. exact Hs.
    Qed.

    (** Every slot after the write's two has a post of the logged kind,
        stable under every relation with a [MemLog] and [PubGrow] part. *)
    Lemma post_cls0 Γ H cs d sd :
      RunCtx k Γ H cs -> WCalls cs -> SlotsOK Γ -> nth_error Γ d = Some sd -> 2 <= d ->
      forall r : PRel VE VF, MemLog si r -> PubGrow si r -> Stable IV r (sl_post sd).
    Proof.
      intros Hc Hw Hok Hd Hd2 r Hm Hpg. rewrite (Hok d sd Hd). cbn [wslot sl_post].
      destruct (runctx_slot k Γ H cs d sd Hc Hd) as (j & c & Hj & [(Ed & Eu & _) | (Ed & rr & Eu)]).
      - assert (Hj0 : j <> 0) by lia. destruct (wcalls_rd _ _ _ Hw Hj Hj0) as (j' & Eo).
        rewrite (wpost_inv _ _ _ Eu), Eo. exact (ard_stable r _ j' Hm Hpg).
      - assert (Hj0 : j <> 0) by lia. destruct (wcalls_rd _ _ _ Hw Hj Hj0) as (j' & Eo).
        destruct c as [hc oc dc]. cbn [rc_op rc_h] in Eo. subst oc.
        rewrite (wpost_res _ hc (fR j') rr Eu). exact (ars_stable r hc j' rr Hm Hpg).
    Qed.

    (** *** The footprint of a finished run *)

    Lemma rd_scan_ok (l : list (RCall ES)) : forall j0 q, map rc_op l = map fR (seq j0 q) ->
      map (fun c : RCall ES => IEw t (rc_h c) (rc_op c)) l = rd_scan t j0 (map rc_h l).
    Proof.
      induction l as [| x l IH]; intros j0 q Hm; [reflexivity |].
      destruct q as [| q]; [discriminate Hm |]. cbn in Hm. injection Hm as Hx Hm.
      cbn [map rd_scan]. rewrite Hx, (IH (S j0) q Hm). reflexivity.
    Qed.

    Lemma chunks_ok M : forall rest : list (RCall ES), map rc_op rest = concat (repeat (rdops n) M) ->
      exists hss : list (list nat), length hss = M /\ Forall (fun hs => length hs = n) hss /\ concat hss = map rc_h rest /\
        map (fun c : RCall ES => IEw t (rc_h c) (rc_op c)) rest = flat_map (rd_scan t 1) hss.
    Proof.
      induction M as [| M IH]; intros rest Hr.
      - cbn in Hr. destruct rest as [| x rest]; [| discriminate Hr].
        exists []. split; [reflexivity |]. split; [constructor |]. split; reflexivity.
      - cbn [repeat concat] in Hr. destruct (map_eq_app' rc_op rest _ _ Hr) as (a1 & a2 & -> & H1 & H2).
        destruct (IH a2 H2) as (hss & Hl & Hf & Hcc & Hm).
        assert (Hl1 : length (map rc_h a1) = n) by (rewrite length_map, <- (length_map rc_op a1), H1; apply rdops_len).
        exists (map rc_h a1 :: hss). split; [rewrite <- Hl; reflexivity |].
        split; [constructor; [exact Hl1 | exact Hf] |].
        split; [cbn [concat]; rewrite Hcc, map_app; reflexivity |].
        rewrite map_app, Hm. cbn [flat_map]. f_equal. exact (rd_scan_ok a1 1 n H1).
    Qed.

    (** The own invocations of a finished run have the shape [WsShape]. *)
    Lemma wshape_calls (cs : list (RCall ES)) m :
      map rc_op cs = wops n i v m n -> NoDup (map rc_h cs) ->
      WsShape n t v (map (fun c : RCall ES => IEw t (rc_h c) (rc_op c)) cs).
    Proof.
      intros Hops Hnd. destruct cs as [| x0 rest]; [discriminate Hops |].
      cbn [map] in Hops. unfold wops in Hops. injection Hops as E0 Er.
      assert (Er' : map rc_op rest = concat (repeat (rdops n) (S m))).
      { rewrite repeat_snoc, concat_app. cbn [concat]. rewrite app_nil_r. exact Er. }
      destruct (chunks_ok (S m) rest Er') as (hss & Hl & Hf & Hcc & Hm).
      exists (rc_h x0), hss. split; [intros E; subst hss; discriminate Hl |].
      split; [exact Hf |]. split; [cbn [map] in Hnd; rewrite Hcc; exact Hnd |].
      cbn [map]. rewrite E0, Hm. reflexivity.
    Qed.

    Context (Hp : participant n t).

    (** *** Part 8. The return *)

    (** The final assertion of each slot: its post. *)
    Definition wfin (Γ : list (Slot VE VF)) (d : nat) : Assn VE VF :=
      match nth_error Γ d with Some sd => sl_post sd | None => fun _ => True end.

    Lemma wclose cs Γ H r :
      RunCtx k Γ H cs -> winv (WsDone r) cs Γ H ->
      Close IV RV GV k Pinit (fun r s => Qws si k v r s /\ True) r Γ H /\ Ows n t (ws v) h (own_invs Γ).
    Proof.
      intros Hc [Hok Hst]. cbv beta iota in Hst. destruct Hst as (m & Hops & Hr). subst r.
      pose proof (runctx_len k Γ H cs Hc) as HlΓ.
      destruct (runctx_store k Γ H cs Hc) as (_ & Hall & Hnd).
      pose proof (participant_inst n t Hp) as Hin.
      assert (Hw : WCalls cs) by (exists m, n; exact Hops).
      assert (Hlc : length cs = wpre n m + n) by (rewrite <- (length_map rc_op cs), Hops; apply wops_len).
      assert (Hb1 : 1 <= wpre n m) by (unfold wpre; lia).
      assert (Hb : length cs - n = wpre n m) by lia.
      assert (Hpost : forall q, q < n -> exists (x : RCall ES) sd, nth_error Γ (S (2 * (wpre n m + q))) = Some sd /\
                         is_response (untag (sl_ev sd)) /\
                         forall s, sl_post sd s -> ARs (rc_h x) (S q) (pvat (evs Γ) (wpre n m + q)) s).
      { intros q Hq. destruct (nth_error cs (wpre n m + q)) as [x |] eqn:Ex; [| apply nth_error_None in Ex; lia].
        assert (Eo : rc_op x = fR (S q)).
        { pose proof (wops_tail n i v m q Hq) as E. rewrite <- Hops, nth_error_map, Ex in E. cbn in E.
          injection E as E. exact E. }
        destruct (res_rd_post Γ H cs (wpre n m + q) x (S q) Hc Hok Ex Eo) as (sd & Hsd & Hres & Hps).
        exists x, sd. auto. }
      split.
      - apply (close_done IV RV GV k Pinit (fun r s => Qws si k v r s /\ True) _ Γ H (wfin Γ) (fun _ => True) Hall).
        constructor.
        + (* bw_est *) intros d sd Hd s _ Hs. unfold wfin. rewrite Hd. exact Hs.
        + (* bw_est0 *) intros s _ _. exact I.
        + (* bw_if *)
          intros d g sg Hdl Hg Hnb. unfold wfin. destruct (nth_error Γ d) as [sd |] eqn:Hd; [| exact (Stable_true IV _)].
          rewrite (Hok g sg Hg). cbn [wslot sl_guar].
          destruct (Nat.eq_dec g 0) as [-> | Hg0].
          * change (wguar 0) with (GV k).
            destruct (Nat.lt_ge_cases d 2) as [Hd2 | Hd2].
            -- exfalso. apply Hnb. destruct d as [| [| d]]; [apply before_refl | | lia].
               apply before_dprec. apply (wdp_res Γ H cs 0 Hc). lia.
            -- exact (post_cls0 Γ H cs d sd Hc Hw Hok Hd Hd2 _ (gws_memlog si k) (gws_pubgrow si k)).
          * rewrite (Hok d sd Hd). cbn [wslot sl_post]. exact (wpost_stable_nz g _ Hg0).
        + (* bw_if0 *) intros g sg _. exact (Stable_true IV _).
        + (* bw_R *)
          intros d. unfold wfin. destruct (nth_error Γ d) as [sd |] eqn:Hd; [| exact (Stable_true IV _)].
          rewrite (Hok d sd Hd). cbn [wslot sl_post]. apply wpost_stable_r.
        + (* bw_R0 *) exact (Stable_true IV _).
        + (* bw_sum *)
          intros s HI _ Hfin. cbv beta.
          destruct (res_wr_post Γ H cs Hc Hok Hw ltac:(lia)) as (sd1 & Hsd1 & Hres1 & Hps1).
          pose proof (Hfin 1 sd1 Hsd1 Hres1) as F1. unfold wfin in F1. rewrite Hsd1 in F1.
          pose proof (Hps1 s F1) as Hlin.
          assert (Hvals : Forall (fun p => KVal si p s) (scanv (evs Γ) (wpre n m) n)).
          { apply Forall_forall. intros p Hp'. unfold scanv in Hp'. apply in_map_iff in Hp' as (c & <- & Hc').
            apply in_seq in Hc'.
            destruct (Hpost (c - wpre n m) ltac:(lia)) as (x & sd & Hsd & Hrs & Hps).
            replace (wpre n m + (c - wpre n m)) with c in Hsd, Hps by lia.
            pose proof (Hfin _ sd Hsd Hrs) as F. unfold wfin in F. rewrite Hsd in F.
            exact (proj1 (proj2 (Hps s F))). }
          assert (Hown : In (1, v) (scanv (evs Γ) (wpre n m) n)).
          { destruct (Hpost (i - 1) ltac:(lia)) as (x & sd & Hsd & Hrs & Hps).
            pose proof (Hfin _ sd Hsd Hrs) as F. unfold wfin in F. rewrite Hsd in F.
            destruct (Hps s F) as (_ & _ & Hph). unfold phv in Hph.
            rewrite <- (Hph ltac:(lia)). unfold scanv. apply in_map. apply in_seq. lia. }
          rewrite Hb. split; [| exact I].
          apply qws_intro; [exact Hlin | exact (fold_scan_in v _ [] Hown) | exact (kincl_scan si _ [] s (kincl_nil si s HI) Hvals)].
      - (* the footprint *)
        unfold Ows. split; [exact Hp |]. cbn [ws_arg]. rewrite (own_invs_run k Γ H cs Hc).
        exact (wshape_calls cs m Hops Hnd).
    Qed.

    (** Every machine step satisfies [RunStepOK]. *)
    Lemma wstep_ok st cs Γ H :
      RunCtx k Γ H cs -> winv st cs Γ H ->
      RunStepOK IV RV GV k Pinit winv
        (fun a Γ' H' => Close IV RV GV k Pinit (fun r s => Qws si k v r s /\ True) a Γ' H' /\
                        Ows n t (ws v) h (own_invs Γ'))
        cs Γ H (wsnext n i v st).
    Proof.
      intros Hc Hi. pose proof (runctx_len k Γ H cs Hc) as HlΓ. pose proof (participant_inst n t Hp) as Hin.
      destruct st as [| j acc prev | r]; cbn [wsnext RunStepOK].
      - (* WsWr: the write *)
        destruct Hi as [Hok Hst]. cbv beta iota in Hst. subst cs. cbn in HlΓ.
        exists (wsi Γ H [] (fW i 1 v)), (wsr Γ H [] (fW i 1 v)).
        apply (wcall winv [] Γ H (fW i 1 v) (fun _ => WsRd 1 [] [v]) Hc Hok).
        + exists 0, 0. reflexivity.
        + intros hu. rewrite HlΓ. apply (su_wr _ hu). reflexivity.
        + intros hu r. apply (su_rs _ _ hu (fW i 1 v) r); [rewrite length_app, HlΓ; reflexivity | reflexivity].
        + intros hu r H' _ _ _. split; [exact (slotsok_snoc _ _ (slotsok_snoc _ _ Hok)) |].
          exists 0. split; [reflexivity |]. split; [lia |]. split; [exists 0; reflexivity |]. reflexivity.
      - (* WsRd j acc prev: the read of instance j *)
        destruct Hi as [Hok Hst]. cbv beta iota in Hst. destruct Hst as (q & -> & Hq & (m & Hops) & Hacc).
        assert (Hlc : length cs = wpre n m + q) by (rewrite <- (length_map rc_op cs), Hops; apply wops_len).
        assert (Hb1 : 1 <= wpre n m) by (unfold wpre; lia).
        exists (wsi Γ H cs (fR (S q))), (wsr Γ H cs (fR (S q))).
        apply (wcall winv cs Γ H (fR (S q)) (fun p => after_rd n (S q) acc prev p) Hc Hok).
        + exists m, (S q). rewrite Hops. apply wops_snoc.
        + intros hu. apply (su_rd _ _ hu (S q)); [lia | rewrite HlΓ; dlia | reflexivity].
        + intros hu r. apply (su_rs _ _ hu (fR (S q)) r); [rewrite length_app; cbn [length]; rewrite HlΓ; dlia | reflexivity].
        + intros hu p H' _ _ _. cbv beta.
          assert (Hops' : map rc_op (cs ++ [@mkRCall ES hu (fR (S q)) []]) = wops n i v m (S q))
            by (rewrite map_app, Hops; apply wops_snoc).
          assert (Hl' : length (cs ++ [@mkRCall ES hu (fR (S q)) []]) = S (length cs)) by (rewrite length_app; cbn; lia).
          assert (Hvals : fold_left scan_step
                            (scanv (evs ((Γ ++ [wsi Γ H cs (fR (S q)) hu]) ++ [wsr Γ H cs (fR (S q)) hu p]))
                               (length cs - q) (S q)) [] = scan_step acc p).
          { rewrite (step_vals Γ H cs (fR (S q)) hu p (length cs - q) q (S q) Hc eq_refl ltac:(lia)).
            rewrite fold_left_app. cbn [fold_left rv]. rewrite <- Hacc. reflexivity. }
          split; [exact (slotsok_snoc _ _ (slotsok_snoc _ _ Hok)) |].
          unfold after_rd. destruct (Nat.ltb_spec (S q) n) as [Hlt | Hge].
          * exists (S q). split; [reflexivity |]. split; [exact Hlt |]. split; [exists m; exact Hops' |].
            rewrite Hl'. replace (S (length cs) - S q) with (length cs - q) by lia. symmetry. exact Hvals.
          * assert (Eq : S q = n) by lia. unfold scan_end. destruct (nl_eqb (scan_step acc p) prev).
            -- exists m. split; [rewrite Hops', Eq; reflexivity |].
               rewrite Hl'. replace (S (length cs) - n) with (length cs - q) by lia. rewrite <- Eq. symmetry. exact Hvals.
            -- exists 0. split; [reflexivity |]. split; [lia |].
               split; [exists (S m); rewrite Hops', Eq; apply wops_wrap |]. reflexivity.
      - (* WsDone r: the return *)
        exact (wclose cs Γ H r Hc Hi).
    Qed.
  End Call.

  (** ** Part 9. The derivations, the main theorems, the corollaries *)

  (** The method of a participant: a syntactic derivation through
      [RelaxedHoareWSLRAInv.ws_run_provable] (hence [run_method_provable],
      [rp_run], [RProvable_coind]) with the machine invariant [winv],
      every [RunStepOK] discharged by [wstep_ok]. *)
  Theorem ws_participant_provable si n t v :
    participant n t ->
    MethodProvable (Ivs si) (Rws si) (Gws si) (Mws slx si n) t (ws v) (fun h => Ows n t (ws v) h)
      (fun h r s => Qws si (t, h) v r s /\ True).
  Proof.
    intros Hp.
    apply (ws_run_provable si n t v (fun _ _ _ => True) (fun h => winv si n t v h) Hp).
    - intros h. exact (winv_init si n t v h).
    - intros h st cs Γ H Hc Hi. exact (wstep_ok si n t v h Hp st cs Γ H Hc Hi).
  Qed.

  (** The premise of the assembly of [RelaxedHoareWSLRAInv], for every
      [si] and [n]. *)
  Theorem ws_methods si n : WSMethods si n.
  Proof. intros t v Hp. exists (fun _ _ _ => True). exact (ws_participant_provable si n t v Hp). Qed.

  (** The derivation-carrying target over [EIhlv δF] and [VF_WS si]. *)
  Theorem ws_main : ws_prov_target.
  Proof. exact (ws_v_of_methods ws_methods). Qed.

  (** Copy-cat inclusion over the plain [EI δF] into [VF_WS], for every
      overlay trace (complete or not). *)
  Corollary ws_complin : ws_complin_target.
  Proof. exact (ws_complin_of_target ws_main). Qed.

  (** The execution of [RelaxedHoareWSLRAProg.ws_exec_a] is a [VF_WS]
      trace, as a consequence of [ws_complin] (Prog checks it directly:
      [ws_a_rtraces]). *)
  Corollary ws_exec_a_vf si v : RelaxedHoareCompLin.RTraces (VF_WS si) vws_init (ws_a_trace si v).
  Proof. exact (ws_complin si 1 _ (ws_exec_a_mtraces si v)). Qed.

  (** The same for [ws_exec_b] (Prog: [ws_b_rtraces]). *)
  Corollary ws_exec_b_vf si a b : RelaxedHoareCompLin.RTraces (VF_WS si) vws_init (ws_b_trace si a b).
  Proof. exact (ws_complin si 2 _ (ws_exec_b_mtraces si a b)). Qed.

  (** The weak, not strong, outcome: for [a <> b], the overlapping calls
      of [ws_exec_b] return the incomparable sets [[a]] and [[b]]; this is
      a complete trace of the module over [EI δF], and, by [ws_complin],
      a trace of the copy-cat over [VF_WS].  It is not a trace of the
      copy-cat over the strong specification
      ([RelaxedHoareWSLRAComp.ws_b_not_strong]). *)
  Corollary ws_weak_outcome si a b :
    a <> b ->
    RelaxedHoareCompLin.MTraces (RelaxedHoareSpec.EI (F := F2 slx) δF) (Mws slx si 2) (A0, []) (ws_b_trace si a b) /\
    PrefixView.complete (ws_b_trace si a b) /\
    RelaxedHoareCompLin.RTraces (VF_WS si) vws_init (ws_b_trace si a b) /\
    ~ incl [a] [b] /\ ~ incl [b] [a].
  Proof.
    intros Hab. destruct (ws_exec_b si a b) as [Hm Hc].
    split; [exact Hm |]. split; [exact Hc |]. split; [exact (ws_complin si 2 _ Hm) |].
    exact (ws_b_incomparable a b Hab).
  Qed.
End RelaxedHoareWSLRAProof.
