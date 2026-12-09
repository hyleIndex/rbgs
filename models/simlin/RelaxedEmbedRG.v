(** * RGSimLin embeds into relaxed linearizability

    For RGSimLin modules whose method bodies are completable, the
    error-aware relaxed criterion of the translation, over sequential
    clients, coincides with the compositional linearizability of RGSimLin
    ([CompLin.CompLin], Def. 4.1 of RGSimLin: inclusion of the module's
    traces in those of the copy-cat over the specification)
    ([complin_iff_rcomplin_seq]).

    The translation (Part 1).
    - [rsig E] is the relaxed signature of an RGSimLin signature [E]:
      handles are natural numbers, no two operations are semi-independent,
      and every operation has mode [Fence].
    - [rlts V] is the relaxed LTS of an RGSimLin LTS [V]: a step is a step
      of [V] on the event without its handle; an invocation raises the
      errors of [V], as in [Semantics.ts_error], and a response raises none.
    - [rmod M] is the relaxed module of an RGSimLin module [M]: each call
      [Vis m k] becomes a future for [m] followed at once by a wait for it
      ([rprog]).

    The criterion.  [RCompLinSeq] is the error-aware relaxed criterion
    [RelaxedHoareErrSpec.RCompLinErr] over the traces whose overlay events
    form a sequential client ([SeqClient]): a thread invokes only when none
    of its calls is active, with a handle it has not used before, and a
    response answers an active call.  The threads of RGSimLin are sequential
    in this sense: a thread invokes only when it is idle
    ([Semantics.invstep]), and every RGSimLin execution has a
    sequential-client annotation with the same erased overlay events
    ([annotate]).

    Completable bodies.  [completable p]: every partial run of [p] from its
    start extends, under some underlay responses, to a run that returns.  A
    completable body has an inhabited return type
    ([completable_inhabited]).  A relaxed invocation commits to a whole run
    of the body and to its return value ([tagged_invoke]); [completable]
    provides this run for a call that has not returned when an RGSimLin
    execution ends.

    The theorems (Part 9).
    - [seq_traces_project]: the erased overlay traces of [rmod M] over
      sequential clients are traces of [M] ([CompLin.ImplTraces]).
    - [seq_traces_lift]: for completable bodies, every error-free trace of
      [M] is the erasure of such a trace.
    - [complin_rcomplin_seq]: [CompLin.CompLin M σ0 ρ0] implies
      [RCompLinSeq (rmod M) VE σ0 VF ρ0], for every [M].
    - [rcomplin_seq_complin]: the converse, for completable bodies.
    - [complin_iff_rcomplin_seq]: the two directions together.
    - [rcomplin_err_complin]: [RCompLinErr] of the translation over every
      client implies [CompLin.CompLin], for completable bodies.
    - [rcomplin_complin]: [RelaxedHoareCompLin.RCompLin] of the translation
      (the criterion that RLHL soundness concludes) implies
      [CompLin.CompLin], for completable bodies and an underlay whose
      invocations raise no error.

    The proof.
    - Parts 2 and 3 relate the runs of an RGSimLin body [p] to the
      relaxed runs of [rprog p] ([ppt_analysis], [ppt_construct]).
    - Part 4 describes the traces of [CompLin.ImplTraces] by labelled
      executions ([impl_traces_inv], [rgexec_impl]).
    - Parts 5 and 6 define the simulation invariant [Rel]: each running
      RGSimLin thread owns one active relaxed call, whose queued underlay
      events are a run of the thread's remaining program.
    - Part 7 maps relaxed executions over sequential clients to RGSimLin
      executions with the same erased overlay events ([project]); an error
      of the relaxed module is an error of the RGSimLin module
      ([project_err]).
    - Part 8 maps RGSimLin executions to relaxed executions ([lift]).  The
      run committed at an invocation starts with the underlay events that
      the thread performs in the rest of the execution ([Proph]), so the
      responses chosen by the RGSimLin execution are the ones the relaxed
      call has committed to.  Errors transfer by [lift_err].
    - Part 9 applies both maps to the implementation over [VE] and to the
      copy-cat over [VF].

    Assumptions: [Print Assumptions] lists the axiom [eq_rect_eq] for the
    theorems of Part 9. *)

Require Import Stdlib.Lists.List.
Require Import Stdlib.Arith.Arith.
Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.PArith.PArith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Relations.Relation_Operators.
Require Import Stdlib.Relations.Operators_Properties.
Require Import Stdlib.Logic.Eqdep.
Require Import Stdlib.Bool.Bool.

Require Import models.EffectSignatures.
Require Import models.RelaxedSignature.
Require Import models.LinCCAL.
Require Import models.simlin.LTS.
Require Import models.simlin.Lang.
Require Import models.simlin.Semantics.
Require Import models.simlin.CompLin.
Require Import models.simlin.RelaxedLTS.
Require Import models.simlin.RelaxedLang.
Require Import models.simlin.RelaxedSemantics.
Require Import models.simlin.RelaxedModuleSemantics.
Require Import models.simlin.RelaxedGSim.
Require Import models.simlin.RelaxedHoareCompLin.
Require Import models.simlin.RelaxedHoareErrSpec.

Import ListNotations.

Module RelaxedEmbedRG.
  Import LinCCALBase.
  Import RelaxedSemantics.
  Import RelaxedModuleSemantics.

  (** ** Part 1: the translation *)

  (** The relaxed signature of an RGSimLin signature: handles are natural
      numbers and no two operations are semi-independent. *)
  Definition rsig (E : Sig.t) : RelaxedSig.t :=
    {| RelaxedSig.effect := E;
       RelaxedSig.handle := nat;
       RelaxedSig.semi_independent := fun _ _ => False;
       RelaxedSig.mode := fun _ => RelaxedSig.Fence |}.

  Lemma rsig_well_formed (E : Sig.t) : RelaxedSig.well_formed (rsig E).
  Proof.
    constructor.
    - intros x Hx. exact Hx.
    - intros e1 e2 [].
    - intros e1 e2 [].
  Qed.

  Section Erase.
    Context {E : Sig.t}.

    Definition erev (e : RelaxedLTSSpec.Event (rsig E)) : @LTSSpec.Event E :=
      match e with
      | RelaxedLTSSpec.InvEv _ op => LTSSpec.InvEv op
      | RelaxedLTSSpec.ResEv _ op r => LTSSpec.ResEv op r
      end.

    Definition erte (e : RelaxedLTSSpec.ThreadEvent (rsig E)) : @LTSSpec.ThreadEvent E :=
      LTSSpec.Build_ThreadEvent (RelaxedLTSSpec.te_tid _ e) (erev (RelaxedLTSSpec.te_ev _ e)).

    Definition erq1 (m : TaggedEvent (rsig E)) : @LTSSpec.Event E :=
      erev (RelaxedLTSSpec.te_ev _ (untag m)).
  End Erase.

  (** The LTS of an RGSimLin LTS: handles are ignored; an invocation raises
      the errors of [V], as in RGSimLin ([Semantics.ts_error]), and a
      response raises none. *)
  Definition rlts {E : Sig.t} (V : @LTSSpec.LTS E) : RelaxedLTSSpec.LTS (rsig E) :=
    {| RelaxedLTSSpec.State := LTSSpec.State V;
       RelaxedLTSSpec.Step := fun ev s s' => LTSSpec.Step V (erte ev) s s';
       RelaxedLTSSpec.Error := fun ev s =>
         match RelaxedLTSSpec.te_ev _ ev with
         | RelaxedLTSSpec.InvEv _ _ => LTSSpec.Error V (erte ev) s
         | RelaxedLTSSpec.ResEv _ _ _ => False
         end |}.

  (** Programs: a call [Vis m k] becomes a future for [m] followed at once
      by a wait for it. *)
  CoFixpoint rprog {E : Sig.t} {R : Type} (p : Lang.Prog E R) : RelaxedLang.Prog (rsig E) R :=
    match p with
    | Lang.Vis m k =>
        RelaxedLang.Future (E := rsig E) m (fun f => RelaxedLang.Wait f (fun r => rprog (k r)))
    | Lang.Ret r => RelaxedLang.Ret r
    | Lang.Tau p' => RelaxedLang.Tau (rprog p')
    end.

  Lemma rprog_unfold {E : Sig.t} {R : Type} (p : Lang.Prog E R) :
    rprog p =
      match p with
      | Lang.Vis m k =>
          RelaxedLang.Future (E := rsig E) m (fun f => RelaxedLang.Wait f (fun r => rprog (k r)))
      | Lang.Ret r => RelaxedLang.Ret r
      | Lang.Tau p' => RelaxedLang.Tau (rprog p')
      end.
  Proof. rewrite (RelaxedLang.PPid (rprog p)) at 1. destruct p; reflexivity. Qed.

  Definition rmod {E F : Sig.t} (M : ModuleImpl E F) : RelaxedModuleImpl (rsig E) (rsig F) :=
    fun op t => rprog (M op t).

  (** [pR p q]: the relaxed program [q] is the translation of [p], up to
      unfolding. *)
  CoInductive pR {E : Sig.t} {R : Type} : Lang.Prog E R -> RelaxedLang.Prog (rsig E) R -> Prop :=
  | pR_ret r : pR (Lang.Ret r) (RelaxedLang.Ret r)
  | pR_tau p q : pR p q -> pR (Lang.Tau p) (RelaxedLang.Tau q)
  | pR_vis (m : Sig.op E) (k : Sig.ar m -> Lang.Prog E R) (K : Sig.ar m -> RelaxedLang.Prog (rsig E) R) :
      (forall x, pR (k x) (K x)) ->
      pR (Lang.Vis m k) (RelaxedLang.Future (E := rsig E) m (fun f => RelaxedLang.Wait f K)).

  Lemma pR_rprog {E : Sig.t} {R : Type} : forall p : Lang.Prog E R, pR p (rprog p).
  Proof.
    cofix CH. intros p. rewrite rprog_unfold. destruct p as [m k | r | p'].
    - apply pR_vis. intros x. apply CH.
    - apply pR_ret.
    - apply pR_tau. apply CH.
  Qed.

  Lemma pR_idImpl {F : Sig.t} (f : Sig.op F) t : pR (CompLin.idImpl f t) (RelaxedHoareCompLin.idF (F := rsig F) f t).
  Proof. apply (pR_vis f (fun v => Lang.Ret v) (fun v => RelaxedLang.Ret v)). intros x. apply pR_ret. Qed.

  (** ** Part 2: thread-local runs of RGSimLin programs *)

  Section ThreadRun.
    Context {E : Sig.t} {R : Type}.

    (** [tpart pe be p b l]: from the program [p] with pending underlay
        operation [b], the thread emits the underlay events [l] and reaches
        [pe] with [be], with the steps of [Semantics.ts_step] and
        [Semantics.ts_taustep]. *)
    Inductive tpart (pe : Lang.Prog E R) (be : option (Sig.op E)) :
        Lang.Prog E R -> option (Sig.op E) -> list (@LTSSpec.Event E) -> Prop :=
    | tp_refl : tpart pe be pe be []
    | tp_tau p b l : tpart pe be p b l -> tpart pe be (Lang.Tau p) b l
    | tp_inv m k l : tpart pe be (Lang.Vis m k) (Some m) l ->
        tpart pe be (Lang.Vis m k) None (LTSSpec.InvEv m :: l)
    | tp_res m (k : Sig.ar m -> Lang.Prog E R) x l : tpart pe be (k x) None l ->
        tpart pe be (Lang.Vis m k) (Some m) (LTSSpec.ResEv m x :: l).

    (** A complete run, returning [r]. *)
    Definition trun (r : R) := tpart (Lang.Ret r) None.

    Lemma tpart_app p1 b1 p b l1 :
      tpart p1 b1 p b l1 -> forall pe be l2, tpart pe be p1 b1 l2 -> tpart pe be p b (l1 ++ l2).
    Proof.
      induction 1; intros pe' be' l2 H2; cbn; try constructor; auto.
    Qed.

    Inductive ttaus : Lang.Prog E R -> Lang.Prog E R -> Prop :=
    | tt_refl p : ttaus p p
    | tt_tau p p' : ttaus p p' -> ttaus (Lang.Tau p) p'.

    Lemma tpart_nil pe be p b : tpart pe be p b [] -> ttaus p pe /\ b = be.
    Proof.
      intros Hp. remember [] as l eqn:Hl. induction Hp; try discriminate.
      - split; [constructor | reflexivity].
      - destruct (IHHp Hl). split; [constructor |]; auto.
    Qed.

    Lemma tpart_cons pe be p b e l : tpart pe be p b (e :: l) ->
      exists p0, ttaus p p0 /\
        ((b = None /\ exists m k, p0 = Lang.Vis m k /\ e = LTSSpec.InvEv m /\ tpart pe be (Lang.Vis m k) (Some m) l) \/
         (exists m (k : Sig.ar m -> Lang.Prog E R) x, b = Some m /\ p0 = Lang.Vis m k /\ e = LTSSpec.ResEv m x /\
            tpart pe be (k x) None l)).
    Proof.
      intros Hp. remember (e :: l) as l0 eqn:Hl. revert e l Hl.
      induction Hp as [| p b l Hp IH | m k l Hp IH | m k x l Hp IH]; intros e0 l0 Hl; try discriminate.
      - destruct (IH e0 l0 Hl) as (p0 & Ht & Hc). exists p0. split; [constructor; exact Ht | exact Hc].
      - injection Hl as <- <-. exists (Lang.Vis m k). split; [constructor |].
        left. split; [reflexivity |]. exists m, k. auto.
      - injection Hl as <- <-. exists (Lang.Vis m k). split; [constructor |].
        right. exists m, k, x. auto.
    Qed.

    Lemma tpart_tau_inv pe be p b l : (forall q, pe <> Lang.Tau q) ->
      tpart pe be (Lang.Tau p) b l -> tpart pe be p b l.
    Proof.
      intros Hne Hp. inversion Hp; subst.
      - exfalso. first [eapply Hne; reflexivity | eapply Hne; symmetry; eassumption].
      - assumption.
    Qed.

    Lemma ttaus_vis m k p : ttaus (Lang.Vis m k) p -> p = Lang.Vis m k.
    Proof. intros H. inversion H. reflexivity. Qed.

    Lemma ttaus_ret r p : ttaus (Lang.Ret r) p -> p = Lang.Ret r.
    Proof. intros H. inversion H. reflexivity. Qed.

    (** Every state reached by a partial run can be completed by a run
        that returns.  The underlay responses of the completion are chosen
        freely: they are guessed, as in the relaxed module semantics. *)
    Definition completable (p : Lang.Prog E R) : Prop :=
      forall l p1 b1, tpart p1 b1 p None l -> exists l2 r, trun r p1 b1 l2.

    (** A completable body returns some value: its return type is
        inhabited. *)
    Lemma completable_inhabited (p : Lang.Prog E R) : completable p -> inhabited R.
    Proof. intros Hc. destruct (Hc [] p None (tp_refl _ _)) as (l2 & r & _). exact (inhabits r). Qed.
  End ThreadRun.

  Lemma completable_id {F : Sig.t} (f : Sig.op F) t :
    inhabited (Sig.ar f) -> completable (CompLin.idImpl f t).
  Proof.
    intros [x0] l p1 b1 Hp. cbn in Hp.
    destruct l as [| e l].
    - apply tpart_nil in Hp as [Ht <-]. apply ttaus_vis in Ht. subst p1.
      exists [LTSSpec.InvEv f; LTSSpec.ResEv f x0], x0. apply tp_inv, tp_res, tp_refl.
    - apply tpart_cons in Hp as (p0 & Ht & [[_ (m & k & -> & -> & Hp)] | (m & k & x & Hb & _)]);
        [| discriminate].
      apply ttaus_vis in Ht. injection Ht as -> Hk. apply inj_pair2 in Hk. subst k.
      destruct l as [| e l].
      + apply tpart_nil in Hp as [Ht1 <-]. apply ttaus_vis in Ht1. subst p1.
        exists [LTSSpec.ResEv f x0], x0. apply tp_res, tp_refl.
      + apply tpart_cons in Hp as (p1' & Ht1 & [[Hb _] | (m & k & x & Hb & Hp0 & -> & Hp)]); [discriminate |].
        apply ttaus_vis in Ht1. rewrite Ht1 in Hp0. injection Hb as <-.
        injection Hp0 as Hk. apply inj_pair2 in Hk. subst k. cbn in Hp.
        destruct l as [| e l].
        * apply tpart_nil in Hp as [Ht2 <-]. apply ttaus_ret in Ht2. subst p1. exists [], x. apply tp_refl.
        * apply tpart_cons in Hp as (p2 & Ht2 & [(_ & m' & k' & Hp2 & _) | (m' & k' & x' & _ & Hp2 & _)]);
            apply ttaus_ret in Ht2; congruence.
  Qed.

  (** ** Part 3: relaxed runs of translated programs *)

  Section Runs.
    Context {E : Sig.t} {R : Type} (t : tid).

    Definition inv_tev (h : nat) (m : Sig.op E) (D : nat -> Prop) : TaggedEvent (rsig E) :=
      Build_TaggedEvent (RelaxedLTSSpec.Build_ThreadEvent (E := rsig E) t (@RelaxedLTSSpec.InvEv (rsig E) h m)) D.

    Definition res_tev (h : nat) (m : Sig.op E) (x : Sig.ar m) : TaggedEvent (rsig E) :=
      Build_TaggedEvent (RelaxedLTSSpec.Build_ThreadEvent (E := rsig E) t (@RelaxedLTSSpec.ResEv (rsig E) h m x)) no_deps.

    Definition pend_only (h : nat) (m : Sig.op E) (H : FutureStore (rsig E)) : Prop :=
      In (Build_FutureEntry (E := rsig E) h (@Pending (rsig E) m)) H /\
      forall e, In e H -> e = Build_FutureEntry (E := rsig E) h (@Pending (rsig E) m) \/ cell_is_resolved (fe_cell _ e).

    Lemma wf_unique (H : FutureStore (rsig E)) e1 e2 :
      store_well_formed H -> In e1 H -> In e2 H -> fe_handle _ e1 = fe_handle _ e2 -> e1 = e2.
    Proof.
      unfold store_well_formed. induction H as [| e H IH]; intros Hwf H1 H2 Heq; [destruct H1 |].
      inversion Hwf as [| x l Hnin Hwf']; subst.
      destruct H1 as [<- | H1]; destruct H2 as [<- | H2]; auto.
      - exfalso. apply Hnin. rewrite Heq. apply in_map. exact H2.
      - exfalso. apply Hnin. rewrite <- Heq. apply in_map. exact H1.
    Qed.

    Lemma resolved_unique (H : FutureStore (rsig E)) h m (x x' : Sig.ar m) :
      store_well_formed H -> resolved_at (E := rsig E) h m x H -> resolved_at (E := rsig E) h m x' H -> x = x'.
    Proof.
      intros Hwf H1 H2. pose proof (wf_unique H _ _ Hwf H1 H2 eq_refl) as Heq.
      injection Heq as Heq. apply inj_pair2 in Heq. exact Heq.
    Qed.

    Lemma all_resolved_no_resolve (H H' : FutureStore (rsig E)) h op x :
      all_resolved H -> resolve_store (E := rsig E) h op x H H' -> False.
    Proof.
      intros Hall Hr. apply resolve_store_pending in Hr. unfold all_resolved in Hall.
      rewrite Forall_forall in Hall. exact (Hall _ Hr).
    Qed.

    Lemma pend_only_resolve (H H' : FutureStore (rsig E)) h m h' op x :
      pend_only h m H -> resolve_store (E := rsig E) h' op x H H' -> h' = h /\ op = m.
    Proof.
      intros [_ Hpo] Hr. apply resolve_store_pending in Hr.
      destruct (Hpo _ Hr) as [Heq | Hc]; [| destruct Hc].
      injection Heq as -> ->. auto.
    Qed.

    Lemma pend_only_resolved (H H' : FutureStore (rsig E)) h m x :
      pend_only h m H -> store_well_formed H -> resolve_store (E := rsig E) h m x H H' -> all_resolved H'.
    Proof.
      intros [Hin Hpo] Hwf Hr. induction Hr as [tail | h' cell H0 H0' Hneq Hr IH].
      - constructor; [exact I |]. apply Forall_forall. intros e He.
        destruct (Hpo e (or_intror He)) as [-> | Hc]; [| exact Hc].
        exfalso. inversion Hwf as [| ? ? Hnin]; subst. apply Hnin.
        change h with (fe_handle _ (Build_FutureEntry (E := rsig E) h (@Pending (rsig E) m))). apply in_map. exact He.
      - constructor.
        + destruct (Hpo _ (or_introl eq_refl)) as [Heq | Hc]; [| exact Hc].
          injection Heq as Heq. exfalso. apply Hneq. exact Heq.
        + inversion Hwf; subst. apply IH; auto.
          * destruct Hin as [Heq | Hin]; [| exact Hin].
            injection Heq as Heq. exfalso. apply Hneq. exact Heq.
          * intros e He. apply Hpo. right. exact He.
    Qed.

    Lemma pend_only_exists (H : FutureStore (rsig E)) h m x :
      pend_only h m H -> store_well_formed H -> exists H', resolve_store (E := rsig E) h m x H H'.
    Proof.
      intros [Hin Hpo]. induction H as [| e H IH]; intros Hwf; [destruct Hin |].
      destruct e as [h0 c0]. destruct (Nat.eq_dec h0 h) as [-> | Hne].
      - destruct (Hpo _ (or_introl eq_refl)) as [Heq | Hc].
        + injection Heq as Hc. subst c0. exists (Build_FutureEntry (E := rsig E) h (@Resolved (rsig E) m x) :: H).
          exact (resolve_here (E := rsig E) h m x H).
        + exfalso. destruct Hin as [Heq | Hin].
          * injection Heq as Hc'. subst c0. exact Hc.
          * pose proof (wf_unique _ _ _ Hwf (or_introl eq_refl) (or_intror Hin) eq_refl) as Heq.
            injection Heq as Hc'. subst c0. exact Hc.
      - destruct Hin as [Heq | Hin]; [injection Heq as Heq; contradiction |].
        inversion Hwf; subst.
        destruct (IH Hin (fun e He => Hpo e (or_intror He)) ltac:(assumption)) as (H' & Hr).
        exists (Build_FutureEntry (E := rsig E) h0 c0 :: H'). apply resolve_next; auto.
    Qed.

    Fixpoint chainf (P : TaggedEvent (rsig E) -> Prop) (l : list (TaggedEvent (rsig E))) : Prop :=
      match l with
      | [] => True
      | e :: l' => P e /\ chainf (must_precede e) l'
      end.

    Inductive pform : (TaggedEvent (rsig E) -> Prop) -> ProgramConfig (rsig E) R ->
        Lang.Prog E R -> option (Sig.op E) -> Prop :=
    | pf_top (P : TaggedEvent (rsig E) -> Prop) (q : RelaxedLang.Prog (rsig E) R) (p : Lang.Prog E R)
        (H : FutureStore (rsig E)) :
        pR p q -> all_resolved H -> store_well_formed H ->
        (forall h m, P (inv_tev h m (resolved_in H))) ->
        pform P (Build_ProgramConfig q H) p None
    | pf_pend (P : TaggedEvent (rsig E) -> Prop) (m : Sig.op E) (h : nat) (k : Sig.ar m -> Lang.Prog E R)
        (K : Sig.ar m -> RelaxedLang.Prog (rsig E) R) (H : FutureStore (rsig E)) :
        (forall x, pR (k x) (K x)) -> pend_only h m H -> store_well_formed H ->
        (forall x, P (res_tev h m x)) ->
        pform P (Build_ProgramConfig (RelaxedLang.Wait (RelaxedLang.MkFutureRef (E := rsig E) m h) K) H)
          (Lang.Vis m k) (Some m)
    | pf_res (P : TaggedEvent (rsig E) -> Prop) (m : Sig.op E) (h : nat) (k : Sig.ar m -> Lang.Prog E R)
        (K : Sig.ar m -> RelaxedLang.Prog (rsig E) R) (x : Sig.ar m) (H : FutureStore (rsig E)) :
        (forall x, pR (k x) (K x)) -> resolved_at (E := rsig E) h m x H -> all_resolved H -> store_well_formed H ->
        (forall h' m', P (inv_tev h' m' (resolved_in H))) ->
        pform P (Build_ProgramConfig (RelaxedLang.Wait (RelaxedLang.MkFutureRef (E := rsig E) m h) K) H) (k x) None.


    (** *** Inversion of single steps *)

    Definition wkey (q : RelaxedLang.Prog (rsig E) R) : option (Sig.op E * nat) :=
      match q with
      | RelaxedLang.Wait f _ => Some (RelaxedLang.future_op f, RelaxedLang.future_handle f)
      | _ => None
      end.

    Definition wcont (q : RelaxedLang.Prog (rsig E) R) : option {A : Type & A -> RelaxedLang.Prog (rsig E) R} :=
      match q with
      | @RelaxedLang.Wait _ _ A _ k => Some (existT _ A k)
      | _ => None
      end.

    Lemma wait_eq m h (K : Sig.ar m -> RelaxedLang.Prog (rsig E) R) op h0 (k : Sig.ar op -> RelaxedLang.Prog (rsig E) R) :
      RelaxedLang.Wait (RelaxedLang.MkFutureRef (E := rsig E) op h0) k =
      RelaxedLang.Wait (RelaxedLang.MkFutureRef (E := rsig E) m h) K ->
      exists (e : op = m), h0 = h /\ K = eq_rect op (fun o => Sig.ar o -> RelaxedLang.Prog (rsig E) R) k m e.
    Proof.
      intros Heq. pose proof (f_equal wkey Heq) as Hk. cbn in Hk. injection Hk as -> ->.
      exists eq_refl. split; [reflexivity |]. cbn.
      pose proof (f_equal wcont Heq) as Hc. cbn in Hc. injection Hc as Hc.
      apply inj_pair2 in Hc. symmetry. exact Hc.
    Qed.

    Lemma step_ret_inv a (r : R) (S : FutureStore (rsig E)) (c2 : ProgramConfig (rsig E) R) :
      program_step_tagged t a (Build_ProgramConfig (RelaxedLang.Ret r) S) c2 -> all_resolved S -> False.
    Proof.
      intros Hst Hall. remember (Build_ProgramConfig (RelaxedLang.Ret r) S) as c eqn:Hc.
      destruct Hst as [op k h0 H0 Hfresh | op deps k h0 H0 Hfresh | op h0 ret k H0 Hres
                      | op h0 ret k H0 H0' Hres | op h0 ret p H0 H0' Hres | p H0];
        try (apply (f_equal pc_prog) in Hc; discriminate Hc).
      apply (f_equal pc_futures) in Hc. cbn in Hc. subst H0.
      exact (all_resolved_no_resolve _ _ _ _ _ Hall Hres).
    Qed.

    Lemma step_tau_inv a (q : RelaxedLang.Prog (rsig E) R) (S : FutureStore (rsig E)) (c2 : ProgramConfig (rsig E) R) :
      program_step_tagged t a (Build_ProgramConfig (RelaxedLang.Tau q) S) c2 -> all_resolved S ->
      a = TSilent /\ c2 = Build_ProgramConfig q S.
    Proof.
      intros Hst Hall. remember (Build_ProgramConfig (RelaxedLang.Tau q) S) as c eqn:Hc.
      destruct Hst as [op k h0 H0 Hfresh | op deps k h0 H0 Hfresh | op h0 ret k H0 Hres
                      | op h0 ret k H0 H0' Hres | op h0 ret p H0 H0' Hres | p H0];
        try (apply (f_equal pc_prog) in Hc; discriminate Hc).
      - apply (f_equal pc_futures) in Hc. cbn in Hc. subst H0.
        exfalso. exact (all_resolved_no_resolve _ _ _ _ _ Hall Hres).
      - injection Hc as -> ->. auto.
    Qed.

    Lemma step_future_inv a m (K0 : RelaxedLang.FutureRef (rsig E) (Sig.ar m) -> RelaxedLang.Prog (rsig E) R)
        (S : FutureStore (rsig E)) (c2 : ProgramConfig (rsig E) R) :
      program_step_tagged t a (Build_ProgramConfig (RelaxedLang.Future (E := rsig E) m K0) S) c2 ->
      all_resolved S ->
      exists h, handle_fresh (E := rsig E) h S /\ a = TEmit (inv_tev h m (resolved_in S)) /\
        c2 = Build_ProgramConfig (K0 (RelaxedLang.MkFutureRef (E := rsig E) m h)) (add_pending h m S).
    Proof.
      intros Hst Hall. remember (Build_ProgramConfig (RelaxedLang.Future (E := rsig E) m K0) S) as c eqn:Hc.
      destruct Hst as [op k h0 H0 Hfresh | op deps k h0 H0 Hfresh | op h0 ret k H0 Hres
                      | op h0 ret k H0 H0' Hres | op h0 ret p H0 H0' Hres | p H0];
        try (apply (f_equal pc_prog) in Hc; discriminate Hc).
      - injection Hc as Hop Hk HS. subst op H0. apply inj_pair2 in Hk. subst k.
        exists h0. auto.
      - apply (f_equal pc_futures) in Hc. cbn in Hc. subst H0.
        exfalso. exact (all_resolved_no_resolve _ _ _ _ _ Hall Hres).
    Qed.

    Lemma step_wait_inv a m h (K : Sig.ar m -> RelaxedLang.Prog (rsig E) R) (S : FutureStore (rsig E)) (c2 : ProgramConfig (rsig E) R) :
      program_step_tagged t a
        (Build_ProgramConfig (RelaxedLang.Wait (RelaxedLang.MkFutureRef (E := rsig E) m h) K) S) c2 ->
      (exists x, resolved_at (E := rsig E) h m x S /\ a = TSilent /\ c2 = Build_ProgramConfig (K x) S) \/
      (exists x S', resolve_store (E := rsig E) h m x S S' /\ a = TEmit (res_tev h m x) /\
         c2 = Build_ProgramConfig (K x) S') \/
      (exists h' op x S', resolve_store (E := rsig E) h' op x S S' /\ a = TEmit (res_tev h' op x) /\
         c2 = Build_ProgramConfig (RelaxedLang.Wait (RelaxedLang.MkFutureRef (E := rsig E) m h) K) S').
    Proof.
      intros Hst. remember (Build_ProgramConfig (RelaxedLang.Wait (RelaxedLang.MkFutureRef (E := rsig E) m h) K) S)
        as c eqn:Hc.
      destruct Hst as [op k h0 H0 Hfresh | op deps k h0 H0 Hfresh | op h0 ret k H0 Hres
                      | op h0 ret k H0 H0' Hres | op h0 ret p H0 H0' Hres | p H0];
        try (apply (f_equal pc_prog) in Hc; discriminate Hc).
      - pose proof (f_equal pc_futures Hc) as HS. cbn in HS. subst H0.
        apply (f_equal pc_prog) in Hc. cbn in Hc.
        destruct (wait_eq _ _ _ _ _ _ Hc) as (e & -> & ->). subst op. cbn.
        left. exists ret. auto.
      - pose proof (f_equal pc_futures Hc) as HS. cbn in HS. subst H0.
        apply (f_equal pc_prog) in Hc. cbn in Hc.
        destruct (wait_eq _ _ _ _ _ _ Hc) as (e & -> & ->). subst op. cbn.
        right. left. exists ret, H0'. auto.
      - injection Hc as -> ->. right. right. exists h0, op, ret, H0'. auto.
    Qed.

    (** *** Inversion of [pR] *)

    Lemma pR_vis_inv m (k : Sig.ar m -> Lang.Prog E R) q :
      pR (Lang.Vis m k) q ->
      exists K, q = RelaxedLang.Future (E := rsig E) m (fun f => RelaxedLang.Wait f K) /\ forall x, pR (k x) (K x).
    Proof.
      intros H. remember (Lang.Vis m k) as p eqn:Hp. destruct H as [r | p' q' H' | m' k' K' H'];
        try discriminate.
      injection Hp as -> Hk. apply inj_pair2 in Hk. subst k'. exists K'. auto.
    Qed.

    Lemma pR_tau_inv (p : Lang.Prog E R) q : pR (Lang.Tau p) q -> exists q', q = RelaxedLang.Tau q' /\ pR p q'.
    Proof.
      intros H. remember (Lang.Tau p) as p0 eqn:Hp. destruct H as [r | p' q' H' | m' k' K' H']; try discriminate.
      injection Hp as ->. exists q'. auto.
    Qed.

    Lemma pR_ret_inv (r : R) (q : RelaxedLang.Prog (rsig E) R) : pR (E := E) (Lang.Ret r) q -> q = RelaxedLang.Ret r.
    Proof.
      intros H. remember (Lang.Ret r) as p0 eqn:Hp. destruct H as [r' | p' q' H' | m' k' K' H']; try discriminate.
      injection Hp as ->. reflexivity.
    Qed.

    (** *** Relaxed runs of a translated program are RGSimLin runs *)

    Lemma resolved_in_resolve (S S' : FutureStore (rsig E)) h m x :
      resolve_store (E := rsig E) h m x S S' -> resolved_in S' h.
    Proof. intros Hr. exists m, x. exact (resolve_store_resolved _ _ _ _ _ Hr). Qed.

    Lemma pend_resolved_absurd (S : FutureStore (rsig E)) h m x :
      pend_only h m S -> store_well_formed S -> resolved_at (E := rsig E) h m x S -> False.
    Proof.
      intros [Hin _] Hwf Hres. pose proof (wf_unique _ _ _ Hwf Hin Hres eq_refl) as Heq. discriminate Heq.
    Qed.

    Lemma analysis (c : ProgramConfig (rsig E) R) trace c' :
      program_execution_tagged t c trace c' ->
      forall r, program_terminal c' r ->
      forall P p b, pform P c p b ->
      tpart (Lang.Ret r) None p b (map erq1 trace) /\ chainf P trace.
    Proof.
      induction 1 as [c | c1 c2 c3 trace Hst Hex IH | c1 c2 c3 m0 trace Hst Hex IH];
        intros r Hterm P p b Hf.
      - destruct Hterm as [S r Hall].
        inversion Hf as [P' q p' S' HpR Hall' Hwf HP | | ]; subst.
        inversion HpR; subst. split; [apply tp_refl | exact I].
      - destruct Hf as [P q p S HpR Hall Hwf HP | P m h k K S Hk Hpo Hwf HP | P m h k K x S Hk Hres Hall Hwf HP].
        + destruct HpR as [r0 | p' q' HpR' | m k K Hk].
          * exfalso. exact (step_ret_inv _ _ _ _ Hst Hall).
          * destruct (step_tau_inv _ _ _ _ Hst Hall) as [_ ->].
            destruct (IH r Hterm P p' None (pf_top P q' p' S HpR' Hall Hwf HP)) as [Hp Hc].
            split; [apply tp_tau; exact Hp | exact Hc].
          * destruct (step_future_inv _ _ _ _ _ Hst Hall) as (h & _ & Ha & _). discriminate Ha.
        + destruct (step_wait_inv _ _ _ _ _ _ Hst) as [(x & Hres & _ & _) | [(x & S' & _ & Ha & _) | (h' & op & x & S' & _ & Ha & _)]].
          * exfalso. exact (pend_resolved_absurd _ _ _ _ Hpo Hwf Hres).
          * discriminate Ha.
          * discriminate Ha.
        + destruct (step_wait_inv _ _ _ _ _ _ Hst) as [(x' & Hres' & _ & ->) | [(x' & S' & Hr & _ & _) | (h' & op & x' & S' & Hr & _ & _)]].
          * pose proof (resolved_unique _ _ _ _ _ Hwf Hres Hres') as <-.
            exact (IH r Hterm P (k x) None (pf_top P (K x) (k x) S (Hk x) Hall Hwf HP)).
          * exfalso. exact (all_resolved_no_resolve _ _ _ _ _ Hall Hr).
          * exfalso. exact (all_resolved_no_resolve _ _ _ _ _ Hall Hr).
      - destruct Hf as [P q p S HpR Hall Hwf HP | P m h k K S Hk Hpo Hwf HP | P m h k K x S Hk Hres Hall Hwf HP].
        + destruct HpR as [r0 | p' q' HpR' | m k K Hk].
          * exfalso. exact (step_ret_inv _ _ _ _ Hst Hall).
          * destruct (step_tau_inv _ _ _ _ Hst Hall) as [Ha _]. discriminate Ha.
          * destruct (step_future_inv _ _ _ _ _ Hst Hall) as (h & Hfresh & Ha & ->).
            injection Ha as Ha; subst m0. cbn [map].
            assert (Hpo : pend_only h m (add_pending h m S)).
            { split; [left; reflexivity |]. intros e [<- | He]; [left; reflexivity | right].
              unfold all_resolved in Hall. rewrite Forall_forall in Hall. exact (Hall e He). }
            assert (Hwf' : store_well_formed (add_pending (E := rsig E) h m S))
              by exact (add_pending_well_formed _ _ _ Hfresh Hwf).
            destruct (IH r Hterm _ (Lang.Vis m k) (Some m)
                        (pf_pend (must_precede (inv_tev h m (resolved_in S))) m h k K _ Hk Hpo Hwf'
                           (fun x => eq_refl))) as [Hp Hc].
            split; [apply tp_inv; exact Hp | split; [apply HP | exact Hc]].
        + destruct (step_wait_inv _ _ _ _ _ _ Hst) as [(x & _ & Ha & _) | [(x & S' & Hr & Ha & ->) | (h' & op & x & S' & Hr & Ha & ->)]].
          * discriminate Ha.
          * injection Ha as Ha; subst m0.
            assert (Hall' : all_resolved S') by exact (pend_only_resolved _ _ _ _ _ Hpo Hwf Hr).
            assert (Hwf' : store_well_formed S') by exact (resolve_store_well_formed _ _ _ _ _ Hr Hwf).
            destruct (IH r Hterm _ (k x) None
                        (pf_top (must_precede (res_tev h m x)) (K x) (k x) S' (Hk x) Hall' Hwf'
                           (fun h' m' => resolved_in_resolve _ _ _ _ _ Hr))) as [Hp Hc].
            split; [apply tp_res; exact Hp | split; [apply HP | exact Hc]].
          * destruct (pend_only_resolve _ _ _ _ _ _ _ Hpo Hr) as [-> ->].
            injection Ha as Ha; subst m0.
            assert (Hall' : all_resolved S') by exact (pend_only_resolved _ _ _ _ _ Hpo Hwf Hr).
            assert (Hwf' : store_well_formed S') by exact (resolve_store_well_formed _ _ _ _ _ Hr Hwf).
            destruct (IH r Hterm _ (k x) None
                        (pf_res (must_precede (res_tev h m x)) m h k K x S' Hk
                           (resolve_store_resolved _ _ _ _ _ Hr) Hall' Hwf'
                           (fun h' m' => resolved_in_resolve _ _ _ _ _ Hr))) as [Hp Hc].
            split; [apply tp_res; exact Hp | split; [apply HP | exact Hc]].
        + destruct (step_wait_inv _ _ _ _ _ _ Hst) as [(x' & _ & Ha & _) | [(x' & S' & Hr & _ & _) | (h' & op & x' & S' & Hr & _ & _)]].
          * discriminate Ha.
          * exfalso. exact (all_resolved_no_resolve _ _ _ _ _ Hall Hr).
          * exfalso. exact (all_resolved_no_resolve _ _ _ _ _ Hall Hr).
    Qed.

    (** *** RGSimLin runs are relaxed runs of the translation *)

    Inductive cform (n : nat) : ProgramConfig (rsig E) R -> Lang.Prog E R -> option (Sig.op E) -> Prop :=
    | cf_top (q : RelaxedLang.Prog (rsig E) R) (p : Lang.Prog E R) (S : FutureStore (rsig E)) :
        pR p q -> all_resolved S -> store_well_formed S -> (forall e, In e S -> fe_handle _ e < n) ->
        cform n (Build_ProgramConfig q S) p None
    | cf_pend (m : Sig.op E) (h : nat) (k : Sig.ar m -> Lang.Prog E R)
        (K : Sig.ar m -> RelaxedLang.Prog (rsig E) R) (S : FutureStore (rsig E)) :
        (forall x, pR (k x) (K x)) -> pend_only h m S -> store_well_formed S ->
        (forall e, In e S -> fe_handle _ e < n) ->
        cform n (Build_ProgramConfig (RelaxedLang.Wait (RelaxedLang.MkFutureRef (E := rsig E) m h) K) S)
          (Lang.Vis m k) (Some m).

    Lemma construct (r : R) (p : Lang.Prog E R) b l :
      trun r p b l ->
      forall n c, cform n c p b ->
      exists trace St', program_execution_tagged t c trace (Build_ProgramConfig (RelaxedLang.Ret r) St') /\
        all_resolved St' /\ map erq1 trace = l /\
        Forall (fun key => fst key = t /\ n <= snd key) (invocation_keys (map untag trace)) /\
        NoDup (invocation_keys (map untag trace)).
    Proof.
      unfold trun. induction 1 as [| p b l Hp IH | m k l Hp IH | m k x l Hp IH]; intros n c Hc.
      - inversion Hc as [q p' St HpR Hall Hwf Hlt | ]; subst.
        apply pR_ret_inv in HpR. subst q.
        exists [], St. split; [apply tagged_execution_refl |]. split; [exact Hall |].
        split; [reflexivity |]. split; constructor.
      - inversion Hc as [q p' St HpR Hall Hwf Hlt | ]; subst.
        destruct (pR_tau_inv _ _ HpR) as (q' & -> & HpR').
        destruct (IH n _ (cf_top n q' p St HpR' Hall Hwf Hlt)) as (trace & St' & Hex & Hall' & Hmap & Hkeys & Hnd).
        exists trace, St'. split; [| auto].
        eapply tagged_execution_silent; [apply tagged_tau | exact Hex].
      - inversion Hc as [q p' St HpR Hall Hwf Hlt | ]; subst.
        destruct (pR_vis_inv _ _ _ HpR) as (K & -> & Hk).
        assert (Hfresh : handle_fresh (E := rsig E) n St).
        { intros Hin. apply in_map_iff in Hin. destruct Hin as (e & He & Hin). specialize (Hlt e Hin). lia. }
        assert (Hpo : pend_only n m (add_pending (E := rsig E) n m St)).
        { split; [left; reflexivity |]. intros e [<- | He]; [left; reflexivity | right].
          unfold all_resolved in Hall. rewrite Forall_forall in Hall. exact (Hall e He). }
        assert (Hwf' : store_well_formed (add_pending (E := rsig E) n m St))
          by exact (add_pending_well_formed _ _ _ Hfresh Hwf).
        assert (Hlt' : forall e, In e (add_pending (E := rsig E) n m St) -> fe_handle _ e < S n).
        { intros e [<- | He]; cbn; [lia |]. specialize (Hlt e He). lia. }
        destruct (IH (S n) _ (cf_pend (S n) m n k K _ Hk Hpo Hwf' Hlt'))
          as (trace & St' & Hex & Hall' & Hmap & Hkeys & Hnd).
        exists (inv_tev n m (resolved_in St) :: trace), St'. split.
        + eapply tagged_execution_emit; [apply tagged_future; exact Hfresh | exact Hex].
        + split; [exact Hall' |]. split; [cbn; f_equal; exact Hmap |].
          cbn. split.
          * constructor; [cbn; split; [reflexivity | lia] |].
            eapply Forall_impl; [| exact Hkeys]. intros key [Ht Hle]. split; [exact Ht | lia].
          * constructor; [| exact Hnd]. intros Hin. rewrite Forall_forall in Hkeys.
            destruct (Hkeys _ Hin) as [_ Hle]. cbn in Hle. lia.
      - inversion Hc as [| m' h k' K St Hk Hpo Hwf Hlt]; subst.
        repeat match goal with Hx : existT _ _ _ = existT _ _ _ |- _ => apply inj_pair2 in Hx end. subst.
        destruct (pend_only_exists _ _ _ x Hpo Hwf) as (St' & Hr).
        assert (Hall' : all_resolved St') by exact (pend_only_resolved _ _ _ _ _ Hpo Hwf Hr).
        assert (Hwf' : store_well_formed St') by exact (resolve_store_well_formed _ _ _ _ _ Hr Hwf).
        assert (Hlt' : forall e, In e St' -> fe_handle _ e < n).
        { intros e He. pose proof (resolve_store_handles _ _ _ _ _ Hr) as Hmap.
          assert (Hin : In (fe_handle _ e) (map (fe_handle _) St)) by (rewrite Hmap; apply in_map; exact He).
          apply in_map_iff in Hin. destruct Hin as (e' & He' & Hin). rewrite <- He'. apply Hlt. exact Hin. }
        destruct (IH n _ (cf_top n (K x) (k x) St' (Hk x) Hall' Hwf' Hlt'))
          as (trace & St'' & Hex & Hall'' & Hmap & Hkeys & Hnd).
        exists (res_tev h m x :: trace), St''. split.
        + eapply tagged_execution_emit; [apply tagged_wait_pending; exact Hr | exact Hex].
        + split; [exact Hall'' |]. split; [cbn; f_equal; exact Hmap |]. cbn. auto.
    Qed.

  End Runs.

  Definition chain {E : Sig.t} (l : list (TaggedEvent (rsig E))) : Prop := chainf (E := E) (fun _ => True) l.

  Lemma ppt_analysis {E : Sig.t} {R : Type} t (p : Lang.Prog E R) q trace r :
    pR p q -> program_produces_tagged t q trace r ->
    trun r p None (map erq1 trace) /\ chain trace.
  Proof.
    intros HpR (c' & Hex & Hterm).
    refine (analysis (R := R) t _ _ _ Hex r Hterm (fun _ => True) p None _).
    apply pf_top; [exact HpR | constructor | constructor | intros; exact I].
  Qed.

  Lemma ppt_construct {E : Sig.t} {R : Type} t (p : Lang.Prog E R) q l r n :
    pR p q -> trun r p None l ->
    exists trace, program_produces_tagged t q trace r /\ map erq1 trace = l /\
      Forall (fun key => fst key = t /\ n <= snd key) (invocation_keys (map untag trace)) /\
      NoDup (invocation_keys (map untag trace)).
  Proof.
    intros HpR Hrun.
    destruct (construct (R := R) t r p None l Hrun n _ (cf_top n q p [] HpR (Forall_nil _) (NoDup_nil _)
                (fun e He => match He with end)))
      as (trace & S' & Hex & Hall & Hmap & Hkeys & Hnd).
    exists trace. split; [| auto].
    exists (Build_ProgramConfig (RelaxedLang.Ret r) S'). split; [exact Hex | constructor; exact Hall].
  Qed.


  (** ** Part 4: labelled RGSimLin executions *)

  Section RG.
    Context {E F : Sig.t} (VE : @LTSSpec.LTS E) (M : ModuleImpl E F).

    Definition RCfg : Type := (LTSSpec.State VE * @Semantics.ThreadPoolState E F)%type.

    Variant rlab : Type :=
    | LInv (t : tid) (f : Sig.op F)
    | LRet (t : tid) (f : Sig.op F) (r : Sig.ar f)
    | LU (ev : @LTSSpec.ThreadEvent E)
    | LTau (t : tid).

    Inductive rgstep : rlab -> RCfg -> RCfg -> Prop :=
    | rs_inv t f σ c c' : Semantics.invstep M t f c c' -> rgstep (LInv t f) (σ, c) (σ, c')
    | rs_ret t f r σ c c' : Semantics.retstep (E := E) t f r c c' -> rgstep (LRet t f r) (σ, c) (σ, c')
    | rs_u ev σ c σ' c' : Semantics.ustep (VE := VE) ev σ c σ' c' -> rgstep (LU ev) (σ, c) (σ', c')
    | rs_tau t σ c c' : Semantics.taustep (E := E) (F := F) t c c' -> rgstep (LTau t) (σ, c) (σ, c').

    Inductive rgexec : RCfg -> list rlab -> RCfg -> Prop :=
    | rx_nil g : rgexec g [] g
    | rx_cons g1 l g2 L g3 : rgstep l g1 g2 -> rgexec g2 L g3 -> rgexec g1 (l :: L) g3.

    Lemma rgexec_app g1 L1 g2 L2 g3 : rgexec g1 L1 g2 -> rgexec g2 L2 g3 -> rgexec g1 (L1 ++ L2) g3.
    Proof. induction 1 as [g | a l b L c Hs Hx IH]; intros Hy; cbn; [exact Hy | econstructor; eauto]. Qed.

    Lemma rgexec_snoc g1 L g2 l g3 : rgexec g1 L g2 -> rgstep l g2 g3 -> rgexec g1 (L ++ [l]) g3.
    Proof. intros H1 H2. apply (rgexec_app _ _ _ _ _ H1). econstructor; [exact H2 | constructor]. Qed.

    Definition rov1 (l : rlab) : list (@LTSSpec.ThreadEvent F) :=
      match l with
      | LInv t f => [LTSSpec.Build_ThreadEvent t (LTSSpec.InvEv f)]
      | LRet t f r => [LTSSpec.Build_ThreadEvent t (LTSSpec.ResEv f r)]
      | _ => []
      end.

    Definition rov (L : list rlab) : list (@LTSSpec.ThreadEvent F) := flat_map rov1 L.

    Lemma rov_app L1 L2 : rov (L1 ++ L2) = rov L1 ++ rov L2.
    Proof. apply flat_map_app. Qed.

    Definition rgerr (g : RCfg) (f : Sig.op F) : Prop :=
      exists ev ts, TMap.find (LTSSpec.te_tid ev) (snd g) = Some ts /\ Semantics.ts_error (VE := VE) f ev (fst g) ts.

    Definition rinit (σ0 : LTSSpec.State VE) : RCfg := (σ0, TMap.empty _).

    Lemma rgexec_trace g L g' : rgexec g L g' -> forall s,
      CompLin.trace_steps M (CompLin.mkTraceConfig s (fst g) (snd g))
        (CompLin.mkTraceConfig (s ++ map CompLin.TEvent (rov L)) (fst g') (snd g')).
    Proof.
      induction 1 as [g | g1 l g2 L g3 Hst Hex IH]; intros s.
      - rewrite app_nil_r. apply rt_refl.
      - eapply rt_trans; [| specialize (IH (s ++ map CompLin.TEvent (rov1 l))); cbn [rov flat_map];
                              rewrite map_app, app_assoc; exact IH].
        apply rt_step. destruct Hst as [t f σ c c' Hs | t f r σ c c' Hs | ev σ c σ' c' Hs | t σ c c' Hs]; cbn.
        + apply CompLin.TraceStepInv. exact Hs.
        + apply CompLin.TraceStepRet. exact Hs.
        + rewrite app_nil_r. eapply CompLin.TraceStepU. exact Hs.
        + rewrite app_nil_r. eapply CompLin.TraceStepTau. exact Hs.
    Qed.

    Lemma rgexec_impl σ0 L g : rgexec (rinit σ0) L g ->
      CompLin.ImplTraces M σ0 (map CompLin.TEvent (rov L)) /\
      forall f, rgerr g f -> CompLin.ImplTraces M σ0 (map CompLin.TEvent (rov L) ++ [CompLin.TErr f]).
    Proof.
      intros Hex. pose proof (rgexec_trace _ _ _ Hex []) as Ht. cbn in Ht. split.
      - exists (fst g), (snd g). exact Ht.
      - intros f (ev & ts & Hfind & Herr). exists (fst g), (snd g).
        eapply rt_trans; [exact Ht |]. apply rt_step.
        eapply CompLin.TraceStepError; [exact Hfind | exact Herr].
    Qed.

    Lemma trace_step_ext tc tc' : CompLin.trace_step M tc tc' ->
      exists X, CompLin.tc_trace (VE := VE) tc' = CompLin.tc_trace (VE := VE) tc ++ X.
    Proof. destruct 1; cbn; eexists; [reflexivity | reflexivity | symmetry; apply app_nil_r | symmetry; apply app_nil_r | reflexivity]. Qed.

    Lemma reach_inv σ0 tc :
      clos_refl_trans_n1 _ (CompLin.trace_step M) (CompLin.mkTraceConfig [] σ0 (TMap.empty _)) tc ->
      (exists L, rgexec (rinit σ0) L (CompLin.tc_state tc, CompLin.tc_pool tc) /\
                 CompLin.tc_trace tc = map CompLin.TEvent (rov L)) \/
      (exists L g f tl, rgexec (rinit σ0) L g /\ rgerr g f /\
                 CompLin.tc_trace tc = map CompLin.TEvent (rov L) ++ CompLin.TErr f :: tl).
    Proof.
      induction 1 as [| y z Hyz Hst IH].
      - left. exists []. split; [constructor | reflexivity].
      - destruct IH as [(L & Hex & Hs) | (L & g & f & tl & Hex & Herr & Hs)].
        + destruct Hyz as [s0 σ1 c1 t f c' Hs1 | s0 σ1 c1 t f r c' Hs1 | s0 σ1 c1 ev σ' c' Hs1
                          | s0 σ1 c1 t c' Hs1 | s0 σ1 c1 f ev ts Hfind Herr]; cbn in *.
          * left. exists (L ++ [LInv t f]). split.
            -- eapply rgexec_snoc; [exact Hex | constructor; exact Hs1].
            -- rewrite rov_app, map_app, Hs. reflexivity.
          * left. exists (L ++ [LRet t f r]). split.
            -- eapply rgexec_snoc; [exact Hex | constructor; exact Hs1].
            -- rewrite rov_app, map_app, Hs. reflexivity.
          * left. exists (L ++ [LU ev]). split.
            -- eapply rgexec_snoc; [exact Hex | constructor; exact Hs1].
            -- rewrite rov_app, map_app, Hs. cbn. rewrite !app_nil_r. reflexivity.
          * left. exists (L ++ [LTau t]). split.
            -- eapply rgexec_snoc; [exact Hex | econstructor; exact Hs1].
            -- rewrite rov_app, map_app, Hs. cbn. rewrite !app_nil_r. reflexivity.
          * right. exists L, (σ1, c1), f, []. split; [exact Hex |]. split; [| rewrite Hs; reflexivity].
            exists ev, ts. auto.
        + right. destruct (trace_step_ext _ _ Hyz) as (X & HX).
          exists L, g, f, (tl ++ X). split; [exact Hex |]. split; [exact Herr |].
          rewrite HX, Hs. rewrite <- app_assoc. reflexivity.
    Qed.

    Lemma impl_traces_inv σ0 s : CompLin.ImplTraces M σ0 s ->
      (exists L g, rgexec (rinit σ0) L g /\ s = map CompLin.TEvent (rov L)) \/
      (exists L g f tl, rgexec (rinit σ0) L g /\ rgerr g f /\ s = map CompLin.TEvent (rov L) ++ CompLin.TErr f :: tl).
    Proof.
      intros (σ & c & Hst). unfold CompLin.trace_steps in Hst. apply clos_rt_rtn1 in Hst.
      destruct (reach_inv _ _ Hst) as [(L & Hex & Hs) | H]; [left | right; exact H].
      eexists L, _. split; [exact Hex | exact Hs].
    Qed.
  End RG.

  Arguments LInv {E F}. Arguments LRet {E F}. Arguments LU {E F}. Arguments LTau {E F}.

  Lemma closed_ext {F : Sig.t} {VF : @LTSSpec.LTS F} (ρ0 : LTSSpec.State VF) (s : CompLin.Trace F) f tl :
    CompLin.ImplTracesClosed CompLin.idImpl ρ0 (s ++ [CompLin.TErr f]) ->
    CompLin.ImplTracesClosed CompLin.idImpl ρ0 (s ++ CompLin.TErr f :: tl).
  Proof.
    intros [H | (p & f' & tl' & H & Heq)].
    - right. exists s, f, (CompLin.TErr f :: tl). auto.
    - right. exists p, f', (tl' ++ tl). split; [exact H |].
      replace (s ++ CompLin.TErr f :: tl) with ((s ++ [CompLin.TErr f]) ++ tl) by (rewrite <- app_assoc; reflexivity).
      rewrite Heq, app_assoc. reflexivity.
  Qed.

  (** ** Part 5: the call queues of a relaxed configuration *)

  Section Queues.
    Context {E F : Sig.t}.

    Definition keyb (k k' : RelaxedLTSSpec.CallKey (rsig F)) : bool :=
      Pos.eqb (fst k) (fst k') && Nat.eqb (snd k) (snd k').

    Lemma keyb_true (k k' : RelaxedLTSSpec.CallKey (rsig F)) : keyb k k' = true <-> k = k'.
    Proof.
      destruct k as [t h], k' as [t' h']. unfold keyb. cbn. rewrite andb_true_iff, Pos.eqb_eq, Nat.eqb_eq.
      split; [intros [-> ->]; reflexivity | intros Heq; injection Heq as -> ->; auto].
    Qed.

    Lemma keyb_false (k k' : RelaxedLTSSpec.CallKey (rsig F)) : keyb k k' = false <-> k <> k'.
    Proof. rewrite <- keyb_true. destruct (keyb k k'); split; congruence. Qed.

    Definition oq (k : RelaxedLTSSpec.CallKey (rsig F)) (q : TaggedQueue (rsig E) (rsig F)) : list (TaggedEvent (rsig E)) :=
      map ts_event (filter (fun e => keyb (ts_owner e) k) q).

    Definition erq (l : list (TaggedEvent (rsig E))) : list (@LTSSpec.Event E) := map erq1 l.

    Lemma oq_app k q1 q2 : oq k (q1 ++ q2) = oq k q1 ++ oq k q2.
    Proof. unfold oq. rewrite filter_app, map_app. reflexivity. Qed.

    Lemma oq_sched_same k trace : oq k (schedule_trace_tagged k trace) = trace.
    Proof.
      unfold oq, schedule_trace_tagged. induction trace as [| e trace IH]; [reflexivity |].
      cbn. replace (keyb k k) with true by (symmetry; apply keyb_true; reflexivity). cbn. f_equal. exact IH.
    Qed.

    Lemma oq_sched_other k k' trace : k' <> k -> oq k' (schedule_trace_tagged k trace) = [].
    Proof.
      intros Hne. unfold oq, schedule_trace_tagged. induction trace as [| e trace IH]; [reflexivity |].
      cbn. replace (keyb k k') with false by (symmetry; apply keyb_false; congruence). exact IH.
    Qed.

    Lemma oq_none k q : (forall e, In e q -> ts_owner e <> k) -> oq k q = [].
    Proof.
      intros H. unfold oq. induction q as [| e q IH]; [reflexivity |]. cbn.
      replace (keyb (ts_owner e) k) with false.
      - apply IH. intros e' He'. apply H. right. exact He'.
      - symmetry. apply keyb_false. apply H. left. reflexivity.
    Qed.

    Lemma oq_nil_done k q : oq k q = [] -> owner_done_tagged k q.
    Proof.
      unfold oq, owner_done_tagged. intros Hnil Hin. apply in_map_iff in Hin. destruct Hin as (e & He & Hin).
      assert (Hf : In e (filter (fun e => keyb (ts_owner e) k) q)) by (apply filter_In; split; [exact Hin | apply keyb_true; exact He]).
      apply (in_map ts_event) in Hf. rewrite Hnil in Hf. destruct Hf.
    Qed.

    Lemma oq_done_nil k q : owner_done_tagged k q -> oq k q = [].
    Proof.
      intros Hd. apply oq_none. intros e He Heq. apply Hd. rewrite <- Heq. apply in_map. exact He.
    Qed.

    Lemma oq_in k q x : In x (oq k q) -> exists e, In e q /\ ts_owner e = k /\ ts_event e = x.
    Proof.
      unfold oq. intros Hin. apply in_map_iff in Hin. destruct Hin as (e & <- & Hin).
      apply filter_In in Hin as [Hin Hk]. apply keyb_true in Hk. exists e. auto.
    Qed.

    Lemma oq_cons_same e q : oq (ts_owner e) (e :: q) = ts_event e :: oq (ts_owner e) q.
    Proof. unfold oq. cbn. replace (keyb (ts_owner e) (ts_owner e)) with true by (symmetry; apply keyb_true; reflexivity). reflexivity. Qed.

    Lemma oq_cons_other k e q : ts_owner e <> k -> oq k (e :: q) = oq k q.
    Proof. intros Hne. unfold oq. cbn. replace (keyb (ts_owner e) k) with false by (symmetry; apply keyb_false; exact Hne). reflexivity. Qed.

    Lemma chainf_weaken (P Q : TaggedEvent (rsig E) -> Prop) l : (forall e, P e -> Q e) -> chainf (E := E) P l -> chainf (E := E) Q l.
    Proof. destruct l as [| e l]; cbn; [auto |]. intros HPQ [HP Hc]. auto. Qed.

    Lemma chain_tail (e : TaggedEvent (rsig E)) l : chain (e :: l) -> chain l.
    Proof. intros [_ Hc]. apply (chainf_weaken _ _ l (fun _ _ => I) Hc). Qed.

    Lemma chainf_last P a e l : forall A, chainf (E := E) P (A ++ a :: e :: l) -> must_precede a e.
    Proof.
      intros A. revert P. induction A as [| x A IH]; intros P Hc; cbn in Hc.
      - destruct Hc as [_ [He _]]. exact He.
      - destruct Hc as [_ Hc]. exact (IH _ Hc).
    Qed.

    (** The scheduler emits the first queued event of a call: a later one
        is preceded by an earlier event of the same call, which it may not
        cross. *)
    Lemma select_first cand queue queue' :
      select_frontier_tagged cand queue queue' ->
      chain (oq (ts_owner cand) queue) ->
      (forall e, In e queue -> ts_owner e = ts_owner cand ->
         RelaxedLTSSpec.te_tid _ (untag (ts_event e)) = RelaxedLTSSpec.te_tid _ (untag (ts_event cand))) ->
      oq (ts_owner cand) queue = ts_event cand :: oq (ts_owner cand) queue' /\
      forall k, k <> ts_owner cand -> oq k queue' = oq k queue.
    Proof.
      intros Hsel Hch Htid.
      destruct (select_frontier_tagged_split _ _ _ Hsel) as (pre & post & -> & -> & Hcross).
      assert (Hpre : oq (ts_owner cand) pre = []).
      { destruct (oq (ts_owner cand) pre) as [| x A] eqn:HA; [reflexivity | exfalso].
        destruct (exists_last (l := x :: A) ltac:(discriminate)) as (A' & a & HA').
        rewrite HA' in HA.
        assert (Ha : In a (oq (ts_owner cand) pre)) by (rewrite HA; apply in_or_app; right; left; reflexivity).
        destruct (oq_in _ _ _ Ha) as (y & Hy & Hyo & <-).
        rewrite oq_app, HA, oq_cons_same, <- app_assoc in Hch. cbn in Hch.
        pose proof (chainf_last _ _ _ _ _ Hch) as Hmp.
        rewrite Forall_forall in Hcross. destruct (Hcross y Hy) as [Hne | [_ Hnmp]].
        - apply Hne. apply Htid; [apply in_or_app; left; exact Hy | exact Hyo].
        - exact (Hnmp Hmp). }
      split.
      - rewrite !oq_app, Hpre, oq_cons_same. reflexivity.
      - intros k Hk. rewrite !oq_app, (oq_cons_other k cand post); [reflexivity |].
        intros Heq. apply Hk. symmetry. exact Heq.
    Qed.

    (** An event that is first in its call's queue, behind events of other
        threads only, is on the frontier. *)
    Lemma select_build k queue e Q :
      oq k queue = e :: Q ->
      (forall y, In y queue -> ts_owner y <> k ->
         RelaxedLTSSpec.te_tid _ (untag (ts_event y)) <> RelaxedLTSSpec.te_tid _ (untag e)) ->
      exists queue', select_frontier_tagged (Build_TaggedScheduledEvent k e) queue queue' /\
        oq k queue' = Q /\ (forall k', k' <> k -> oq k' queue' = oq k' queue) /\
        (forall y, In y queue' -> In y queue).
    Proof.
      induction queue as [| y queue IH]; intros Hq Htid; [discriminate |].
      destruct (keyb (ts_owner y) k) eqn:Hk.
      - apply keyb_true in Hk. destruct y as [ko ey]. cbn in Hk. subst ko.
        rewrite (oq_cons_same (Build_TaggedScheduledEvent k ey)) in Hq. cbn in Hq. injection Hq as <- <-.
        exists queue. split; [apply tagged_select_here |]. split; [reflexivity |]. split.
        + intros k' Hk'. rewrite (oq_cons_other k' (Build_TaggedScheduledEvent k ey)); [reflexivity | cbn; congruence].
        + intros z Hz. right. exact Hz.
      - apply keyb_false in Hk. rewrite (oq_cons_other k y queue Hk) in Hq.
        destruct (IH Hq (fun z Hz => Htid z (or_intror Hz))) as (queue' & Hsel & HQ & Hoth & Hsub).
        exists (y :: queue'). split.
        + apply tagged_select_next; [| exact Hsel]. left. apply (Htid y (or_introl eq_refl) Hk).
        + split; [rewrite (oq_cons_other k y queue' Hk); exact HQ |]. split.
          * intros k' Hk'. unfold oq. cbn. destruct (keyb (ts_owner y) k'); cbn; [f_equal |]; apply Hoth; exact Hk'.
          * intros z [<- | Hz]; [left; reflexivity | right; apply Hsub; exact Hz].
    Qed.
  End Queues.

  Arguments oq : simpl never.
  Arguments erq : simpl never.
  Arguments chain : simpl never.

  Lemma erq_cons {E : Sig.t} (x : TaggedEvent (rsig E)) l : erq (x :: l) = erq1 x :: erq l.
  Proof. reflexivity. Qed.

  Lemma erq_nil {E : Sig.t} : erq (E := E) [] = [].
  Proof. reflexivity. Qed.

  (** ** Part 6: the simulation invariant *)

  Section PoolFacts.
    Context {F : RelaxedSig.t}.

    Lemma pool_unique (pool : CallPool F) e1 e2 :
      call_pool_well_formed pool -> In e1 pool -> In e2 pool -> call_key e1 = call_key e2 -> e1 = e2.
    Proof.
      unfold call_pool_well_formed. induction pool as [| e pool IH]; intros Hnd H1 H2 Hk; [destruct H1 |].
      cbn in Hnd. apply NoDup_cons_iff in Hnd as [Hnin Hnd].
      destruct H1 as [<- | H1], H2 as [<- | H2].
      - reflexivity.
      - exfalso. apply Hnin. rewrite Hk. apply in_map. exact H2.
      - exfalso. apply Hnin. rewrite <- Hk. apply in_map. exact H1.
      - exact (IH Hnd H1 H2 Hk).
    Qed.

    Lemma finish_in t h op (ret : Sig.ar op) (pool pool' : CallPool F) :
      finish_call t h op ret pool pool' -> In (Build_CallEntry t h (ActiveCall op ret)) pool.
    Proof. induction 1; [left; reflexivity | right; assumption]. Qed.

    Lemma finish_back' t h op (ret : Sig.ar op) (pool pool' : CallPool F) e :
      finish_call t h op ret pool pool' -> In e pool' -> In e pool \/ e = Build_CallEntry t h DeadCall.
    Proof.
      induction 1 as [tail | t' h' cell pool pool' Hneq Hf IH]; intros Hin.
      - destruct Hin as [<- | Hin]; [right; reflexivity | left; right; exact Hin].
      - destruct Hin as [<- | Hin]; [left; left; reflexivity |].
        destruct (IH Hin) as [H | H]; [left; right; exact H | right; exact H].
    Qed.

    Lemma finish_keep' t h op (ret : Sig.ar op) (pool pool' : CallPool F) e :
      finish_call t h op ret pool pool' -> In e pool -> call_key e <> (t, h) -> In e pool'.
    Proof.
      induction 1 as [tail | t' h' cell pool pool' Hneq Hf IH]; intros Hin Hk.
      - destruct Hin as [<- | Hin]; [exfalso; apply Hk; reflexivity | right; exact Hin].
      - destruct Hin as [<- | Hin]; [left; reflexivity | right; exact (IH Hin Hk)].
    Qed.

    Lemma finish_no_active' t h op (ret : Sig.ar op) (pool pool' : CallPool F) op' (ret' : Sig.ar op') :
      finish_call t h op ret pool pool' -> call_pool_well_formed pool ->
      ~ In (Build_CallEntry t h (ActiveCall op' ret')) pool'.
    Proof.
      unfold call_pool_well_formed.
      induction 1 as [tail | t' h' cell pool pool' Hneq Hf IH]; intros Hnd Hin.
      - cbn in Hnd. apply NoDup_cons_iff in Hnd as [Hnin _].
        destruct Hin as [Heq | Hin]; [discriminate |].
        apply Hnin. apply (in_map call_key) in Hin. exact Hin.
      - cbn in Hnd. apply NoDup_cons_iff in Hnd as [_ Hnd].
        destruct Hin as [Heq | Hin].
        + injection Heq as -> -> _. apply Hneq. reflexivity.
        + exact (IH Hnd Hin).
    Qed.

    Lemma finish_exists t h op (ret : Sig.ar op) (pool : CallPool F) :
      call_pool_well_formed pool -> In (Build_CallEntry t h (ActiveCall op ret)) pool ->
      exists pool', finish_call t h op ret pool pool'.
    Proof.
      unfold call_pool_well_formed. induction pool as [| e pool IH]; intros Hnd Hin; [destruct Hin |].
      cbn in Hnd. apply NoDup_cons_iff in Hnd as [Hnin Hnd].
      destruct Hin as [-> | Hin].
      - eexists. apply finish_here.
      - destruct (IH Hnd Hin) as (pool' & Hf). destruct e as [t' h' cell].
        exists (Build_CallEntry t' h' cell :: pool'). apply finish_next; [| exact Hf].
        intros Heq. injection Heq as -> ->. apply Hnin. apply (in_map call_key) in Hin. exact Hin.
    Qed.

    Lemma select_in {E : RelaxedSig.t} (cand : TaggedScheduledEvent E F) queue queue' e :
      select_frontier_tagged cand queue queue' -> In e queue' -> In e queue.
    Proof.
      induction 1 as [suffix | earlier queue queue' Hcross Hsel IH]; intros Hin.
      - right. exact Hin.
      - destruct Hin as [<- | Hin]; [left; reflexivity | right; exact (IH Hin)].
    Qed.

    Lemma select_mem {E : RelaxedSig.t} (cand : TaggedScheduledEvent E F) queue queue' :
      select_frontier_tagged cand queue queue' -> In cand queue.
    Proof. induction 1; [left; reflexivity | right; assumption]. Qed.
  End PoolFacts.

  Ltac rsimpl := cbn [fst snd tm_lts_state tm_calls tm_queue tm_used_underlay
                      Semantics.ts_op Semantics.ts_prog Semantics.ts_pend].
  Tactic Notation "rsimpl" "in" "*" := cbn [fst snd tm_lts_state tm_calls tm_queue tm_used_underlay
                      Semantics.ts_op Semantics.ts_prog Semantics.ts_pend] in *.

  Section Rel.
    Context {E F : Sig.t} (VE : @LTSSpec.LTS E).

    Abbreviation RKey := (RelaxedLTSSpec.CallKey (rsig F)).
    Abbreviation RMC := (@TaggedModuleConfig (rsig E) (rsig F) (rlts VE)).
    Abbreviation RG := (@RCfg E F VE).

    (** [Rel g d act seen]: the RGSimLin configuration [g] and the relaxed
        configuration [d] agree.  Each running thread [t] of [g] owns
        exactly one active call [(t, h)] of [d], whose queued events are a
        run of the thread's remaining program that returns the value
        committed at the invocation.  [act] holds the active calls and
        [seen] every call key of [d]. *)
    Record Rel (g : RG) (d : RMC) (act seen : RKey -> Prop) : Prop := {
      rl_state : fst g = tm_lts_state d;
      rl_run : forall t ts, TMap.find t (snd g) = Some ts ->
        exists h (ret : Sig.ar (Semantics.ts_op ts)), act (t, h) /\
          In (Build_CallEntry t h (ActiveCall (F := rsig F) (Semantics.ts_op ts) ret)) (tm_calls d) /\
          trun ret (Semantics.ts_prog ts) (Semantics.ts_pend ts) (erq (oq (t, h) (tm_queue d))) /\
          chain (oq (t, h) (tm_queue d));
      rl_act : forall t h, act (t, h) -> TMap.find t (snd g) <> None;
      rl_one : forall t h h', act (t, h) -> act (t, h') -> h = h';
      rl_actk : forall t h, act (t, h) <->
        exists op ret, In (Build_CallEntry t h (ActiveCall (F := rsig F) op ret)) (tm_calls d);
      rl_owner : forall e, In e (tm_queue d) -> act (ts_owner e);
      rl_tid : forall e, In e (tm_queue d) ->
        RelaxedLTSSpec.te_tid _ (untag (ts_event e)) = fst (ts_owner e);
      rl_wf : call_pool_well_formed (tm_calls d);
      rl_seen : forall k, In k (map call_key (tm_calls d)) -> seen k;
    }.

    Lemma rel_init σ0 :
      Rel (σ0, TMap.empty _) (initial_tagged_module (F := rsig F) (rlts VE) σ0) (fun _ => False) (fun _ => False).
    Proof.
      constructor; rsimpl.
      - reflexivity.
      - intros t ts Hf. rewrite TMap.gempty in Hf. discriminate.
      - intros t h [].
      - intros t h h' [].
      - intros t h. split; [intros [] | intros (op & ret & [])].
      - intros e [].
      - intros e [].
      - constructor.
      - intros k [].
    Qed.

    Lemma rel_active g d act seen t h : Rel g d act seen -> act (t, h) ->
      exists ts, TMap.find t (snd g) = Some ts /\ exists ret : Sig.ar (Semantics.ts_op ts),
        In (Build_CallEntry t h (ActiveCall (F := rsig F) (Semantics.ts_op ts) ret)) (tm_calls d) /\
        trun ret (Semantics.ts_prog ts) (Semantics.ts_pend ts) (erq (oq (t, h) (tm_queue d))) /\
        chain (oq (t, h) (tm_queue d)).
    Proof.
      intros HR Ha. pose proof (rl_act _ _ _ _ HR t h Ha) as Hf.
      destruct (TMap.find t (snd g)) as [ts |] eqn:Hts; [| contradiction].
      destruct (rl_run _ _ _ _ HR t ts Hts) as (h0 & ret & Ha0 & Hin & Hrun & Hch).
      rewrite (rl_one _ _ _ _ HR t h h0 Ha Ha0). exists ts. split; [reflexivity |]. exists ret. auto.
    Qed.

    Lemma rel_other_tid g d act seen t h y : Rel g d act seen -> act (t, h) -> In y (tm_queue d) ->
      ts_owner y <> (t, h) -> RelaxedLTSSpec.te_tid _ (untag (ts_event y)) <> t.
    Proof.
      intros HR Ha Hy Hne Heq. rewrite (rl_tid _ _ _ _ HR y Hy) in Heq.
      pose proof (rl_owner _ _ _ _ HR y Hy) as Hay. destruct (ts_owner y) as [t' h'] eqn:Ho. cbn in Heq. subst t'.
      apply Hne. rewrite (rl_one _ _ _ _ HR t h h' Ha Hay). reflexivity.
    Qed.

    Lemma rel_same_entry g d act seen t h op1 (r1 : Sig.ar op1) op2 (r2 : Sig.ar op2) :
      Rel g d act seen ->
      In (Build_CallEntry t h (ActiveCall (F := rsig F) op1 r1)) (tm_calls d) ->
      In (Build_CallEntry t h (ActiveCall (F := rsig F) op2 r2)) (tm_calls d) ->
      existT (fun o : Sig.op F => Sig.ar o) op1 r1 = existT _ op2 r2.
    Proof.
      intros HR H1 H2. pose proof (pool_unique _ _ _ (rl_wf _ _ _ _ HR) H1 H2 eq_refl) as Heq.
      injection Heq as Hop Hr. subst op2. apply inj_pair2 in Hr. subst r2. reflexivity.
    Qed.

    (** One thread changes its program; its call's queue loses a prefix. *)
    Lemma rel_thread σ c q pool queue used act seen t f (p2 : Lang.Prog E (Sig.ar f)) b2 h
        (ret : Sig.ar f) σ' q' queue' :
      Rel (σ, c) (Build_TaggedModuleConfig (VE := rlts VE) q pool queue used) act seen ->
      act (t, h) ->
      In (Build_CallEntry t h (ActiveCall (F := rsig F) f ret)) pool ->
      trun ret p2 b2 (erq (oq (t, h) queue')) -> chain (oq (t, h) queue') ->
      (forall k, k <> (t, h) -> oq k queue' = oq k queue) ->
      (forall y, In y queue' -> In y queue) ->
      σ' = q' ->
      Rel (σ', TMap.add t (Semantics.Build_ThreadState f p2 b2) c)
          (Build_TaggedModuleConfig (VE := rlts VE) q' pool queue' used) act seen.
    Proof.
      intros HR Ha Hin Hrun Hch Hoth Hsub Hst. constructor; rsimpl.
      - exact Hst.
      - intros t0 ts0 Hf. destruct (Pos.eq_dec t0 t) as [-> | Hne].
        + rewrite TMap.gss in Hf. injection Hf as <-. rsimpl. exists h, ret. auto.
        + rewrite TMap.gso in Hf by exact Hne.
          destruct (rl_run _ _ _ _ HR t0 ts0 Hf) as (h0 & ret0 & Ha0 & Hin0 & Hrun0 & Hch0). rsimpl in *.
          exists h0, ret0. rewrite Hoth by congruence. auto.
      - intros t0 h0 Ha0. destruct (Pos.eq_dec t0 t) as [-> | Hne].
        + rewrite TMap.gss. discriminate.
        + rewrite TMap.gso by exact Hne. exact (rl_act _ _ _ _ HR t0 h0 Ha0).
      - exact (rl_one _ _ _ _ HR).
      - exact (rl_actk _ _ _ _ HR).
      - intros e He. exact (rl_owner _ _ _ _ HR e (Hsub e He)).
      - intros e He. exact (rl_tid _ _ _ _ HR e (Hsub e He)).
      - exact (rl_wf _ _ _ _ HR).
      - exact (rl_seen _ _ _ _ HR).
    Qed.

    Lemma rel_tau σ c d act seen t f (p : Lang.Prog E (Sig.ar f)) b :
      Rel (σ, c) d act seen ->
      TMap.find t c = Some (Semantics.Build_ThreadState f (Lang.Tau p) b) ->
      Rel (σ, TMap.add t (Semantics.Build_ThreadState f p b) c) d act seen.
    Proof.
      intros HR Hf. destruct d as [q pool queue used].
      destruct (rl_run _ _ _ _ HR t _ Hf) as (h & ret & Ha & Hin & Hrun & Hch). rsimpl in *.
      eapply rel_thread; eauto.
      - apply tpart_tau_inv; [intros q0; discriminate | exact Hrun].
      - pose proof (rl_state _ _ _ _ HR) as Hs. exact Hs.
    Qed.

    Lemma rel_invoke σ c q pool queue used used' act seen t h f (p : Lang.Prog E (Sig.ar f)) (ret : Sig.ar f) trace :
      Rel (σ, c) (Build_TaggedModuleConfig (VE := rlts VE) q pool queue used) act seen ->
      (forall h', ~ act (t, h')) ->
      call_fresh (t, h) pool ->
      Forall (fun m => RelaxedLTSSpec.te_tid _ (untag m) = t) trace ->
      trun ret p None (erq trace) -> chain trace ->
      Rel (σ, TMap.add t (Semantics.Build_ThreadState f p None) c)
          (Build_TaggedModuleConfig (VE := rlts VE) q (Build_CallEntry t h (ActiveCall (F := rsig F) f ret) :: pool)
             (queue ++ schedule_trace_tagged (t, h) trace) used')
          (fun k => act k \/ k = (t, h)) (fun k => seen k \/ k = (t, h)).
    Proof.
      intros HR Hnone Hfresh Htid Hrun Hch.
      assert (Hq0 : oq (t, h) queue = []).
      { apply oq_none. intros e He Heq. apply (Hnone h). rewrite <- Heq. exact (rl_owner _ _ _ _ HR e He). }
      constructor; rsimpl.
      - exact (rl_state _ _ _ _ HR).
      - intros t0 ts0 Hf. destruct (Pos.eq_dec t0 t) as [-> | Hne].
        + rewrite TMap.gss in Hf. injection Hf as <-. rsimpl. exists h, ret.
          rewrite oq_app, Hq0, oq_sched_same. split; [right; reflexivity |]. split; [left; reflexivity |]. auto.
        + rewrite TMap.gso in Hf by exact Hne.
          destruct (rl_run _ _ _ _ HR t0 ts0 Hf) as (h0 & ret0 & Ha0 & Hin0 & Hrun0 & Hch0). rsimpl in *.
          exists h0, ret0. rewrite oq_app, (oq_sched_other (t, h) (t0, h0)), app_nil_r by congruence.
          split; [left; exact Ha0 |]. split; [right; exact Hin0 |]. auto.
      - intros t0 h0 [Ha0 | Heq].
        + destruct (Pos.eq_dec t0 t) as [-> | Hne].
          * rewrite TMap.gss. discriminate.
          * rewrite TMap.gso by exact Hne. exact (rl_act _ _ _ _ HR t0 h0 Ha0).
        + injection Heq as -> ->. rewrite TMap.gss. discriminate.
      - intros t0 h1 h2 [A1 | E1] [A2 | E2].
        + exact (rl_one _ _ _ _ HR t0 h1 h2 A1 A2).
        + injection E2 as -> ->. exfalso. exact (Hnone h1 A1).
        + injection E1 as -> ->. exfalso. exact (Hnone h2 A2).
        + injection E1 as -> ->. injection E2 as ->. reflexivity.
      - intros t0 h0. split.
        + intros [Ha0 | Heq].
          * destruct (proj1 (rl_actk _ _ _ _ HR t0 h0) Ha0) as (op & r & Hin). exists op, r. right. exact Hin.
          * injection Heq as -> ->. exists f, ret. left. reflexivity.
        + intros (op & r & [Heq | Hin]).
          * injection Heq as -> -> _. right. reflexivity.
          * left. apply (proj2 (rl_actk _ _ _ _ HR t0 h0)). exists op, r. exact Hin.
      - intros e He. apply in_app_iff in He as [He | He].
        + left. exact (rl_owner _ _ _ _ HR e He).
        + right. unfold schedule_trace_tagged in He. apply in_map_iff in He as (m & <- & _). reflexivity.
      - intros e He. apply in_app_iff in He as [He | He].
        + exact (rl_tid _ _ _ _ HR e He).
        + unfold schedule_trace_tagged in He. apply in_map_iff in He as (m & <- & Hm). cbn.
          rewrite Forall_forall in Htid. exact (Htid m Hm).
      - unfold call_pool_well_formed. cbn. constructor; [exact Hfresh | exact (rl_wf _ _ _ _ HR)].
      - intros k [<- | Hk]; [right; reflexivity | left; exact (rl_seen _ _ _ _ HR k Hk)].
    Qed.

    Lemma rel_return σ c q pool pool' queue used act seen t h f (r : Sig.ar f) :
      Rel (σ, c) (Build_TaggedModuleConfig (VE := rlts VE) q pool queue used) act seen ->
      act (t, h) ->
      finish_call (F := rsig F) t h f r pool pool' ->
      owner_done_tagged (t, h) queue ->
      Rel (σ, TMap.remove t c) (Build_TaggedModuleConfig (VE := rlts VE) q pool' queue used)
          (fun k => act k /\ k <> (t, h)) seen.
    Proof.
      intros HR Ha Hfin Hdone. constructor; rsimpl.
      - exact (rl_state _ _ _ _ HR).
      - intros t0 ts0 Hf. destruct (Pos.eq_dec t0 t) as [-> | Hne].
        + rewrite TMap.grs in Hf. discriminate.
        + rewrite TMap.gro in Hf by exact Hne.
          destruct (rl_run _ _ _ _ HR t0 ts0 Hf) as (h0 & ret0 & Ha0 & Hin0 & Hrun0 & Hch0). rsimpl in *.
          exists h0, ret0. split; [split; [exact Ha0 | congruence] |]. split; [| auto].
          eapply finish_keep'; [exact Hfin | exact Hin0 | unfold call_key; cbn; intros Heq; injection Heq as Heq _; exact (Hne Heq)].
      - intros t0 h0 [Ha0 Hne0]. destruct (Pos.eq_dec t0 t) as [-> | Hne].
        + exfalso. apply Hne0. rewrite (rl_one _ _ _ _ HR t h0 h Ha0 Ha). reflexivity.
        + rewrite TMap.gro by exact Hne. exact (rl_act _ _ _ _ HR t0 h0 Ha0).
      - intros t0 h1 h2 [A1 _] [A2 _]. exact (rl_one _ _ _ _ HR t0 h1 h2 A1 A2).
      - intros t0 h0. split.
        + intros [Ha0 Hne0]. destruct (proj1 (rl_actk _ _ _ _ HR t0 h0) Ha0) as (op & r0 & Hin).
          exists op, r0. eapply finish_keep'; [exact Hfin | exact Hin | cbn; exact Hne0].
        + intros (op & r0 & Hin). destruct (finish_back' _ _ _ _ _ _ _ Hfin Hin) as [Hin0 | Heq]; [| discriminate].
          split.
          * apply (proj2 (rl_actk _ _ _ _ HR t0 h0)). exists op, r0. exact Hin0.
          * intros Heq. injection Heq as -> ->.
            exact (finish_no_active' _ _ _ _ _ _ _ _ Hfin (rl_wf _ _ _ _ HR) Hin).
      - intros e He. split; [exact (rl_owner _ _ _ _ HR e He) |].
        intros Heq. apply Hdone. rewrite <- Heq. apply in_map. exact He.
      - exact (rl_tid _ _ _ _ HR).
      - exact (finish_call_well_formed _ _ _ _ _ _ Hfin (rl_wf _ _ _ _ HR)).
      - intros k Hk. apply (rl_seen _ _ _ _ HR). cbn. rewrite (finish_call_keys _ _ _ _ _ _ Hfin). exact Hk.
    Qed.

    Lemma rel_taus (M : ModuleImpl E F) σ c d act seen t f (p p0 : Lang.Prog E (Sig.ar f)) b :
      Rel (σ, c) d act seen ->
      TMap.find t c = Some (Semantics.Build_ThreadState f p b) ->
      ttaus p p0 ->
      exists L c', rgexec VE M (σ, c) L (σ, c') /\ rov L = [] /\
        TMap.find t c' = Some (Semantics.Build_ThreadState f p0 b) /\ Rel (σ, c') d act seen /\
        (forall t', t' <> t -> TMap.find t' c' = TMap.find t' c).
    Proof.
      intros HR Hf Ht. revert c HR Hf. induction Ht as [p | p p' Ht IH]; intros c HR Hf.
      - exists [], c. split; [constructor |]. auto.
      - destruct (IH (TMap.add t (Semantics.Build_ThreadState f p b) c)) as (L & c' & Hex & Hov & Hf' & HR' & Hoth).
        + exact (rel_tau _ _ _ _ _ _ _ _ _ HR Hf).
        + apply TMap.gss.
        + exists (LTau t :: L), c'. split; [| split; [exact Hov |]; split; [exact Hf' |]; split; [exact HR' |]].
          * econstructor; [| exact Hex]. constructor. econstructor; [exact Hf | constructor | reflexivity].
          * intros t' Hne. rewrite Hoth by exact Hne. apply TMap.gso. exact Hne.
    Qed.
  End Rel.

  Arguments rl_state {E F VE g d act seen}.
  Arguments rl_run {E F VE g d act seen}.
  Arguments rl_act {E F VE g d act seen}.
  Arguments rl_one {E F VE g d act seen}.
  Arguments rl_actk {E F VE g d act seen}.
  Arguments rl_owner {E F VE g d act seen}.
  Arguments rl_tid {E F VE g d act seen}.
  Arguments rl_wf {E F VE g d act seen}.
  Arguments rl_seen {E F VE g d act seen}.
  Arguments rel_active {E F VE g d act seen t h}.
  Arguments rel_other_tid {E F VE g d act seen t h y}.
  Arguments rel_same_entry {E F VE g d act seen t h op1 r1 op2 r2}.
  Arguments rel_thread {E F VE σ c q pool queue used act seen t f p2 b2 h ret σ' q' queue'}.
  Arguments rel_tau {E F VE σ c d act seen t f p b}.
  Arguments rel_invoke {E F VE σ c q pool queue used used' act seen t h f p ret trace}.
  Arguments rel_return {E F VE σ c q pool pool' queue used act seen t h f r}.
  Arguments rel_taus {E F VE} M {σ c d act seen t f p p0 b}.

  (** ** Part 7: sequential clients and the projection *)

  Section Wh.
    Context {F : Sig.t}.

    (** [seq_from act seen s]: in [s], a thread invokes only when none of its
        calls is active ([act]), with a handle never used before
        ([seen]), and a response answers an active call. *)
    Fixpoint seq_from (act seen : RelaxedLTSSpec.CallKey (rsig F) -> Prop)
        (s : list (RelaxedLTSSpec.ThreadEvent (rsig F))) : Prop :=
      match s with
      | [] => True
      | e :: s' =>
          match RelaxedLTSSpec.te_ev _ e with
          | RelaxedLTSSpec.InvEv h _ =>
              ~ seen (RelaxedLTSSpec.te_tid _ e, h) /\ (forall h', ~ act (RelaxedLTSSpec.te_tid _ e, h')) /\
              seq_from (fun k => act k \/ k = (RelaxedLTSSpec.te_tid _ e, h))
                 (fun k => seen k \/ k = (RelaxedLTSSpec.te_tid _ e, h)) s'
          | RelaxedLTSSpec.ResEv h _ _ =>
              act (RelaxedLTSSpec.te_tid _ e, h) /\
              seq_from (fun k => act k /\ k <> (RelaxedLTSSpec.te_tid _ e, h)) seen s'
          end
      end.

    Lemma seq_from_app act seen s1 s2 : seq_from act seen (s1 ++ s2) -> seq_from act seen s1.
    Proof.
      revert act seen. induction s1 as [| e s1 IH]; intros act seen H; [exact I |]. cbn in *.
      destruct (RelaxedLTSSpec.te_ev _ e) as [h op | h op r].
      - destruct H as (H1 & H2 & H3). split; [exact H1 |]. split; [exact H2 |]. exact (IH _ _ H3).
      - destruct H as (H1 & H2). split; [exact H1 | exact (IH _ _ H2)].
    Qed.

    (** Sequential clients: every thread waits for the response of its
        call before it invokes again, and handles are fresh. *)
    Definition SeqClient (s : list (RelaxedLTSSpec.ThreadEvent (rsig F))) : Prop :=
      seq_from (fun _ => False) (fun _ => False) s.
  End Wh.

  Section RltsFacts.
    Context {E : Sig.t} (V : @LTSSpec.LTS E).

    Lemma rlts_error_inv ev σ m :
      RelaxedLTSSpec.Error (rlts V) ev σ -> erev (RelaxedLTSSpec.te_ev _ ev) = LTSSpec.InvEv m ->
      LTSSpec.Error V (LTSSpec.Build_ThreadEvent (RelaxedLTSSpec.te_tid _ ev) (LTSSpec.InvEv m)) σ.
    Proof.
      destruct ev as [t [h op | h op r]]; cbn; intros Herr Hev; [| discriminate].
      injection Hev as <-. exact Herr.
    Qed.

    Lemma rlts_error_res ev σ m x :
      RelaxedLTSSpec.Error (rlts V) ev σ -> erev (RelaxedLTSSpec.te_ev _ ev) = LTSSpec.ResEv m x -> False.
    Proof. destruct ev as [t [h op | h op r]]; cbn; intros Herr Hev; [discriminate | exact Herr]. Qed.

    Lemma rlts_error_intro ev σ m :
      erev (RelaxedLTSSpec.te_ev _ ev) = LTSSpec.InvEv m ->
      LTSSpec.Error V (LTSSpec.Build_ThreadEvent (RelaxedLTSSpec.te_tid _ ev) (LTSSpec.InvEv m)) σ ->
      RelaxedLTSSpec.Error (rlts V) ev σ.
    Proof.
      destruct ev as [t [h op | h op r]]; cbn; intros Hev Herr; [| discriminate].
      injection Hev as <-. exact Herr.
    Qed.

    Lemma erte_untag (e : TaggedEvent (rsig E)) :
      erte (untag e) = LTSSpec.Build_ThreadEvent (RelaxedLTSSpec.te_tid _ (untag e)) (erq1 e).
    Proof. reflexivity. Qed.
  End RltsFacts.

  Section Project.
    Context {E F : Sig.t} (VE : @LTSSpec.LTS E) (M : ModuleImpl E F)
            (M' : RelaxedModuleImpl (rsig E) (rsig F)) (HpR : forall f t, pR (M f t) (M' f t)).

    (** The call [(t, h)] of the scheduled event: it is first in its queue. *)
    Lemma rel_select g q (pool : CallPool (rsig F)) (queue queue' : TaggedQueue (rsig E) (rsig F)) used act seen t h e :
      Rel VE g (Build_TaggedModuleConfig (VE := rlts VE) q pool queue used) act seen ->
      select_frontier_tagged (Build_TaggedScheduledEvent (t, h) e) queue queue' ->
      act (t, h) /\ RelaxedLTSSpec.te_tid _ (untag e) = t /\
      oq (t, h) queue = e :: oq (t, h) queue' /\ (forall k, k <> (t, h) -> oq k queue' = oq k queue).
    Proof.
      intros HR Hsel. pose proof (select_mem _ _ _ Hsel) as Hmem.
      pose proof (rl_owner HR _ Hmem) as Ha. pose proof (rl_tid HR _ Hmem) as Htid. cbn in Ha, Htid.
      destruct (rel_active HR Ha) as (ts & Hf & ret & Hin & Hrun & Hch). cbn [tm_queue] in Hch.
      destruct (select_first _ _ _ Hsel) as [Hq Hoth].
      - exact Hch.
      - intros y Hy Hyo. cbn [ts_owner ts_event] in *. rewrite (rl_tid HR y Hy), Hyo, Htid. reflexivity.
      - auto.
    Qed.

    Lemma project_step ev d d' g act seen s :
      module_step_tagged (rlts VE) M' ev d d' -> Rel VE g d act seen ->
      seq_from act seen (RelaxedGSim.overlay_events [ev] ++ s) ->
      exists L g' act' seen', rgexec VE M g L g' /\ rov L = map erte (RelaxedGSim.overlay_events [ev]) /\
        Rel VE g' d' act' seen' /\ seq_from act' seen' s.
    Proof.
      intros Hstep HR Hwh. destruct g as [σ c].
      destruct Hstep as [t h op q pool queue used trace ret Hfresh Hmeth Hfr
                        | cand q q' pool queue queue' used Hsel Hlts
                        | t h op ret q pool pool' queue used Hfin Hdone].
      - (* invocation *)
        cbn in Hwh. destruct Hwh as (Hns & Hnone & Hwh).
        destruct (ppt_analysis _ _ _ _ _ (HpR op t) Hmeth) as [Hrun Hch].
        assert (Hc : TMap.find t c = None).
        { destruct (TMap.find t c) as [ts |] eqn:Hf; [| reflexivity]. exfalso.
          destruct (rl_run HR t ts Hf) as (h0 & _ & Ha0 & _). exact (Hnone h0 Ha0). }
        exists [LInv t op], (σ, TMap.add t (Semantics.Build_ThreadState op (M op t) None) c),
          (fun k => act k \/ k = (t, h)), (fun k => seen k \/ k = (t, h)).
        split; [| split; [reflexivity | split; [| exact Hwh]]].
        + econstructor; [| constructor]. constructor. constructor; [exact Hc | reflexivity].
        + eapply rel_invoke; [exact HR | exact Hnone | exact Hfresh | | exact Hrun | exact Hch].
          eapply program_produces_tagged_trace_tid. exact Hmeth.
      - (* underlay event *)
        cbn in Hwh. destruct cand as [[t h] e].
        destruct (rel_select _ _ _ _ _ _ _ _ _ _ _ HR Hsel) as (Ha & Htid & Hq & Hoth).
        destruct (rel_active HR Ha) as (ts & Hf & ret & Hin & Hrun & Hch). cbn [snd tm_queue tm_calls] in *.
        rewrite Hq, erq_cons in Hrun. rewrite Hq in Hch. apply chain_tail in Hch.
        pose proof (rl_state HR) as Hst. cbn in Hst. subst σ.
        destruct ts as [f prog pend]. cbn [Semantics.ts_op Semantics.ts_prog Semantics.ts_pend] in *.
        apply tpart_cons in Hrun as (p0 & Ht & [(Hb & m & k & -> & Hev & Hrest) | (m & k & x & Hb & -> & Hev & Hrest)]);
          subst pend; destruct (rel_taus M HR Hf Ht) as (L & c1 & Hx & Hov & Hf1 & HR1 & _).
        + exists (L ++ [LU (LTSSpec.Build_ThreadEvent t (LTSSpec.InvEv m))]),
            (q', TMap.add t (Semantics.Build_ThreadState f (Lang.Vis m k) (Some m)) c1), act, seen.
          split; [| split; [rewrite rov_app, Hov; reflexivity | split; [| exact Hwh]]].
          * eapply rgexec_snoc; [exact Hx |]. constructor.
            econstructor; [exact Hf1 | | reflexivity]. constructor.
            cbn in Hlts. rewrite erte_untag, Htid, Hev in Hlts. exact Hlts.
          * eapply rel_thread; [exact HR1 | exact Ha | exact Hin | exact Hrest | exact Hch | exact Hoth | | reflexivity].
            intros y Hy. exact (select_in _ _ _ _ Hsel Hy).
        + exists (L ++ [LU (LTSSpec.Build_ThreadEvent t (LTSSpec.ResEv m x))]),
            (q', TMap.add t (Semantics.Build_ThreadState f (k x) None) c1), act, seen.
          split; [| split; [rewrite rov_app, Hov; reflexivity | split; [| exact Hwh]]].
          * eapply rgexec_snoc; [exact Hx |]. constructor.
            econstructor; [exact Hf1 | | reflexivity]. constructor.
            cbn in Hlts. rewrite erte_untag, Htid, Hev in Hlts. exact Hlts.
          * eapply rel_thread; [exact HR1 | exact Ha | exact Hin | exact Hrest | exact Hch | exact Hoth | | reflexivity].
            intros y Hy. exact (select_in _ _ _ _ Hsel Hy).
      - (* return *)
        cbn in Hwh. destruct Hwh as (Ha & Hwh).
        destruct (rel_active HR Ha) as (ts & Hf & ret0 & Hin0 & Hrun & Hch). cbn [snd tm_queue tm_calls] in *.
        rewrite (oq_done_nil _ _ Hdone), erq_nil in Hrun.
        pose proof (rel_same_entry HR Hin0 (finish_in _ _ _ _ _ _ Hfin)) as Heq.
        destruct ts as [f prog pend]. cbn [Semantics.ts_op Semantics.ts_prog Semantics.ts_pend] in *.
        assert (Hfo : f = op) by exact (f_equal (@projT1 _ _) Heq). subst op.
        apply inj_pair2 in Heq. subst ret.
        apply tpart_nil in Hrun as [Ht ->].
        destruct (rel_taus M HR Hf Ht) as (L & c1 & Hx & Hov & Hf1 & HR1 & _).
        exists (L ++ [LRet t f ret0]), (σ, TMap.remove t c1), (fun k => act k /\ k <> (t, h)), seen.
        split; [| split; [rewrite rov_app, Hov; reflexivity | split; [| exact Hwh]]].
        + eapply rgexec_snoc; [exact Hx |]. constructor. constructor; [exact Hf1 | reflexivity].
        + eapply rel_return; [exact HR1 | exact Ha | exact Hfin | exact Hdone].
    Qed.

    Lemma project d evs d' : module_execution_tagged (rlts VE) M' d evs d' ->
      forall g act seen s, Rel VE g d act seen -> seq_from act seen (RelaxedGSim.overlay_events evs ++ s) ->
      exists L g' act' seen', rgexec VE M g L g' /\ rov L = map erte (RelaxedGSim.overlay_events evs) /\
        Rel VE g' d' act' seen' /\ seq_from act' seen' s.
    Proof.
      induction 1 as [d | d1 d2 d3 ev evs Hst Hex IH]; intros g act seen s HR Hwh.
      - exists [], g, act, seen. split; [constructor |]. auto.
      - rewrite RelaxedGSim.overlay_events_cons, <- app_assoc in Hwh.
        destruct (project_step _ _ _ _ _ _ _ Hst HR Hwh) as (L1 & g1 & act1 & seen1 & Hx1 & Hov1 & HR1 & Hwh1).
        destruct (IH _ _ _ _ HR1 Hwh1) as (L2 & g2 & act2 & seen2 & Hx2 & Hov2 & HR2 & Hwh2).
        exists (L1 ++ L2), g2, act2, seen2. split; [eapply rgexec_app; eauto |]. split; [| auto].
        rewrite rov_app, Hov1, Hov2, (RelaxedGSim.overlay_events_cons ev evs), map_app. reflexivity.
    Qed.

    Lemma project_err g d act seen k op :
      Rel VE g d act seen -> RelaxedHoareErrSpec.module_error_tagged (rlts VE) k op d ->
      exists L g', rgexec VE M g L g' /\ rov L = [] /\ rgerr VE g' op.
    Proof.
      intros HR Herr. destruct g as [σ c].
      destruct Herr as [cand op ret q pool queue queue' used Hsel Hact Herr].
      destruct cand as [[t h] e]. cbn [fst snd ts_owner ts_event] in *.
      destruct (rel_select _ _ _ _ _ _ _ _ _ _ _ HR Hsel) as (Ha & Htid & Hq & _).
      destruct (rel_active HR Ha) as (ts & Hf & ret0 & Hin0 & Hrun & Hch). cbn [snd tm_queue tm_calls] in *.
      pose proof (rel_same_entry HR Hin0 Hact) as Heq.
      rewrite Hq, erq_cons in Hrun.
      pose proof (rl_state HR) as Hst. cbn in Hst. subst σ.
      destruct ts as [f prog pend]. cbn [Semantics.ts_op Semantics.ts_prog Semantics.ts_pend] in *.
      assert (Hfo : f = op) by exact (f_equal (@projT1 _ _) Heq). subst op.
      apply tpart_cons in Hrun as (p0 & Ht & [(Hb & m & k & -> & Hev & Hrest) | (m & k & x & Hb & -> & Hev & Hrest)]).
      - subst pend. destruct (rel_taus M HR Hf Ht) as (L & c1 & Hx & Hov & Hf1 & HR1 & _).
        exists L, (q, c1). split; [exact Hx |]. split; [exact Hov |].
        exists (LTSSpec.Build_ThreadEvent t (LTSSpec.InvEv m)), (Semantics.Build_ThreadState f (Lang.Vis m k) None).
        split; [exact Hf1 |]. constructor.
        pose proof (rlts_error_inv _ _ _ _ Herr Hev) as He. rewrite Htid in He. exact He.
      - exfalso. exact (rlts_error_res _ _ _ _ _ Herr Hev).
    Qed.
  End Project.

  (** ** Part 8: the lift *)

  Lemma trun_ret_inv {E : Sig.t} {R : Type} (ret r : R) l :
    trun (E := E) ret (Lang.Ret r) None l -> l = [] /\ ret = r.
  Proof.
    destruct l as [| e l]; intros H.
    - apply tpart_nil in H as [Ht _]. apply ttaus_ret in Ht. injection Ht as ->. auto.
    - apply tpart_cons in H as (p0 & Ht & [(_ & m & k & Hp & _) | (m & k & x & _ & Hp & _)]);
        apply ttaus_ret in Ht; subst p0; discriminate.
  Qed.

  Lemma rov_cons {E F : Sig.t} (l : @rlab E F) L : rov (l :: L) = rov1 l ++ rov L.
  Proof. reflexivity. Qed.

  Lemma overlay_events_app {E F : RelaxedSig.t} (evs1 evs2 : list (ModuleEvent E F)) :
    RelaxedGSim.overlay_events (evs1 ++ evs2) = RelaxedGSim.overlay_events evs1 ++ RelaxedGSim.overlay_events evs2.
  Proof. unfold RelaxedGSim.overlay_events. apply flat_map_app. Qed.

  Lemma module_execution_tagged_app {E F : RelaxedSig.t} (VE : RelaxedLTSSpec.LTS E) (M : RelaxedModuleImpl E F)
      d1 evs1 d2 evs2 d3 :
    module_execution_tagged VE M d1 evs1 d2 -> module_execution_tagged VE M d2 evs2 d3 ->
    module_execution_tagged VE M d1 (evs1 ++ evs2) d3.
  Proof.
    induction 1 as [d | c1 c2 c3 ev evs Hst Hex IH]; intros H2; [exact H2 |].
    cbn. eapply tagged_module_execution_cons; [exact Hst | exact (IH H2)].
  Qed.

  Section ThreadAdv.
    Context {E F : Sig.t} (VE : @LTSSpec.LTS E).

    Lemma ts_step_op (f : Sig.op F) ev σ ts1 σ' ts2 :
      Semantics.ts_step (VE := VE) f ev σ ts1 σ' ts2 -> Semantics.ts_op ts1 = f.
    Proof. destruct 1; reflexivity. Qed.

    (** An underlay step of a thread consumes the first event of its run. *)
    Lemma thread_adv (f : Sig.op F) ev σ σ' (p1 : Lang.Prog E (Sig.ar f)) b1 ts2 (ret : Sig.ar f) l :
      Semantics.ts_step (VE := VE) f ev σ (Semantics.Build_ThreadState f p1 b1) σ' ts2 ->
      trun ret p1 b1 (LTSSpec.te_ev ev :: l) ->
      LTSSpec.Step VE ev σ σ' /\
      exists p2 b2, ts2 = Semantics.Build_ThreadState f p2 b2 /\ trun ret p2 b2 l.
    Proof.
      intros Hs Hrun. remember (Semantics.Build_ThreadState f p1 b1) as ts1 eqn:Hts1.
      destruct Hs as [t op k s1 s2 Hs | t op x k s1 s2 Hs];
        injection Hts1 as Hp Hb; apply inj_pair2 in Hp; subst p1 b1; cbn in Hrun; split; try exact Hs;
        apply tpart_cons in Hrun as (p0 & Ht & [(Hb & m & k' & Hp0 & Hev & Hrest) | (m & k' & x' & Hb & Hp0 & Hev & Hrest)]);
        apply ttaus_vis in Ht; subst p0; try discriminate.
      - injection Hev as <-. injection Hp0 as Hk. apply inj_pair2 in Hk. subst k'.
        exists (Lang.Vis op k), (Some op). auto.
      - injection Hb as <-. injection Hp0 as Hk. apply inj_pair2 in Hk. subst k'.
        injection Hev as Hx. apply inj_pair2 in Hx. subst x'.
        exists (k x), None. auto.
    Qed.
  End ThreadAdv.

  Section Lift.
    Context {E F : Sig.t} (VE : @LTSSpec.LTS E) (M : ModuleImpl E F)
            (M' : RelaxedModuleImpl (rsig E) (rsig F)) (HpR : forall f t, pR (M f t) (M' f t)).

    (** The underlay events of thread [t] in [L], up to its next return. *)
    Fixpoint uevs (t : tid) (L : list (@rlab E F)) : list (@LTSSpec.Event E) :=
      match L with
      | [] => []
      | LU ev :: L' => if Pos.eqb (LTSSpec.te_tid ev) t then LTSSpec.te_ev ev :: uevs t L' else uevs t L'
      | LRet t' _ _ :: L' => if Pos.eqb t' t then [] else uevs t L'
      | _ :: L' => uevs t L'
      end.

    Lemma extract g L g' : rgexec VE M g L g' -> forall t ts, TMap.find t (snd g) = Some ts ->
      exists p1 b1, tpart (R := Sig.ar (Semantics.ts_op ts)) p1 b1 (Semantics.ts_prog ts) (Semantics.ts_pend ts) (uevs t L).
    Proof.
      induction 1 as [g | g1 l g2 L g3 Hst Hex IH]; intros t ts Hf.
      - exists (Semantics.ts_prog ts), (Semantics.ts_pend ts). constructor.
      - destruct Hst as [t' f σ c c' Hs | t' f r σ c c' Hs | ev σ c σ' c' Hs | t' σ c c' Hs]; cbn [snd] in Hf.
        + destruct Hs as [Hfind Hupd]. subst c'. cbn [uevs]. apply (IH t ts). cbn [snd].
          rewrite TMap.gso by congruence. exact Hf.
        + destruct Hs as [Hfind Hupd]. subst c'. cbn [uevs].
          destruct (Pos.eqb_spec t' t) as [-> | Hne].
          * exists (Semantics.ts_prog ts), (Semantics.ts_pend ts). constructor.
          * apply (IH t ts). cbn [snd]. rewrite TMap.gro by congruence. exact Hf.
        + destruct Hs as [f ts1 ts2 Hfind Hstep Hupd]. subst c'. cbn [uevs].
          destruct (Pos.eqb_spec (LTSSpec.te_tid ev) t) as [Heq | Hne].
          * subst t. rewrite Hf in Hfind. injection Hfind as <-.
            destruct (IH (LTSSpec.te_tid ev) ts2) as (p1 & b1 & Hp); [cbn [snd]; apply TMap.gss |].
            destruct Hstep as [t0 op k s1 s2 Hs | t0 op x k s1 s2 Hs]; cbn in *.
            -- exists p1, b1. apply tp_inv. exact Hp.
            -- exists p1, b1. apply tp_res. exact Hp.
          * apply (IH t ts). cbn [snd]. rewrite TMap.gso by congruence. exact Hf.
        + destruct Hs as [ts1 ts2 Hfind Hstep Hupd]. subst c'. cbn [uevs].
          destruct (Pos.eq_dec t' t) as [-> | Hne].
          * rewrite Hf in Hfind. injection Hfind as <-. destruct Hstep as [f p b].
            destruct (IH t (Semantics.Build_ThreadState f p b)) as (p1 & b1 & Hp); [cbn [snd]; apply TMap.gss |].
            exists p1, b1. cbn in *. apply tp_tau. exact Hp.
          * apply (IH t ts). cbn [snd]. rewrite TMap.gso by congruence. exact Hf.
    Qed.

    (** The prophecy: the queue of each active call starts with the
        underlay events its thread performs in the rest of the execution. *)
    Definition Proph (act : RelaxedLTSSpec.CallKey (rsig F) -> Prop)
        (d : @TaggedModuleConfig (rsig E) (rsig F) (rlts VE)) (L : list (@rlab E F)) : Prop :=
      forall t h, act (t, h) -> exists X, erq (oq (t, h) (tm_queue d)) = uevs t L ++ X.

    Definition maxh (used : list (RelaxedLTSSpec.CallKey (rsig E))) : nat :=
      fold_right (fun k m => Nat.max (snd k) m) 0 used.

    Lemma maxh_ge used k : In k used -> snd k <= maxh used.
    Proof.
      induction used as [| k' used IH]; cbn; intros Hin; [destruct Hin |].
      destruct Hin as [<- | Hin]; [apply Nat.le_max_l |].
      eapply Nat.le_trans; [exact (IH Hin) | apply Nat.le_max_r].
    Qed.

    Lemma lift_step l g1 g2 L g3 d act seen s1 s2 :
      rgstep VE M l g1 g2 -> rgexec VE M g2 L g3 ->
      (forall t f, l = LInv t f -> completable (M f t)) ->
      Rel VE g1 d act seen -> Proph act d (l :: L) -> seq_from act seen (s1 ++ s2) -> map erte s1 = rov1 l ->
      exists evs d' act' seen', module_execution_tagged (rlts VE) M' d evs d' /\
        RelaxedGSim.overlay_events evs = s1 /\ Rel VE g2 d' act' seen' /\ Proph act' d' L /\ seq_from act' seen' s2.
    Proof.
      intros Hst Hex Hc HR HP Hwh Hov. destruct d as [q pool queue used].
      destruct Hst as [t f σ c c' Hs | t f r σ c c' Hs | ev σ c σ' c' Hs | t σ c c' Hs].
      - (* invocation *)
        destruct Hs as [Hfind Hupd]. subst c'. cbn [rov1] in Hov.
        destruct s1 as [| e [| e' s1]]; try discriminate.
        destruct e as [t0 [h op | h op x]]; cbn in Hov; [| discriminate]. injection Hov as -> ->.
        cbn in Hwh. destruct Hwh as (Hns & Hnone & Hwh).
        assert (HfM : TMap.find t (snd (σ, TMap.add t (Semantics.Build_ThreadState f (M f t) None) c)) =
                      Some (Semantics.Build_ThreadState f (M f t) None)) by apply TMap.gss.
        destruct (extract _ _ _ Hex t _ HfM) as (p1 & b1 & Hp1). cbn [Semantics.ts_op Semantics.ts_prog Semantics.ts_pend] in Hp1.
        destruct (Hc t f eq_refl _ _ _ Hp1) as (l2 & r & Hr).
        pose proof (tpart_app _ _ _ _ _ Hp1 _ _ _ Hr) as Hrun.
        destruct (ppt_construct t (M f t) (M' f t) _ r (S (maxh used)) (HpR f t) Hrun) as (trace & Hmeth & Hmap & Hkeys & Hnd).
        destruct (ppt_analysis _ _ _ _ _ (HpR f t) Hmeth) as [Hrun' Hch].
        assert (Hfresh : call_fresh (t, h) pool) by (intros Hin; apply Hns; exact (rl_seen HR _ Hin)).
        assert (Hq0 : oq (t, h) queue = []).
        { apply oq_none. intros y Hy Heq. pose proof (rl_owner HR y Hy) as Hy'. rewrite Heq in Hy'. exact (Hnone h Hy'). }
        exists [OverlayEvent (RelaxedLTSSpec.Build_ThreadEvent t (RelaxedLTSSpec.InvEv (E := rsig F) h f))],
          (Build_TaggedModuleConfig (VE := rlts VE) q (Build_CallEntry t h (ActiveCall (F := rsig F) f r) :: pool)
             (queue ++ schedule_trace_tagged (t, h) trace) (used ++ invocation_keys (map untag trace))),
          (fun k => act k \/ k = (t, h)), (fun k => seen k \/ k = (t, h)).
        split; [| split; [reflexivity | split; [| split; [| exact Hwh]]]].
        + econstructor; [| constructor]. apply tagged_invoke; [exact Hfresh | exact Hmeth |].
          split; [exact Hnd |]. intros key Hk Hu. rewrite Forall_forall in Hkeys.
          destruct (Hkeys key Hk) as [_ Hge]. pose proof (maxh_ge _ _ Hu). lia.
        + eapply rel_invoke; [exact HR | exact Hnone | exact Hfresh | | exact Hrun' | exact Hch].
          eapply program_produces_tagged_trace_tid. exact Hmeth.
        + intros t0 h0 [Ha0 | Heq].
          * assert (Hne : t0 <> t) by (intros ->; exact (Hnone h0 Ha0)).
            destruct (HP t0 h0 Ha0) as (X & HX). exists X. cbn [tm_queue uevs] in HX |- *.
            rewrite oq_app, (oq_sched_other (t, h) (t0, h0)), app_nil_r by congruence. exact HX.
          * injection Heq as -> ->. exists l2. cbn [tm_queue].
            rewrite oq_app, Hq0, oq_sched_same. exact Hmap.
      - (* return *)
        destruct Hs as [Hfind Hupd]. subst c'. cbn [rov1] in Hov.
        destruct s1 as [| e [| e' s1]]; try discriminate.
        destruct e as [t0 [h op | h op x]]; cbn in Hov; [discriminate |].
        injection Hov as Ht0 Hop Hx. subst t0 op. apply inj_pair2 in Hx. subst x.
        cbn in Hwh. destruct Hwh as (Ha & Hwh).
        destruct (rel_active HR Ha) as (ts & Hf & ret0 & Hin0 & Hrun & Hch). cbn [snd tm_queue tm_calls] in *.
        rewrite Hfind in Hf. injection Hf as <-.
        cbn [Semantics.ts_op Semantics.ts_prog Semantics.ts_pend] in *.
        destruct (trun_ret_inv _ _ _ Hrun) as [Hnil ->].
        assert (Hdone : owner_done_tagged (t, h) queue).
        { apply oq_nil_done. unfold erq in Hnil. apply map_eq_nil in Hnil. exact Hnil. }
        destruct (finish_exists _ _ _ _ _ (rl_wf HR) Hin0) as (pool' & Hfin).
        exists [OverlayEvent (RelaxedLTSSpec.Build_ThreadEvent t (RelaxedLTSSpec.ResEv (E := rsig F) h f r))],
          (Build_TaggedModuleConfig (VE := rlts VE) q pool' queue used), (fun k => act k /\ k <> (t, h)), seen.
        split; [| split; [reflexivity | split; [| split; [| exact Hwh]]]].
        + econstructor; [| constructor]. apply tagged_return; [exact Hfin | exact Hdone].
        + exact (rel_return HR Ha Hfin Hdone).
        + intros t0 h0 [Ha0 Hne0].
          assert (Hne : t <> t0) by (intros <-; apply Hne0; rewrite (rl_one HR t h0 h Ha0 Ha); reflexivity).
          destruct (HP t0 h0 Ha0) as (X & HX). exists X. cbn [tm_queue uevs] in HX |- *.
          rewrite (proj2 (Pos.eqb_neq _ _) Hne) in HX. exact HX.
      - (* underlay event *)
        destruct Hs as [f ts1 ts2 Hfind Hstep Hupd]. subst c'.
        destruct s1; [| discriminate]. clear Hov. cbn [app] in Hwh.
        pose proof (ts_step_op _ _ _ _ _ _ _ Hstep) as Ho1.
        destruct (rl_run HR _ _ Hfind) as (h & ret & Ha & Hin & Hrun & Hch). cbn [tm_queue tm_calls] in *.
        destruct ts1 as [f1 p1 b1]. cbn [Semantics.ts_op Semantics.ts_prog Semantics.ts_pend] in *. subst f1.
        destruct (HP _ _ Ha) as (X & HX). cbn [tm_queue uevs] in HX. rewrite Pos.eqb_refl in HX. cbn [app] in HX.
        unfold erq in HX. apply map_eq_cons in HX as (e & Q & Hoq & He & HQ).
        assert (Htid : RelaxedLTSSpec.te_tid _ (untag e) = LTSSpec.te_tid ev).
        { destruct (oq_in (LTSSpec.te_tid ev, h) queue e) as (y & Hy & Hyo & Hye); [rewrite Hoq; left; reflexivity |].
          rewrite <- Hye, (rl_tid HR y Hy), Hyo. reflexivity. }
        destruct (select_build (LTSSpec.te_tid ev, h) queue e Q Hoq) as (queue' & Hsel & HQ' & Hoth & Hsub).
        { intros y Hy Hyo. rewrite Htid. exact (rel_other_tid HR Ha Hy Hyo). }
        rewrite Hoq, erq_cons, He in Hrun. rewrite Hoq in Hch. apply chain_tail in Hch.
        destruct (thread_adv _ _ _ _ _ _ _ _ _ _ Hstep Hrun) as (HVE & p2 & b2 & -> & Hrun2).
        pose proof (rl_state HR) as Hst. cbn in Hst. subst σ.
        exists [UnderlayEvent (untag e)], (Build_TaggedModuleConfig (VE := rlts VE) σ' pool queue' used), act, seen.
        split; [| split; [reflexivity | split; [| split; [| exact Hwh]]]].
        + econstructor; [| constructor].
          refine (tagged_underlay (rlts VE) M' (Build_TaggedScheduledEvent (LTSSpec.te_tid ev, h) e)
                    q σ' pool queue queue' used Hsel _).
          change (LTSSpec.Step VE (erte (untag e)) q σ'). rewrite erte_untag, Htid, He.
          destruct ev as [tt ee]. exact HVE.
        + eapply rel_thread; [exact HR | exact Ha | exact Hin | rewrite HQ'; exact Hrun2 | rewrite HQ'; exact Hch
                             | exact Hoth | | reflexivity].
          intros y Hy. exact (Hsub y Hy).
        + intros t0 h0 Ha0. destruct (HP t0 h0 Ha0) as (X0 & HX0). cbn [tm_queue uevs] in HX0 |- *.
          destruct (Pos.eqb_spec (LTSSpec.te_tid ev) t0) as [<- | Hne].
          * rewrite (rl_one HR _ _ _ Ha0 Ha). exists X. rewrite HQ'. exact HQ.
          * exists X0. rewrite Hoth by congruence. exact HX0.
      - (* silent step *)
        destruct Hs as [ts1 ts2 Hfind Hstep Hupd]. subst c'. destruct Hstep as [f p b].
        destruct s1; [| discriminate].
        exists [], (Build_TaggedModuleConfig (VE := rlts VE) q pool queue used), act, seen.
        split; [constructor |]. split; [reflexivity |]. split; [exact (rel_tau HR Hfind) |]. split; [| exact Hwh].
        intros t0 h0 Ha0. destruct (HP t0 h0 Ha0) as (X & HX). exists X. cbn [uevs] in HX. exact HX.
    Qed.

    Lemma lift g L g' : rgexec VE M g L g' ->
      (forall t f, In (LInv t f) L -> completable (M f t)) ->
      forall d act seen s s', Rel VE g d act seen -> Proph act d L -> seq_from act seen (s ++ s') -> map erte s = rov L ->
      exists evs d' act' seen', module_execution_tagged (rlts VE) M' d evs d' /\
        RelaxedGSim.overlay_events evs = s /\ Rel VE g' d' act' seen' /\ seq_from act' seen' s'.
    Proof.
      induction 1 as [g | g1 l g2 L g3 Hst Hex IH]; intros Hcompl d act seen s s' HR HP Hwh Hov.
      - destruct s; [| discriminate]. exists [], d, act, seen. split; [constructor |]. auto.
      - rewrite rov_cons in Hov. apply map_eq_app in Hov as (s1 & s2 & -> & Hov1 & Hov2).
        rewrite <- app_assoc in Hwh.
        destruct (lift_step _ _ _ _ _ _ _ _ _ _ Hst Hex (fun t f Heq => Hcompl t f (or_introl Heq))
                    HR HP Hwh Hov1) as (evs1 & d1 & act1 & seen1 & Hx1 & Ho1 & HR1 & HP1 & Hwh1).
        destruct (IH (fun t f H => Hcompl t f (or_intror H)) d1 act1 seen1 s2 s' HR1 HP1 Hwh1 Hov2)
          as (evs2 & d2 & act2 & seen2 & Hx2 & Ho2 & HR2 & Hwh2).
        exists (evs1 ++ evs2), d2, act2, seen2. split; [exact (module_execution_tagged_app _ _ _ _ _ _ _ Hx1 Hx2) |].
        split; [rewrite overlay_events_app, Ho1, Ho2; reflexivity | auto].
    Qed.

    Lemma lift_err g d act seen (f : Sig.op F) : Rel VE g d act seen -> rgerr VE g f ->
      exists k : RelaxedLTSSpec.CallKey (rsig F), RelaxedHoareErrSpec.module_error_tagged (rlts VE) k f d.
    Proof.
      intros HR (ev & ts & Hfind & Herr). destruct g as [σ c], d as [q pool queue used]. cbn [fst snd] in *.
      destruct Herr as [t op s0 k Herror].
      destruct (rl_run HR _ _ Hfind) as (h & ret & Ha & Hin & Hrun & Hch).
      cbn [tm_queue tm_calls Semantics.ts_op Semantics.ts_prog Semantics.ts_pend LTSSpec.te_tid] in *.
      destruct (oq (t, h) queue) as [| e Q] eqn:Hoq.
      - rewrite erq_nil in Hrun. apply tpart_nil in Hrun as [Ht _]. apply ttaus_vis in Ht. discriminate.
      - rewrite erq_cons in Hrun.
        apply tpart_cons in Hrun as (p0 & Ht & [(_ & m & k' & Hp0 & Hev & _) | (m & k' & x & Hb & _)]); [| discriminate].
        apply ttaus_vis in Ht. subst p0. injection Hp0 as Hm _. subst m.
        assert (Htid : RelaxedLTSSpec.te_tid _ (untag e) = t).
        { destruct (oq_in (t, h) queue e) as (y & Hy & Hyo & Hye); [rewrite Hoq; left; reflexivity |].
          rewrite <- Hye, (rl_tid HR y Hy), Hyo. reflexivity. }
        destruct (select_build (t, h) queue e Q Hoq) as (queue' & Hsel & _ & _ & _).
        { intros y Hy Hyo. rewrite Htid. exact (rel_other_tid HR Ha Hy Hyo). }
        pose proof (rl_state HR) as Hst. cbn in Hst. subst s0.
        exists (t, h). change (t, h) with (ts_owner (Build_TaggedScheduledEvent (E := rsig E) (t, h) e)).
        eapply RelaxedHoareErrSpec.tagged_error; [exact Hsel | exact Hin |].
        apply (rlts_error_intro VE (untag e) q op); [exact Hev | rewrite Htid; exact Herror].
    Qed.
  End Lift.

  (** ** Part 9: agreement on sequential clients *)

  Section ListFacts.
    Context {A B : Type} (inj : A -> B) (bad : B -> Prop).
    Hypothesis Hinj : forall x y, inj x = inj y -> x = y.
    Hypothesis Hbad : forall x, ~ bad (inj x).

    Lemma gnotin (l : list A) z : bad z -> ~ In z (map inj l).
    Proof. intros Hz Hin. apply in_map_iff in Hin as (x & <- & _). exact (Hbad x Hz). Qed.

    Lemma gmap_inj (l1 l2 : list A) : map inj l1 = map inj l2 -> l1 = l2.
    Proof.
      revert l2. induction l1 as [| x l1 IH]; intros [| y l2] H; cbn in H; try discriminate; [reflexivity |].
      injection H as Hxy Hl. f_equal; [exact (Hinj _ _ Hxy) | exact (IH _ Hl)].
    Qed.

    (** [o] is a prefix of [s] when the two lists agree up to a marker. *)
    Lemma gprefix (o s : list A) rest Z :
      map inj o ++ rest = map inj s ++ Z -> (Z = [] \/ exists z Z', Z = z :: Z' /\ bad z) ->
      exists s2, s = o ++ s2.
    Proof.
      revert s. induction o as [| x o IH]; intros s H HZ; [exists s; reflexivity |].
      destruct s as [| y s]; cbn in H.
      - destruct HZ as [-> | (z & Z' & -> & Hz)]; [discriminate |].
        injection H as Hxz _. subst z. exfalso. exact (Hbad x Hz).
      - injection H as Hxy H. destruct (IH s H HZ) as (s2 & ->). exists s2. rewrite (Hinj _ _ Hxy). reflexivity.
    Qed.

    Lemma gprefix_last (Y : list A) R (p : list B) z :
      map inj Y ++ R = p ++ [z] -> bad z -> exists X, p = map inj Y ++ X.
    Proof.
      revert p. induction Y as [| y Y IH]; intros p H Hz; [exists p; reflexivity |].
      destruct p as [| x p]; cbn in H.
      - injection H as Hyz _. subst z. exfalso. exact (Hbad y Hz).
      - injection H as Hxy H. destruct (IH p H Hz) as (X & ->). exists X. subst x. reflexivity.
    Qed.
  End ListFacts.

  Lemma TEvent_inj {F : Sig.t} (x y : @LTSSpec.ThreadEvent F) : CompLin.TEvent x = CompLin.TEvent y -> x = y.
  Proof. intros H. injection H as H. exact H. Qed.

  Lemma TEv_inj {F : RelaxedSig.t} (x y : RelaxedLTSSpec.ThreadEvent F) :
    RelaxedHoareErrSpec.TEv x = RelaxedHoareErrSpec.TEv y -> x = y.
  Proof. intros H. injection H as H. exact H. Qed.

  Definition rgbad {F : Sig.t} (z : @CompLin.TraceItem F) : Prop := exists f, z = CompLin.TErr f.
  Definition rbad {F : RelaxedSig.t} (z : RelaxedHoareErrSpec.TItem F) : Prop :=
    exists k op, z = RelaxedHoareErrSpec.TErr k op.

  Lemma rgbad_ev {F : Sig.t} (x : @LTSSpec.ThreadEvent F) : ~ rgbad (CompLin.TEvent x).
  Proof. intros (f & H). discriminate. Qed.

  Lemma rbad_ev {F : RelaxedSig.t} (x : RelaxedLTSSpec.ThreadEvent F) : ~ rbad (RelaxedHoareErrSpec.TEv x).
  Proof. intros (k & op & H). discriminate. Qed.

  (** The overlay events of the relaxed items of a trace. *)
  Definition tevs {F : RelaxedSig.t} (s : list (RelaxedHoareErrSpec.TItem F)) : list (RelaxedLTSSpec.ThreadEvent F) :=
    flat_map (fun i => match i with RelaxedHoareErrSpec.TEv e => [e] | RelaxedHoareErrSpec.TErr _ _ => [] end) s.

  Lemma tevs_map {F : RelaxedSig.t} (s : list (RelaxedLTSSpec.ThreadEvent F)) Z :
    (forall z, In z Z -> rbad z) -> tevs (map RelaxedHoareErrSpec.TEv s ++ Z) = s.
  Proof.
    intros HZ. unfold tevs. rewrite flat_map_app.
    replace (flat_map _ Z) with (@nil (RelaxedLTSSpec.ThreadEvent F)).
    - rewrite app_nil_r. induction s as [| e s IH]; cbn; [reflexivity | f_equal; exact IH].
    - induction Z as [| z Z IH]; [reflexivity |]. cbn.
      destruct (HZ z (or_introl eq_refl)) as (k & op & ->). cbn. apply IH. intros z' Hz'. apply HZ. right. exact Hz'.
  Qed.

  (** The relaxed criterion over sequential clients: the error-aware
      [RelaxedHoareErrSpec.RCompLinErr], for the traces whose overlay
      events form a sequential client. *)
  Definition RCompLinSeq {E F : Sig.t} (M' : RelaxedModuleImpl (rsig E) (rsig F))
      (VE : @LTSSpec.LTS E) (σ0 : LTSSpec.State VE) (VF : @LTSSpec.LTS F) (ρ0 : LTSSpec.State VF) : Prop :=
    forall s, RelaxedHoareErrSpec.MTracesE (rlts VE) M' σ0 s -> SeqClient (tevs s) ->
      RelaxedHoareErrSpec.RTracesClosed (rlts VF) ρ0 s.

  Section Final.

    Lemma annotate {E F : Sig.t} (VE : @LTSSpec.LTS E) (M : ModuleImpl E F) g L g' :
      rgexec VE M g L g' ->
      forall (act seen : RelaxedLTSSpec.CallKey (rsig F) -> Prop) (cur : tid -> nat) n,
        (forall t h, act (t, h) <-> (TMap.find t (snd g) <> None /\ h = cur t)) ->
        (forall k, seen k -> snd k < n) ->
        exists s, seq_from act seen s /\ map erte s = rov L.
    Proof.
      induction 1 as [g | g1 l g2 L g3 Hst Hex IH]; intros act seen cur n Hact Hseen.
      - exists []. split; [exact I | reflexivity].
      - destruct Hst as [t f σ c c' Hs | t f r σ c c' Hs | ev σ c σ' c' Hs | t σ c c' Hs]; cbn [snd] in Hact.
        + destruct Hs as [Hfind Hupd]. subst c'.
          destruct (IH (fun k => act k \/ k = (t, n)) (fun k => seen k \/ k = (t, n))
                      (fun t' => if Pos.eqb t' t then n else cur t') (S n)) as (s & Hwh & Hov).
          * intros t0 h0. cbn [snd]. destruct (Pos.eqb_spec t0 t) as [-> | Hne].
            -- rewrite TMap.gss. split.
               ++ intros [Ha | Heq]; (split; [discriminate |]).
                  ** apply Hact in Ha as [Hf _]. contradiction.
                  ** injection Heq as ->. reflexivity.
               ++ intros [_ ->]. right. reflexivity.
            -- rewrite TMap.gso by exact Hne. rewrite <- Hact. split.
               ++ intros [H | Heq]; [exact H | injection Heq as Heq _; contradiction].
               ++ intros H. left. exact H.
          * intros k [Hk | ->]; [specialize (Hseen k Hk); lia | cbn; lia].
          * exists (RelaxedLTSSpec.Build_ThreadEvent t (RelaxedLTSSpec.InvEv (E := rsig F) n f) :: s). split.
            -- cbn. split; [intros Hk; specialize (Hseen _ Hk); cbn in Hseen; lia |]. split; [| exact Hwh].
               intros h' Ha. apply Hact in Ha as [Hf _]. contradiction.
            -- cbn. f_equal. exact Hov.
        + destruct Hs as [Hfind Hupd]. subst c'.
          destruct (IH (fun k => act k /\ k <> (t, cur t)) seen cur n) as (s & Hwh & Hov).
          * intros t0 h0. cbn [snd]. destruct (Pos.eq_dec t0 t) as [-> | Hne].
            -- rewrite TMap.grs. split; [| intros [Hc _]; contradiction].
               intros [Ha Hne]. apply Hact in Ha as [_ ->]. contradiction.
            -- rewrite TMap.gro by exact Hne. rewrite <- Hact. split; [intros [H _]; exact H |].
               intros H. split; [exact H | intros Heq; injection Heq as Heq _; contradiction].
          * exact Hseen.
          * exists (RelaxedLTSSpec.Build_ThreadEvent t (RelaxedLTSSpec.ResEv (E := rsig F) (cur t) f r) :: s). split.
            -- cbn. split; [| exact Hwh]. apply Hact. rewrite Hfind. split; [discriminate | reflexivity].
            -- cbn. f_equal. exact Hov.
        + destruct Hs as [f ts1 ts2 Hfind Hstep Hupd]. subst c'.
          destruct (IH act seen cur n) as (s & Hwh & Hov); [| exact Hseen |].
          * intros t0 h0. cbn [snd]. rewrite Hact. destruct (Pos.eq_dec t0 (LTSSpec.te_tid ev)) as [-> | Hne].
            -- rewrite TMap.gss, Hfind. split; intros [_ H]; split; auto; discriminate.
            -- rewrite TMap.gso by exact Hne. reflexivity.
          * exists s. split; [exact Hwh | exact Hov].
        + destruct Hs as [ts1 ts2 Hfind Hstep Hupd]. subst c'.
          destruct (IH act seen cur n) as (s & Hwh & Hov); [| exact Hseen |].
          * intros t0 h0. cbn [snd]. rewrite Hact. destruct (Pos.eq_dec t0 t) as [-> | Hne].
            -- rewrite TMap.gss, Hfind. split; intros [_ H]; split; auto; discriminate.
            -- rewrite TMap.gso by exact Hne. reflexivity.
          * exists s. split; [exact Hwh | exact Hov].
    Qed.

    Lemma inv_inhabited {E F : RelaxedSig.t} (VE : RelaxedLTSSpec.LTS E) (M' : RelaxedModuleImpl E F) d evs d' :
      module_execution_tagged VE M' d evs d' ->
      forall t h op, In (RelaxedLTSSpec.Build_ThreadEvent t (RelaxedLTSSpec.InvEv h op)) (RelaxedGSim.overlay_events evs) ->
      inhabited (Sig.ar op).
    Proof.
      induction 1 as [d | c1 c2 c3 ev evs Hst Hex IH]; intros t h op Hin; [destruct Hin |].
      rewrite RelaxedGSim.overlay_events_cons in Hin. apply in_app_iff in Hin as [Hin | Hin]; [| exact (IH _ _ _ Hin)].
      destruct Hst as [t' h' op' q pool queue used trace ret Hfresh Hmeth Hfr
                      | cand q q' pool queue queue' used Hsel Hlts
                      | t' h' op' ret q pool pool' queue used Hfin Hdone]; cbn in Hin.
      - destruct Hin as [Heq | []]. injection Heq as -> -> ->. exact (inhabits ret).
      - destruct Hin.
      - destruct Hin as [Heq | []]. discriminate.
    Qed.

    Lemma inv_in_rov {E F : Sig.t} (L : list (@rlab E F)) t f :
      In (LInv t f) L -> In (LTSSpec.Build_ThreadEvent t (LTSSpec.InvEv f)) (rov L).
    Proof. intros H. unfold rov. apply in_flat_map. exists (LInv t f). split; [exact H | left; reflexivity]. Qed.

    Lemma inv_in_erte {F : Sig.t} (s : list (RelaxedLTSSpec.ThreadEvent (rsig F))) t f :
      In (LTSSpec.Build_ThreadEvent t (LTSSpec.InvEv f)) (map erte s) ->
      exists h, In (RelaxedLTSSpec.Build_ThreadEvent t (RelaxedLTSSpec.InvEv (E := rsig F) h f)) s.
    Proof.
      intros H. apply in_map_iff in H as ([t0 [h op | h op r]] & Heq & Hin); cbn in Heq; [| discriminate].
      injection Heq as -> ->. exists h. exact Hin.
    Qed.

    (** From relaxed executions to RGSimLin traces. *)
    Lemma project_full {E F : Sig.t} (VE : @LTSSpec.LTS E) (M : ModuleImpl E F)
        (M' : RelaxedModuleImpl (rsig E) (rsig F)) (HpR : forall f t, pR (M f t) (M' f t)) σ0 evs d :
      module_execution_tagged (rlts VE) M' (initial_tagged_module (rlts VE) σ0) evs d ->
      SeqClient (RelaxedGSim.overlay_events evs) ->
      CompLin.ImplTraces M σ0 (map CompLin.TEvent (map erte (RelaxedGSim.overlay_events evs))) /\
      forall k op, RelaxedHoareErrSpec.module_error_tagged (rlts VE) k op d ->
        CompLin.ImplTraces M σ0 (map CompLin.TEvent (map erte (RelaxedGSim.overlay_events evs)) ++ [CompLin.TErr op]).
    Proof.
      intros Hx Hseq.
      destruct (project VE M M' HpR _ _ _ Hx (rinit VE σ0) _ _ [] (rel_init VE σ0) ltac:(rewrite app_nil_r; exact Hseq))
        as (L & g & act & seen & HL & Hov & HR & _).
      destruct (rgexec_impl VE M σ0 L g HL) as [Hok Herr]. rewrite Hov in Hok. split; [exact Hok |].
      intros k op Hk. destruct (project_err VE M _ _ _ _ _ _ HR Hk) as (L2 & g2 & HL2 & Hov2 & He2).
      destruct (rgexec_impl VE M σ0 (L ++ L2) g2 (rgexec_app _ _ _ _ _ _ _ HL HL2)) as [_ Herr2].
      specialize (Herr2 op He2). rewrite rov_app, Hov2, app_nil_r, Hov in Herr2. exact Herr2.
    Qed.

    (** From RGSimLin executions to relaxed traces. *)
    Lemma lift_full {E F : Sig.t} (VE : @LTSSpec.LTS E) (M : ModuleImpl E F)
        (M' : RelaxedModuleImpl (rsig E) (rsig F)) (HpR : forall f t, pR (M f t) (M' f t)) σ0 L g s :
      rgexec VE M (rinit VE σ0) L g -> (forall t f, In (LInv t f) L -> completable (M f t)) ->
      SeqClient s -> map erte s = rov L ->
      RelaxedHoareErrSpec.MTracesE (rlts VE) M' σ0 (map RelaxedHoareErrSpec.TEv s) /\
      forall f, rgerr VE g f -> exists k : RelaxedLTSSpec.CallKey (rsig F),
        RelaxedHoareErrSpec.MTracesE (rlts VE) M' σ0 (map RelaxedHoareErrSpec.TEv s ++ [RelaxedHoareErrSpec.TErr (F := rsig F) k f]).
    Proof.
      intros HL Hc Hseq Hov.
      destruct (lift VE M M' HpR _ _ _ HL Hc (initial_tagged_module (rlts VE) σ0) _ _ s [] (rel_init VE σ0)
                  (fun t h H => match H with end) ltac:(rewrite app_nil_r; exact Hseq) Hov)
        as (evs & d & act & seen & Hx & Ho & HR & _).
      split.
      - exists evs, d. split; [exact Hx | left; rewrite Ho; reflexivity].
      - intros f He. destruct (lift_err VE _ _ _ _ _ HR He) as (k & Hk). exists k.
        exists evs, d. split; [exact Hx | right]. exists k, f. split; [exact Hk | rewrite Ho; reflexivity].
    Qed.

    Lemma closed_inv {F : Sig.t} (VF : @LTSSpec.LTS F) (ρ0 : LTSSpec.State VF) T :
      CompLin.ImplTracesClosed CompLin.idImpl ρ0 T ->
      (exists L g, rgexec VF CompLin.idImpl (rinit VF ρ0) L g /\ T = map CompLin.TEvent (rov L)) \/
      (exists L g f rest, rgexec VF CompLin.idImpl (rinit VF ρ0) L g /\ rgerr VF g f /\
         T = map CompLin.TEvent (rov L) ++ rest).
    Proof.
      intros [H | (p & f & tl & H & ->)].
      - destruct (impl_traces_inv VF CompLin.idImpl ρ0 T H) as [(L & g & HL & ->) | (L & g & f & tl & HL & He & ->)].
        + left. eauto.
        + right. exists L, g, f, (CompLin.TErr f :: tl). auto.
      - destruct (impl_traces_inv VF CompLin.idImpl ρ0 _ H) as [(L & g & HL & Heq) | (L & g & f' & tl' & HL & He & Heq)].
        + exfalso. apply (gnotin CompLin.TEvent rgbad rgbad_ev (rov L) (CompLin.TErr f)); [exists f; reflexivity |].
          rewrite <- Heq. apply in_or_app. right. left. reflexivity.
        + destruct (gprefix_last CompLin.TEvent rgbad rgbad_ev (rov L) _ p (CompLin.TErr f) (eq_sym Heq))
            as (X & ->); [exists f; reflexivity |].
          right. exists L, g, f', (X ++ tl). split; [exact HL |]. split; [exact He |]. rewrite app_assoc. reflexivity.
    Qed.

    Lemma rclosed_inv {F : RelaxedSig.t} (VF : RelaxedLTSSpec.LTS F) v S :
      RelaxedHoareErrSpec.RTracesClosed VF v S ->
      (exists evs c, module_execution_tagged VF RelaxedHoareCompLin.idF (initial_tagged_module VF v) evs c /\
         S = map RelaxedHoareErrSpec.TEv (RelaxedGSim.overlay_events evs)) \/
      (exists evs c k op rest, module_execution_tagged VF RelaxedHoareCompLin.idF (initial_tagged_module VF v) evs c /\
         RelaxedHoareErrSpec.module_error_tagged VF k op c /\
         S = map RelaxedHoareErrSpec.TEv (RelaxedGSim.overlay_events evs) ++ rest).
    Proof.
      intros [(evs & c & Hx & [-> | (k & op & He & ->)]) | (p & k & op & tl & (evs & c & Hx & [Heq | (k' & op' & He & Heq)]) & ->)].
      - left. eauto.
      - right. exists evs, c, k, op, [RelaxedHoareErrSpec.TErr k op]. auto.
      - exfalso. apply (gnotin RelaxedHoareErrSpec.TEv rbad rbad_ev (RelaxedGSim.overlay_events evs) (RelaxedHoareErrSpec.TErr k op));
          [exists k, op; reflexivity |].
        rewrite <- Heq. apply in_or_app. right. left. reflexivity.
      - apply app_inj_tail in Heq as [-> Hk]. injection Hk as -> ->.
        right. exists evs, c, k', op', tl. auto.
    Qed.

    Lemma fwd_core {F : Sig.t} (VF : @LTSSpec.LTS F) (ρ0 : LTSSpec.State VF)
        (s : list (RelaxedLTSSpec.ThreadEvent (rsig F))) (Z : list (CompLin.TraceItem F))
        (ZR : list (RelaxedHoareErrSpec.TItem (rsig F))) :
      SeqClient s ->
      (forall t h op, In (RelaxedLTSSpec.Build_ThreadEvent t (RelaxedLTSSpec.InvEv (E := rsig F) h op)) s -> inhabited (Sig.ar op)) ->
      (Z = [] /\ ZR = [] \/ exists (op : Sig.op F) (k : RelaxedLTSSpec.CallKey (rsig F)),
         Z = [CompLin.TErr op] /\ ZR = [RelaxedHoareErrSpec.TErr (F := rsig F) k op]) ->
      CompLin.ImplTracesClosed CompLin.idImpl ρ0 (map CompLin.TEvent (map erte s) ++ Z) ->
      RelaxedHoareErrSpec.RTracesClosed (rlts VF) ρ0 (map RelaxedHoareErrSpec.TEv s ++ ZR).
    Proof.
      intros Hseq Hinh HZ Hcl.
      assert (Hc : forall s1 s2 (L : list (@rlab F F)), s = s1 ++ s2 -> map erte s1 = rov L ->
                     forall t f, In (LInv t f) L -> completable (CompLin.idImpl f t)).
      { intros s1 s2 L -> Hov t f Hin. apply completable_id. apply inv_in_rov in Hin. rewrite <- Hov in Hin.
        destruct (inv_in_erte _ _ _ Hin) as (h & Hh). apply (Hinh t h). apply in_or_app. left. exact Hh. }
      destruct (closed_inv VF ρ0 _ Hcl) as [(L & g & HL & Heq) | (L & g & f & rest & HL & He & Heq)].
      - destruct HZ as [[-> ->] | (op & k & -> & ->)].
        + rewrite app_nil_r in *. apply (gmap_inj CompLin.TEvent TEvent_inj) in Heq.
          left. apply (proj1 (lift_full VF CompLin.idImpl RelaxedHoareCompLin.idF pR_idImpl ρ0 L g s HL
                    (Hc s [] L ltac:(rewrite app_nil_r; reflexivity) Heq) Hseq Heq)).
        + exfalso. apply (gnotin CompLin.TEvent rgbad rgbad_ev (rov L) (CompLin.TErr op)); [exists op; reflexivity |].
          rewrite <- Heq. apply in_or_app. right. left. reflexivity.
      - destruct (gprefix CompLin.TEvent rgbad TEvent_inj rgbad_ev (rov L) (map erte s) rest Z (eq_sym Heq))
          as (Y2 & HY).
        { destruct HZ as [[-> _] | (op & k & -> & _)]; [left; reflexivity | right]. exists (CompLin.TErr op), []. split; [reflexivity |]. exists op. reflexivity. }
        apply map_eq_app in HY as (s1 & s2 & -> & Hov1 & _).
        destruct (lift_full VF CompLin.idImpl RelaxedHoareCompLin.idF pR_idImpl ρ0 L g s1 HL
                    (Hc s1 s2 L eq_refl Hov1) (seq_from_app _ _ _ _ Hseq) Hov1) as [_ Herr].
        destruct (Herr f He) as (k & Hk).
        right. exists (map RelaxedHoareErrSpec.TEv s1), k, f, (map RelaxedHoareErrSpec.TEv s2 ++ ZR). split; [exact Hk |].
        rewrite map_app, app_assoc. reflexivity.
    Qed.

    Lemma bwd_core {F : Sig.t} (VF : @LTSSpec.LTS F) (ρ0 : LTSSpec.State VF)
        (s : list (RelaxedLTSSpec.ThreadEvent (rsig F))) (Z : list (CompLin.TraceItem F))
        (ZR : list (RelaxedHoareErrSpec.TItem (rsig F))) :
      SeqClient s ->
      (Z = [] /\ ZR = [] \/ exists (op : Sig.op F) (k : RelaxedLTSSpec.CallKey (rsig F)),
         Z = [CompLin.TErr op] /\ ZR = [RelaxedHoareErrSpec.TErr (F := rsig F) k op]) ->
      RelaxedHoareErrSpec.RTracesClosed (rlts VF) ρ0 (map RelaxedHoareErrSpec.TEv s ++ ZR) ->
      CompLin.ImplTracesClosed CompLin.idImpl ρ0 (map CompLin.TEvent (map erte s) ++ Z).
    Proof.
      intros Hseq HZ Hcl.
      destruct (rclosed_inv _ _ _ Hcl) as [(evs & c & Hx & Heq) | (evs & c & k & op & rest & Hx & He & Heq)].
      - destruct HZ as [[-> ->] | (op & k & -> & ->)].
        + rewrite app_nil_r in *. apply (gmap_inj RelaxedHoareErrSpec.TEv TEv_inj) in Heq. subst s.
          left. exact (proj1 (project_full VF CompLin.idImpl RelaxedHoareCompLin.idF pR_idImpl ρ0 evs c Hx Hseq)).
        + exfalso. apply (gnotin RelaxedHoareErrSpec.TEv rbad rbad_ev (RelaxedGSim.overlay_events evs) (RelaxedHoareErrSpec.TErr k op));
            [exists k, op; reflexivity |].
          rewrite <- Heq. apply in_or_app. right. left. reflexivity.
      - destruct (gprefix RelaxedHoareErrSpec.TEv rbad TEv_inj rbad_ev (RelaxedGSim.overlay_events evs) s rest ZR (eq_sym Heq))
          as (s2 & ->).
        { destruct HZ as [[_ ->] | (op' & k' & _ & ->)]; [left; reflexivity | right].
          exists (RelaxedHoareErrSpec.TErr k' op'), []. split; [reflexivity |]. exists k', op'. reflexivity. }
        destruct (project_full VF CompLin.idImpl RelaxedHoareCompLin.idF pR_idImpl ρ0 evs c Hx (seq_from_app _ _ _ _ Hseq))
          as [_ Herr].
        right. exists (map CompLin.TEvent (map erte (RelaxedGSim.overlay_events evs))), op,
          (map CompLin.TEvent (map erte s2) ++ Z). split; [exact (Herr k op He) |].
        rewrite !map_app, app_assoc. reflexivity.
    Qed.

    (** Trace-level adequacy.  The erased overlay traces of [rmod M] over
        sequential clients are traces of [M]; with completable bodies,
        every error-free trace of [M] is the erasure of such a trace. *)
    Theorem seq_traces_project {E F : Sig.t} (M : ModuleImpl E F) (VE : @LTSSpec.LTS E) σ0 s :
      RelaxedHoareErrSpec.MTracesE (rlts VE) (rmod M) σ0 (map RelaxedHoareErrSpec.TEv s) -> SeqClient s ->
      CompLin.ImplTraces M σ0 (map CompLin.TEvent (map erte s)).
    Proof.
      intros (evs & d & Hx & [Heq | (k & op & _ & Heq)]) Hseq.
      - apply (gmap_inj RelaxedHoareErrSpec.TEv TEv_inj) in Heq. subst s.
        exact (proj1 (project_full VE M (rmod M) (fun f t => pR_rprog (M f t)) σ0 evs d Hx Hseq)).
      - exfalso. apply (gnotin RelaxedHoareErrSpec.TEv rbad rbad_ev s (RelaxedHoareErrSpec.TErr k op));
          [exists k, op; reflexivity |].
        rewrite Heq. apply in_or_app. right. left. reflexivity.
    Qed.

    Theorem seq_traces_lift {E F : Sig.t} (M : ModuleImpl E F) (VE : @LTSSpec.LTS E) σ0 T :
      (forall f t, completable (M f t)) ->
      CompLin.ImplTraces M σ0 (map CompLin.TEvent T) ->
      exists s, SeqClient s /\ map erte s = T /\
        RelaxedHoareErrSpec.MTracesE (rlts VE) (rmod M) σ0 (map RelaxedHoareErrSpec.TEv s).
    Proof.
      intros Hc HT.
      destruct (impl_traces_inv VE M σ0 _ HT) as [(L & g & HL & Heq) | (L & g & f & tl & HL & _ & Heq)].
      - apply (gmap_inj CompLin.TEvent TEvent_inj) in Heq. subst T.
        destruct (annotate VE M _ _ _ HL (fun _ => False) (fun _ => False) (fun _ => 1%nat) 0) as (s & Hseq & Hov).
        + intros t h. cbn [snd rinit]. rewrite TMap.gempty. split; [intros [] | intros [Hn _]; exfalso; apply Hn; reflexivity].
        + intros k [].
        + exists s. split; [exact Hseq |]. split; [exact Hov |].
          exact (proj1 (lift_full VE M (rmod M) (fun f t => pR_rprog (M f t)) σ0 L g s HL (fun t f _ => Hc f t) Hseq Hov)).
      - exfalso. apply (gnotin CompLin.TEvent rgbad rgbad_ev T (CompLin.TErr f)); [exists f; reflexivity |].
        rewrite Heq. apply in_or_app. right. left. reflexivity.
    Qed.

    Theorem complin_rcomplin_seq {E F : Sig.t} (M : ModuleImpl E F) (VE : @LTSSpec.LTS E) (VF : @LTSSpec.LTS F) σ0 ρ0 :
      CompLin.CompLin (VE := VE) (VF := VF) M σ0 ρ0 -> RCompLinSeq (rmod M) VE σ0 VF ρ0.
    Proof.
      intros HCL S (evs & d & Hx & HS) Hseq.
      assert (Hinh : forall t h op, In (RelaxedLTSSpec.Build_ThreadEvent t (RelaxedLTSSpec.InvEv (E := rsig F) h op))
                                      (RelaxedGSim.overlay_events evs) -> inhabited (Sig.ar op))
        by exact (inv_inhabited _ _ _ _ _ Hx).
      destruct HS as [-> | (k & op & Herr & ->)].
      - rewrite <- app_nil_r. rewrite <- (app_nil_r (map _ _)) in Hseq. rewrite tevs_map in Hseq by (intros z []).
        destruct (project_full VE M (rmod M) (fun f t => pR_rprog (M f t)) σ0 evs d Hx Hseq) as [Hok _].
        apply (fwd_core VF ρ0 _ [] []); [exact Hseq | exact Hinh | left; auto |].
        rewrite app_nil_r. exact (HCL _ Hok).
      - rewrite tevs_map in Hseq by (intros z [<- | []]; exists k, op; reflexivity).
        destruct (project_full VE M (rmod M) (fun f t => pR_rprog (M f t)) σ0 evs d Hx Hseq) as [_ Herr'].
        apply (fwd_core VF ρ0 _ [CompLin.TErr op]); [exact Hseq | exact Hinh | right; eauto |].
        exact (HCL _ (Herr' k op Herr)).
    Qed.

    Theorem rcomplin_seq_complin {E F : Sig.t} (M : ModuleImpl E F) (VE : @LTSSpec.LTS E) (VF : @LTSSpec.LTS F) σ0 ρ0 :
      (forall f t, completable (M f t)) ->
      RCompLinSeq (rmod M) VE σ0 VF ρ0 -> CompLin.CompLin (VE := VE) (VF := VF) M σ0 ρ0.
    Proof.
      intros Hc HR T HT.
      destruct (impl_traces_inv VE M σ0 T HT) as [(L & g & HL & ->) | (L & g & f & tl & HL & He & ->)].
      - destruct (annotate VE M _ _ _ HL (fun _ => False) (fun _ => False) (fun _ => 1%nat) 0) as (s & Hseq & Hov).
        + intros t h. cbn [snd rinit]. rewrite TMap.gempty. split; [intros [] | intros [Hn _]; exfalso; apply Hn; reflexivity].
        + intros k [].
        + destruct (lift_full VE M (rmod M) (fun f t => pR_rprog (M f t)) σ0 L g s HL (fun t f _ => Hc f t) Hseq Hov)
            as [Hok _].
          specialize (HR _ Hok). rewrite <- (app_nil_r (map _ s)) in HR.
          pose proof (bwd_core VF ρ0 s [] [] Hseq (or_introl (conj eq_refl eq_refl))) as Hb.
          rewrite <- Hov, <- (app_nil_r (map CompLin.TEvent (map erte s))). apply Hb. apply HR.
          rewrite tevs_map by (intros z []). exact Hseq.
      - destruct (annotate VE M _ _ _ HL (fun _ => False) (fun _ => False) (fun _ => 1%nat) 0) as (s & Hseq & Hov).
        + intros t h. cbn [snd rinit]. rewrite TMap.gempty. split; [intros [] | intros [Hn _]; exfalso; apply Hn; reflexivity].
        + intros k [].
        + destruct (lift_full VE M (rmod M) (fun f t => pR_rprog (M f t)) σ0 L g s HL (fun t f _ => Hc f t) Hseq Hov)
            as [_ Herr].
          destruct (Herr f He) as (k & Hk).
          specialize (HR _ Hk). 
          pose proof (bwd_core VF ρ0 s [CompLin.TErr f] [RelaxedHoareErrSpec.TErr k f] Hseq
                        (or_intror (ex_intro _ f (ex_intro _ k (conj eq_refl eq_refl))))) as Hb.
          rewrite <- Hov. apply closed_ext. apply Hb. apply HR.
          rewrite tevs_map by (intros z [<- | []]; exists k, f; reflexivity). exact Hseq.
    Qed.

    (** For RGSimLin modules with completable bodies, the error-aware
        relaxed criterion of the translation over sequential clients
        coincides with [CompLin.CompLin]. *)
    Theorem complin_iff_rcomplin_seq {E F : Sig.t} (M : ModuleImpl E F) (VE : @LTSSpec.LTS E) (VF : @LTSSpec.LTS F) σ0 ρ0 :
      (forall f t, completable (M f t)) ->
      CompLin.CompLin (VE := VE) (VF := VF) M σ0 ρ0 <-> RCompLinSeq (rmod M) VE σ0 VF ρ0.
    Proof.
      intros Hc. split; [apply complin_rcomplin_seq | apply rcomplin_seq_complin; exact Hc].
    Qed.

    (** The error-aware relaxed criterion for the translation, over every
        client, gives [CompLin.CompLin]. *)
    Corollary rcomplin_err_complin {E F : Sig.t} (M : ModuleImpl E F) (VE : @LTSSpec.LTS E) (VF : @LTSSpec.LTS F) σ0 ρ0 :
      (forall f t, completable (M f t)) ->
      RelaxedHoareErrSpec.RCompLinErr (rmod M) (rlts VE) σ0 (rlts VF) ρ0 ->
      CompLin.CompLin (VE := VE) (VF := VF) M σ0 ρ0.
    Proof. intros Hc HR. apply rcomplin_seq_complin; [exact Hc |]. intros s Hs _. exact (HR s Hs). Qed.

    (** The relaxed criterion [RelaxedHoareCompLin.RCompLin] (the
        criterion that RLHL soundness concludes) for the translation gives
        [CompLin.CompLin] when the invocations of the underlay raise no
        error. *)
    Corollary rcomplin_complin {E F : Sig.t} (M : ModuleImpl E F) (VE : @LTSSpec.LTS E) (VF : @LTSSpec.LTS F) σ0 ρ0 :
      (forall f t, completable (M f t)) ->
      (forall t m q, ~ LTSSpec.Error VE (LTSSpec.Build_ThreadEvent t (LTSSpec.InvEv m)) q) ->
      RelaxedHoareCompLin.RCompLin (rmod M) (rlts VE) σ0 (rlts VF) ρ0 ->
      CompLin.CompLin (VE := VE) (VF := VF) M σ0 ρ0.
    Proof.
      intros Hc Hne HR. apply rcomplin_err_complin; [exact Hc |].
      apply RelaxedHoareErrSpec.rcomplin_err_of_rcomplin; [| exact HR].
      intros [t [h op | h op r]] q; cbn; [apply Hne | intros []].
    Qed.
  End Final.

End RelaxedEmbedRG.
