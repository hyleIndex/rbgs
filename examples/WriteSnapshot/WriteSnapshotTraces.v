Require Import Stdlib.FSets.FMapPositive.
Require Import Stdlib.Lists.List.
Require Import Stdlib.PArith.PArith.
Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Program.Equality.
Require Import Stdlib.Logic.Eqdep.
Require Import Stdlib.Relations.Relation_Operators.
Require Import Stdlib.micromega.Lia.

Require Import models.EffectSignatures.
Require Import LinCCAL.
Require Import LTS.
Require Import Lang.
Require Import Semantics.
Require Import TPSimulationSet.
Require Import CompLin.
Require Import models.view.UnderlayRefinement.

Require Import examples.Common.ThreadDomain.
Require Import examples.WriteSnapshot.WriteSnapshotSpec.
Require Import examples.WriteSnapshot.WeakWriteSnapshotSpec.


(** * Traces of the write-snapshot specifications

    The trace semantics of [CompLin] ([models/simlin/CompLin.v]) compares
    an implementation with the copy-cat [idImpl] run over a
    specification.  For the write-snapshot specifications:

    - [strong_traces_chain]: in a trace of [idImpl] over the strong
      specification [VWriteSnapshot D], every response is a response of a
      run of the specification, so any two results are comparable by
      inclusion ([WeakWriteSnapshotSpec.strong_results_chain]).
      [strong_traces_err]: an error marker needs a thread that invoked
      twice, or outside [D].
    - [two_singletons_not_strong]: hence a trace in which only two threads
      of [D] invoke, once each, and they return [[a]] and [[b]] with
      [a <> b], is not accepted by the strong specification, even up to
      errors.  Two such traces: [sb_trace] (the calls overlap) and
      [seq_trace] (thread [β] invokes only after thread [α] has returned).
    - [strong_CompLin_weak]: a module that is [CompLin] against the strong
      specification is [CompLin] against the weak one
      ([WeakWriteSnapshotSpec]).  Every strong response of [t] is a weak
      one because [t]'s own value is in the state from its invocation on
      ([pend_ok]).  So the weak specification is a weakening of the
      strong one, as its name says. *)
Module WriteSnapshotTraces.
  Import Reg LinCCALBase LTSSpec Lang Semantics CompLin.
  Import WriteSnapshotSpec WeakWriteSnapshotSpec.
  Import (coercions, canonicals, notations) Sig.

  Local Open Scope nat_scope.

  Ltac crush_eq :=
    repeat match goal with
    | H : existT _ _ _ = existT _ _ _ |- _ => apply inj_pair2 in H
    | H : ?x = ?x |- _ => clear H
    | H : ?x = ?y |- _ => is_var y; subst y
    | H : ?x = ?y |- _ => is_var x; subst x
    end.

  (** * Traces of the strong specification *)

  Section StrongTraces.
    Context {A : Type}.
    Context (D : ThreadDomain.t).

    Notation FS := (@EWriteSnapshot A).
    Notation VS := (@VWriteSnapshot A D).
    Notation TS := (@ThreadState FS FS).

    (** The states of a thread running the copy-cat [idImpl]: before its
        call to the specification, during it, and after it. *)
    Variant id_ts (evs : list (@ThreadEvent FS)) (t : tid) : TS -> Prop :=
    | id_fresh f : id_ts evs t (Build_ThreadState f (Vis f (fun v => Ret v)) None)
    | id_pending f : id_ts evs t (Build_ThreadState f (Vis f (fun v => Ret v)) (Some f))
    | id_done f r : In {| te_tid := t; te_ev := ResEv f r |} evs ->
        id_ts evs t (Build_ThreadState f (Ret r) None).

    Definition is_inv_of (t : tid) (it : TraceItem FS) : bool :=
      match it with
      | TEvent (Build_ThreadEvent t' (InvEv _)) => Pos.eqb t t'
      | _ => false
      end.

    (** The number of invocations by [t] in a trace. *)
    Definition count_inv (t : tid) (tr : Trace FS) : nat :=
      length (filter (is_inv_of t) tr).

    Lemma count_inv_app t tr1 tr2 :
      count_inv t (tr1 ++ tr2) = count_inv t tr1 + count_inv t tr2.
    Proof. unfold count_inv. rewrite filter_app, length_app. reflexivity. Qed.

    Lemma count_inv_inv t t' f :
      count_inv t (TEvent {| te_tid := t'; te_ev := InvEv f |} :: nil) =
      if Pos.eqb t t' then 1 else 0.
    Proof. unfold count_inv. simpl. destruct (Pos.eqb t t'); reflexivity. Qed.

    Lemma count_inv_res t t' f r :
      count_inv t (TEvent {| te_tid := t'; te_ev := ResEv f r |} :: nil) = 0.
    Proof. reflexivity. Qed.

    Lemma count_inv_err t f : count_inv t (TErr f :: nil) = 0.
    Proof. reflexivity. Qed.

    Record id_inv (tr : Trace FS) (ρ : WSState A) (c : @ThreadPoolState FS FS)
        (evs : list (@ThreadEvent FS)) : Prop := {
      ii_reach : UnderlayRefinement.Reach VS ws_initial evs ρ;
      ii_pool : forall t ts, TMap.find t c = Some ts -> id_ts evs t ts;
      ii_res : forall t f r,
        In (TEvent {| te_tid := t; te_ev := ResEv f r |}) tr ->
        In {| te_tid := t; te_ev := ResEv f r |} evs;
      ii_dom : forall t ts, TMap.find t c = Some ts -> 1 <= count_inv t tr;
      ii_entry : forall t, @TMap.find A t ρ <> None -> 1 <= count_inv t tr;
      ii_fresh : forall t f,
        TMap.find t c = Some (Build_ThreadState f (Vis f (fun v => Ret v)) None) ->
        @TMap.find A t ρ <> None -> 2 <= count_inv t tr;
      ii_err : forall f, In (TErr f) tr ->
        exists t, 2 <= count_inv t tr \/
                  (1 <= count_inv t tr /\ ~ ThreadDomain.contains D t)
    }.

    Lemma reach_snoc (s : WSState A) evs s' ev s'' :
      UnderlayRefinement.Reach VS s evs s' -> Step VS ev s' s'' ->
      UnderlayRefinement.Reach VS s (evs ++ ev :: nil) s''.
    Proof.
      induction 1 as [s | s ev0 s1 evs0 s2 Hstep Hreach IH]; intros Hlast.
      - econstructor; [exact Hlast | constructor].
      - simpl. econstructor; [exact Hstep | apply IH; exact Hlast].
    Qed.

    Lemma id_ts_grow evs ev t ts : id_ts evs t ts -> id_ts (evs ++ ev :: nil) t ts.
    Proof.
      destruct 1 as [f | f | f r Hin]; [constructor | constructor |].
      constructor. apply in_or_app. left. exact Hin.
    Qed.

    Definition prog_tau (ts : TS) : bool :=
      match ts_prog ts with Tau _ => true | _ => false end.

    Lemma id_ts_not_tau evs t ts : id_ts evs t ts -> prog_tau ts = false.
    Proof. destruct 1; reflexivity. Qed.

    Lemma id_inv_init : id_inv nil ws_initial (TMap.empty _) nil.
    Proof.
      constructor.
      - constructor.
      - intros t ts H. rewrite TMap.gempty in H. discriminate.
      - intros t f r [].
      - intros t ts H. rewrite TMap.gempty in H. discriminate.
      - intros t H. exfalso. apply H. apply TMap.gempty.
      - intros t f H. rewrite TMap.gempty in H. discriminate.
      - intros f [].
    Qed.

    Lemma id_inv_step x y :
      @trace_step FS FS VS idImpl x y ->
      (exists evs, id_inv (tc_trace x) (tc_state x) (tc_pool x) evs) ->
      exists evs, id_inv (tc_trace y) (tc_state y) (tc_pool y) evs.
    Proof.
      intros Hstep [evs Hinv].
      destruct Hstep as [tr ρ c t f c' Hinvs | tr ρ c t f ret c' Hret | tr ρ c ev ρ' c' Hu
                        | tr ρ c t c' Htau | tr ρ c f ev ts Hfind Herror]; simpl in *.
      - (* a new invocation *)
        destruct Hinvs as [Hnone Hc']. subst c'. exists evs.
        destruct Hinv as [Hr Hp Hres Hdom Hent Hfr Herr]. constructor.
        + exact Hr.
        + intros t' ts Hf. destruct (Pos.eq_dec t' t) as [-> | Hne].
          * rewrite TMap.gss in Hf. injection Hf as <-. apply id_fresh.
          * rewrite TMap.gso in Hf by exact Hne. exact (Hp _ _ Hf).
        + intros t' f' r Hin. apply in_app_or in Hin. destruct Hin as [Hin | [Heq | [] ] ].
          * exact (Hres _ _ _ Hin).
          * discriminate Heq.
        + intros t' ts Hf. rewrite count_inv_app, count_inv_inv.
          destruct (Pos.eq_dec t' t) as [-> | Hne].
          * rewrite Pos.eqb_refl. lia.
          * rewrite TMap.gso in Hf by exact Hne. specialize (Hdom _ _ Hf). lia.
        + intros t' Hρ. rewrite count_inv_app. specialize (Hent _ Hρ). lia.
        + intros t' f' Hf Hρ. rewrite count_inv_app, count_inv_inv.
          destruct (Pos.eq_dec t' t) as [-> | Hne].
          * rewrite Pos.eqb_refl. specialize (Hent _ Hρ). lia.
          * rewrite TMap.gso in Hf by exact Hne. specialize (Hfr _ _ Hf Hρ). lia.
        + intros f' Hin. apply in_app_or in Hin. destruct Hin as [Hin | [Heq | [] ] ];
            [| discriminate Heq].
          destruct (Herr _ Hin) as (t' & [H' | [H1 H2] ]); exists t'; rewrite count_inv_app;
            [left; lia | right; split; [lia | exact H2] ].
      - (* a return *)
        destruct Hret as [Hf Hc']. subst c'. exists evs.
        destruct Hinv as [Hr Hp Hres Hdom Hent Hfr Herr]. constructor.
        + exact Hr.
        + intros t' ts Hf'. destruct (Pos.eq_dec t' t) as [-> | Hne].
          * rewrite TMap.grs in Hf'. discriminate.
          * rewrite TMap.gro in Hf' by exact Hne. exact (Hp _ _ Hf').
        + intros t' f' r Hin. apply in_app_or in Hin. destruct Hin as [Hin | [Heq | [] ] ].
          * exact (Hres _ _ _ Hin).
          * injection Heq as Ht Hf' Hr'. subst t' f'. apply inj_pair2 in Hr'. subst r.
            pose proof (Hp _ _ Hf) as Hid. dependent destruction Hid.
            match goal with H : In _ evs |- _ => exact H end.
        + intros t' ts Hf'. rewrite count_inv_app, count_inv_res.
          destruct (Pos.eq_dec t' t) as [-> | Hne].
          * rewrite TMap.grs in Hf'. discriminate.
          * rewrite TMap.gro in Hf' by exact Hne. specialize (Hdom _ _ Hf'). lia.
        + intros t' Hρ. rewrite count_inv_app. specialize (Hent _ Hρ). lia.
        + intros t' f' Hf' Hρ. rewrite count_inv_app.
          destruct (Pos.eq_dec t' t) as [-> | Hne].
          * rewrite TMap.grs in Hf'. discriminate.
          * rewrite TMap.gro in Hf' by exact Hne. specialize (Hfr _ _ Hf' Hρ). lia.
        + intros f' Hin. apply in_app_or in Hin. destruct Hin as [Hin | [Heq | [] ] ];
            [| discriminate Heq].
          destruct (Herr _ Hin) as (t' & [H' | [H1 H2] ]); exists t'; rewrite count_inv_app;
            [left; lia | right; split; [lia | exact H2] ].
      - (* a call to the specification *)
        destruct Hu as [f0 ts1 ts2 Hf Hts Hc']. subst c'.
        destruct Hinv as [Hr Hp Hres Hdom Hent Hfr Herr].
        pose proof (Hp _ _ Hf) as Hid.
        destruct Hts as [t op k s1 s2 Hspec | t op ret k s1 s2 Hspec]; simpl in *.
        + (* invocation *)
          dependent destruction Hid.
          inversion Hspec as [t0 v s0 e0 He Hnone | t0 v s0 l e0 He Hsnap]; subst;
            [| pose proof (f_equal te_ev He) as Hev; discriminate Hev].
          pose proof (f_equal te_tid He) as Ht0. pose proof (f_equal te_ev He) as Hev.
          simpl in Ht0, Hev. subst t0. injection Hev as Hv. subst.
          eexists. constructor.
          * eapply reach_snoc; [exact Hr | exact Hspec].
          * intros t' ts Hf'. destruct (Pos.eq_dec t' t) as [-> | Hne].
            -- rewrite TMap.gss in Hf'. injection Hf' as <-. apply id_pending.
            -- rewrite TMap.gso in Hf' by exact Hne. apply id_ts_grow. exact (Hp _ _ Hf').
          * intros t' f' r Hin. apply in_or_app. left. exact (Hres _ _ _ Hin).
          * intros t' ts Hf'. destruct (Pos.eq_dec t' t) as [-> | Hne].
            -- exact (Hdom _ _ Hf).
            -- rewrite TMap.gso in Hf' by exact Hne. exact (Hdom _ _ Hf').
          * intros t' Hρ. destruct (Pos.eq_dec t' t) as [-> | Hne].
            -- exact (Hdom _ _ Hf).
            -- rewrite TMap.gso in Hρ by exact Hne. exact (Hent _ Hρ).
          * intros t' f' Hf' Hρ. destruct (Pos.eq_dec t' t) as [-> | Hne].
            -- rewrite TMap.gss in Hf'. injection Hf' as Hb. discriminate.
            -- rewrite TMap.gso in Hf' by exact Hne. rewrite TMap.gso in Hρ by exact Hne.
               exact (Hfr _ _ Hf' Hρ).
          * exact Herr.
        + (* response *)
          dependent destruction Hid.
          eexists. constructor.
          * eapply reach_snoc; [exact Hr | exact Hspec].
          * intros t' ts Hf'. destruct (Pos.eq_dec t' t) as [-> | Hne].
            -- rewrite TMap.gss in Hf'. injection Hf' as <-. apply id_done.
               apply in_or_app. right. left. reflexivity.
            -- rewrite TMap.gso in Hf' by exact Hne. apply id_ts_grow. exact (Hp _ _ Hf').
          * intros t' f' r Hin. apply in_or_app. left. exact (Hres _ _ _ Hin).
          * intros t' ts Hf'. destruct (Pos.eq_dec t' t) as [-> | Hne].
            -- exact (Hdom _ _ Hf).
            -- rewrite TMap.gso in Hf' by exact Hne. exact (Hdom _ _ Hf').
          * intros t' Hρ. apply Hent.
            inversion Hspec as [t0 v s0 e0 He Hnone | t0 v s0 l e0 He Hsnap]; subst;
              [pose proof (f_equal te_ev He) as Hev; discriminate Hev | exact Hρ].
          * intros t' f' Hf' Hρ. destruct (Pos.eq_dec t' t) as [-> | Hne].
            -- rewrite TMap.gss in Hf'. injection Hf' as Hb. crush_eq. discriminate.
            -- rewrite TMap.gso in Hf' by exact Hne. apply (Hfr _ _ Hf').
               inversion Hspec as [t0 v s0 e0 He Hnone | t0 v s0 l e0 He Hsnap]; subst;
                 [pose proof (f_equal te_ev He) as Hev; discriminate Hev | exact Hρ].
          * exact Herr.
      - (* no thread of [idImpl] has a silent step *)
        exfalso. destruct Htau as [ts1 ts2 Hf Hts Hc'].
        pose proof (id_ts_not_tau _ _ _ (ii_pool _ _ _ _ Hinv _ _ Hf)) as Hnt.
        destruct Hts. simpl in Hnt. discriminate.
      - (* an error *)
        exists evs. destruct Hinv as [Hr Hp Hres Hdom Hent Hfr Herr].
        destruct Herror as [t op s k Herr0].
        pose proof (Hp _ _ Hfind) as Hid. simpl in *.
        constructor.
        + exact Hr.
        + exact Hp.
        + intros t' f' r Hin. apply in_app_or in Hin. destruct Hin as [Hin | [Heq | [] ] ];
            [exact (Hres _ _ _ Hin) | discriminate Heq].
        + intros t' ts Hf'. rewrite count_inv_app, count_inv_err. specialize (Hdom _ _ Hf'). lia.
        + intros t' Hρ. rewrite count_inv_app, count_inv_err. specialize (Hent _ Hρ). lia.
        + intros t' f' Hf' Hρ. rewrite count_inv_app, count_inv_err. specialize (Hfr _ _ Hf' Hρ). lia.
        + intros f' Hin. apply in_app_or in Hin. destruct Hin as [Hin | [Heq | [] ] ].
          * destruct (Herr _ Hin) as (t' & [H' | [H1 H2] ]); exists t'; rewrite count_inv_app, count_inv_err;
              [left; lia | right; split; [lia | exact H2] ].
          * exists t. rewrite count_inv_app, count_inv_err.
            dependent destruction Hid.
            inversion Herr0 as [actor op0 s0 e0 Hout He | actor op0 s0 e0 Hdouble He]; subst.
            -- right. rewrite Nat.add_0_r. split; [exact (Hdom _ _ Hfind) |].
               pose proof (f_equal te_tid He) as Ht. simpl in Ht. subst actor. exact Hout.
            -- left. pose proof (f_equal te_tid He) as Ht. simpl in Ht. subst actor.
               rewrite Nat.add_0_r. exact (Hfr _ _ Hfind Hdouble).
    Qed.

    Lemma id_traces_inv x y :
      clos_refl_trans _ (@trace_step FS FS VS idImpl) x y ->
      (exists evs, id_inv (tc_trace x) (tc_state x) (tc_pool x) evs) ->
      exists evs, id_inv (tc_trace y) (tc_state y) (tc_pool y) evs.
    Proof.
      induction 1 as [x y Hs | x | x y z Hxy IHxy Hyz IHyz]; intros H.
      - exact (id_inv_step _ _ Hs H).
      - exact H.
      - apply IHyz, IHxy, H.
    Qed.

    Lemma strong_traces_inv tr :
      @ImplTraces FS FS VS idImpl ws_initial tr ->
      exists ρ c evs, id_inv tr ρ c evs.
    Proof.
      intros (ρ & c & Hsteps).
      destruct (id_traces_inv _ _ Hsteps) as [evs Hinv].
      - exists nil. exact id_inv_init.
      - exists ρ, c, evs. exact Hinv.
    Qed.

    (** The results in a trace of the strong specification form a chain. *)
    Theorem strong_traces_chain tr t1 v1 l1 t2 v2 l2 :
      @ImplTraces FS FS VS idImpl ws_initial tr ->
      In (TEvent {| te_tid := t1; te_ev := ResEv (write_snapshot v1) l1 |}) tr ->
      In (TEvent {| te_tid := t2; te_ev := ResEv (write_snapshot v2) l2 |}) tr ->
      incl l1 l2 \/ incl l2 l1.
    Proof.
      intros Htr H1 H2. destruct (strong_traces_inv _ Htr) as (ρ & c & evs & Hinv).
      apply (strong_results_chain D evs ρ t1 v1 l1 t2 v2 l2 (ii_reach _ _ _ _ Hinv)).
      - exact (ii_res _ _ _ _ Hinv _ _ _ H1).
      - exact (ii_res _ _ _ _ Hinv _ _ _ H2).
    Qed.

    (** An error marker needs a thread that invoked twice, or outside [D]. *)
    Theorem strong_traces_err tr f :
      @ImplTraces FS FS VS idImpl ws_initial tr -> In (TErr f) tr ->
      exists t, 2 <= count_inv t tr \/ (1 <= count_inv t tr /\ ~ ThreadDomain.contains D t).
    Proof.
      intros Htr Hin. destruct (strong_traces_inv _ Htr) as (ρ & c & evs & Hinv).
      exact (ii_err _ _ _ _ Hinv _ Hin).
    Qed.


    (** * Two incomparable singleton results *)

    Theorem two_singletons_not_strong (tr : Trace FS) (α β : tid) (a b : A) :
      a <> b ->
      ThreadDomain.contains D α -> ThreadDomain.contains D β ->
      (forall t, count_inv t tr <= 1) ->
      (forall t, 1 <= count_inv t tr -> t = α \/ t = β) ->
      In (TEvent {| te_tid := α; te_ev := ResEv (write_snapshot a) (a :: nil) |}) tr ->
      In (TEvent {| te_tid := β; te_ev := ResEv (write_snapshot b) (b :: nil) |}) tr ->
      ~ @ImplTracesClosed FS VS idImpl ws_initial tr.
    Proof.
      intros Hab Hα Hβ Hle1 Hinv H1 H2 [Htr | (p & f & tl & Hp & Heq) ].
      - destruct (strong_traces_chain _ α a (a :: nil) β b (b :: nil) Htr H1 H2) as [Hi | Hi].
        + specialize (Hi a (or_introl eq_refl)). destruct Hi as [Hi | [] ]. exact (Hab (eq_sym Hi)).
        + specialize (Hi b (or_introl eq_refl)). destruct Hi as [Hi | [] ]. exact (Hab Hi).
      - destruct (strong_traces_err _ f Hp) as (t & Ht).
        { apply in_or_app. right. left. reflexivity. }
        assert (Hle : count_inv t (p ++ TErr f :: nil) <= count_inv t tr).
        { rewrite Heq, !count_inv_app, count_inv_err. lia. }
        specialize (Hle1 t).
        destruct Ht as [Ht | [Ht Hout] ]; [lia |].
        destruct (Hinv t ltac:(lia)) as [-> | ->]; contradiction.
    Qed.

    (** The calls of [α] and [β] overlap. *)
    Definition sb_trace (α β : tid) (a b : A) : Trace FS :=
      TEvent {| te_tid := α; te_ev := InvEv (write_snapshot a) |} ::
      TEvent {| te_tid := β; te_ev := InvEv (write_snapshot b) |} ::
      TEvent {| te_tid := α; te_ev := ResEv (write_snapshot a) (a :: nil) |} ::
      TEvent {| te_tid := β; te_ev := ResEv (write_snapshot b) (b :: nil) |} :: nil.

    (** [β] invokes only after [α] has returned. *)
    Definition seq_trace (α β : tid) (a b : A) : Trace FS :=
      TEvent {| te_tid := α; te_ev := InvEv (write_snapshot a) |} ::
      TEvent {| te_tid := α; te_ev := ResEv (write_snapshot a) (a :: nil) |} ::
      TEvent {| te_tid := β; te_ev := InvEv (write_snapshot b) |} ::
      TEvent {| te_tid := β; te_ev := ResEv (write_snapshot b) (b :: nil) |} :: nil.

    Lemma count_inv_two (α β t : tid) :
      α <> β ->
      (if Pos.eqb t α then 1 else 0) + (if Pos.eqb t β then 1 else 0) <= 1 /\
      (1 <= (if Pos.eqb t α then 1 else 0) + (if Pos.eqb t β then 1 else 0) -> t = α \/ t = β).
    Proof.
      intros Hne. destruct (Pos.eqb_spec t α) as [Ha | Ha]; destruct (Pos.eqb_spec t β) as [Hb | Hb].
      - exfalso. apply Hne. congruence.
      - split; [lia | auto].
      - split; [lia | auto].
      - split; [lia | intros H; lia].
    Qed.

    Theorem sb_not_strong (α β : tid) (a b : A) :
      α <> β -> a <> b -> ThreadDomain.contains D α -> ThreadDomain.contains D β ->
      ~ @ImplTracesClosed FS VS idImpl ws_initial (sb_trace α β a b).
    Proof.
      intros Hne Hab Hα Hβ.
      assert (Hc : forall t, count_inv t (sb_trace α β a b) =
                (if Pos.eqb t α then 1 else 0) + (if Pos.eqb t β then 1 else 0)).
      { intros t. unfold count_inv. cbn [filter is_inv_of sb_trace te_ev te_tid].
        destruct (Pos.eqb t α), (Pos.eqb t β); reflexivity. }
      apply two_singletons_not_strong with (α := α) (β := β) (a := a) (b := b); auto.
      - intros t. rewrite Hc. apply (count_inv_two α β t Hne).
      - intros t. rewrite Hc. apply (count_inv_two α β t Hne).
      - right. right. left. reflexivity.
      - right. right. right. left. reflexivity.
    Qed.

    Theorem seq_not_strong (α β : tid) (a b : A) :
      α <> β -> a <> b -> ThreadDomain.contains D α -> ThreadDomain.contains D β ->
      ~ @ImplTracesClosed FS VS idImpl ws_initial (seq_trace α β a b).
    Proof.
      intros Hne Hab Hα Hβ.
      assert (Hc : forall t, count_inv t (seq_trace α β a b) =
                (if Pos.eqb t α then 1 else 0) + (if Pos.eqb t β then 1 else 0)).
      { intros t. unfold count_inv. cbn [filter is_inv_of seq_trace te_ev te_tid].
        destruct (Pos.eqb t α), (Pos.eqb t β); reflexivity. }
      apply two_singletons_not_strong with (α := α) (β := β) (a := a) (b := b); auto.
      - intros t. rewrite Hc. apply (count_inv_two α β t Hne).
      - intros t. rewrite Hc. apply (count_inv_two α β t Hne).
      - right. left. reflexivity.
      - right. right. right. left. reflexivity.
    Qed.

  End StrongTraces.

  (** * The strong specification implies the weak one *)

  Section StrongWeak.
    Context {A : Type}.
    Context (D : ThreadDomain.t).

    Notation FS := (@EWriteSnapshot A).
    Notation VS := (@VWriteSnapshot A D).
    Notation VW := (@VWeakWriteSnapshot A D).

    (** A thread with a pending call to the specification has its own value
        in the state. *)
    Definition pend_ok (ρ : WSState A) (c : @ThreadPoolState FS FS) : Prop :=
      forall t ts v, TMap.find t c = Some ts -> ts_pend ts = Some (write_snapshot v) ->
        @TMap.find A t ρ = Some v.

    (** The same configuration, over the weak specification. *)
    Definition cw (x : @TraceConfig FS FS VS) : @TraceConfig FS FS VW :=
      @mkTraceConfig FS FS VW (tc_trace x) (tc_state x) (tc_pool x).

    Lemma strong_weak_step x y :
      @trace_step FS FS VS idImpl x y -> pend_ok (tc_state x) (tc_pool x) ->
      @trace_step FS FS VW idImpl (cw x) (cw y) /\ pend_ok (tc_state y) (tc_pool y).
    Proof.
      intros Hstep Hok.
      destruct Hstep as [tr ρ c t f c' Hinvs | tr ρ c t f ret c' Hret | tr ρ c ev ρ' c' Hu
                        | tr ρ c t c' Htau | tr ρ c f ev ts Hfind Herror];
        unfold cw; cbn [tc_trace tc_state tc_pool] in *.
      - split; [apply TraceStepInv; exact Hinvs |].
        destruct Hinvs as [Hnone ->]. intros t' ts v Hf Hp.
        destruct (Pos.eq_dec t' t) as [-> | Hne].
        + rewrite TMap.gss in Hf. injection Hf as <-. discriminate Hp.
        + rewrite TMap.gso in Hf by exact Hne. exact (Hok _ _ _ Hf Hp).
      - split; [apply TraceStepRet; exact Hret |].
        destruct Hret as [_ ->]. intros t' ts v Hf Hp.
        destruct (Pos.eq_dec t' t) as [-> | Hne].
        + rewrite TMap.grs in Hf. discriminate.
        + rewrite TMap.gro in Hf by exact Hne. exact (Hok _ _ _ Hf Hp).
      - destruct Hu as [f0 ts1 ts2 Hf Hts Hc']. subst c'.
        destruct Hts as [t op k s1 s2 Hspec | t op ret k s1 s2 Hspec]; simpl in *.
        + (* invocation of the specification *)
          assert (Hw : Step VW {| te_tid := t; te_ev := InvEv op |} s1 s2).
          { apply strong_step_weak; [exact Hspec |].
            intros t0 v l He. pose proof (f_equal te_ev He) as Hev. discriminate Hev. }
          split.
          * apply TraceStepU with (ev := {| te_tid := t; te_ev := InvEv op |}).
            econstructor; [exact Hf | constructor; exact Hw | reflexivity].
          * inversion Hspec as [t0 v s0 e0 He Hnone | t0 v s0 l e0 He Hsnap]; subst;
              [| pose proof (f_equal te_ev He) as Hev; discriminate Hev].
            pose proof (f_equal te_tid He) as Ht0. pose proof (f_equal te_ev He) as Hev.
            simpl in Ht0, Hev. subst t0. injection Hev as Hv. subst op.
            intros t' ts v' Hf' Hp. destruct (Pos.eq_dec t' t) as [-> | Hne].
            -- rewrite TMap.gss in Hf'. injection Hf' as <-. simpl in Hp.
               injection Hp as ->. apply TMap.gss.
            -- rewrite TMap.gso in Hf' by exact Hne. rewrite TMap.gso by exact Hne.
               exact (Hok _ _ _ Hf' Hp).
        + (* response of the specification *)
          destruct op as [v].
          assert (Hown : @TMap.find A t s1 = Some v) by (exact (Hok _ _ _ Hf eq_refl)).
          assert (Hw : Step VW {| te_tid := t; te_ev := ResEv (write_snapshot v) ret |} s1 s2).
          { apply strong_step_weak; [exact Hspec |].
            intros t0 v0 l He. destruct (ws_res_event_inv _ _ _ _ _ _ He) as (<- & <- & _).
            exact Hown. }
          split.
          * apply TraceStepU with (ev := {| te_tid := t; te_ev := ResEv (write_snapshot v) ret |}).
            econstructor; [exact Hf | constructor; exact Hw | reflexivity].
          * destruct (strong_res_step _ _ _ _ _ Hspec) as [-> _].
            intros t' ts v' Hf' Hp. destruct (Pos.eq_dec t' t) as [-> | Hne].
            -- rewrite TMap.gss in Hf'. injection Hf' as <-. discriminate Hp.
            -- rewrite TMap.gso in Hf' by exact Hne. exact (Hok _ _ _ Hf' Hp).
      - split; [apply TraceStepTau with (t := t); exact Htau |].
        destruct Htau as [ts1 ts2 Hf Hts ->]. intros t' ts v Hf' Hp.
        destruct (Pos.eq_dec t' t) as [-> | Hne].
        + rewrite TMap.gss in Hf'. injection Hf' as <-. destruct Hts. simpl in Hp.
          exact (Hok _ _ _ Hf Hp).
        + rewrite TMap.gso in Hf' by exact Hne. exact (Hok _ _ _ Hf' Hp).
      - split; [| exact Hok].
        apply TraceStepError with (ev := ev) (ts := ts); [exact Hfind |].
        destruct Herror as [t op s k Herr0]. constructor. exact Herr0.
    Qed.

    Lemma strong_weak_steps x y :
      clos_refl_trans _ (@trace_step FS FS VS idImpl) x y -> pend_ok (tc_state x) (tc_pool x) ->
      clos_refl_trans _ (@trace_step FS FS VW idImpl) (cw x) (cw y) /\
      pend_ok (tc_state y) (tc_pool y).
    Proof.
      induction 1 as [x y Hs | x | x y z Hxy IHxy Hyz IHyz]; intros Hok.
      - destruct (strong_weak_step _ _ Hs Hok) as [Hw Hok']. split; [apply rt_step; exact Hw | exact Hok'].
      - split; [apply rt_refl | exact Hok].
      - destruct (IHxy Hok) as [H1 Hok1]. destruct (IHyz Hok1) as [H2 Hok2].
        split; [eapply rt_trans; eauto | exact Hok2].
    Qed.

    Lemma strong_traces_weak (ρ0 : WSState A) tr :
      @ImplTraces FS FS VS idImpl ρ0 tr -> @ImplTraces FS FS VW idImpl ρ0 tr.
    Proof.
      intros (ρ & c & Hsteps).
      destruct (strong_weak_steps _ _ Hsteps) as [Hw _].
      - intros t ts v Hf. rewrite TMap.gempty in Hf. discriminate.
      - exists ρ, c. exact Hw.
    Qed.

    Theorem strong_CompLin_weak {E : Op.t} {VE : @LTS E} (M : ModuleImpl E FS) σ0 (ρ0 : WSState A) :
      @CompLin E FS VE VS M σ0 ρ0 -> @CompLin E FS VE VW M σ0 ρ0.
    Proof.
      intros H tr Htr. destruct (H tr Htr) as [Hs | (p & f & tl & Hs & Heq) ].
      - left. exact (strong_traces_weak _ _ Hs).
      - right. exists p, f, tl. split; [exact (strong_traces_weak _ _ Hs) | exact Heq].
    Qed.

  End StrongWeak.

End WriteSnapshotTraces.
