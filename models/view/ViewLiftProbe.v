(** * ViewLift with probes

    [VLP P probe] is [VL P] in which an appended operation [o] with
    [probe o = Some q] also records an earlier timestamp [e], its probe.
    The timeline must already be the current state on [[e, w)], where [w]
    is the timestamp of [o] ([window]).  A later operation [m] of the
    same thread with [vl_dep P q m = true] must then be timestamped above
    [e] ([probe_ok]): the probe acts as a phantom [q] at [e].  Every other
    rule is that of [VL P]; the lifted state of [P] is kept unchanged
    ([pv]), and the probes are recorded beside it ([pp]).

    Use: a ticket lock implemented on TSO learns that it holds the lock
    at its last spin read, before the write that announces it.  A
    presentation of the lock whose acquire carries that read's timestamp
    as a probe keeps the lock's implementation proof pointwise
    ([examples/View/TicketTowerLockProbe.v]).  Clients use the lock
    without probes, with the acquire ordered before later data reads
    ([TicketTowerProbeSpecs.TLCp]).  [ViewLiftProbeSim] relates the two.

    Contents:
    - the lifted LTS [VLP], its projection to [VL P] ([pstep_vstep]);
    - [PInv]: invariants of reachable states that the simulation of
      [ViewLiftProbeSim] needs (each probe's window stays constant, and
      the appended operation took the state at the probe to the state at
      its own timestamp);
    - helpers for rely-guarantee proofs: step inversion, [PMove], and
      linearization points on an idle overlay ([vp_lp], [vp_lp_error]). *)

Require Import Stdlib.PArith.PArith.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Relations.Relation_Operators.
Require Import models.EffectSignatures.
Require Import LinCCAL.
Require Import LTS.
Require Import Lang.
Require Import Semantics.
Require Import models.simlin.AtomicLTS.
Require Import models.view.ViewLift.
Require Import models.view.ViewLiftRG.
Import ListNotations.

Module ViewLiftProbe.
  Import Reg LinCCALBase LTSSpec AtomicLTS ViewLift ViewLiftRG.

  Section Def.
    Context {E : Op.t} (P : @Params E) (probe : Sig.op E -> option (Sig.op E)).

    Record PState : Type := mkPS {
      pv : VState P;
      pp : tid -> list (Sig.op E * Time * Time);
    }.

    Definition push_probe (pp0 : tid -> list (Sig.op E * Time * Time)) (t : tid)
        (o : Sig.op E) (w e : Time) : tid -> list (Sig.op E * Time * Time) :=
      fun t' => if Pos.eqb t t' then (o, w, e) :: pp0 t' else pp0 t'.

    (** The probes of [t] that constrain a later [m] at [h]. *)
    Definition probe_ok (s : PState) (t : tid) (m : Sig.op E) (h : Time) : Prop :=
      forall o w e q, In (o, w, e) (pp s t) -> probe o = Some q -> vl_dep P q m = true -> Pos.lt e h.

    (** The timeline is the current state on [[e, h)]. *)
    Definition window (v : VState P) (e h : Time) : Prop :=
      Pos.lt e h /\ forall h', Pos.le e h' -> Pos.lt h' h -> vs_tl P v h' = cur P v.

    Definition probe_cond (v : VState P) (m : Sig.op E) (h : Time) (oe : option Time) : Prop :=
      match probe m, oe with
      | Some _, Some e => window v e h
      | None, None => True
      | _, _ => False
      end.

    Definition probe_upd (s : PState) (t : tid) (m : Sig.op E) (h : Time) (oe : option Time) :
        tid -> list (Sig.op E * Time * Time) :=
      match oe with
      | Some e => push_probe (pp s) t m h e
      | None => pp s
      end.

    Variant PStep : @ThreadEvent E -> PState -> PState -> Prop :=
    | pstep_inv t m s e
        (He : e = Build_ThreadEvent t (InvEv m)) :
        PStep e s s
    | pstep_retro t m r h s s' e
        (He : e = Build_ThreadEvent t (ResEv m r))
        (Hretro : vl_retro P m = true)
        (Hfloor : Pos.lt (vs_floor P (pv s)) h)
        (Hdep : dep_ok P (pv s) t m h)
        (Hprobe : probe_ok s t m h)
        (Hspec : vl_spec P (vs_tl P (pv s) h) t m r (vs_tl P (pv s) h))
        (Hupd : s' = mkPS (upd_retro P (pv s) t m h) (pp s)) :
        PStep e s s'
    | pstep_app t m r h st oe s s' e
        (He : e = Build_ThreadEvent t (ResEv m r))
        (Hretro : vl_retro P m = false)
        (Hhor : Pos.lt (vs_hor P (pv s)) h)
        (Hdep : dep_ok P (pv s) t m h)
        (Hprobe : probe_ok s t m h)
        (Hspec : vl_spec P (vs_tl P (pv s) h) t m r st)
        (Hwin : probe_cond (pv s) m h oe)
        (Hupd : s' = mkPS (upd_app P (pv s) t m h st) (probe_upd s t m h oe)) :
        PStep e s s'.

    Definition PError : @ThreadEvent E -> @AState E PState -> Prop :=
      AError (fun ev s => err_at P ev (cur P (pv s))).

    Definition VLP : @LTS E := VAE PStep PError.

    Definition pinit (s0 : vl_state P) : PState := mkPS (vinit P s0) (fun _ => []).

    (** ** Projection to [VL P] *)

    Lemma pstep_vstep ev s s' : PStep ev s s' -> VStep P ev (pv s) (pv s').
    Proof.
      intros Hs. destruct Hs as [t m s0 e He | t m r h s0 s1 e He Hr Hf Hd Hp Hsp Hu
                                | t m r h st oe s0 s1 e He Hr Hh Hd Hp Hsp Hw Hu]; subst.
      - eapply vstep_inv; reflexivity.
      - cbn [pv]. eapply vstep_retro; [reflexivity | exact Hr | exact Hf | exact Hd | exact Hsp | reflexivity].
      - cbn [pv]. eapply vstep_app; [reflexivity | exact Hr | exact Hh | exact Hd | exact Hsp | reflexivity].
    Qed.

    Lemma PStep_Inv ev s s' : PStep ev s s' -> Inv P (pv s) -> Inv P (pv s').
    Proof. intros Hs. exact (VStep_Inv P _ _ _ (pstep_vstep _ _ _ Hs)). Qed.

    (** ** Inversion of steps *)

    Lemma pstep_inv_same t (m : Sig.op E) s s' :
      PStep (Build_ThreadEvent t (InvEv m)) s s' -> s' = s.
    Proof. intros Hs. inversion Hs; subst; [reflexivity | discriminate | discriminate]. Qed.

    Lemma pstep_res_cases t (m : Sig.op E) (r : Sig.ar m) s s' :
      PStep (Build_ThreadEvent t (ResEv m r)) s s' ->
      (vl_retro P m = true /\ exists h, Pos.lt (vs_floor P (pv s)) h /\ dep_ok P (pv s) t m h /\
         probe_ok s t m h /\ vl_spec P (vs_tl P (pv s) h) t m r (vs_tl P (pv s) h) /\
         s' = mkPS (upd_retro P (pv s) t m h) (pp s)) \/
      (vl_retro P m = false /\ exists h st oe, Pos.lt (vs_hor P (pv s)) h /\ dep_ok P (pv s) t m h /\
         probe_ok s t m h /\ vl_spec P (vs_tl P (pv s) h) t m r st /\ probe_cond (pv s) m h oe /\
         s' = mkPS (upd_app P (pv s) t m h st) (probe_upd s t m h oe)).
    Proof.
      intros Hs. remember (Build_ThreadEvent t (ResEv m r)) as ev eqn:Hev.
      destruct Hs as [t1 m1 s1 e He | t1 m1 r1 h s1 s2 e He Hretro Hfloor Hdep Hprobe Hspec Hupd
                     | t1 m1 r1 h st oe s1 s2 e He Hretro Hhor Hdep Hprobe Hspec Hwin Hupd];
        rewrite He in Hev; [discriminate| |].
      - pose proof (f_equal te_tid Hev) as Ht. simpl in Ht. subst t1.
        pose proof (f_equal te_ev Hev) as Hr. simpl in Hr.
        assert (Hm : m1 = m) by (injection Hr; auto). subst m1.
        apply ResEvInversion in Hr. subst r1.
        left. split; [exact Hretro|]. exists h. auto.
      - pose proof (f_equal te_tid Hev) as Ht. simpl in Ht. subst t1.
        pose proof (f_equal te_ev Hev) as Hr. simpl in Hr.
        assert (Hm : m1 = m) by (injection Hr; auto). subst m1.
        apply ResEvInversion in Hr. subst r1.
        right. split; [exact Hretro|]. exists h, st, oe. auto 7.
    Qed.

    Lemma astep_inv_cases_p t (m : Sig.op E) (x y : State VLP) :
      Step VLP (Build_ThreadEvent t (InvEv m)) x y ->
      exists v, x = Idle v /\ y = Pending v t m.
    Proof.
      intros Hs. remember (Build_ThreadEvent t (InvEv m)) as ev eqn:Hev.
      destruct Hs as [t1 m1 s1 s2 Hs | t1 m1 r1 s1 s2 Hs]; [|discriminate].
      injection Hev as -> ->. apply pstep_inv_same in Hs. subst s2. eauto.
    Qed.

    Lemma astep_res_cases_p t (m : Sig.op E) (r : Sig.ar m) (x y : State VLP) :
      Step VLP (Build_ThreadEvent t (ResEv m r)) x y ->
      exists v v', x = Pending v t m /\ y = Idle v' /\
        PStep (Build_ThreadEvent t (ResEv m r)) v v'.
    Proof.
      intros Hs. remember (Build_ThreadEvent t (ResEv m r)) as ev eqn:Hev.
      destruct Hs as [t1 m1 s1 s2 Hs | t1 m1 r1 s1 s2 Hs]; [discriminate|].
      pose proof (f_equal te_tid Hev) as Ht. simpl in Ht. subst t1.
      pose proof (f_equal te_ev Hev) as Hr. simpl in Hr.
      assert (Hm : m1 = m) by (injection Hr; auto). subst m1.
      apply ResEvInversion in Hr. subst r1.
      exists s1, s2. auto.
    Qed.

    Lemma push_probe_In pp0 t o w e t' o' w' e' :
      In (o', w', e') (push_probe pp0 t o w e t') ->
      (t = t' /\ o' = o /\ w' = w /\ e' = e) \/ In (o', w', e') (pp0 t').
    Proof.
      unfold push_probe. destruct (Pos.eqb t t') eqn:Hb; [|auto].
      apply Pos.eqb_eq in Hb. intros [H | H]; [left | right; exact H].
      inversion H; subst; auto.
    Qed.

    Lemma push_probe_other pp0 t o w e t' : t <> t' -> push_probe pp0 t o w e t' = pp0 t'.
    Proof.
      intros Hne. unfold push_probe. destruct (Pos.eqb t t') eqn:Hb; [|reflexivity].
      apply Pos.eqb_eq in Hb. contradiction.
    Qed.

    Lemma push_probe_self pp0 t o w e : push_probe pp0 t o w e t = (o, w, e) :: pp0 t.
    Proof. unfold push_probe. rewrite Pos.eqb_refl. reflexivity. Qed.

    Lemma probe_upd_mono s t m h oe t' x :
      In x (pp s t') -> In x (probe_upd s t m h oe t').
    Proof.
      intros Hin. unfold probe_upd. destruct oe as [e|]; [|exact Hin].
      unfold push_probe. destruct (Pos.eqb t t'); [right|]; exact Hin.
    Qed.

    Lemma probe_upd_other s t m h oe t' : t <> t' -> probe_upd s t m h oe t' = pp s t'.
    Proof. intros Hne. unfold probe_upd. destruct oe; [apply push_probe_other; exact Hne | reflexivity]. Qed.

    (** ** Moves of one thread *)

    Definition PMove (t : tid) (x y : PState) : Prop :=
      y = x \/ exists m (r : Sig.ar m), PStep (Build_ThreadEvent t (ResEv m r)) x y.

    Lemma pmove_refl t x : PMove t x x.
    Proof. left. reflexivity. Qed.

    Lemma pmove_step t m (r : Sig.ar m) x y :
      PStep (Build_ThreadEvent t (ResEv m r)) x y -> PMove t x y.
    Proof. intros Hs. right. exists m, r. exact Hs. Qed.

    Lemma pmove_vlmove t x y : PMove t x y -> VLMove P t (pv x) (pv y).
    Proof.
      intros [-> | (m & r & Hs)]; [apply vlmove_refl|].
      exact (vlmove_step P t m r _ _ (pstep_vstep _ _ _ Hs)).
    Qed.

    Lemma pmove_pp t1 t x y : t1 <> t -> PMove t1 x y -> pp y t = pp x t.
    Proof.
      intros Hne [-> | (m & r & Hs)]; [reflexivity|].
      destruct (pstep_res_cases t1 m r x y Hs)
        as [ (_ & h & _ & _ & _ & _ & ->) | (_ & h & st & oe & _ & _ & _ & _ & _ & ->)];
        [reflexivity|].
      change (probe_upd x t1 m h oe t = pp x t). apply probe_upd_other. exact Hne.
    Qed.

    Lemma pmove_inv t x y : PMove t x y -> Inv P (pv x) -> Inv P (pv y).
    Proof. intros Hm. exact (vlmove_inv P t _ _ (pmove_vlmove _ _ _ Hm)). Qed.

    (** ** Invariants of reachable states *)

    (** For each probe [(o, w, e)] of [t]: [o] was appended at [w] by [t],
        the timeline is constant on [[e, w)], and [o] took the state at [e]
        to the state at [w].  The stamps of probes are distinct, and every
        appended operation with a probe has one. *)
    Record PInv (s : PState) : Prop := {
      pi_inv : Inv P (pv s);
      pi_past : forall t o w e, In (o, w, e) (pp s t) -> In (o, w) (vs_past P (pv s) t);
      pi_probe : forall t o w e, In (o, w, e) (pp s t) -> exists q, probe o = Some q;
      pi_lt : forall t o w e, In (o, w, e) (pp s t) -> Pos.lt e w;
      pi_const : forall t o w e, In (o, w, e) (pp s t) ->
        forall h', Pos.le e h' -> Pos.lt h' w -> vs_tl P (pv s) h' = vs_tl P (pv s) e;
      pi_spec : forall t o w e, In (o, w, e) (pp s t) ->
        exists t0 r0, vl_spec P (vs_tl P (pv s) e) t0 o r0 (vs_tl P (pv s) w);
      pi_uniq : forall t o w e o' e', In (o, w, e) (pp s t) -> In (o', w, e') (pp s t) -> o' = o /\ e' = e;
      pi_has : forall t o w q, In (o, w) (vs_past P (pv s) t) -> vl_retro P o = false ->
        probe o = Some q -> exists e, In (o, w, e) (pp s t);
    }.

    Lemma PInv_init s0 : PInv (pinit s0).
    Proof.
      constructor; simpl; try (intros; contradiction).
      apply Inv_init.
    Qed.

    Lemma tl_write_below (tl : Time -> vl_state P) h st h' :
      Pos.lt h' h -> tl_write P tl h st h' = tl h'.
    Proof.
      intros Hlt. unfold tl_write. destruct (Pos.leb h h') eqn:Hb; [|reflexivity].
      apply Pos.leb_le in Hb. exfalso. apply (Pos.lt_irrefl h'). eapply Pos.lt_le_trans; eauto.
    Qed.

    Lemma tl_write_at (tl : Time -> vl_state P) h st : tl_write P tl h st h = st.
    Proof. unfold tl_write. rewrite Pos.leb_refl. reflexivity. Qed.

    Lemma vs_tl_app v t m h st : vs_tl P (upd_app P v t m h st) = tl_write P (vs_tl P v) h st.
    Proof. reflexivity. Qed.

    Lemma vs_tl_retro v t m h : vs_tl P (upd_retro P v t m h) = vs_tl P v.
    Proof. reflexivity. Qed.

    Lemma vs_past_app v t m h st : vs_past P (upd_app P v t m h st) = push_past (vs_past P v) t m h.
    Proof. reflexivity. Qed.

    Lemma vs_past_retro v t m h : vs_past P (upd_retro P v t m h) = push_past (vs_past P v) t m h.
    Proof. reflexivity. Qed.

    Lemma In_push_past_mono (past : tid -> list (Sig.op E * Time)) t m h t' x :
      In x (past t') -> In x (push_past past t m h t').
    Proof. intros Hin. unfold push_past. destruct (Pos.eqb t t'); [right|]; exact Hin. Qed.

    Lemma PStep_PInv ev s s' : PStep ev s s' -> PInv s -> PInv s'.
    Proof.
      intros Hs HI. pose proof (PStep_Inv _ _ _ Hs (pi_inv _ HI)) as HIv'.
      destruct Hs as [t m s0 e He | t m r h s0 s1 e He Hretro Hfloor Hdep Hprobe Hspec Hupd
                     | t m r h st oe s0 s1 e He Hretro Hhor Hdep Hprobe Hspec Hwin Hupd];
        subst; [exact HI | |].
      - (* retroactive: the timeline and the probes are unchanged *)
        cbn [pv pp] in HIv' |- *.
        destruct HI as [Hi Hpa Hpr Hlt Hc Hsp Hu Hh]. constructor; cbn [pv pp].
        + exact HIv'.
        + intros t' o w e' Hin. rewrite vs_past_retro. apply In_push_past_mono. exact (Hpa t' o w e' Hin).
        + exact Hpr.
        + exact Hlt.
        + rewrite !vs_tl_retro. exact Hc.
        + rewrite !vs_tl_retro. exact Hsp.
        + exact Hu.
        + intros t' o w q Hin Hr Hq. rewrite vs_past_retro in Hin.
          apply push_past_In in Hin as [(-> & -> & ->) | Hin].
          * congruence.
          * exact (Hh t' o w q Hin Hr Hq).
      - (* appended at h: the old timeline below h is unchanged *)
        cbn [pv pp] in HIv' |- *.
        destruct HI as [Hi Hpa Hpr Hlt Hc Hsp Hu Hh].
        assert (Hwlt : forall t' o w e', In (o, w, e') (pp s0 t') -> Pos.lt w h).
        { intros t' o w e' Hin. eapply Pos.le_lt_trans; [|exact Hhor].
          exact (inv_past _ _ Hi _ _ _ (Hpa _ _ _ _ Hin)). }
        assert (Hnew : forall t' o w e', In (o, w, e') (probe_upd s0 t m h oe t') ->
                  (t' = t /\ o = m /\ w = h /\ oe = Some e') \/ In (o, w, e') (pp s0 t')).
        { intros t' o w e' Hin. unfold probe_upd in Hin. destruct oe as [e0|]; [|right; exact Hin].
          apply push_probe_In in Hin as [(-> & -> & -> & ->) | Hin]; [left; auto | right; exact Hin]. }
        unfold probe_cond in Hwin.
        constructor; cbn [pv pp].
        + exact HIv'.
        + intros t' o w e' Hin. rewrite vs_past_app.
          destruct (Hnew _ _ _ _ Hin) as [(-> & -> & -> & _) | Hin'].
          * rewrite push_past_self. left. reflexivity.
          * apply In_push_past_mono. exact (Hpa _ _ _ _ Hin').
        + intros t' o w e' Hin. destruct (Hnew _ _ _ _ Hin) as [(-> & -> & -> & ->) | Hin'].
          * destruct (probe m) as [q|]; [exists q; reflexivity | contradiction].
          * exact (Hpr _ _ _ _ Hin').
        + intros t' o w e' Hin. destruct (Hnew _ _ _ _ Hin) as [(-> & -> & -> & ->) | Hin'].
          * destruct (probe m); [exact (proj1 Hwin) | contradiction].
          * exact (Hlt _ _ _ _ Hin').
        + intros t' o w e' Hin h' Hle Hlt'. rewrite vs_tl_app.
          destruct (Hnew _ _ _ _ Hin) as [(-> & -> & -> & ->) | Hin'].
          * destruct (probe m); [|contradiction]. destruct Hwin as [Hew Hwin].
            rewrite (tl_write_below _ _ _ h' Hlt'), (tl_write_below _ _ _ e' Hew).
            rewrite (Hwin h' Hle Hlt'), (Hwin e' (Pos.le_refl _) Hew). reflexivity.
          * pose proof (Hwlt _ _ _ _ Hin') as Hw.
            pose proof (Hlt _ _ _ _ Hin') as Hew.
            rewrite (tl_write_below _ _ _ h' (Pos.lt_trans _ _ _ Hlt' Hw)).
            rewrite (tl_write_below _ _ _ e' (Pos.lt_trans _ _ _ Hew Hw)).
            exact (Hc _ _ _ _ Hin' h' Hle Hlt').
        + intros t' o w e' Hin. rewrite !vs_tl_app.
          destruct (Hnew _ _ _ _ Hin) as [(-> & -> & -> & ->) | Hin'].
          * destruct (probe m); [|contradiction]. destruct Hwin as [Hew Hwin].
            exists t, r. rewrite (tl_write_below _ _ _ e' Hew), tl_write_at.
            rewrite (Hwin e' (Pos.le_refl _) Hew).
            rewrite <- (tl_above P (pv s0) h Hi (Pos.lt_le_incl _ _ Hhor)). exact Hspec.
          * destruct (Hsp _ _ _ _ Hin') as (t0 & r0 & Hs0). exists t0, r0.
            pose proof (Hwlt _ _ _ _ Hin') as Hw.
            pose proof (Hlt _ _ _ _ Hin') as Hew.
            rewrite (tl_write_below _ _ _ w Hw), (tl_write_below _ _ _ e' (Pos.lt_trans _ _ _ Hew Hw)).
            exact Hs0.
        + intros t' o w e' o' e'' Hin1 Hin2.
          destruct (Hnew _ _ _ _ Hin1) as [(Ht1 & Ho1 & Hw1 & H1) | Hin1'];
          destruct (Hnew _ _ _ _ Hin2) as [(Ht2 & Ho2 & Hw2 & H2) | Hin2'].
          * rewrite H1 in H2. injection H2 as He. split; congruence.
          * exfalso. pose proof (Hwlt _ _ _ _ Hin2') as Hlt'. rewrite Hw1 in Hlt'. exact (Pos.lt_irrefl _ Hlt').
          * exfalso. pose proof (Hwlt _ _ _ _ Hin1') as Hlt'. rewrite Hw2 in Hlt'. exact (Pos.lt_irrefl _ Hlt').
          * exact (Hu _ _ _ _ _ _ Hin1' Hin2').
        + intros t' o w q Hin Hr Hq. rewrite vs_past_app in Hin.
          apply push_past_In in Hin as [(-> & -> & ->) | Hin].
          * rewrite Hq in Hwin. destruct oe as [e0|]; [|contradiction].
            exists e0. unfold probe_upd. rewrite push_probe_self. left. reflexivity.
          * destruct (Hh t' o w q Hin Hr Hq) as (e0 & He0). exists e0. apply probe_upd_mono. exact He0.
    Qed.

    Definition APInv (x : @AState E PState) : Prop := PInv (state x).

    Lemma AStep_APInv ev x x' : Step VLP ev x x' -> APInv x -> APInv x'.
    Proof.
      intros Hs. destruct Hs as [t op s1 s2 Hstep | t op r s1 s2 Hstep]; unfold APInv; simpl;
        apply PStep_PInv with (1 := Hstep).
    Qed.
  End Def.

  (** ** Linearization points on an idle overlay *)

  Section LP.
    Context {F : Op.t} (Q : @Params F) (probe : Sig.op F -> option (Sig.op F)).

    Lemma vp_lp (w w' : PState Q) t (f : Sig.op F) (r : Sig.ar f) (pi : tmap (@Semantics.LinState F)) :
      TMap.find t pi = Some (Semantics.ls_inv f) ->
      PStep Q probe (Build_ThreadEvent t (ResEv f r)) w w' ->
      @Semantics.poss_steps F (VLP Q probe) (@Semantics.PossOk F (VLP Q probe) (Idle w) pi)
        (@Semantics.PossOk F (VLP Q probe) (Idle w') (TMap.add t (Semantics.ls_linr f r) (TMap.add t (Semantics.ls_lini f) pi))).
    Proof.
      intros Hpi Hs.
      eapply rt_trans; apply rt_step.
      - apply Semantics.ps_inv; [| exact Hpi].
        exact (step_inv (PStep Q probe) t f w w (pstep_inv Q probe t f w _ eq_refl)).
      - apply Semantics.ps_ret; [| apply TMap.gss].
        exact (step_res (PStep Q probe) t f r w w' Hs).
    Qed.

    Lemma vp_lp_error (w : PState Q) t (f : Sig.op F) pi :
      TMap.find t pi = Some (Semantics.ls_inv f) -> vl_err Q t f (cur Q (pv Q w)) ->
      @Semantics.poss_steps F (VLP Q probe) (@Semantics.PossOk F (VLP Q probe) (Idle w) pi) Semantics.PossError.
    Proof.
      intros Hpi He. apply rt_step. eapply Semantics.ps_error; [| exact Hpi].
      constructor. exact He.
    Qed.
  End LP.
End ViewLiftProbe.
