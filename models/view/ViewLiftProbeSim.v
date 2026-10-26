(** * Probes are only a presentation: [VLP P probe] and [VL Pplus] simulate each other

    [Pplus] is [P] with the probes folded into the dependency table: a
    later [m] depends on [o] when it depends on [o] or on [o]'s probe
    ([Pplus]).  The two LTSs simulate each other, so a client's proof
    transfers between them in both directions
    ([UnderlayRefinement.cal_refine]): they are two presentations of one
    object.  [probe_sim] assumes four conditions on [P] and [probe]:

    - ([Hnosync]) there are no synchronizing operations;
    - ([Hprobe_app]) only appended operations have probes;
    - (commutation, [Hcomm]) if [m] depends on the probe of [o] but not
      on [o] ([relaxed o m]), then [m] is retroactive and a result that
      [m] may return before [o] it may also return after [o];
    - (closure, [Hclosed]) a retroactive operation that depends on such
      an [m] depends on [o] or on its probe.

    [plus_sim] assumes none.

    [probe_sim]: [VLP P probe] is simulated by [VL Pplus].  This is the
    direction used to compose: a client proved against [VL Pplus] runs
    over [VLP P probe] ([UnderlayRefinement.cal_refine]).  The construction
    stretches the timestamps by [f h = 2^h].  An operation keeps its
    timestamp [h] as [f h], except a read [m] that is relaxed for some
    probed [(o, w, e)] of its thread with [h <= w]: it moves to
    [f W + (h - e)] for the window with the largest [W].  That position
    lies between [f W] and [f (W + 1)], where the stretched timeline holds
    the state right after [o]; the read's result is unchanged by the
    window's constancy and commutation.  The stretching leaves room for
    every read that may move: a window [(e, W]] holds fewer than [2^W]
    timestamps.

    [plus_sim]: [VL Pplus] is simulated by [VLP P probe], taking the
    horizon as the probe.

    [examples/View/TicketTowerProbeSpecs.v] instantiates both for the
    ticket lock. *)

Require Import Stdlib.PArith.PArith.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.micromega.Lia.
Require Import models.EffectSignatures.
Require Import LinCCAL.
Require Import LTS.
Require Import Lang.
Require Import Semantics.
Require Import models.simlin.AtomicLTS.
Require Import models.view.UnderlayRefinement.
Require Import models.view.ViewLift.
Require Import models.view.ViewLiftRG.
Require Import models.view.ViewLiftProbe.
Import ListNotations.

Module ViewLiftProbeSim.
  Import Reg LinCCALBase LTSSpec AtomicLTS ViewLift ViewLiftRG ViewLiftProbe.
  Local Open Scope positive_scope.

  (** ** Stretching the timestamps *)

  Lemma pos_le_gt (a b : positive) : Pos.le a b \/ Pos.lt b a.
  Proof. lia. Qed.

  Definition f (h : Time) : Time := Pos.pow 2 h.
  Definition g (h : Time) : Time := Pos.pred (Pos.size h).

  Lemma f_succ h : f (Pos.succ h) = xO (f h).
  Proof. unfold f. rewrite Pos.pow_succ_r. reflexivity. Qed.

  Lemma f_lt_succ h : Pos.lt (f h) (f (Pos.succ h)).
  Proof. rewrite f_succ, <- Pos.add_diag. apply Pos.lt_add_r. Qed.

  Lemma f_lt a b : Pos.lt a b -> Pos.lt (f a) (f b).
  Proof.
    revert b. apply (Pos.lt_ind (fun b => Pos.lt (f a) (f b)) a).
    - apply f_lt_succ.
    - intros m _ IH. eapply Pos.lt_trans; [exact IH | apply f_lt_succ].
  Qed.

  Lemma f_le a b : Pos.le a b -> Pos.le (f a) (f b).
  Proof.
    intros H. destruct (Pos.lt_total a b) as [Hl | [-> | Hl]].
    - apply Pos.lt_le_incl, f_lt, Hl.
    - apply Pos.le_refl.
    - exfalso. apply (Pos.lt_irrefl a). eapply Pos.le_lt_trans; eauto.
  Qed.

  Lemma f_lt_inv a b : Pos.lt (f a) (f b) -> Pos.lt a b.
  Proof.
    intros H. destruct (Pos.lt_total a b) as [Hl | [-> | Hl]]; [exact Hl | |].
    - exfalso. exact (Pos.lt_irrefl _ H).
    - exfalso. pose proof (f_lt _ _ Hl). apply (Pos.lt_irrefl (f a)). eapply Pos.lt_trans; eauto.
  Qed.

  Lemma lt_f h : Pos.lt h (f h).
  Proof.
    induction h as [|h IH] using Pos.peano_ind; [reflexivity|].
    rewrite f_succ, <- Pos.add_diag. lia.
  Qed.

  Lemma f_ge2 h : Pos.le 2 (f h).
  Proof. pose proof (lt_f h). destruct (Pos.eq_dec h 1) as [-> | Hh]; [apply Pos.le_refl | lia]. Qed.

  Lemma size_f h : Pos.size (f h) = Pos.succ h.
  Proof.
    induction h as [|h IH] using Pos.peano_ind; [reflexivity|].
    rewrite f_succ. simpl. rewrite IH. reflexivity.
  Qed.

  Lemma g_f h : g (f h) = h.
  Proof. unfold g. rewrite size_f. apply Pos.pred_succ. Qed.

  Lemma g_1 : g 1 = 1.
  Proof. reflexivity. Qed.

  Lemma g_spec p : Pos.le 2 p -> Pos.le (f (g p)) p /\ Pos.lt p (f (Pos.succ (g p))).
  Proof.
    intros H2. unfold g.
    assert (Hs : Pos.succ (Pos.pred (Pos.size p)) = Pos.size p).
    { apply Pos.succ_pred. destruct p as [p|p|]; simpl; try apply Pos.succ_not_1.
      exfalso. lia. }
    rewrite Hs. split.
    - pose proof (Pos.size_le p) as Hle. rewrite <- Hs in Hle. fold (f (Pos.pred (Pos.size p))) in Hle.
      rewrite f_succ in Hle. exact Hle.
    - exact (Pos.size_gt p).
  Qed.

  Lemma g_range k p : Pos.le (f k) p -> Pos.lt p (f (Pos.succ k)) -> g p = k.
  Proof.
    intros H1 H2. assert (H2p : Pos.le 2 p) by (pose proof (f_ge2 k); lia).
    destruct (g_spec p H2p) as [A B].
    pose proof (f_lt_inv _ _ (Pos.le_lt_trans _ _ _ A H2)) as C.
    pose proof (f_lt_inv _ _ (Pos.le_lt_trans _ _ _ H1 B)) as D.
    lia.
  Qed.

  Lemma g_mono a b : Pos.le a b -> Pos.le (g a) (g b).
  Proof.
    intros H. destruct (Pos.eq_dec a 1) as [-> | Ha]; [rewrite g_1; apply Pos.le_1_l|].
    assert (H2a : Pos.le 2 a) by lia. assert (H2b : Pos.le 2 b) by lia.
    destruct (g_spec a H2a) as [A _]. destruct (g_spec b H2b) as [_ B].
    pose proof (f_lt_inv _ _ (Pos.le_lt_trans _ _ _ (Pos.le_trans _ _ _ A H) B)). lia.
  Qed.

  Lemma galois w p : Pos.le 2 w -> (Pos.le (f w) p <-> Pos.le w (g p)).
  Proof.
    intros Hw. split; intros H.
    - assert (H2p : Pos.le 2 p) by (pose proof (f_ge2 w); lia).
      destruct (g_spec p H2p) as [_ B].
      pose proof (f_lt_inv _ _ (Pos.le_lt_trans _ _ _ H B)). lia.
    - destruct (Pos.eq_dec p 1) as [-> | Hp]; [rewrite g_1 in H; lia|].
      assert (H2p : Pos.le 2 p) by lia. destruct (g_spec p H2p) as [A _].
      eapply Pos.le_trans; [apply f_le, H | exact A].
  Qed.

  Lemma win_bounds W e h : Pos.lt e h -> Pos.le h W ->
    Pos.lt (f W) (f W + (h - e)) /\ Pos.lt (f W + (h - e)) (f (Pos.succ W)).
  Proof.
    intros H1 H2. pose proof (lt_f W). rewrite f_succ, <- Pos.add_diag. lia.
  Qed.

  Lemma g_win W e h : Pos.lt e h -> Pos.le h W -> g (f W + (h - e)) = W.
  Proof. intros H1 H2. destruct (win_bounds W e h H1 H2). apply g_range; lia. Qed.

  Lemma g_max a b : g (Pos.max a b) = Pos.max (g a) (g b).
  Proof.
    destruct (pos_le_gt a b) as [H | H].
    - rewrite (Pos.max_r _ _ H), (Pos.max_r _ _ (g_mono _ _ H)). reflexivity.
    - apply Pos.lt_le_incl in H.
      rewrite (Pos.max_l _ _ H), (Pos.max_l _ _ (g_mono _ _ H)). reflexivity.
  Qed.

  Lemma Forall2_In_l {A B} (R : A -> B -> Prop) la lb a :
    Forall2 R la lb -> In a la -> exists b, In b lb /\ R a b.
  Proof.
    induction 1 as [|a0 b0 la0 lb0 Hab Hrest IH]; [intros []|].
    intros [-> | Hin]; [exists b0; split; [left; reflexivity | exact Hab]|].
    destruct (IH Hin) as (b & Hb & HR). exists b. split; [right; exact Hb | exact HR].
  Qed.

  Lemma Forall2_In_r {A B} (R : A -> B -> Prop) la lb b :
    Forall2 R la lb -> In b lb -> exists a, In a la /\ R a b.
  Proof.
    induction 1 as [|a0 b0 la0 lb0 Hab Hrest IH]; [intros []|].
    intros [-> | Hin]; [exists a0; split; [left; reflexivity | exact Hab]|].
    destruct (IH Hin) as (a & Ha & HR). exists a. split; [right; exact Ha | exact HR].
  Qed.

  Section Sim.
    Context {E : Op.t} (P : @Params E) (probe : Sig.op E -> option (Sig.op E)).

    Definition Pplus : @Params E := {|
      vl_state := vl_state P;
      vl_spec := vl_spec P;
      vl_err := vl_err P;
      vl_retro := vl_retro P;
      vl_dep := fun o m => vl_dep P o m || match probe o with Some q => vl_dep P q m | None => false end;
      vl_sync := vl_sync P;
    |}.

    Definition relaxed (o m : Sig.op E) : bool :=
      match probe o with Some q => vl_dep P q m && negb (vl_dep P o m) | None => false end.

    Lemma relaxed_spec o m : relaxed o m = true ->
      exists q, probe o = Some q /\ vl_dep P q m = true /\ vl_dep P o m = false.
    Proof.
      unfold relaxed. destruct (probe o) as [q|]; [|discriminate].
      intros H. apply andb_true_iff in H as [H1 H2]. apply negb_true_iff in H2. eauto.
    Qed.

    (** The window with the largest [W] among the probes [(o, W, e)] with
        [relaxed o m] and [h <= W]. *)
    Fixpoint maxwin (m : Sig.op E) (h : Time) (l : list (Sig.op E * Time * Time)) : option (Time * Time) :=
      match l with
      | [] => None
      | (o, w, e) :: l' =>
          let r := maxwin m h l' in
          if relaxed o m && Pos.leb h w then
            match r with
            | Some (w', e') => if Pos.ltb w w' then r else Some (w, e)
            | None => Some (w, e)
            end
          else r
      end.

    Lemma maxwin_some m h l W e : maxwin m h l = Some (W, e) ->
      (exists o, In (o, W, e) l /\ relaxed o m = true /\ Pos.le h W) /\
      (forall o w e', In (o, w, e') l -> relaxed o m = true -> Pos.le h w -> Pos.le w W).
    Proof.
      revert W e. induction l as [|[[o w] e0] l IH]; intros W e Hm; [discriminate|].
      simpl in Hm. destruct (relaxed o m && Pos.leb h w) eqn:Hc.
      - apply andb_true_iff in Hc as [Hr Hle]. apply Pos.leb_le in Hle.
        destruct (maxwin m h l) as [[w' e']|] eqn:Hl.
        + destruct (IH w' e' eq_refl) as ((o' & Hin' & Hr' & Hle') & Hmax).
          destruct (Pos.ltb w w') eqn:Hlt.
          * injection Hm as <- <-. apply Pos.ltb_lt in Hlt. split.
            -- exists o'. split; [right; exact Hin' | split; assumption].
            -- intros o2 w2 e2 [Heq | Hin] Hr2 Hle2; [injection Heq as <- <- <-; lia|].
               exact (Hmax _ _ _ Hin Hr2 Hle2).
          * injection Hm as <- <-. apply Pos.ltb_ge in Hlt. split.
            -- exists o. split; [left; reflexivity | split; assumption].
            -- intros o2 w2 e2 [Heq | Hin] Hr2 Hle2; [injection Heq as <- <- <-; lia|].
               pose proof (Hmax _ _ _ Hin Hr2 Hle2). lia.
        + injection Hm as <- <-. split.
          * exists o. split; [left; reflexivity | split; assumption].
          * intros o2 w2 e2 [Heq | Hin] Hr2 Hle2; [injection Heq as <- <- <-; lia|].
            exfalso. clear IH. induction l as [|[[o3 w3] e3] l IHl]; [contradiction|].
            simpl in Hl. destruct (relaxed o3 m && Pos.leb h w3) eqn:Hc3.
            -- destruct (maxwin m h l) as [[? ?]|]; [destruct (Pos.ltb w3 _)|]; discriminate.
            -- destruct Hin as [Heq | Hin]; [|exact (IHl Hl Hin)].
               injection Heq as -> -> ->. rewrite Hr2 in Hc3. apply Pos.leb_le in Hle2.
               rewrite Hle2 in Hc3. discriminate.
      - destruct (IH W e Hm) as ((o' & Hin' & Hr' & Hle') & Hmax). split.
        + exists o'. split; [right; exact Hin' | split; assumption].
        + intros o2 w2 e2 [Heq | Hin] Hr2 Hle2; [|exact (Hmax _ _ _ Hin Hr2 Hle2)].
          injection Heq as -> -> ->. rewrite Hr2 in Hc. apply Pos.leb_le in Hle2.
          rewrite Hle2 in Hc. discriminate.
    Qed.

    Lemma maxwin_none m h l : maxwin m h l = None ->
      forall o w e, In (o, w, e) l -> relaxed o m = true -> Pos.le h w -> False.
    Proof.
      induction l as [|[[o0 w0] e0] l IH]; intros Hm o w e Hin Hr Hle; [contradiction|].
      simpl in Hm. destruct (relaxed o0 m && Pos.leb h w0) eqn:Hc.
      - destruct (maxwin m h l) as [[? ?]|]; [destruct (Pos.ltb w0 _)|]; discriminate.
      - destruct Hin as [Heq | Hin]; [|exact (IH Hm _ _ _ Hin Hr Hle)].
        injection Heq as -> -> ->. rewrite Hr in Hc. apply Pos.leb_le in Hle. rewrite Hle in Hc. discriminate.
    Qed.

    (** The stretched timestamp of an operation at [h], given its thread's probes. *)
    Definition ystamp (m : Sig.op E) (h : Time) (l : list (Sig.op E * Time * Time)) : Time :=
      if vl_retro P m then
        match maxwin m h l with Some (W, e) => f W + (h - e) | None => f h end
      else f h.

    (** A stretched entry of a past: kept at [f h], or moved into a window. *)
    Definition EntryOK (l : list (Sig.op E * Time * Time)) (o : Sig.op E) (ho hy : Time) : Prop :=
      hy = f ho \/
      (vl_retro P o = true /\ exists ow W e, In (ow, W, e) l /\ relaxed ow o = true /\
         Pos.lt e ho /\ Pos.le ho W /\ hy = f W + (ho - e)).

    Lemma EntryOK_mono (l l' : list (Sig.op E * Time * Time)) o ho hy :
      (forall x, In x l -> In x l') -> EntryOK l o ho hy -> EntryOK l' o ho hy.
    Proof.
      intros Hsub [H | (Hr & ow & W & e & Hin & H)]; [left; exact H | right].
      split; [exact Hr|]. exists ow, W, e. split; [apply Hsub; exact Hin | exact H].
    Qed.

    Definition PastOK (l : list (Sig.op E * Time * Time)) (py px : list (Sig.op E * Time)) : Prop :=
      Forall2 (fun a b => fst a = fst b /\ EntryOK l (fst b) (snd b) (snd a)) py px.

    Lemma PastOK_mono l l' py px :
      (forall x, In x l -> In x l') -> PastOK l py px -> PastOK l' py px.
    Proof.
      intros Hsub. unfold PastOK. apply Forall2_impl.
      intros a b [H1 H2]. split; [exact H1 | exact (EntryOK_mono _ _ _ _ _ Hsub H2)].
    Qed.

    Record SRel (x : PState P) (y : VState Pplus) : Prop := {
      sr_pinv : PInv P probe x;
      sr_inv : Inv Pplus y;
      sr_tl : forall h', vs_tl Pplus y h' = vs_tl P (pv P x) (g h');
      sr_hor : g (vs_hor Pplus y) = vs_hor P (pv P x);
      sr_flx : vs_floor P (pv P x) = xH;
      sr_fly : vs_floor Pplus y = xH;
      sr_past : forall t, PastOK (pp P x t) (vs_past Pplus y t) (vs_past P (pv P x) t);
    }.

    Hypothesis Hnosync : forall m, vl_sync P m = false.
    Hypothesis Hprobe_app : forall o q, probe o = Some q -> vl_retro P o = false.
    Hypothesis Hcomm : forall o m, relaxed o m = true -> vl_retro P m = true /\
      forall s t0 r0 st t r, vl_spec P s t0 o r0 st -> vl_spec P s t m r s -> vl_spec P st t m r st.
    Hypothesis Hclosed : forall o q m m2, probe o = Some q -> relaxed o m = true ->
      vl_dep P m m2 = true -> vl_retro P m2 = true -> vl_dep P o m2 = true \/ vl_dep P q m2 = true.

    (** *** Facts about the stretched timestamp of a new operation *)

    Section NewOp.
      Context (x : PState P) (y : VState Pplus) (HR : SRel x y).
      Context (t : tid) (m : Sig.op E) (h : Time).
      Context (Hdep : dep_ok P (pv P x) t m h) (Hprobe : probe_ok P probe x t m h).

      Let l := pp P x t.
      Let Y := ystamp m h l.

      Lemma probe_le_hor o w e : In (o, w, e) l -> Pos.le w (vs_hor P (pv P x)).
      Proof using All.
        intros Hin. exact (inv_past _ _ (pi_inv _ _ _ (sr_pinv _ _ HR)) _ _ _ (pi_past _ _ _ (sr_pinv _ _ HR) _ _ _ _ Hin)).
      Qed.

      Lemma relaxed_e_lt o w e : In (o, w, e) l -> relaxed o m = true -> Pos.lt e h.
      Proof using All.
        intros Hin Hr. destruct (relaxed_spec _ _ Hr) as (q & Hq & Hd & _).
        exact (Hprobe _ _ _ _ Hin Hq Hd).
      Qed.

      Lemma Y_ge : Pos.le (f h) Y.
      Proof using All.
        unfold Y, ystamp. destruct (vl_retro P m); [|apply Pos.le_refl].
        destruct (maxwin m h l) as [[W e]|] eqn:Hm; [|apply Pos.le_refl].
        destruct (maxwin_some _ _ _ _ _ Hm) as ((o & Hin & Hr & HhW) & _).
        pose proof (relaxed_e_lt _ _ _ Hin Hr) as He.
        destruct (win_bounds W e h He HhW) as [B _]. pose proof (f_le _ _ HhW). lia.
      Qed.

      Lemma Y_gt_win o w e : vl_retro P m = true -> In (o, w, e) l -> relaxed o m = true ->
        Pos.le h w -> Pos.lt (f w) Y.
      Proof using All.
        intros Hrm Hin Hr Hle. unfold Y, ystamp. rewrite Hrm.
        destruct (maxwin m h l) as [[W e']|] eqn:Hm.
        - destruct (maxwin_some _ _ _ _ _ Hm) as ((o' & Hin' & Hr' & HhW) & Hmax).
          pose proof (Hmax _ _ _ Hin Hr Hle) as HwW.
          pose proof (relaxed_e_lt _ _ _ Hin' Hr') as He.
          destruct (win_bounds W e' h He HhW) as [B _]. pose proof (f_le _ _ HwW). lia.
        - exfalso. exact (maxwin_none _ _ _ Hm _ _ _ Hin Hr Hle).
      Qed.

      (** Every entry of the stretched past is below [Y], when the entry's
          operation is one [m] depends on in [Pplus]. *)
      Lemma dep_main (Happ : vl_retro P m = false -> Pos.lt (vs_hor P (pv P x)) h) :
        dep_ok Pplus y t m Y.
      Proof using All.
        intros o hy Hin Hd. simpl in Hd.
        destruct (Forall2_In_l _ _ _ _ (sr_past _ _ HR t) Hin) as ([o' ho] & Hin' & Heq & HE).
        simpl in Heq, HE. subst o'.
        pose proof (pi_inv _ _ _ (sr_pinv _ _ HR)) as HI.
        pose proof (inv_past _ _ HI _ _ _ Hin') as Hhor_o.
        pose proof Y_ge as HYge.
        destruct HE as [-> | (Hro & ow & W & e & HinW & HrW & Heo & HoW & ->)].
        - (* the entry kept its stamp *)
          destruct (vl_dep P o m) eqn:Hom.
          + pose proof (Hdep _ _ Hin' Hom). pose proof (f_lt _ _ H). lia.
          + destruct (probe o) as [q|] eqn:Hq; [|discriminate]. simpl in Hd.
            assert (Hr : relaxed o m = true) by (unfold relaxed; rewrite Hq, Hd, Hom; reflexivity).
            pose proof (Hprobe_app _ _ Hq) as Hoa.
            destruct (pi_has _ _ _ (sr_pinv _ _ HR) _ _ _ _ Hin' Hoa Hq) as (e & Hine).
            destruct (vl_retro P m) eqn:Hrm.
            * destruct (pos_le_gt h ho) as [Hle | Hgt].
              -- exact (Y_gt_win _ _ _ Hrm Hine Hr Hle).
              -- pose proof (f_lt _ _ Hgt). lia.
            * pose proof (Happ eq_refl). assert (Pos.lt ho h) by lia. pose proof (f_lt _ _ H0). lia.
        - (* the entry was moved into the window (e, W] of [ow] *)
          assert (Hpo : probe o = None).
          { destruct (probe o) as [q|] eqn:Hq; [|reflexivity]. pose proof (Hprobe_app _ _ Hq). congruence. }
          rewrite Hpo, orb_false_r in Hd.
          pose proof (Hdep _ _ Hin' Hd) as Hoh.
          destruct (win_bounds W e ho Heo HoW) as [_ Bo].
          pose proof (probe_le_hor _ _ _ HinW) as HWhor.
          destruct (vl_retro P m) eqn:Hrm.
          + destruct (relaxed_spec _ _ HrW) as (qw & Hqw & _ & _).
            destruct (Hclosed _ _ _ _ Hqw HrW Hd Hrm) as [Hwm | Hqm].
            * pose proof (pi_past _ _ _ (sr_pinv _ _ HR) _ _ _ _ HinW) as HinWp.
              pose proof (Hdep _ _ HinWp Hwm) as HWh.
              assert (Pos.le (f (Pos.succ W)) (f h)) by (apply f_le; lia). lia.
            * destruct (vl_dep P ow m) eqn:Hwm.
              -- pose proof (pi_past _ _ _ (sr_pinv _ _ HR) _ _ _ _ HinW) as HinWp.
                 pose proof (Hdep _ _ HinWp Hwm) as HWh.
                 assert (Pos.le (f (Pos.succ W)) (f h)) by (apply f_le; lia). lia.
              -- assert (Hrm2 : relaxed ow m = true) by (unfold relaxed; rewrite Hqw, Hqm, Hwm; reflexivity).
                 pose proof (relaxed_e_lt _ _ _ HinW Hrm2) as Heh.
                 destruct (pos_le_gt h W) as [HhW | HhW].
                 ++ unfold Y, ystamp. rewrite Hrm.
                    destruct (maxwin m h l) as [[W' e']|] eqn:Hm;
                      [|exfalso; exact (maxwin_none _ _ _ Hm _ _ _ HinW Hrm2 HhW)].
                    destruct (maxwin_some _ _ _ _ _ Hm) as ((o' & Hin'' & Hr' & HhW') & Hmax).
                    pose proof (Hmax _ _ _ HinW Hrm2 HhW) as HWW'.
                    destruct (Pos.eq_dec W W') as [<- | HneW].
                    ** destruct (pi_uniq _ _ _ (sr_pinv _ _ HR) _ _ _ _ _ _ HinW Hin'') as [_ <-]. lia.
                    ** pose proof (relaxed_e_lt _ _ _ Hin'' Hr') as He'.
                       destruct (win_bounds W' e' h He' HhW') as [B' _].
                       assert (Pos.le (f (Pos.succ W)) (f W')) by (apply f_le; lia). lia.
                 ++ assert (Pos.le (f (Pos.succ W)) (f h)) by (apply f_le; lia). lia.
          + pose proof (Happ eq_refl) as Hh.
            assert (Pos.le (f (Pos.succ W)) (f h)) by (apply f_le; lia).
            unfold Y, ystamp in *. rewrite Hrm in *. lia.
      Qed.

      (** The value read at the stretched timestamp. *)
      Lemma spec_Y r : vl_retro P m = true ->
        vl_spec P (vs_tl P (pv P x) h) t m r (vs_tl P (pv P x) h) ->
        vl_spec Pplus (vs_tl Pplus y Y) t m r (vs_tl Pplus y Y).
      Proof using All.
        intros Hrm Hs. simpl. unfold Y, ystamp. rewrite Hrm, (sr_tl _ _ HR).
        destruct (maxwin m h l) as [[W e]|] eqn:Hm; [|rewrite g_f; exact Hs].
        destruct (maxwin_some _ _ _ _ _ Hm) as ((ow & HinW & HrW & HhW) & _).
        pose proof (relaxed_e_lt _ _ _ HinW HrW) as Heh.
        rewrite (g_win W e h Heh HhW).
        destruct (Pos.eq_dec h W) as [<- | HneW]; [exact Hs|].
        pose proof (pi_const _ _ _ (sr_pinv _ _ HR) _ _ _ _ HinW h (Pos.lt_le_incl _ _ Heh) ltac:(lia)) as Hc.
        rewrite Hc in Hs.
        destruct (pi_spec _ _ _ (sr_pinv _ _ HR) _ _ _ _ HinW) as (t0 & r0 & Hs0).
        exact (proj2 (Hcomm _ _ HrW) _ _ _ _ _ _ Hs0 Hs).
      Qed.

      (** Where the stretched timestamp falls back on the original timeline. *)
      Lemma g_Y : vl_retro P m = true ->
        g Y = h \/ (Pos.le h (g Y) /\ Pos.le (g Y) (vs_hor P (pv P x))).
      Proof using All.
        intros Hrm. unfold Y, ystamp. rewrite Hrm.
        destruct (maxwin m h l) as [[W e]|] eqn:Hm; [|left; apply g_f].
        destruct (maxwin_some _ _ _ _ _ Hm) as ((ow & HinW & HrW & HhW) & _).
        pose proof (relaxed_e_lt _ _ _ HinW HrW) as Heh.
        rewrite (g_win W e h Heh HhW). right. split; [exact HhW | exact (probe_le_hor _ _ _ HinW)].
      Qed.

      Lemma entry_Y : EntryOK l m h Y.
      Proof using All.
        unfold Y, ystamp. destruct (vl_retro P m) eqn:Hrm; [|left; reflexivity].
        destruct (maxwin m h l) as [[W e]|] eqn:Hm; [|left; reflexivity].
        destruct (maxwin_some _ _ _ _ _ Hm) as ((ow & HinW & HrW & HhW) & _).
        right. split; [exact Hrm|]. exists ow, W, e.
        split; [exact HinW|]. split; [exact HrW|].
        split; [exact (relaxed_e_lt _ _ _ HinW HrW)|]. split; [exact HhW | reflexivity].
      Qed.

      Lemma Y_app : vl_retro P m = false -> Y = f h.
      Proof using All. intros Hrm. unfold Y, ystamp. rewrite Hrm. reflexivity. Qed.
    End NewOp.

    (** *** The simulation *)

    Lemma sr_past_push x y t m h hy (l' : tid -> list (Sig.op E * Time * Time)) :
      (forall t', PastOK (pp P x t') (vs_past Pplus y t') (vs_past P (pv P x) t')) ->
      (forall t' z, In z (pp P x t') -> In z (l' t')) ->
      EntryOK (l' t) m h hy ->
      forall t', PastOK (l' t') (push_past (vs_past Pplus y) t m hy t') (push_past (vs_past P (pv P x)) t m h t').
    Proof.
      intros Hp Hsub HE t'. destruct (Pos.eq_dec t t') as [<- | Hne].
      - rewrite !push_past_self. constructor; [split; [reflexivity | exact HE]|].
        exact (PastOK_mono _ _ _ _ (Hsub t) (Hp t)).
      - rewrite !push_past_other by exact Hne. exact (PastOK_mono _ _ _ _ (Hsub t') (Hp t')).
    Qed.

    Lemma two_le_app x h : Pos.lt (vs_hor P (pv P x)) h -> Pos.le 2 h.
    Proof. intros H. lia. Qed.

    Lemma srel_step x y t m r x' :
      SRel x y -> PStep P probe (Build_ThreadEvent t (ResEv m r)) x x' ->
      exists y', VStep Pplus (Build_ThreadEvent t (ResEv m r)) y y' /\ SRel x' y'.
    Proof.
      intros HR Hs. pose proof (PStep_PInv _ _ _ _ _ Hs (sr_pinv _ _ HR)) as HPI'.
      destruct (pstep_res_cases P probe t m r x x' Hs) as
        [(Hrm & h & Hfl & Hdep & Hprobe & Hspec & ->) |
         (Hrm & h & st & oe & Hhor & Hdep & Hprobe & Hspec & Hwin & ->)].
      - (* retroactive *)
        assert (Happ : vl_retro P m = false -> Pos.lt (vs_hor P (pv P x)) h) by congruence.
        set (Y := ystamp m h (pp P x t)).
        assert (HY2 : Pos.lt 1 Y).
        { pose proof (Y_ge x y HR t m h Hdep Hprobe) as Hge. pose proof (f_ge2 h). fold Y in Hge. lia. }
        assert (Hv : VStep Pplus (Build_ThreadEvent t (ResEv m r)) y (upd_retro Pplus y t m Y)).
        { eapply vstep_retro; [reflexivity | exact Hrm | | | | reflexivity].
          - rewrite (sr_fly _ _ HR). exact HY2.
          - exact (dep_main x y HR t m h Hdep Hprobe Happ).
          - exact (spec_Y x y HR t m h Hdep Hprobe r Hrm Hspec). }
        exists (upd_retro Pplus y t m Y). split; [exact Hv|].
        constructor; cbn [pv pp].
        + exact HPI'.
        + exact (VStep_Inv Pplus _ _ _ Hv (sr_inv _ _ HR)).
        + intros h'. rewrite vs_tl_retro. simpl. exact (sr_tl _ _ HR h').
        + simpl. rewrite g_max, (sr_hor _ _ HR).
          destruct (g_Y x y HR t m h Hdep Hprobe Hrm) as [Hg | [Hg1 Hg2]].
          * fold Y in Hg. rewrite Hg. reflexivity.
          * fold Y in Hg1, Hg2. rewrite (Pos.max_l _ _ Hg2), (Pos.max_l _ _ (Pos.le_trans _ _ _ Hg1 Hg2)). reflexivity.
        + simpl. rewrite Hnosync. exact (sr_flx _ _ HR).
        + simpl. rewrite Hnosync. exact (sr_fly _ _ HR).
        + intros t'. rewrite vs_past_retro. simpl.
          apply (sr_past_push x y t m h Y (pp P x) (sr_past _ _ HR)); [intros; assumption|].
          exact (entry_Y x y HR t m h Hdep Hprobe).
      - (* appended *)
        assert (Happ : vl_retro P m = false -> Pos.lt (vs_hor P (pv P x)) h) by (intros; exact Hhor).
        pose proof (two_le_app x h Hhor) as H2h.
        assert (Hhy : Pos.lt (vs_hor Pplus y) (f h)).
        { destruct (Pos.lt_total (vs_hor Pplus y) (f h)) as [Hl | Hge]; [exact Hl|].
          exfalso. assert (Hle : Pos.le (f h) (vs_hor Pplus y)) by (destruct Hge as [-> | Hl]; [apply Pos.le_refl | apply Pos.lt_le_incl, Hl]).
          apply (galois h _ H2h) in Hle. rewrite (sr_hor _ _ HR) in Hle. lia. }
        assert (Hv : VStep Pplus (Build_ThreadEvent t (ResEv m r)) y (upd_app Pplus y t m (f h) st)).
        { eapply vstep_app; [reflexivity | exact Hrm | exact Hhy | | | reflexivity].
          - rewrite <- (Y_app x y HR t m h Hdep Hprobe Hrm). exact (dep_main x y HR t m h Hdep Hprobe Happ).
          - simpl. rewrite (sr_tl _ _ HR), g_f. exact Hspec. }
        exists (upd_app Pplus y t m (f h) st). split; [exact Hv|].
        constructor; cbn [pv pp].
        + exact HPI'.
        + exact (VStep_Inv Pplus _ _ _ Hv (sr_inv _ _ HR)).
        + intros h'. rewrite vs_tl_app. simpl. unfold tl_write.
          destruct (Pos.leb (f h) h') eqn:Hb1, (Pos.leb h (g h')) eqn:Hb2; try reflexivity.
          * apply Pos.leb_le in Hb1. apply (galois h _ H2h) in Hb1. apply Pos.leb_nle in Hb2. contradiction.
          * apply Pos.leb_le in Hb2. apply (galois h _ H2h) in Hb2. apply Pos.leb_nle in Hb1. contradiction.
          * exact (sr_tl _ _ HR h').
        + simpl. apply g_f.
        + simpl. rewrite Hnosync. exact (sr_flx _ _ HR).
        + simpl. rewrite Hnosync. exact (sr_fly _ _ HR).
        + intros t'. rewrite vs_past_app. simpl.
          apply (sr_past_push x y t m h (f h) (probe_upd P x t m h oe) (sr_past _ _ HR)).
          * intros t0 z Hz. apply probe_upd_mono. exact Hz.
          * left. reflexivity.
    Qed.

    Definition ARel (x : @AState E (PState P)) (y : @AState E (VState Pplus)) : Prop :=
      match x, y with
      | Idle a, Idle b => SRel a b
      | Pending a t m, Pending b t' m' => SRel a b /\ t = t' /\ m = m'
      | _, _ => False
      end.

    Lemma SRel_init s0 : SRel (pinit P s0) (vinit Pplus s0).
    Proof.
      constructor; simpl.
      - apply PInv_init.
      - apply Inv_init.
      - intros h'. reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - intros t. constructor.
    Qed.

    Lemma SRel_cur x y : SRel x y -> cur Pplus y = cur P (pv P x).
    Proof. intros HR. unfold cur. rewrite (sr_tl _ _ HR), (sr_hor _ _ HR). reflexivity. Qed.

    (** [VLP P probe] is simulated by [VL Pplus]. *)
    Theorem probe_sim : UnderlayRefinement.UnderlaySim (VL Pplus) (VLP P probe) ARel.
    Proof.
      constructor.
      - intros ev x x' y HR Hs.
        destruct Hs as [t op s1 s2 Hs | t op r s1 s2 Hs].
        + apply pstep_inv_same in Hs. subst s2.
          destruct y as [b | b t' op']; [|contradiction].
          exists (Pending b t op). split.
          * constructor. econstructor. reflexivity.
          * simpl. auto.
        + destruct y as [b | b t' op']; [contradiction|].
          destruct HR as (HR & <- & <-).
          destruct (srel_step _ _ _ _ _ _ HR Hs) as (b' & Hb & HR').
          exists (Idle b'). split; [constructor; exact Hb | exact HR'].
      - intros ev x y HR He. destruct He as [ev a Herr].
        destruct y as [b | b t' op']; [|contradiction].
        constructor. unfold err_at in *. destruct (te_ev ev); [|exact Herr].
        simpl. rewrite (SRel_cur _ _ HR). exact Herr.
    Qed.

    (** *** The other direction: the horizon as the probe *)

    Record PRel (y : VState Pplus) (x : PState P) : Prop := {
      pr_tl : forall h, vs_tl Pplus y h = vs_tl P (pv P x) h;
      pr_past : forall t, vs_past Pplus y t = vs_past P (pv P x) t;
      pr_floor : vs_floor Pplus y = vs_floor P (pv P x);
      pr_hor : vs_hor Pplus y = vs_hor P (pv P x);
      pr_inv : Inv Pplus y;
      pr_probe : forall t o w e, In (o, w, e) (pp P x t) -> Pos.lt e w /\ In (o, w) (vs_past P (pv P x) t);
    }.

    Definition ARel' (y : @AState E (VState Pplus)) (x : @AState E (PState P)) : Prop :=
      match y, x with
      | Idle b, Idle a => PRel b a
      | Pending b t m, Pending a t' m' => PRel b a /\ t = t' /\ m = m'
      | _, _ => False
      end.

    Lemma PRel_init s0 : PRel (vinit Pplus s0) (pinit P s0).
    Proof. constructor; simpl; try reflexivity. apply Inv_init. intros; contradiction. Qed.

    Lemma prel_dep y x t m h : PRel y x -> dep_ok Pplus y t m h ->
      dep_ok P (pv P x) t m h /\ probe_ok P probe x t m h.
    Proof.
      intros HR Hd. split.
      - intros o h' Hin Ho. rewrite <- (pr_past _ _ HR) in Hin. apply (Hd o h' Hin). simpl. rewrite Ho. reflexivity.
      - intros o w e q Hin Hq Hqm. destruct (pr_probe _ _ HR _ _ _ _ Hin) as [Hew Hinw].
        rewrite <- (pr_past _ _ HR) in Hinw.
        assert (Hdep : vl_dep Pplus o m = true) by (simpl; rewrite Hq, Hqm, orb_true_r; reflexivity).
        pose proof (Hd o w Hinw Hdep). eapply Pos.lt_trans; eauto.
    Qed.

    Theorem plus_sim : UnderlayRefinement.UnderlaySim (VLP P probe) (VL Pplus) ARel'.
    Proof.
      constructor.
      - intros ev y y' x HR Hs.
        destruct Hs as [t op s1 s2 Hs | t op r s1 s2 Hs].
        + apply (vstep_inv_same Pplus) in Hs. subst s2.
          destruct x as [a | a t' op']; [|contradiction].
          exists (Pending a t op). split.
          * constructor. econstructor. reflexivity.
          * simpl. auto.
        + destruct x as [a | a t' op']; [contradiction|].
          destruct HR as (HR & <- & <-).
          destruct (vstep_res_cases Pplus t op r s1 s2 Hs)
            as [(Hr & h & Hfl & Hd & Hsp & ->) | (Hr & h & st & Hh & Hd & Hsp & ->)].
          * destruct (prel_dep _ _ _ _ _ HR Hd) as [Hd' Hp'].
            exists (Idle (mkPS P (upd_retro P (pv P a) t op h) (pp P a))). split.
            -- constructor. eapply pstep_retro; [reflexivity | exact Hr | | exact Hd' | exact Hp' | | reflexivity].
               ++ rewrite <- (pr_floor _ _ HR). exact Hfl.
               ++ rewrite <- (pr_tl _ _ HR). exact Hsp.
            -- constructor; cbn [pv pp].
               ++ intros h'. reflexivity || (simpl; exact (pr_tl _ _ HR h')).
               ++ intros t'. simpl. unfold push_past. rewrite (pr_past _ _ HR). reflexivity.
               ++ simpl. rewrite (pr_floor _ _ HR). reflexivity.
               ++ simpl. rewrite (pr_hor _ _ HR). reflexivity.
               ++ exact (VStep_Inv Pplus _ _ _ Hs (pr_inv _ _ HR)).
               ++ intros t' o w e Hin. destruct (pr_probe _ _ HR _ _ _ _ Hin) as [Hew Hinw].
                  split; [exact Hew|]. rewrite vs_past_retro. apply In_push_past_mono. exact Hinw.
          * destruct (prel_dep _ _ _ _ _ HR Hd) as [Hd' Hp'].
            set (oe := match probe op with Some _ => Some (vs_hor P (pv P a)) | None => None end).
            assert (Hwin : probe_cond P probe (pv P a) op h oe).
            { unfold probe_cond, oe. destruct (probe op); [|exact I].
              rewrite <- (pr_hor _ _ HR). split; [exact Hh|].
              intros h' Hle _. rewrite (pr_hor _ _ HR) in Hle.
              exact (tl_above P (pv P a) h' (ltac:(constructor; [rewrite <- (pr_floor _ _ HR), <- (pr_hor _ _ HR); exact (inv_floor _ _ (pr_inv _ _ HR))
                 | intros t0 o0 h0 Hin0; rewrite <- (pr_past _ _ HR) in Hin0; rewrite <- (pr_hor _ _ HR); exact (inv_past _ _ (pr_inv _ _ HR) _ _ _ Hin0)
                 | intros h0 Hle0; rewrite <- !(pr_tl _ _ HR); rewrite <- (pr_hor _ _ HR) in Hle0 |- *; exact (inv_const _ _ (pr_inv _ _ HR) _ Hle0)])) Hle). }
            exists (Idle (mkPS P (upd_app P (pv P a) t op h st) (probe_upd P a t op h oe))). split.
            -- constructor. eapply pstep_app; [reflexivity | exact Hr | | exact Hd' | exact Hp' | | exact Hwin | reflexivity].
               ++ rewrite <- (pr_hor _ _ HR). exact Hh.
               ++ rewrite <- (pr_tl _ _ HR). exact Hsp.
            -- constructor; cbn [pv pp].
               ++ intros h'. rewrite !vs_tl_app. unfold tl_write. simpl. destruct (Pos.leb h h'); [reflexivity | exact (pr_tl _ _ HR h')].
               ++ intros t'. rewrite !vs_past_app. unfold push_past. rewrite (pr_past _ _ HR). reflexivity.
               ++ simpl. rewrite (pr_floor _ _ HR). reflexivity.
               ++ reflexivity.
               ++ exact (VStep_Inv Pplus _ _ _ Hs (pr_inv _ _ HR)).
               ++ intros t' o w e Hin. unfold probe_upd, oe in Hin.
                  destruct (probe op) as [q|].
                  ** apply push_probe_In in Hin as [(-> & -> & -> & ->) | Hin].
                     --- split; [rewrite <- (pr_hor _ _ HR); exact Hh|].
                         rewrite vs_past_app, push_past_self. left. reflexivity.
                     --- destruct (pr_probe _ _ HR _ _ _ _ Hin) as [Hew Hinw]. split; [exact Hew|].
                         rewrite vs_past_app. apply In_push_past_mono. exact Hinw.
                  ** destruct (pr_probe _ _ HR _ _ _ _ Hin) as [Hew Hinw]. split; [exact Hew|].
                     rewrite vs_past_app. apply In_push_past_mono. exact Hinw.
      - intros ev y x HR He. destruct He as [ev b Herr].
        destruct x as [a | a t' op']; [|contradiction].
        constructor. unfold err_at in *. destruct (te_ev ev); [|exact Herr].
        unfold cur in *. rewrite <- (pr_hor _ _ HR), <- (pr_tl _ _ HR). exact Herr.
    Qed.
  End Sim.
End ViewLiftProbeSim.
