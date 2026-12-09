(** * Bookkeeping along a trace: issue, pending and publication indices

    Both directions of the declarative characterization reason about a
    fixed trace of the buffered memory by positions: the index at which a
    write is issued, the indices at which it is pending, and the index of
    the flush block that publishes it.  This file collects those facts for
    an arbitrary trace [s] in which every non-flush block occurs at most
    once ([NoDup (hide s)]); the facts that need every block to be enabled
    are stated under [enabled_along].

    The central statement is [pending_iff]: a write is pending after the
    first [k] blocks iff it was issued before [k] and no flush block in
    between has published it.

    Section [Realized] defines the witness a trace realizes
    (Def. mem:def:realize): a trace is [drained] when nothing is pending
    after it; [pub_before] is its publication order (writes at one
    location, ordered by the flush blocks that publish them); [src u r]
    says that the read [r] takes its value from the write [u], either by
    forwarding the youngest pending write of its thread ([RdF]) or from
    the write published by the last flush at its location ([RdM]); and
    [realizes s w] says that [mo w] is [pub_before s] and [rf w] is
    [src s].  On a trace whose read and write blocks are pairwise distinct
    ([NoDup (hide s)]), every read has at most one source ([src_unique]).
    On a trace whose blocks are all enabled, a read returns the value of
    its source, or [0] if it has none ([src_val], [src_none_val]).

    [flush_renaming s s'] says that [s'] is [s] with the handles of its
    flush blocks replaced, block by block.  It preserves [V I], [hide],
    [drained], [pub_before], [src] and [realizes] ([V_flush_renaming],
    [hide_flush_renaming], [drained_flush_renaming],
    [pub_before_flush_renaming], [src_flush_renaming],
    [realizes_flush_renaming]).  [freshen n s] is the flush renaming of [s]
    that gives the flush block at index [i] the handle [n + i]; with [n]
    above every handle of a candidate [X], its flush handles are pairwise
    distinct and differ from the handles of [X] ([freshen_fresh]). *)

Require Import Stdlib.Lists.List.
Require Import Stdlib.Arith.Arith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.PArith.PArith.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Logic.Classical.

Require Import memory.Prelude.
Require Import memory.Cell.
Require Import memory.Declarative.

Import ListNotations.

Module Pending.

  Import Cell.

  Section General.
    Context (C : Cfg).

    Abbreviation block := (block C).
    Abbreviation trace := (trace C).

    (** ** [remove_first_at] *)

    Lemma In_remove_first_at (x : Loc C) (b : block) (l : list block) :
      In b (remove_first_at x l) -> In b l.
    Proof.
      induction l as [| c l IH]; cbn; auto.
      destruct (at_loc x c); cbn; auto. intros [-> | H]; auto.
    Qed.

    Lemma before_remove_first_at (x : Loc C) (a b : block) (l : list block) :
      before (remove_first_at x l) a b -> before l a b.
    Proof.
      induction l as [| c l IH]; intros H.
      - destruct H as (i & j & _ & Hi & _). destruct i; discriminate.
      - rewrite remove_first_at_cons in H. destruct (at_loc x c).
        + apply before_cons. auto.
        + destruct H as (i & j & Hij & Hi & Hj).
          destruct i as [| i]; destruct j as [| j]; cbn in *; try lia.
          * inversion Hi; subst. apply before_cons_head.
            eapply In_remove_first_at. eapply nth_error_In. eauto.
          * apply before_cons. apply IH. exists i, j. auto with arith.
    Qed.

    Lemma NoDup_remove_first_at (x : Loc C) (l : list block) : NoDup l -> NoDup (remove_first_at x l).
    Proof.
      induction l as [| c l IH]; intros Hnd; cbn; auto.
      apply NoDup_cons_iff in Hnd. destruct Hnd as [Hc Hnd].
      destruct (at_loc x c); auto.
      constructor; auto. intros H. apply Hc. eapply In_remove_first_at. eauto.
    Qed.

    Lemma In_proj (x : Loc C) (b : block) (l : list block) : In b (proj x l) <-> In b l /\ b_loc b = x.
    Proof.
      unfold proj. rewrite filter_In. rewrite at_loc_true. reflexivity.
    Qed.

    Lemma In_remove_first_at_iff (x : Loc C) (b : block) (l : list block) :
      NoDup l ->
      (In b (remove_first_at x l) <-> In b l /\ hd_error (proj x l) <> Some b).
    Proof.
      induction l as [| c l IH]; intros Hnd.
      - cbn. tauto.
      - apply NoDup_cons_iff in Hnd. destruct Hnd as [Hc Hnd].
        rewrite remove_first_at_cons, proj_cons.
        destruct (at_loc x c) eqn:Hxc.
        + cbn. split.
          * intros H. split; [right; auto |]. intros Heq. inversion Heq; subst. contradiction.
          * intros [[-> | H] Hne]; [congruence | auto].
        + cbn. rewrite IH by auto. split.
          * intros [Heq | [H Hne]].
            -- subst b. split; [left; auto |]. intros Heq.
               assert (Hin : In c (proj x l)).
               { destruct (proj x l); [discriminate |]. cbn in Heq. inversion Heq. left. auto. }
               apply In_proj in Hin. destruct Hin. contradiction.
            -- split; [right; auto | auto].
          * intros [[Heq | H] Hne]; [left; auto | right; auto].
    Qed.

    (** ** [pend] is an order-preserving subsequence of the trace *)

    Lemma before_pend (t : tid) (s : trace) (a b : block) : before (pend t s) a b -> before s a b.
    Proof.
      induction s as [| c s IH] using rev_ind; intros H.
      - unfold pend in H. cbn in H. destruct H as (i & j & _ & Hi & _). destruct i; discriminate.
      - rewrite pend_snoc in H. unfold pend_step in H.
        destruct c as [u h x v m | u h x m v | u h x].
        + destruct (Pos.eq_dec u t).
          * apply before_app_inv in H. destruct H as [H | [H | [Ha Hb]]].
            -- apply before_app_l. auto.
            -- destruct H as (i & j & Hij & Hi & Hj).
               destruct j as [| j]; [lia | destruct j; discriminate].
            -- apply before_app_lr; [| exact Hb]. apply pend_In in Ha. tauto.
          * apply before_app_l. auto.
        + apply before_app_l. auto.
        + destruct (Pos.eq_dec u t).
          * apply before_app_l. apply IH. apply before_remove_first_at in H. auto.
          * apply before_app_l. auto.
    Qed.

    Lemma pend_NoDup (t : tid) (s : trace) : NoDup (hide s) -> NoDup (pend t s).
    Proof.
      induction s as [| c s IH] using rev_ind; intros Hnd.
      - constructor.
      - rewrite hide_app in Hnd.
        assert (Hnd' : NoDup (hide s)) by (eapply NoDup_app_remove_r; eauto).
        rewrite pend_snoc. unfold pend_step.
        destruct c as [u h x v m | u h x m v | u h x]; auto.
        + destruct (Pos.eq_dec u t); auto.
          apply NoDup_snoc; auto. intros Hin.
          apply pend_In in Hin. destruct Hin as (Hin & _ & _).
          eapply (@NoDup_app_disjoint _ _ _ (BW u h x v m)); [exact Hnd | |].
          * apply In_hide. split; [auto | cbn; tauto].
          * cbn. left. auto.
        + destruct (Pos.eq_dec u t); auto. apply NoDup_remove_first_at. auto.
    Qed.

    (** Membership in [pend] and in a projection, by index. *)
    Lemma In_pend_pfx (t : tid) (s : trace) (k : nat) (b : block) :
      In b (pend t (firstn k s)) -> exists i, i < k /\ nth_error s i = Some b.
    Proof.
      intros H. apply pend_In in H. destruct H as (H & _ & _).
      apply In_nth_error in H. destruct H as [i Hi].
      apply nth_error_firstn_iff in Hi. exists i. tauto.
    Qed.

  End General.

  (** ** Indexed bookkeeping on a fixed trace *)

  Section Indexed.
    Context (C : Cfg).
    Abbreviation block := (block C).
    Abbreviation trace := (trace C).

    Variable s : trace.
    Hypothesis Hnd : NoDup (hide s).

    Definition at_idx (i : nat) (b : block) : Prop := nth_error s i = Some b.
    Definition pfx (k : nat) : trace := firstn k s.

    (** [w] is pending (issued and unpublished) after the first [k]
        blocks. *)
    Definition pending (k : nat) (w : block) : Prop :=
      In w (pend (b_tid w) (pfx k)).

    (** [w] is the oldest pending write of its thread at its location. *)
    Definition head_at (k : nat) (w : block) : Prop :=
      hd_error (proj (b_loc w) (pend (b_tid w) (pfx k))) = Some w.

    (** [w] is the youngest pending write of its thread at its location. *)
    Definition last_at (k : nat) (w : block) : Prop :=
      hd_error (rev (proj (b_loc w) (pend (b_tid w) (pfx k)))) = Some w.

    Definition flush_at (j : nat) (t : tid) (x : Loc C) : Prop :=
      exists h, at_idx j (BF t h x).

    (** The flush block at [j] publishes [w]. *)
    Definition removes (j : nat) (w : block) : Prop :=
      flush_at j (b_tid w) (b_loc w) /\ head_at j w.

    Lemma at_idx_lt i b : at_idx i b -> i < length s.
    Proof. intros H. apply nth_error_Some. unfold at_idx in H. congruence. Qed.

    Lemma at_idx_unique i j b :
      ~ is_flush b -> at_idx i b -> at_idx j b -> i = j.
    Proof.
      intros Hb Hi Hj.
      assert (Hu : unique_occ s b).
      { intros i' j' Hi' Hj'.
        destruct (lt_eq_lt_dec i' j') as [[Hlt | Heq] | Hgt]; auto; exfalso.
        - assert (before s b b) by (exists i', j'; auto).
          apply (@before_irrefl _ (hide s) b Hnd).
          apply before_filter; auto; destruct b; cbn in *; first [reflexivity | exfalso; apply Hb; exact I].
        - assert (before s b b) by (exists j', i'; auto).
          apply (@before_irrefl _ (hide s) b Hnd).
          apply before_filter; auto; destruct b; cbn in *; first [reflexivity | exfalso; apply Hb; exact I]. }
      apply Hu; auto.
    Qed.

    Lemma unique_occ_nonflush b : ~ is_flush b -> unique_occ s b.
    Proof. intros Hb i j Hi Hj. eapply at_idx_unique; eauto. Qed.

    Lemma pfx_S k b : at_idx k b -> pfx (S k) = pfx k ++ [b].
    Proof. intros H. unfold pfx. apply firstn_S_nth. exact H. Qed.

    Lemma pfx_S_none k : length s <= k -> pfx (S k) = pfx k.
    Proof. intros H. unfold pfx. rewrite !firstn_all2; auto; lia. Qed.

    Lemma pfx_all : pfx (length s) = s.
    Proof. unfold pfx. apply firstn_all. Qed.

    Lemma pfx_0 : pfx 0 = [].
    Proof. reflexivity. Qed.

    Lemma pend_pfx_S t k b :
      at_idx k b -> pend t (pfx (S k)) = pend_step t (pend t (pfx k)) b.
    Proof. intros H. rewrite (pfx_S k b H). apply pend_snoc. Qed.

    Lemma In_pfx k b : In b (pfx k) <-> exists i, i < k /\ at_idx i b.
    Proof.
      unfold pfx, at_idx. split.
      - intros H. apply In_nth_error in H. destruct H as [i Hi].
        apply nth_error_firstn_iff in Hi. exists i. tauto.
      - intros (i & Hi & H). apply nth_error_In with i. apply nth_error_firstn_iff. auto.
    Qed.

    Lemma before_pfx k a b : before (pfx k) a b -> before s a b.
    Proof.
      intros H. rewrite <- (firstn_skipn k s). apply before_app_l. exact H.
    Qed.

    Lemma pend_pfx_NoDup t k : NoDup (pend t (pfx k)).
    Proof.
      apply pend_NoDup. unfold pfx. rewrite <- (firstn_skipn k s) in Hnd.
      rewrite hide_app in Hnd. eapply NoDup_app_remove_r. eauto.
    Qed.

    Lemma pending_write k w : pending k w -> is_write w.
    Proof. intros H. apply pend_In in H. tauto. Qed.

    Lemma pending_idx k w : pending k w -> exists i, i < k /\ at_idx i w.
    Proof. intros H. eapply In_pend_pfx. exact H. Qed.

    Lemma head_at_pending k w : head_at k w -> pending k w.
    Proof.
      unfold head_at, pending. intros H.
      destruct (proj (b_loc w) (pend (b_tid w) (pfx k))) as [| c l] eqn:Hp; [discriminate |].
      cbn in H. inversion H; subst c.
      assert (In w (proj (b_loc w) (pend (b_tid w) (pfx k)))) by (rewrite Hp; left; auto).
      apply In_proj in H0. tauto.
    Qed.

    Lemma last_at_pending k w : last_at k w -> pending k w.
    Proof.
      unfold last_at, pending. intros H.
      apply hd_error_rev_iff in H. destruct H as [l' Hl'].
      assert (In w (proj (b_loc w) (pend (b_tid w) (pfx k)))).
      { rewrite Hl'. apply in_or_app. right. left. auto. }
      apply In_proj in H. tauto.
    Qed.

    Lemma removes_pending j w : removes j w -> pending j w.
    Proof. intros [_ H]. apply head_at_pending. exact H. Qed.

    Lemma removes_write j w : removes j w -> is_write w.
    Proof. intros H. eapply pending_write. apply removes_pending. exact H. Qed.

    Lemma flush_at_idx j t x b : flush_at j t x -> at_idx j b -> b = BF t (b_handle b) x.
    Proof.
      intros [h Hj] Hb. unfold at_idx in *. rewrite Hj in Hb. inversion Hb; subst. reflexivity.
    Qed.

    (** *** The characterization of pending writes *)

    Lemma pending_iff k w :
      is_write w ->
      (pending k w <->
       exists i, at_idx i w /\ i < k /\ forall j, i < j < k -> ~ removes j w).
    Proof.
      intros Hw. induction k as [| k IH].
      - split.
        + intros H. unfold pending in H. rewrite pfx_0 in H. inversion H.
        + intros (i & _ & Hi & _). lia.
      - destruct (le_lt_dec (length s) k) as [Hlen | Hlen].
        + (* no block at k *)
          assert (Hpf : pfx (S k) = pfx k) by (apply pfx_S_none; auto).
          unfold pending. rewrite Hpf. fold (pending k w). rewrite IH. split.
          * intros (i & Hi & Hik & Hno). exists i. split; auto. split; [lia |].
            intros j Hj Hr. destruct (lt_dec j k) as [Hjk | Hjk]; [eapply Hno; eauto; lia |].
            assert (j = k) by lia. subst j. destruct Hr as [[h Hf] _].
            apply at_idx_lt in Hf. lia.
          * intros (i & Hi & Hik & Hno). exists i. split; auto.
            apply at_idx_lt in Hi. split; [lia |]. intros j Hj. apply Hno. lia.
        + destruct (nth_error s k) as [b |] eqn:Hb; [| apply nth_error_None in Hb; lia].
          assert (Hbk : at_idx k b) by exact Hb.
          assert (Hstep : pending (S k) w <-> In w (pend_step (b_tid w) (pend (b_tid w) (pfx k)) b)).
          { unfold pending. rewrite (pend_pfx_S _ _ _ Hbk). reflexivity. }
          (* the right-hand side at [S k] versus at [k] *)
          assert (Hrhs : (exists i, at_idx i w /\ i < S k /\ forall j, i < j < S k -> ~ removes j w) <->
                         ((exists i, at_idx i w /\ i < k /\ forall j, i < j < k -> ~ removes j w) /\ ~ removes k w)
                         \/ at_idx k w).
          { split.
            - intros (i & Hi & Hik & Hno).
              destruct (lt_dec i k) as [Hlt | Hge].
              + left. split.
                * exists i. split; auto. split; auto. intros j Hj. apply Hno. lia.
                * apply Hno. lia.
              + right. replace k with i by lia. auto.
            - intros [[(i & Hi & Hik & Hno) Hk] | Hk].
              + exists i. split; auto. split; [lia |]. intros j Hj.
                destruct (lt_dec j k) as [Hjk | Hjk]; [apply Hno; lia |].
                replace j with k by lia. auto.
              + exists k. split; auto. split; [lia |]. intros j Hj. lia. }
          rewrite Hstep, Hrhs. rewrite <- IH. clear Hstep Hrhs IH.
          destruct b as [u h x v m | u h x m v | u h x].
          * (* a write block at [k] *)
            assert (Hnr : ~ removes k w).
            { intros [[h' Hf] _]. unfold at_idx in *. rewrite Hb in Hf. discriminate. }
            unfold pend_step. destruct (Pos.eq_dec u (b_tid w)) as [Hu | Hu].
            -- rewrite in_app_iff. cbn. split.
               ++ intros [H | [H | []]].
                  ** left. split; [exact H | exact Hnr].
                  ** right. subst w. exact Hb.
               ++ intros [[H _] | H]; [left; exact H |].
                  right. left. unfold at_idx in *. rewrite Hb in H. inversion H. reflexivity.
            -- split.
               ++ intros H. left. split; [exact H | exact Hnr].
               ++ intros [[H _] | H]; [exact H |].
                  unfold at_idx in *. rewrite Hb in H. inversion H; subst. cbn in Hu. congruence.
          * (* a read block at [k] *)
            assert (Hnr : ~ removes k w).
            { intros [[h' Hf] _]. unfold at_idx in *. rewrite Hb in Hf. discriminate. }
            cbn. split.
            -- intros H. left. split; [exact H | exact Hnr].
            -- intros [[H _] | H]; [exact H |].
               unfold at_idx in *. rewrite Hb in H. inversion H; subst. destruct Hw.
          * (* a flush block at [k] *)
            assert (Hnw : ~ at_idx k w).
            { intros H. unfold at_idx in *. rewrite Hb in H. inversion H; subst. destruct Hw. }
            unfold pend_step. destruct (Pos.eq_dec u (b_tid w)) as [Hu | Hu].
            -- subst u. rewrite In_remove_first_at_iff by apply pend_pfx_NoDup.
               split.
               ++ intros [Hin Hhd]. left. split; auto.
                  intros [[h' Hf] Hhead]. unfold head_at in Hhead.
                  unfold at_idx in Hf. rewrite Hb in Hf. inversion Hf; subst x.
                  congruence.
               ++ intros [[Hin Hnr] | H]; [| contradiction].
                  split; auto. intros Hhd.
                  destruct (Loc_eq_dec C x (b_loc w)) as [-> | Hx].
                  ** apply Hnr. split; [exists h; exact Hb | exact Hhd].
                  ** assert (In w (proj x (pend (b_tid w) (pfx k)))).
                     { destruct (proj x (pend (b_tid w) (pfx k))); [discriminate |].
                       cbn in Hhd. inversion Hhd; left; auto. }
                     apply In_proj in H. destruct H. congruence.
            -- split.
               ++ intros H. left. split; auto.
                  intros [[h' Hf] _]. unfold at_idx in Hf. rewrite Hb in Hf. inversion Hf. congruence.
               ++ intros [[H _] | H]; auto. contradiction.
    Qed.

    (** *** Consequences *)

    Lemma removes_after_idx j w i : removes j w -> at_idx i w -> i < j.
    Proof.
      intros Hr Hi.
      assert (Hw : is_write w) by (eapply removes_write; eauto).
      apply removes_pending in Hr. apply pending_iff in Hr; auto.
      destruct Hr as (i' & Hi' & Hlt & _).
      assert (i = i') by (eapply at_idx_unique; eauto; destruct w; cbn in *; tauto).
      lia.
    Qed.

    Lemma removes_not_pending_S j w : removes j w -> ~ pending (S j) w.
    Proof.
      intros Hr Hp.
      assert (Hw : is_write w) by (eapply removes_write; eauto).
      apply pending_iff in Hp; auto. destruct Hp as (i & Hi & Hik & Hno).
      assert (i < j) by (eapply removes_after_idx; eauto).
      apply (Hno j); [lia | exact Hr].
    Qed.

    Lemma removes_unique j j' w : removes j w -> removes j' w -> j = j'.
    Proof.
      intros Hj Hj'.
      assert (Hw : is_write w) by (eapply removes_write; eauto).
      destruct (lt_eq_lt_dec j j') as [[Hlt | Heq] | Hgt]; auto; exfalso.
      - apply removes_pending in Hj'. apply pending_iff in Hj'; auto.
        destruct Hj' as (i & Hi & _ & Hno). apply (Hno j); [| exact Hj].
        split; auto. eapply removes_after_idx; eauto.
      - apply removes_pending in Hj. apply pending_iff in Hj; auto.
        destruct Hj as (i & Hi & _ & Hno). apply (Hno j'); [| exact Hj'].
        split; auto. eapply removes_after_idx; eauto.
    Qed.

    (** With a known publication index, pending is an interval. *)
    Lemma pending_interval i j w k :
      at_idx i w -> removes j w -> (pending k w <-> i < k <= j).
    Proof.
      intros Hi Hj.
      assert (Hw : is_write w) by (eapply removes_write; eauto).
      assert (Hij : i < j) by (eapply removes_after_idx; eauto).
      rewrite pending_iff by auto. split.
      - intros (i' & Hi' & Hik & Hno).
        assert (i = i') by (eapply at_idx_unique; eauto; destruct w; cbn in *; tauto). subst i'.
        split; auto.
        destruct (le_lt_dec k j) as [Hkj | Hkj]; auto.
        exfalso. apply (Hno j); auto.
      - intros [Hik Hkj]. exists i. split; auto. split; auto.
        intros j' Hj' Hr. assert (j' = j) by (eapply removes_unique; eauto). lia.
    Qed.

    (** Pending writes that are never published stay pending. *)
    Lemma pending_persists_no_removal i w k k' :
      at_idx i w -> is_write w -> i < k -> k <= k' ->
      (forall j, i < j < k' -> ~ removes j w) -> pending k' w.
    Proof.
      intros Hi Hw Hik Hkk Hno. apply pending_iff; auto. exists i. split; auto. split; [lia | auto].
    Qed.

    (** A write that is not pending at the end of a trace it appears in has
        been published. *)
    Lemma issued_not_pending_removed i w k :
      at_idx i w -> is_write w -> i < k -> ~ pending k w ->
      exists j, i < j < k /\ removes j w.
    Proof.
      intros Hi Hw Hik Hnp. apply NNPP. intros Hno. apply Hnp.
      apply pending_iff; auto. exists i. split; auto. split; auto.
      intros j Hj Hr. apply Hno. eauto.
    Qed.

    (** *** Head and last of the pending writes at a location *)

    Lemma head_at_iff k w :
      head_at k w <->
      (pending k w /\
       forall w', pending k w' -> b_loc w' = b_loc w -> b_tid w' = b_tid w -> w' <> w ->
         before s w w').
    Proof.
      unfold head_at, pending. split.
      - intros H. split.
        + apply head_at_pending. exact H.
        + intros w' Hw' Hloc Htid Hne.
          destruct (proj (b_loc w) (pend (b_tid w) (pfx k))) as [| c l] eqn:Hp; [discriminate |].
          cbn in H. inversion H; subst c.
          assert (Hin : In w' (proj (b_loc w) (pend (b_tid w) (pfx k)))).
          { apply In_proj. rewrite <- Htid. auto. }
          rewrite Hp in Hin. destruct Hin as [-> | Hin]; [congruence |].
          apply before_pfx with k. apply before_pend with (b_tid w).
          apply before_filter_inv with (at_loc (b_loc w)). fold (proj (b_loc w) (pend (b_tid w) (pfx k))).
          rewrite Hp. apply before_cons_head. auto.
      - intros [Hin Hmin].
        assert (Hin' : In w (proj (b_loc w) (pend (b_tid w) (pfx k)))) by (apply In_proj; auto).
        destruct (proj (b_loc w) (pend (b_tid w) (pfx k))) as [| c l] eqn:Hp; [inversion Hin' |].
        cbn. destruct Hin' as [-> | Hin']; [reflexivity |].
        exfalso.
        assert (Hc : In c (proj (b_loc w) (pend (b_tid w) (pfx k)))) by (rewrite Hp; left; auto).
        apply In_proj in Hc. destruct Hc as [Hc Hcloc].
        assert (Hctid : b_tid c = b_tid w) by (apply pend_In in Hc; tauto).
        assert (Hcw : c <> w).
        { intros ->. pose proof (pend_pfx_NoDup (b_tid w) k) as Hnd'.
          assert (NoDup (proj (b_loc w) (pend (b_tid w) (pfx k)))) by (apply NoDup_filter; auto).
          rewrite Hp in H. apply NoDup_cons_iff in H. tauto. }
        assert (Hbefore : before s c w).
        { apply before_pfx with k. apply before_pend with (b_tid w).
          apply before_filter_inv with (at_loc (b_loc w)). fold (proj (b_loc w) (pend (b_tid w) (pfx k))).
          rewrite Hp. apply before_cons_head. auto. }
        assert (Hbefore' : before s w c).
        { apply Hmin; auto. unfold pending. rewrite Hctid. auto. }
        assert (Hwc : is_write c) by (apply pend_In in Hc; tauto).
        assert (Hww : is_write w) by (apply pend_In in Hin; tauto).
        eapply before_asym_u; [| | exact Hbefore' | exact Hbefore];
          apply unique_occ_nonflush; [destruct w | destruct c]; cbn in *; tauto.
    Qed.

    Lemma last_at_iff k w :
      last_at k w <->
      (pending k w /\
       forall w', pending k w' -> b_loc w' = b_loc w -> b_tid w' = b_tid w -> w' <> w ->
         before s w' w).
    Proof.
      unfold last_at, pending. split.
      - intros H. split.
        + apply last_at_pending. exact H.
        + intros w' Hw' Hloc Htid Hne.
          apply hd_error_rev_iff in H. destruct H as [l' Hl'].
          assert (Hin : In w' (proj (b_loc w) (pend (b_tid w) (pfx k)))).
          { apply In_proj. rewrite <- Htid. auto. }
          rewrite Hl' in Hin. apply in_app_or in Hin. destruct Hin as [Hin | [-> | []]]; [| congruence].
          apply before_pfx with k. apply before_pend with (b_tid w).
          apply before_filter_inv with (at_loc (b_loc w)). fold (proj (b_loc w) (pend (b_tid w) (pfx k))).
          rewrite Hl'. apply before_app_lr; auto. left. auto.
      - intros [Hin Hmax].
        assert (Hin' : In w (proj (b_loc w) (pend (b_tid w) (pfx k)))) by (apply In_proj; auto).
        apply hd_error_rev_iff.
        apply in_split in Hin'. destruct Hin' as (l1 & l2 & Hp).
        destruct l2 as [| c l2].
        + exists l1. exact Hp.
        + exfalso.
          assert (Hc : In c (proj (b_loc w) (pend (b_tid w) (pfx k)))).
          { rewrite Hp. apply in_or_app. right. right. left. auto. }
          apply In_proj in Hc. destruct Hc as [Hc Hcloc].
          assert (Hctid : b_tid c = b_tid w) by (apply pend_In in Hc; tauto).
          assert (Hcw : c <> w).
          { intros ->. pose proof (pend_pfx_NoDup (b_tid w) k) as Hnd'.
            assert (NoDup (proj (b_loc w) (pend (b_tid w) (pfx k)))) by (apply NoDup_filter; auto).
            rewrite Hp in H. apply NoDup_remove_2 in H. apply H. apply in_or_app. right. left. auto. }
          assert (Hbefore : before s w c).
          { apply before_pfx with k. apply before_pend with (b_tid w).
            apply before_filter_inv with (at_loc (b_loc w)). fold (proj (b_loc w) (pend (b_tid w) (pfx k))).
            rewrite Hp. replace (l1 ++ w :: c :: l2) with ((l1 ++ [w]) ++ c :: l2)
              by (rewrite <- app_assoc; reflexivity).
            apply before_app_lr; [apply in_or_app; right; left; auto | left; auto]. }
          assert (Hbefore' : before s c w).
          { apply Hmax; auto. unfold pending. rewrite Hctid. auto. }
          assert (Hwc : is_write c) by (apply pend_In in Hc; tauto).
          assert (Hww : is_write w) by (apply pend_In in Hin; tauto).
          eapply before_asym_u; [| | exact Hbefore | exact Hbefore'];
            apply unique_occ_nonflush; [destruct w | destruct c]; cbn in *; tauto.
    Qed.

    (** Two pending writes of one thread at one location are ordered in the
        trace as their issue order (FIFO). *)
    Lemma head_at_unique k w w' : head_at k w -> head_at k w' -> b_loc w = b_loc w' -> b_tid w = b_tid w' -> w = w'.
    Proof.
      intros H H' Hloc Htid. unfold head_at in *. rewrite Hloc, Htid in H. congruence.
    Qed.

    Lemma removes_head_unique j w w' : removes j w -> removes j w' -> w = w'.
    Proof.
      intros [[h Hf] Hh] [[h' Hf'] Hh']. unfold at_idx in *.
      rewrite Hf in Hf'. inversion Hf'; subst.
      eapply head_at_unique; eauto.
    Qed.

    (** *** The global value *)

    Definition no_flush_before (k : nat) (x : Loc C) : Prop :=
      forall j t, j < k -> ~ flush_at j t x.

    Definition last_flush_before (k : nat) (x : Loc C) (j : nat) : Prop :=
      (exists t, flush_at j t x) /\ j < k /\
      forall j' t', j < j' < k -> ~ flush_at j' t' x.

    Lemma cg_step_nonflush x k b :
      at_idx k b -> (forall t, b <> BF t (b_handle b) x) ->
      cg (state_after x (pfx (S k))) = cg (state_after x (pfx k)).
    Proof.
      intros Hk Hnf. rewrite (pfx_S k b Hk). rewrite state_after_snoc.
      unfold step_at. destruct (at_loc x b) eqn:Hx; auto.
      apply at_loc_true in Hx.
      destruct b as [t h y v a | t h y a v | t h y]; cbn in *; auto.
      subst y. exfalso. apply (Hnf t). reflexivity.
    Qed.

    Lemma cg_no_flush k x : no_flush_before k x -> cg (state_after x (pfx k)) = 0.
    Proof.
      induction k as [| k IH]; intros H.
      - reflexivity.
      - destruct (le_lt_dec (length s) k) as [Hlen | Hlen].
        + rewrite pfx_S_none by auto. apply IH. intros j t Hj. apply H. lia.
        + destruct (nth_error s k) as [b |] eqn:Hb; [| apply nth_error_None in Hb; lia].
          assert (Hnf : forall t, b <> BF t (b_handle b) x).
          { intros t Heq. rewrite Heq in Hb. apply (H k t); [lia |]. exists (b_handle b). exact Hb. }
          rewrite (cg_step_nonflush x k b Hb Hnf).
          apply IH. intros j t Hj. apply H. lia.
    Qed.

    Lemma cg_after_removal j w :
      removes j w -> cg (state_after (b_loc w) (pfx (S j))) = b_val w.
    Proof.
      intros [[h Hf] Hh]. rewrite (pfx_S j _ Hf). rewrite state_after_snoc.
      unfold step_at.
      replace (at_loc (b_loc w) (BF (b_tid w) h (b_loc w))) with true
        by (symmetry; apply at_loc_true; reflexivity).
      unfold next. rewrite bookkeeping. unfold head_at in Hh.
      destruct (proj (b_loc w) (pend (b_tid w) (pfx j))) as [| c l]; [discriminate |].
      cbn in Hh. inversion Hh; subst c. reflexivity.
    Qed.

    Lemma cg_last_flush k x j u :
      last_flush_before k x j -> removes j u -> cg (state_after x (pfx k)) = b_val u.
    Proof.
      intros (Hf & Hjk & Hno) Hr.
      assert (Hx : b_loc u = x).
      { destruct Hf as [t [h Hf]]. destruct Hr as [[h' Hr] _]. unfold at_idx in *.
        rewrite Hf in Hr. inversion Hr. reflexivity. }
      subst x.
      induction k as [| k IH]; [lia |].
      destruct (le_lt_dec (length s) k) as [Hlen | Hlen].
      - rewrite pfx_S_none by auto.
        destruct Hf as [t [h Hf]]. apply at_idx_lt in Hf.
        apply IH; [lia |]. intros j' t' Hj'. apply Hno. lia.
      - destruct (lt_eq_lt_dec j k) as [[Hlt | Heq] | Hgt]; [| subst j; apply cg_after_removal; auto | lia].
        destruct (nth_error s k) as [b |] eqn:Hb; [| apply nth_error_None in Hb; lia].
        assert (Hnf : forall t, b <> BF t (b_handle b) (b_loc u)).
        { intros t Heq. rewrite Heq in Hb. apply (Hno k t); [lia |]. exists (b_handle b). exact Hb. }
        rewrite (cg_step_nonflush (b_loc u) k b Hb Hnf).
        apply IH; [lia |]. intros j' t' Hj'. apply Hno. lia.
    Qed.

    (** *** Facts that need every block to be enabled *)

    Section Enabled.
      Hypothesis Hen : forall x, enabled_along x s.

      (** Every flush block publishes some pending write. *)
      Lemma flush_effective j t x :
        flush_at j t x -> exists u, removes j u /\ b_tid u = t /\ b_loc u = x.
      Proof.
        intros [h Hj].
        specialize (Hen x j (BF t h x) Hj eq_refl). fold (pfx j) in Hen.
        apply flush_enabled_iff in Hen.
        destruct (proj x (pend t (pfx j))) as [| u l] eqn:Hp; [congruence |].
        assert (Hu : In u (proj x (pend t (pfx j)))) by (rewrite Hp; left; auto).
        apply In_proj in Hu. destruct Hu as [Hu Hux].
        assert (Hut : b_tid u = t) by (apply pend_In in Hu; tauto).
        exists u. split; [| auto]. split.
        - exists h. rewrite Hut, Hux. exact Hj.
        - unfold head_at. rewrite Hut, Hux, Hp. reflexivity.
      Qed.

      (** A read block returns the forwarded value or the global value
          ([RdF] / [RdM]). *)
      Lemma read_value i r :
        at_idx i r -> is_read r ->
        (exists u, last_at i u /\ b_tid u = b_tid r /\ b_loc u = b_loc r /\ b_val u = b_val r) \/
        (proj (b_loc r) (pend (b_tid r) (pfx i)) = [] /\
         b_val r = cg (state_after (b_loc r) (pfx i))).
      Proof.
        intros Hi Hr. destruct r as [| t h x a v |]; cbn in Hr; try contradiction.
        specialize (Hen x i _ Hi eq_refl). fold (pfx i) in Hen. cbn in Hen.
        rewrite bookkeeping in Hen.
        destruct Hen as [[Hne Hv] | [Hnil Hv]].
        - left. cbn.
          destruct (proj x (pend t (pfx i))) as [| c l] eqn:Hp; [exfalso; apply Hne; reflexivity |].
          set (u := last (c :: l) c).
          assert (Hlast : c :: l = removelast (c :: l) ++ [u]) by (apply app_removelast_last; discriminate).
          assert (Hu : In u (c :: l)) by (rewrite Hlast; apply in_or_app; right; left; auto).
          assert (Hu' : In u (proj x (pend t (pfx i)))) by (rewrite Hp; auto).
          apply In_proj in Hu'. destruct Hu' as [Hu' Hux].
          assert (Hut : b_tid u = t) by (apply pend_In in Hu'; tauto).
          exists u. split; [| split; [auto | split; auto]].
          + unfold last_at. rewrite Hut, Hux, Hp. apply hd_error_rev_iff.
            exists (removelast (c :: l)). exact Hlast.
          + rewrite Hv. rewrite Hlast. rewrite map_app. cbn. rewrite last_app_single. reflexivity.
        - right. cbn. destruct (proj x (pend t (pfx i))); [| cbn in Hnil; discriminate].
          auto.
      Qed.

    End Enabled.

  End Indexed.

  (** ** Drained traces and the witness they realize (Def. mem:def:realize) *)

  Section Realized.
    Context {C : Cfg}.

    Variable s : trace C.

    (** A trace is drained when no thread has a pending write after it. *)
    Definition drained : Prop := forall t, pend t s = [].

    (** Publication order: [a] and [b] are writes at one location, and the
        flush block publishing [a] precedes the one publishing [b]. *)
    Definition pub_before (a b : block C) : Prop :=
      is_write a /\ is_write b /\ b_loc a = b_loc b /\
      exists ja jb, removes C s ja a /\ removes C s jb b /\ ja < jb.

    (** The source of a read: [u] is the youngest pending write of the
        reader's thread at the location ([RdF]), or nothing of the reader's
        thread is pending at the location and [u] is the write published by
        the last flush at the location before the read ([RdM]).  A read
        with no source reads the initial value. *)
    Definition src (u r : block C) : Prop :=
      is_write u /\ is_read r /\ b_loc u = b_loc r /\
      exists i, at_idx C s i r /\
        ((last_at C s i u /\ b_tid u = b_tid r) \/
         (proj (b_loc r) (pend (b_tid r) (pfx C s i)) = [] /\
          exists j, last_flush_before C s i (b_loc r) j /\ removes C s j u)).

    (** [s] realizes the witness [w]: the modification order of [w] is the
        publication order of [s], and the reads-from relation of [w] is the
        source relation of [s]. *)
    Definition realizes (w : Decl.witness C) : Prop :=
      (forall a b, Decl.mo w a b <-> pub_before a b) /\
      (forall u r, Decl.rf w u r <-> src u r).

    (** A trace realizes at most one witness, up to extensional equality. *)
    Lemma realizes_ext (w w' : Decl.witness C) :
      realizes w -> realizes w' ->
      (forall a b, Decl.mo w a b <-> Decl.mo w' a b) /\
      (forall u r, Decl.rf w u r <-> Decl.rf w' u r).
    Proof.
      intros [Hmo Hrf] [Hmo' Hrf']. split.
      - intros a b. split; intros H; [apply Hmo'; apply Hmo | apply Hmo; apply Hmo']; exact H.
      - intros u r. split; intros H; [apply Hrf'; apply Hrf | apply Hrf; apply Hrf']; exact H.
    Qed.

    Lemma last_flush_before_unique i x j j' :
      last_flush_before C s i x j -> last_flush_before C s i x j' -> j = j'.
    Proof.
      intros ([t Hf] & Hj & Hno) ([t' Hf'] & Hj' & Hno').
      destruct (lt_eq_lt_dec j j') as [[Hlt | Heq] | Hgt]; auto; exfalso.
      - apply (Hno j' t'); auto.
      - apply (Hno' j t); auto.
    Qed.

    (** A location flushed before [i] has a last flush before [i]. *)
    Lemma last_flush_exists i x :
      (exists j t, j < i /\ flush_at C s j t x) -> exists j, last_flush_before C s i x j.
    Proof.
      induction i as [| i IH]; intros (j & t & Hj & Hf); [lia |].
      destruct (classic (exists t', flush_at C s i t' x)) as [[t' Hf'] | Hnf].
      - exists i. split; [eauto |]. split; [lia |]. intros j' t'' Hj'. lia.
      - assert (Hji : j < i).
        { destruct (lt_eq_lt_dec j i) as [[H | H] | H]; auto; [| lia].
          subst j. exfalso. apply Hnf. exists t. exact Hf. }
        destruct IH as [j' (Hf'' & Hj' & Hno)]; [exists j, t; auto |].
        exists j'. split; auto. split; [lia |]. intros j'' t'' Hj'' Hf3.
        destruct (lt_dec j'' i) as [Hlt | Hge]; [eapply Hno; eauto; lia |].
        assert (j'' = i) by lia. subst j''. apply Hnf. exists t''. exact Hf3.
    Qed.

    Hypothesis Hnd : NoDup (hide s).

    (** Every read has at most one source. *)
    Lemma src_unique u u' r : src u r -> src u' r -> u = u'.
    Proof.
      intros (Hwu & Hr & Hl & i & Hi & Hu) (Hwu' & _ & Hl' & i' & Hi' & Hu').
      assert (Hnf : ~ is_flush r) by (destruct r; cbn in *; tauto).
      assert (i' = i) by (apply (at_idx_unique C s Hnd i' i r Hnf Hi' Hi)).
      subst i'.
      assert (Hnin : forall v, last_at C s i v -> b_tid v = b_tid r -> b_loc v = b_loc r ->
                     proj (b_loc r) (pend (b_tid r) (pfx C s i)) <> []).
      { intros v Hv Ht Hlv Hp. apply last_at_pending in Hv.
        assert (Hin : In v (proj (b_loc r) (pend (b_tid r) (pfx C s i)))).
        { apply In_proj. rewrite <- Ht. split; [exact Hv | exact Hlv]. }
        rewrite Hp in Hin. inversion Hin. }
      destruct Hu as [[Hlu Ht] | [Hp (j & Hlf & Hrj)]];
        destruct Hu' as [[Hlu' Ht'] | [Hp' (j' & Hlf' & Hrj')]].
      - unfold last_at in Hlu, Hlu'. rewrite Ht, Hl in Hlu. rewrite Ht', Hl' in Hlu'. congruence.
      - exfalso. exact (Hnin u Hlu Ht Hl Hp').
      - exfalso. exact (Hnin u' Hlu' Ht' Hl' Hp).
      - assert (j' = j) by (eapply last_flush_before_unique; eauto). subst j'.
        eapply removes_head_unique; eauto.
    Qed.

    (** The publication order relates no write to itself. *)
    Lemma pub_before_irrefl a : ~ pub_before a a.
    Proof.
      intros (_ & _ & _ & ja & jb & Hja & Hjb & Hlt).
      assert (ja = jb) by (eapply removes_unique; eauto). lia.
    Qed.

    (** A read returns the value of its source, and a read with no source
        returns the initial value [0]. *)
    Section Values.
      Hypothesis Hen : forall x, enabled_along x s.

      Lemma src_val u r : src u r -> b_val u = b_val r.
      Proof.
        intros (Hwu & Hr & Hl & i & Hi & Hu).
        destruct (read_value C s Hen i r Hi Hr) as [(v & Hlv & Htv & Hxv & Hv) | [Hp Hv]].
        - destruct Hu as [[Hlu Ht] | [Hp (j & Hlf & Hrj)]].
          + unfold last_at in Hlu, Hlv. rewrite Ht, Hl in Hlu. rewrite Htv, Hxv in Hlv.
            congruence.
          + exfalso. apply last_at_pending in Hlv.
            assert (Hin : In v (proj (b_loc r) (pend (b_tid r) (pfx C s i)))).
            { apply In_proj. rewrite <- Htv. split; [exact Hlv | exact Hxv]. }
            rewrite Hp in Hin. inversion Hin.
        - destruct Hu as [[Hlu Ht] | [_ (j & Hlf & Hrj)]].
          + exfalso. apply last_at_pending in Hlu.
            assert (Hin : In u (proj (b_loc r) (pend (b_tid r) (pfx C s i)))).
            { apply In_proj. rewrite <- Ht. split; [exact Hlu | exact Hl]. }
            rewrite Hp in Hin. inversion Hin.
          + rewrite Hv. symmetry. eapply cg_last_flush; eauto.
      Qed.

      Lemma src_none_val r i :
        at_idx C s i r -> is_read r -> (forall u, ~ src u r) -> b_val r = 0.
      Proof.
        intros Hi Hr Hno.
        destruct (read_value C s Hen i r Hi Hr) as [(v & Hlv & Htv & Hxv & Hv) | [Hp Hv]].
        - exfalso. apply (Hno v).
          assert (Hwv : is_write v) by (eapply pending_write; eapply last_at_pending; exact Hlv).
          split; [exact Hwv |]. split; [exact Hr |]. split; [exact Hxv |].
          exists i. split; [exact Hi |]. left. split; [exact Hlv | exact Htv].
        - rewrite Hv. apply cg_no_flush. intros j t Hj Hf.
          (* the last flush at the location before the read publishes a source *)
          destruct (last_flush_exists i (b_loc r)) as [j' Hlf]; [exists j, t; auto |].
          assert (Hf' : exists t', flush_at C s j' t' (b_loc r)) by (destruct Hlf as (Hf' & _); exact Hf').
          destruct Hf' as [t' Hf'].
          destruct (flush_effective C s Hen j' t' (b_loc r) Hf') as (u & Hru & Hut & Hux).
          apply (Hno u).
          assert (Hwu : is_write u) by (eapply removes_write; exact Hru).
          split; [exact Hwu |]. split; [exact Hr |]. split; [exact Hux |].
          exists i. split; [exact Hi |]. right. split; [exact Hp |].
          exists j'. split; [exact Hlf | exact Hru].
      Qed.

    End Values.

  End Realized.

  (** ** Renaming the handles of flush blocks *)

  Section FlushRename.
    Context {C : Cfg}.

    (** [fnorm] resets the handle of a flush block; [s'] is a flush
        renaming of [s] when the two traces agree block by block up to the
        handles of their flush blocks. *)
    Definition fnorm (b : block C) : block C :=
      match b with BF t _ x => BF t 0 x | _ => b end.

    Definition flush_renaming (s s' : trace C) : Prop := map fnorm s = map fnorm s'.

    Lemma flush_renaming_refl s : flush_renaming s s.
    Proof. reflexivity. Qed.

    Lemma flush_renaming_sym s s' : flush_renaming s s' -> flush_renaming s' s.
    Proof. unfold flush_renaming. auto. Qed.

    Lemma flush_renaming_trans s s' s'' :
      flush_renaming s s' -> flush_renaming s' s'' -> flush_renaming s s''.
    Proof. unfold flush_renaming. congruence. Qed.

    Lemma fnorm_nonflush b : ~ is_flush b -> fnorm b = b.
    Proof. intros H. destruct b; cbn in *; [reflexivity | reflexivity | exfalso; exact (H Logic.I)]. Qed.

    Lemma fnorm_eq_nonflush b b' : fnorm b' = fnorm b -> ~ is_flush b -> b' = b.
    Proof.
      intros H Hb. rewrite (fnorm_nonflush b Hb) in H. subst b.
      destruct b'; cbn in *; [reflexivity | reflexivity | exfalso; exact (Hb Logic.I)].
    Qed.

    Lemma fnorm_eq_flush b' t h x : fnorm b' = fnorm (BF t h x) -> exists h', b' = BF t h' x.
    Proof. destruct b'; cbn; intros H; inversion H; subst; eauto. Qed.

    Lemma b_loc_fnorm b : b_loc (fnorm b) = b_loc b.
    Proof. destruct b; reflexivity. Qed.

    Lemma enabled_fnorm b st : enabled (fnorm b) st = enabled b st.
    Proof. destruct b; reflexivity. Qed.

    Lemma pend_fnorm t s : pend t (map fnorm s) = pend t s.
    Proof.
      unfold pend. generalize (@nil (block C)) as acc.
      induction s as [| b s IH]; intros acc; [reflexivity |].
      cbn. rewrite <- IH. f_equal. destruct b; reflexivity.
    Qed.

    Lemma state_after_fnorm x s : state_after x (map fnorm s) = state_after x s.
    Proof.
      unfold state_after. generalize init_state as st.
      induction s as [| b s IH]; intros st; [reflexivity |].
      cbn. rewrite <- IH. f_equal. destruct b; reflexivity.
    Qed.

    Lemma hide_fnorm s : hide (map fnorm s) = hide s.
    Proof.
      unfold hide. induction s as [| b s IH]; [reflexivity |].
      destruct b; cbn; rewrite ?IH; reflexivity.
    Qed.

    (** *** Invariance *)

    Section Renaming.
      Variables s s' : trace C.
      Hypothesis Hfr : flush_renaming s s'.

      Lemma pend_flush_renaming t : pend t s = pend t s'.
      Proof. rewrite <- (pend_fnorm t s), <- (pend_fnorm t s'). f_equal. exact Hfr. Qed.

      Lemma state_after_flush_renaming x : state_after x s = state_after x s'.
      Proof. rewrite <- (state_after_fnorm x s), <- (state_after_fnorm x s'). f_equal. exact Hfr. Qed.

      Lemma hide_flush_renaming : hide s = hide s'.
      Proof. rewrite <- (hide_fnorm s), <- (hide_fnorm s'). f_equal. exact Hfr. Qed.

      Lemma flush_renaming_firstn k : flush_renaming (firstn k s) (firstn k s').
      Proof. unfold flush_renaming. rewrite <- !firstn_map. f_equal. exact Hfr. Qed.

      Lemma flush_renaming_nth i b :
        nth_error s i = Some b -> exists b', nth_error s' i = Some b' /\ fnorm b' = fnorm b.
      Proof.
        intros H.
        assert (Hm : nth_error (map fnorm s) i = Some (fnorm b)) by (rewrite nth_error_map, H; reflexivity).
        unfold flush_renaming in Hfr. rewrite Hfr, nth_error_map in Hm.
        destruct (nth_error s' i) as [b' |]; cbn in Hm; [| discriminate].
        exists b'. inversion Hm. auto.
      Qed.

      Lemma at_idx_flush_renaming i b : ~ is_flush b -> at_idx C s i b -> at_idx C s' i b.
      Proof.
        intros Hb H. destruct (flush_renaming_nth i b H) as (b' & H' & Heq).
        unfold at_idx. rewrite H'. f_equal. eapply fnorm_eq_nonflush; eauto.
      Qed.

      Lemma flush_at_flush_renaming j t x : flush_at C s j t x -> flush_at C s' j t x.
      Proof.
        intros [h H]. destruct (flush_renaming_nth j _ H) as (b' & H' & Heq).
        apply fnorm_eq_flush in Heq. destruct Heq as [h' ->]. exists h'. exact H'.
      Qed.

      Lemma pend_pfx_flush_renaming t k : pend t (pfx C s k) = pend t (pfx C s' k).
      Proof.
        unfold pfx. rewrite <- (pend_fnorm t (firstn k s)), <- (pend_fnorm t (firstn k s')).
        f_equal. exact (flush_renaming_firstn k).
      Qed.

      Lemma head_at_flush_renaming k w : head_at C s k w -> head_at C s' k w.
      Proof. unfold head_at. rewrite pend_pfx_flush_renaming. auto. Qed.

      Lemma last_at_flush_renaming k w : last_at C s k w -> last_at C s' k w.
      Proof. unfold last_at. rewrite pend_pfx_flush_renaming. auto. Qed.

      Lemma removes_flush_renaming j w : removes C s j w -> removes C s' j w.
      Proof.
        intros [Hf Hh]. split; [apply flush_at_flush_renaming | apply head_at_flush_renaming]; auto.
      Qed.

    End Renaming.

    Lemma enabled_along_flush_renaming s s' x :
      flush_renaming s s' -> enabled_along x s -> enabled_along x s'.
    Proof.
      intros Hfr Hen i b Hi Hloc.
      destruct (flush_renaming_nth s' s (flush_renaming_sym s s' Hfr) i b Hi) as (b0 & H0 & Heq).
      assert (Hl0 : b_loc b0 = x) by (rewrite <- b_loc_fnorm, Heq, b_loc_fnorm; exact Hloc).
      specialize (Hen i b0 H0 Hl0).
      rewrite <- (state_after_flush_renaming (firstn i s) (firstn i s') (flush_renaming_firstn s s' Hfr i)).
      rewrite <- enabled_fnorm, <- Heq, enabled_fnorm. exact Hen.
    Qed.

    Lemma contract_flush_renaming I s s' :
      flush_renaming s s' -> contract I s -> contract I s'.
    Proof.
      intros Hfr Hc s1 t h x s2 m Hs Hm m' Hin Hlt.
      unfold flush_renaming in Hfr. rewrite Hs, map_app in Hfr. cbn in Hfr.
      apply map_eq_app in Hfr. destruct Hfr as (l1 & l2 & -> & H1 & H2).
      apply map_eq_cons in H2. destruct H2 as (b & l3 & -> & Hb & _).
      destruct b as [? ? ? ? ? | ? ? ? ? ? | t0 h0 x0]; cbn in Hb; try discriminate Hb.
      assert (Htx : t0 = t /\ x0 = x) by (inversion Hb; auto). destruct Htx as [-> ->].
      assert (Hp : pend t l1 = pend t s1) by (apply pend_flush_renaming; exact H1).
      apply (Hc l1 t h0 x l3 m); [reflexivity | rewrite Hp; exact Hm | rewrite Hp; exact Hin | exact Hlt].
    Qed.

    Lemma V_flush_renaming I s s' : flush_renaming s s' -> (V I s <-> V I s').
    Proof.
      assert (Hdir : forall s s', flush_renaming s s' -> V I s -> V I s').
      { intros s0 s0' Hfr [Hc Hb]. split; [eapply contract_flush_renaming; eauto |].
        intros x. apply VBuf_proj_iff. eapply enabled_along_flush_renaming; [exact Hfr |].
        apply VBuf_proj_iff. apply Hb. }
      intros Hfr. split; apply Hdir; [exact Hfr | apply flush_renaming_sym; exact Hfr].
    Qed.

    Lemma drained_flush_renaming s s' : flush_renaming s s' -> (drained s <-> drained s').
    Proof.
      intros Hfr. unfold drained. split; intros H t; [rewrite <- (pend_flush_renaming s s' Hfr) | rewrite (pend_flush_renaming s s' Hfr)]; apply H.
    Qed.

    Lemma last_flush_before_flush_renaming s s' i x j :
      flush_renaming s s' -> last_flush_before C s i x j -> last_flush_before C s' i x j.
    Proof.
      intros Hfr ([t Hf] & Hj & Hno). split; [| split; [exact Hj |]].
      - exists t. eapply flush_at_flush_renaming; eauto.
      - intros j' t' Hj' Hf'. apply (Hno j' t' Hj').
        eapply flush_at_flush_renaming; [apply flush_renaming_sym; exact Hfr | exact Hf'].
    Qed.

    Lemma pub_before_flush_renaming_dir s s' a b :
      flush_renaming s s' -> pub_before s a b -> pub_before s' a b.
    Proof.
      intros Hfr (Ha & Hb & Hl & ja & jb & Hja & Hjb & Hlt).
      repeat split; auto. exists ja, jb.
      split; [| split; [| exact Hlt]]; eapply removes_flush_renaming; eauto.
    Qed.

    Lemma src_flush_renaming_dir s s' u r :
      flush_renaming s s' -> src s u r -> src s' u r.
    Proof.
      intros Hfr (Hu & Hr & Hl & i & Hi & Hcase).
      assert (Hnf : ~ is_flush r) by (destruct r; cbn in *; tauto).
      repeat split; auto. exists i. split; [eapply at_idx_flush_renaming; eauto |].
      destruct Hcase as [[Hlast Ht] | [Hp (j & Hlf & Hrj)]].
      - left. split; [eapply last_at_flush_renaming; eauto | exact Ht].
      - right. split; [rewrite <- (pend_pfx_flush_renaming s s' Hfr); exact Hp |].
        exists j. split; [eapply last_flush_before_flush_renaming | eapply removes_flush_renaming]; eauto.
    Qed.

    Lemma pub_before_flush_renaming s s' a b :
      flush_renaming s s' -> (pub_before s a b <-> pub_before s' a b).
    Proof.
      intros Hfr. split; apply pub_before_flush_renaming_dir; [exact Hfr | apply flush_renaming_sym; exact Hfr].
    Qed.

    Lemma src_flush_renaming s s' u r :
      flush_renaming s s' -> (src s u r <-> src s' u r).
    Proof.
      intros Hfr. split; apply src_flush_renaming_dir; [exact Hfr | apply flush_renaming_sym; exact Hfr].
    Qed.

    Lemma realizes_flush_renaming s s' (w : Decl.witness C) :
      flush_renaming s s' -> (realizes s w <-> realizes s' w).
    Proof.
      intros Hfr. unfold realizes. split; intros [Hmo Hrf]; split; intros a b.
      - rewrite Hmo. apply pub_before_flush_renaming. exact Hfr.
      - rewrite Hrf. apply src_flush_renaming. exact Hfr.
      - rewrite Hmo. symmetry. apply pub_before_flush_renaming. exact Hfr.
      - rewrite Hrf. symmetry. apply src_flush_renaming. exact Hfr.
    Qed.

    (** *** Fresh flush handles *)

    (** [freshen n s] gives the flush block at index [i] of [s] the handle
        [n + i]. *)
    Fixpoint freshen (n : nat) (s : trace C) : trace C :=
      match s with
      | [] => []
      | b :: s0 => (match b with BF t _ x => BF t n x | _ => b end) :: freshen (S n) s0
      end.

    Lemma freshen_renaming n s : flush_renaming s (freshen n s).
    Proof.
      unfold flush_renaming. revert n.
      induction s as [| b s IH]; intros n; [reflexivity |].
      cbn. rewrite <- IH. destruct b; reflexivity.
    Qed.

    Lemma freshen_flush n s i t h x : nth_error (freshen n s) i = Some (BF t h x) -> h = n + i.
    Proof.
      revert n i. induction s as [| b s IH]; intros n i H; [destruct i; discriminate |].
      destruct i as [| i]; cbn in H.
      - destruct b; inversion H; lia.
      - apply IH in H. lia.
    Qed.

    (** The flush blocks of [s] carry pairwise distinct handles, none of
        which is the handle of an operation of [X]. *)
    Definition fresh_flush_handles (X : Decl.cand C) (s : trace C) : Prop :=
      (forall i j t t' h x x', at_idx C s i (BF t h x) -> at_idx C s j (BF t' h x') -> i = j) /\
      (forall i t h x b, at_idx C s i (BF t h x) -> In b (Decl.ops X) -> b_handle b <> h).

    Lemma freshen_fresh (X : Decl.cand C) s :
      fresh_flush_handles X (freshen (S (list_max (map b_handle (Decl.ops X)))) s).
    Proof.
      split.
      - intros i j t t' h x x' Hi Hj. unfold at_idx in Hi, Hj.
        apply freshen_flush in Hi. apply freshen_flush in Hj. lia.
      - intros i t h x b Hi Hb. unfold at_idx in Hi. apply freshen_flush in Hi.
        assert (Hle : Forall (fun k => k <= list_max (map b_handle (Decl.ops X)))
                             (map b_handle (Decl.ops X))) by (apply list_max_le; lia).
        rewrite Forall_forall in Hle. specialize (Hle (b_handle b) (in_map _ _ _ Hb)). lia.
    Qed.

  End FlushRename.

End Pending.
