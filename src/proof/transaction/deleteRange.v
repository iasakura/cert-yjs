(** The transaction's delete loops (issue #133, plan section 5):
    [Transaction.deleteRange] tombstones a whole clock range, splitting at
    the range boundaries so the deletion covers exactly the requested chars,
    and [Transaction.applyDeleteSpans] retries the buffered spans plus a
    decoded batch, keeping what did not land; both record what they
    tombstone through [Transaction.deleteNode].

    The specs: [wp_Transaction__deleteRange] over [own_store_state] and the
    record, stepping the pool by [pool_after_delete] and reporting what
    became of the range as [deletions_applied], and
    [wp_Transaction__applyDeleteSpans] over the transaction whole (issue
    #219), the second half of [Transaction.applyUpdate]: it takes the
    transaction as [integrateStructs] left it and gives [own_transaction]
    back with the promise that no read shows a received deletion's
    character ([is_delete_set_lb], issue #133). The loops speak indices,
    addresses and runs; the store is
    opened and re-closed around the node-level core by
    [wp_Transaction__deleteNode_store] and the store's node borrow
    [own_store_state_node_acc]. The [#[local]] stepping stones
    [wp_Transaction__applyDeleteSpans_state] (at the pool) and
    [wp_Transaction__applyDeleteSpans_data] (over the store's data) carry
    the public form. *)
From New.proof Require Import proof_prelude.
From New.code.github_com.iasakura.cert_yjs Require Import yjs.
From New.generatedproof.github_com.iasakura.cert_yjs Require Import yjs.
From New.proof Require Import core.
From New.proof Require Import algebra.
From New.proof Require Import prelude.
From New.proof Require Import history.
From New.proof.id Require Import id.
From New.proof.item Require Import item.
From New.proof.ytype Require Import ytype.
From New.proof.sync_proof Require Import base mutex rwmutex rwmutex_guard.
From New.proof Require Import tok_set.
From iris.algebra Require Import auth gmap gset.
From iris.algebra.lib Require Import dfrac_agree.
From stdpp Require Import sorting.
Local Open Scope Z_scope.
From New.proof.store Require Import store.
From New.proof.transaction Require Import model heap wp_private.
From RecordUpdate Require Import RecordSet.

Section transaction_deleteRange.

Context `{hG: heapGS Σ, !ffi_semantics _ _}.

Context {sem : go.Semantics} {package_sem : yjs.Assumptions}.

Set Default Proof Using "Type*".

Notation A := (list w16).

Notation P := go_string.

Local Notation TId := (TypeId P).

Local Notation Op := (TId * @YjsOperation A)%type.

Local Notation Ev := (@Event Op).

Local Notation DocModel := (gmap TId (list (YjsItem A))).

Context {seq_inG : inG Σ (authR (gmapUR loc (gsetUR (YjsItem A))))}.
Context {acc_inG : inG Σ (authR (gsetUR YjsId))}.
Context {ftypes_inG : inG Σ (dfrac_agreeR (leibnizO store_state))}.
Context {observed_inG : ghost_varG Σ (list (YjsItem A * bool))}.
Context {observers_inG : inG Σ (authR (gsetUR (gname * go_string)))}.
Context {observers_agree_inG : inG Σ (dfrac_agreeR (leibnizO registered_entries))}.

(* ===== lemmas ============================================================= *)

(** One step of [Transaction.deleteRange]'s loop: what the range up to [cur]
    reported at the pool [p], and the ids from [cur] to [cur'] all tombstoned
    at the pool [p'] that the step leaves, report the range up to [cur'] at
    [p']. *)
#[local] Lemma range_deleted_step (client dclock cur cur' : w64) (covered : bool) (p p' : pool) :
  pool_invs p' ->
  pool_after_delete p p' ->
  (uint.Z dclock <= uint.Z cur)%Z -> (uint.Z cur <= uint.Z cur')%Z ->
  delete_set_tombstoned (range_ids client dclock (w64_word_instance.(word.sub) cur dclock)) (all_runs p) ∧
    (covered = true ->
     ids_tombstoned (range_ids client dclock (w64_word_instance.(word.sub) cur dclock)) (all_runs p)) ->
  ids_tombstoned (range_ids client cur (w64_word_instance.(word.sub) cur' cur)) (all_runs p') ->
  delete_set_tombstoned (range_ids client dclock (w64_word_instance.(word.sub) cur' dclock)) (all_runs p') ∧
    (covered = true ->
     ids_tombstoned (range_ids client dclock (w64_word_instance.(word.sub) cur' dclock)) (all_runs p')).
Proof using Type*.
  move=> Hinvs Hfacts Hle Hle' [Hdead Hcovered] Hstep.
  have -> : range_ids client dclock (w64_word_instance.(word.sub) cur' dclock)
          = range_ids client dclock (w64_word_instance.(word.sub) cur dclock)
              ∪ range_ids client cur (w64_word_instance.(word.sub) cur' cur).
  { apply stdpp.sets.set_eq => i. rewrite elem_of_union !range_ids_elem.
    have -> : uint.nat (w64_word_instance.(word.sub) cur' dclock) = (uint.nat cur' - uint.nat dclock)%nat by word.
    have -> : uint.nat (w64_word_instance.(word.sub) cur dclock) = (uint.nat cur - uint.nat dclock)%nat by word.
    have -> : uint.nat (w64_word_instance.(word.sub) cur' cur) = (uint.nat cur' - uint.nat cur)%nat by word.
    have H1 : (uint.nat dclock <= uint.nat cur)%nat by word.
    have H2 : (uint.nat cur <= uint.nat cur')%nat by word.
    split; [| intuition lia].
    move=> [Hcid Hbounds]. destruct (decide (clock i < uint.nat cur)%nat); [left | right]; split_and!; lia. }
  split.
  - apply delete_set_tombstoned_union.
    + exact (delete_set_tombstoned_refine _ p p' (proj1 (proj2 (proj2 Hfacts))) Hdead).
    + exact (delete_set_tombstoned_of_ids_tombstoned _ p' Hinvs Hstep).
  - move=> Hcov i /elem_of_union [Hi | Hi]; [| exact (Hstep i Hi)].
    exact (ids_tombstoned_dead_kept _ p p' (proj1 (proj2 (proj2 (proj2 Hfacts)))) (Hcovered Hcov) i Hi).
Qed.

(** [Transaction.deleteRange]: tombstone the chars [(client, dclock) ..
    (client, dclock + dlen)) that are integrated. Each iteration looks the
    current char up, makes it START a node ([splitAtAndGetRight]), makes the
    range's last char END that node when the range stops inside it
    ([splitAtAndGetLeft]), and tombstones the node whole ([deleteNode]).

    The pool steps by [pool_after_delete] (each type's document survives, no
    type disappears, live and dead chars refine), which is what the caller
    needs to put the store invariant back together. On top of that the loop
    REPORTS what it did with the range ([deletions_applied]): no live char
    has an id of the range, whether or not all of them are here; when it
    returns [true] all of them are, each in a run that is now tombstoned;
    and no char outside the range is newly tombstoned. That is the content
    half, and it is what lets the store's delete set take the ids of a whole
    batch ([own_delete_set_sweep]).

    Nothing is claimed about a span whose clock range WRAPS. Spans come off
    the wire, so a peer can send one; the Go loop's [cur < clock + length]
    test then fails immediately and the loop tombstones nothing, which is
    exactly what the guarded postcondition says. *)
(* NB: the two range binders are [dclock] / [dlen], not [clock] / [length]:
   the Go parameters are called [clock] and [length], but those are [YjsId]'s
   clock projection and [list]'s length in Rocq, and shadowing them breaks
   every [clock (item_id ...)] / [length (run_items r)] below. *)
Lemma wp_Transaction__deleteRange (tr s : loc) (state : store_state)
    (client dclock dlen : w64) (inserted tombstoned : gset YjsId) (changed : gset loc) :
  tombstoned ⊆ pool_tombstoned (ss_pool state) ->
  {{{ is_pkg_init yjs ∗ own_store_state s 1 state ∗
      own_transaction_changes tr s inserted tombstoned changed }}}
    tr @! (go.PointerType yjs.Transaction) @! "deleteRange" #client #dclock #dlen
  {{{ (p' : pool) (locs' : gmap loc (list loc)) (covered : bool)
      (tombstoned' : gset YjsId) (changed' : gset loc), RET #covered;
      own_store_state s 1 (state <| ss_pool := p' |> <| ss_locs := locs' |>) ∗
      own_transaction_changes tr s inserted tombstoned' changed' ∗
      ⌜pool_after_delete (ss_pool state) p'⌝ ∗
      ⌜range_no_overflow dclock dlen ->
         deletions_applied (range_ids client dclock dlen)
           (if covered then ∅ else range_ids client dclock dlen)
           (all_runs (ss_pool state)) (all_runs p')⌝ ∗
      (* the transaction's record of this sweep: it grows by exactly the
         chars tombstoned here, which were live and sit in the types it
         marks *)
      ⌜tombstone_pass (pool_tombstoned (ss_pool state)) tombstoned (pool_tombstoned p') tombstoned'⌝ ∗
      ⌜changed ⊆ changed'⌝ ∗
      ⌜ids_in_types p' (tombstoned' ∖ tombstoned) changed'⌝ ∗
      ⌜∀ q, q ∈ changed' -> q ∈ changed ∨ is_Some (p' !! q)⌝ }}}.
Proof using Type*.
  move=> Hsub.
  iIntros (Φ) "(#Hpkg & Hruns & Hchanges) HΦ".
  destruct state as [client0 k0 locs p bind pend pdel]. simpl in *.
  iDestruct (own_transaction_changes_store_acc with "Hchanges") as "[Htrstore Hchangesback]".
  wp_method_call. wp_call. wp_call. wp_auto.
  iDestruct ("Hchangesback" with "Htrstore") as "Hchanges".
  iAssert (∃ (cur : w64) (cov : bool) (locs_i : gmap loc (list loc)) (p_i : pool)
             (tombstoned_i : gset YjsId) (changed_i : gset loc),
    "Hcur" ∷ cur_ptr ↦ cur ∗
    "Hcov" ∷ covered_ptr ↦ cov ∗
    "Hruns" ∷ own_store_state s 1 (MkStoreState client0 k0 locs_i p_i bind pend pdel) ∗
    "Hchanges" ∷ own_transaction_changes tr s inserted tombstoned_i changed_i ∗
    "%Hcurb" ∷ ⌜(uint.Z dclock <= uint.Z cur)%Z⌝ ∗
    "%Hcovj" ∷ ⌜range_no_overflow dclock dlen ->
        delete_set_tombstoned (range_ids client dclock (w64_word_instance.(word.sub) cur dclock))
          (all_runs p_i) ∧
        (cov = true ->
         ids_tombstoned (range_ids client dclock (w64_word_instance.(word.sub) cur dclock))
           (all_runs p_i))⌝ ∗
    "%Hfacts" ∷ ⌜pool_after_delete p p_i⌝ ∗
    "%Htsub" ∷ ⌜tombstoned ⊆ tombstoned_i⌝ ∗
    "%Hcsub" ∷ ⌜changed ⊆ changed_i⌝ ∗
    "%Htomb" ∷ ⌜pool_tombstoned p_i = pool_tombstoned p ∪ tombstoned_i⌝ ∗
    "%Hfresh" ∷ ⌜(tombstoned_i ∖ tombstoned) ## pool_tombstoned p⌝ ∗
    "%Honly" ∷ ⌜range_no_overflow dclock dlen ->
        tombstoned_i ⊆ tombstoned ∪ range_ids client dclock dlen⌝ ∗
    "%Hcover" ∷ ⌜ids_in_types p_i (tombstoned_i ∖ tombstoned) changed_i⌝ ∗
    "%Hckeys" ∷ ⌜∀ q, q ∈ changed_i -> q ∈ changed ∨ is_Some (p_i !! q)⌝)%I
    with "[cur covered Hruns Hchanges]" as "IH".
  { iExists dclock, true, locs, p, tombstoned, changed. iFrame "cur covered Hruns Hchanges". iPureIntro.
    split_and!; [lia | | exact (pool_after_delete_refl p) | done | done | | | (move=> _; apply union_subseteq_l) | | ].
    - move=> _.
      have Hnone : ∀ i, i ∉ range_ids client dclock (w64_word_instance.(word.sub) dclock dclock).
      { move=> i. rewrite range_ids_elem /=.
        have -> : uint.nat (w64_word_instance.(word.sub) dclock dclock) = 0%nat by word.
        lia. }
      split; [move=> r Hr y Hy Hin; by destruct (Hnone _ Hin) | move=> _ i Hi; by destruct (Hnone _ Hi)].
    - symmetry. rewrite union_comm_L. exact (subseteq_union_1_L _ _ Hsub).
    - rewrite difference_diag_L. apply disjoint_empty_l.
    - rewrite difference_diag_L. apply ids_in_types_empty.
    - move=> q Hq. by left. }
  wp_for "IH".
  wp_if_destruct; last first.
  { iApply ("HΦ" $! p_i locs_i cov tombstoned_i changed_i). simpl. iFrame "Hruns Hchanges". iPureIntro.
    split_and!; [exact Hfacts | | exact (conj Htsub (conj Htomb Hfresh)) | exact Hcsub | exact Hcover | exact Hckeys].
    move=> Hnw. destruct (Hcovj Hnw) as [Hdead Hcovered].
    have Hwhole : range_ids client dclock dlen
                ⊆ range_ids client dclock (w64_word_instance.(word.sub) cur dclock).
    { move=> i. rewrite !range_ids_elem.
      have -> : uint.nat (w64_word_instance.(word.sub) cur dclock)
              = (uint.nat cur - uint.nat dclock)%nat by word.
      move: n Hnw. rewrite /range_no_overflow /= => Hstop Hnw2. word. }
    split_and!.
    - move=> r Hr y Hy Hin. exact (Hdead r Hr y Hy (Hwhole _ Hin)).
    - move=> i /elem_of_difference [Hi Hkept]. destruct cov; last by destruct (Hkept Hi).
      exact (Hcovered eq_refl i (Hwhole _ Hi)).
    - destruct cov; [apply empty_subseteq | done].
    - rewrite -/(pool_tombstoned p_i) -/(pool_tombstoned p) Htomb.
      apply union_least; [apply union_subseteq_l |]. etrans; [exact (Honly Hnw) |].
      apply union_mono; [exact Hsub | done]. }
  wp_apply wp_NewId.
  wp_apply (wp_store__GetNode_state s _ (MkStoreState client0 k0 locs_i p_i bind pend pdel)
              with "[$Hpkg $Hruns]").
  iIntros (nl found) "(Hruns & %Hres)". simpl in Hres.
  wp_auto.
  destruct found; last first.
  { iDestruct (own_store_state_run_wf with "Hruns") as %Hwf_none. simpl in Hwf_none.
    wp_auto. wp_for_post.
    iFrame "HΦ s client end tr".
    iExists (w64_word_instance.(word.add) cur (W64 1)), false, locs_i, p_i, tombstoned_i, changed_i.
    iFrame "Hcur Hcov Hruns Hchanges". iPureIntro.
    split_and!; [word | | exact Hfacts | exact Htsub | exact Hcsub | exact Htomb | exact Hfresh | exact Honly | exact Hcover | exact Hckeys].
    (* no char has the id [cur], so the report grows by it for free *)
    move=> Hnw. split; last done.
    move=> r Hr y Hy Hin.
    destruct (decide (clock (item_id y) < uint.nat cur)%nat) as [Hold | Hnew].
    - apply (proj1 (Hcovj Hnw) r Hr y Hy). move: Hin. rewrite !range_ids_elem.
      move=> [Hcid [Hlo _]]. split_and!; [exact Hcid | exact Hlo | word].
    - exfalso.
      have Hid : item_id y = MkYjsId (uint.nat client) (uint.nat cur).
      { move: Hin. rewrite range_ids_elem. destruct (item_id y) as [cid clk]. simpl in *.
        move=> [-> [_ Hhi]]. f_equal.
        move: Hhi Hnw l. rewrite /range_no_overflow. word. }
      apply elem_of_all_runs in Hr as (q & tm & Hq & Hr).
      have Hrmem : r ∈ all_runs p_i by (apply elem_of_all_runs; exists q, tm).
      apply list_elem_of_lookup in Hr as [kr Hkr].
      apply (Hres q kr). exists tm, r. split_and!; [exact Hq | exact Hkr |].
      apply (char_ids_run_covers r _ (Hwf_none r Hrmem)).
      rewrite /toYjsId /= -Hid /char_ids elem_of_list_to_set.
      apply list_elem_of_fmap. by exists y. }
  destruct Hres as (pw & kw & Hcovw & Hlocw).
  wp_auto.
  wp_apply wp_NewId.
  destruct Hcovw as (tmw & rw & Hpw & Hrw & Hrwcov).
  destruct (locs_i !! pw) as [lsw|] eqn:Hlsw; last done. simpl in Hlocw.
  iDestruct (own_store_state_run_wf with "Hruns") as %Hwf_i.
  wp_apply (wp_store__splitAtAndGetRight_state s _ (MkStoreState client0 k0 locs_i p_i bind pend pdel)
              pw tmw lsw kw rw nl Hpw Hlsw Hrw Hlocw Hrwcov with "[$Hpkg $Hruns]").
  iIntros (rl p1 locs1) "(Hruns & %Hrstep1)".
  iEval (simpl) in "Hruns".
  have Hrwslot : ∃ tm, p_i !! pw = Some tm ∧ tm_runs tm !! kw = Some rw := ex_intro _ tmw (conj Hpw Hrw).
  have Hrwwf : run_wf (run_items rw).
  { apply Hwf_i. apply (elem_of_all_runs p_i rw). exists pw, tmw.
    split; [exact Hpw | exact (list_elem_of_lookup_2 _ _ _ Hrw)]. }
  have Hsstep1 := pool_split_step_of_right _ _ _ _ _ _ _ _ _ Hrwslot Hrwcov Hrstep1.
  have Hstep1 : pool_after_split p_i p1 pw kw
    := pool_after_split_of_split_step _ _ _ _ _ _ Hwf_i Hsstep1.
  have Htomb1 : pool_tombstoned p1 = pool_tombstoned p ∪ tombstoned_i.
  { rewrite (pool_tombstoned_split_step _ _ _ _ _ _ Hsstep1). exact Htomb. }
  have Hcover1 : ids_in_types p1 (tombstoned_i ∖ tombstoned) changed_i
    := ids_in_types_same_docs _ _ _ _ (proj1 (proj2 Hstep1)) (proj1 Hstep1) Hcover.
  destruct (pool_split_right_step_starts_at _ _ _ _ _ _ _ _ _ Hrwslot Hrwwf Hrwcov Hrstep1)
    as (kR & HkRstart & HkRloc).
  destruct HkRstart as (tmR & HpR & rR & HrR & HrRid).
  destruct (locs1 !! pw) as [lsR|] eqn:HlsR; last done. simpl in HkRloc.
  have HrRcl : run_client rR = uint.nat client by rewrite /run_client HrRid.
  have HrRclk : run_clock rR = uint.nat cur by rewrite /run_clock HrRid.
  iDestruct (own_store_state_run_pool_invs with "Hruns") as %Hrinv1.
  have HrRmem : rR ∈ all_runs p1.
  { apply (elem_of_all_runs_lookup p1 pw tmR rR HpR). left. exact (list_elem_of_lookup_2 _ _ _ HrR). }
  have HrRfits : run_fits rR := proj1 (proj2 (proj1 Hrinv1 rR HrRmem)).
  iDestruct (own_store_state_node_acc s (MkStoreState client0 k0 locs1 p1 bind pend pdel) pw lsR tmR kR rl rR
               HlsR HpR HkRloc HrR with "Hruns") as (ivR) "H".
  iNamed "H".
  (* the parent pin names [pw]; [wp_if_destruct]'s bare [subst] would take it *)
  clear Haccpar.
  wp_auto.
  wp_apply (wp_item__Len rl (DfracOwn 1) ivR with "[$Haccval $Hacccontent]").
  iIntros "Haccval".
  iDestruct ("Haccback" with "Haccval") as "Hruns".
  (* kept at the [uint.Z] level on purpose: [wp_if_destruct]'s bare [subst]
     would consume a [clock' = cur] equation and take [cur] with it *)
  have HivRclk : uint.Z ivR.(yjs.item.id').(yjs.id.clock') = uint.Z cur.
  { move: Haccid. rewrite HrRid /toYjsId /=. move=> [_ Hk]. word. }
  have HivRlen : length (items_string (run_items rR)) = length (run_items rR) := Haccle.
  iDestruct (own_store_state_run_wf with "Hruns") as %Hwf1.
  have HrRwf : run_wf (run_items rR) := Hwf1 rR HrRmem.
  have Hcurlt : (uint.Z cur < uint.Z (w64_word_instance.(word.add) dclock dlen))%Z := l.
  have HrRclkZ : Z.of_nat (run_clock rR) = uint.Z cur by rewrite HrRclk; word.
  have HrRfitsZ : (uint.Z cur + Z.of_nat (length (run_items rR)) < 2^64)%Z.
  { move: HrRfits. rewrite /run_fits HrRclkZ //. }
  have Hnext : uint.Z (w64_word_instance.(word.add) ivR.(yjs.item.id').(yjs.id.clock')
                        (W64 (length (items_string (run_items rR)))))
             = (uint.Z cur + Z.of_nat (length (run_items rR)))%Z.
  { rewrite HivRlen. move: HivRclk HrRfitsZ. word. }
  wp_auto.
  wp_if_destruct.
  - (* the range stops inside this node: cut it at the range's last char *)
    wp_apply wp_NewId.
    set (idL := {| yjs.id.clientId' := client;
                   yjs.id.clock' := w64_word_instance.(word.sub)
                     (w64_word_instance.(word.add) dclock dlen) (W64 1) |}).
    have HrRcovL : run_covers rR (toYjsId idL).
    { rewrite /run_covers /toYjsId /= HrRcl HrRclk. split_and!; [done | word | word]. }
    wp_apply (wp_store__splitAtAndGetLeft_state s idL (MkStoreState client0 k0 locs1 p1 bind pend pdel)
                pw tmR lsR kR rR rl HpR HlsR HrR HkRloc HrRcovL with "[$Hpkg $Hruns]").
    iIntros (p2 locs2) "(Hruns & %Hlstep2)".
    iEval (simpl) in "Hruns".
    have HrRslot : ∃ tm, p1 !! pw = Some tm ∧ tm_runs tm !! kR = Some rR := ex_intro _ tmR (conj HpR HrR).
    have Hsstep2 := pool_split_step_of_left _ _ _ _ _ _ _ _ HrRslot HrRcovL Hlstep2.
    have Hstep2 : pool_after_split p1 p2 pw kR
      := pool_after_split_of_split_step _ _ _ _ _ _ Hwf1 Hsstep2.
    have Htomb2 : pool_tombstoned p2 = pool_tombstoned p ∪ tombstoned_i.
    { rewrite (pool_tombstoned_split_step _ _ _ _ _ _ Hsstep2). exact Htomb1. }
    have Hcover2 : ids_in_types p2 (tombstoned_i ∖ tombstoned) changed_i
      := ids_in_types_same_docs _ _ _ _ (proj1 (proj2 Hstep2)) (proj1 Hstep2) Hcover1.
    have HkRloc' : (locs1 !! pw) ≫= (λ ls, ls !! kR) = Some rl by rewrite HlsR /= HkRloc.
    destruct (pool_split_left_step_ends_at _ _ _ _ _ _ _ _ _ HrRslot HkRloc' HrRwf HrRcovL Hlstep2)
      as (HkLstart & HkLend & HkLloc).
    destruct HkLstart as (tmL & HpL & rL & HrL & HrLid).
    destruct HkLend as (tmL' & HpL' & rL' & HrL' & HrLcl & HrLend).
    rewrite HpL in HpL'. injection HpL' as <-. rewrite HrL in HrL'. injection HrL' as <-.
    destruct (locs2 !! pw) as [lsL|] eqn:HlsL; last done. simpl in HkLloc.
    iDestruct (own_store_state_run_wf with "Hruns") as %Hwf2.
    iDestruct (own_store_state_run_pool_invs with "Hruns") as %Hrpi2.
    have HrLmem : rL ∈ all_runs p2.
    { apply (elem_of_all_runs_lookup p2 pw tmL rL HpL). left. exact (list_elem_of_lookup_2 _ _ _ HrL). }
    have HrLwf : run_wf (run_items rL) := Hwf2 rL HrLmem.
    wp_auto.
    (* tombstone the truncated node *)
    wp_apply (wp_Transaction__deleteNode_store tr s (MkStoreState client0 k0 locs2 p2 bind pend pdel)
                pw lsL tmL kR rl rL inserted tombstoned_i changed_i HlsL HpL HkLloc HrL with "[$Hpkg $Hruns $Hchanges]").
    iIntros "[Hruns Hchanges]".
    iEval (simpl) in "Hruns".
    set (p3 := <[pw := MkTypeModel (<[kR := flip_run rL]> (tm_runs tmL))]> p2).
    iDestruct (own_store_state_run_pool_invs with "Hruns") as %Hrpi3. simpl in Hrpi3.
    have Htomb3 : pool_tombstoned p3 = pool_tombstoned p ∪ (if run_deleted rL then tombstoned_i else tombstoned_i ∪ char_ids (run_items rL))
      := pool_tombstoned_flip_record p2 pw tmL kR rL _ _ HpL HrL Htomb2.
    have Hcover3 := ids_in_types_flip_record p2 pw tmL kR rL tombstoned tombstoned_i changed_i HpL HrL Hcover2.
    wp_auto. wp_for_post.
    iFrame "HΦ s client end tr".
    iExists (w64_word_instance.(word.add) dclock dlen), cov, locs2, p3,
      (if run_deleted rL then tombstoned_i else tombstoned_i ∪ char_ids (run_items rL)),
      (if run_deleted rL then changed_i else changed_i ∪ {[pw]}).
    iFrame "Hcur Hcov Hruns Hchanges".
    have Hstep3 : pool_after_delete p_i p3.
    { eapply pool_after_delete_trans; first exact (pool_after_split_delete _ _ _ _ Hstep1).
      eapply pool_after_delete_trans; first exact (pool_after_split_delete _ _ _ _ Hstep2).
      exact (pool_after_delete_flip p2 pw tmL kR rL HpL HrL). }
    have HrLcl' : run_client rL = uint.nat client.
    { rewrite /run_client HrLid HrRid //. }
    have HrLclk : run_clock rL = uint.nat cur.
    { rewrite /run_clock HrLid HrRid //. }
    have HrLendn : (run_clock rL + length (run_items rL))%nat
                 = uint.nat (w64_word_instance.(word.add) dclock dlen).
    { rewrite HrLend /idL /toYjsId /=. word. }
    iPureIntro. split_and!; [word | | exact (pool_after_delete_trans _ _ _ Hfacts Hstep3)
      | (destruct (run_deleted rL); [exact Htsub | etrans; [exact Htsub | apply union_subseteq_l]])
      | (destruct (run_deleted rL); [exact Hcsub | etrans; [exact Hcsub | apply union_subseteq_l]])
      | exact Htomb3
      | (destruct (run_deleted rL) eqn:HdL; [exact Hfresh
         | exact (fresh_tombstones_flip p p2 pw tmL kR rL tombstoned tombstoned_i Hrpi2 HpL HrL HdL
                    ltac:(rewrite Htomb2; apply union_subseteq_l) Hfresh)])
      | (* the node lies inside the range *)
        (move=> Hnw; destruct (run_deleted rL); [exact (Honly Hnw) |];
         apply union_least; [exact (Honly Hnw) |]; move=> i Hi; apply elem_of_union_r;
         move: (char_ids_run_covers rL i HrLwf Hi); rewrite /run_covers HrLendn HrLcl' HrLclk range_ids_elem;
         move=> [-> [Hlo Hhi]]; split_and!; [done | lia |];
         move: Hhi Hnw; rewrite /range_no_overflow /=; word)
      | exact Hcover3 | ].
    2: { move=> q Hq. destruct (run_deleted rL).
         - destruct (Hckeys q Hq) as [Hold | Hsome]; [by left | right].
           exact (proj1 (proj2 Hstep3) q Hsome).
         - apply elem_of_union in Hq as [Hq | Hq].
           + destruct (Hckeys q Hq) as [Hold | Hsome]; [by left | right].
             exact (proj1 (proj2 Hstep3) q Hsome).
           + apply elem_of_singleton in Hq as ->. right. rewrite /p3 lookup_insert_eq. by eexists. }
    (* the record grows by the truncated node's chars, which reach exactly
       the end of the requested range *)
      move=> Hnw.
      apply (range_deleted_step client dclock cur (w64_word_instance.(word.add) dclock dlen) cov p_i p3
               Hrpi3 Hstep3 Hcurb (Z.lt_le_incl _ _ Hcurlt) (Hcovj Hnw)).
      move=> i. rewrite range_ids_elem /=. move=> [Hcid [Hlo Hhi]].
      exists (flip_run rL). split_and!.
      * apply (elem_of_all_runs_insert p2 pw tmL _ _ HpL). left. simpl.
        apply list_elem_of_insert. exact (lookup_lt_Some _ _ _ HrL).
      * done.
      * rewrite flip_run_items.
        apply (run_covers_char_ids rL i HrLwf).
        rewrite /run_covers HrLendn HrLcl' HrLclk. split_and!; [by rewrite Hcid | lia |].
        move: Hhi Hnw. rewrite /range_no_overflow /=. word.
  - (* the node ends inside the range: tombstone it whole *)
    iDestruct (own_store_state_run_pool_invs with "Hruns") as %Hrpi1.
    wp_apply (wp_Transaction__deleteNode_store tr s (MkStoreState client0 k0 locs1 p1 bind pend pdel)
                pw lsR tmR kR rl rR inserted tombstoned_i changed_i HlsR HpR HkRloc HrR with "[$Hpkg $Hruns $Hchanges]").
    iIntros "[Hruns Hchanges]".
    iEval (simpl) in "Hruns".
    set (p3 := <[pw := MkTypeModel (<[kR := flip_run rR]> (tm_runs tmR))]> p1).
    iDestruct (own_store_state_run_pool_invs with "Hruns") as %Hrpi3. simpl in Hrpi3.
    have Htomb3 : pool_tombstoned p3 = pool_tombstoned p ∪ (if run_deleted rR then tombstoned_i else tombstoned_i ∪ char_ids (run_items rR))
      := pool_tombstoned_flip_record p1 pw tmR kR rR _ _ HpR HrR Htomb1.
    have Hcover3 := ids_in_types_flip_record p1 pw tmR kR rR tombstoned tombstoned_i changed_i HpR HrR Hcover1.
    wp_auto. wp_for_post.
    iFrame "HΦ s client end tr".
    iExists (w64_word_instance.(word.add) ivR.(yjs.item.id').(yjs.id.clock')
               (W64 (length (items_string (run_items rR))))), cov, locs1, p3,
      (if run_deleted rR then tombstoned_i else tombstoned_i ∪ char_ids (run_items rR)),
      (if run_deleted rR then changed_i else changed_i ∪ {[pw]}).
    iFrame "Hcur Hcov Hruns Hchanges".
    have Hstep3 : pool_after_delete p_i p3.
    { eapply pool_after_delete_trans; first exact (pool_after_split_delete _ _ _ _ Hstep1).
      exact (pool_after_delete_flip p1 pw tmR kR rR HpR HrR). }
    have Hcurstep : uint.nat (w64_word_instance.(word.add) ivR.(yjs.item.id').(yjs.id.clock')
                       (W64 (length (items_string (run_items rR)))))
                  = (uint.nat cur + length (run_items rR))%nat.
    { move: Hnext. word. }
    iPureIntro. split_and!; [move: Hnext Hcurb; word | | exact (pool_after_delete_trans _ _ _ Hfacts Hstep3)
      | (destruct (run_deleted rR); [exact Htsub | etrans; [exact Htsub | apply union_subseteq_l]])
      | (destruct (run_deleted rR); [exact Hcsub | etrans; [exact Hcsub | apply union_subseteq_l]])
      | exact Htomb3
      | (destruct (run_deleted rR) eqn:HdR; [exact Hfresh
         | exact (fresh_tombstones_flip p p1 pw tmR kR rR tombstoned tombstoned_i Hrpi1 HpR HrR HdR
                    ltac:(rewrite Htomb1; apply union_subseteq_l) Hfresh)])
      | (* the node lies inside the range *)
        (move=> Hnw; destruct (run_deleted rR); [exact (Honly Hnw) |];
         apply union_least; [exact (Honly Hnw) |]; move=> i Hi; apply elem_of_union_r;
         move: (char_ids_run_covers rR i HrRwf Hi); rewrite /run_covers HrRcl HrRclk range_ids_elem;
         move=> [-> [Hlo Hhi]]; split_and!; [done | lia |];
         move: Hhi Hcurstep Hcurb Hnw; rewrite /range_no_overflow /=; word)
      | exact Hcover3 | ].
    2: { move=> q Hq. destruct (run_deleted rR).
         - destruct (Hckeys q Hq) as [Hold | Hsome]; [by left | right].
           exact (proj1 (proj2 Hstep3) q Hsome).
         - apply elem_of_union in Hq as [Hq | Hq].
           + destruct (Hckeys q Hq) as [Hold | Hsome]; [by left | right].
             exact (proj1 (proj2 Hstep3) q Hsome).
           + apply elem_of_singleton in Hq as ->. right. rewrite /p3 lookup_insert_eq. by eexists. }
    (* the record grows by exactly this node's chars *)
      move=> Hnw.
      have Hcurle : (uint.Z cur <= uint.Z (w64_word_instance.(word.add) ivR.(yjs.item.id').(yjs.id.clock')
                       (W64 (length (items_string (run_items rR))))))%Z by (rewrite Hnext; lia).
      apply (range_deleted_step client dclock cur _ cov p_i p3 Hrpi3 Hstep3 Hcurb Hcurle (Hcovj Hnw)).
      move=> i. rewrite range_ids_elem /=. move=> [Hcid [Hlo Hhi]].
      exists (flip_run rR). split_and!.
      * apply (elem_of_all_runs_insert p1 pw tmR _ _ HpR). left. simpl.
        apply list_elem_of_insert. exact (lookup_lt_Some _ _ _ HrR).
      * done.
      * rewrite flip_run_items.
        apply (run_covers_char_ids rR i HrRwf).
        rewrite /run_covers HrRcl HrRclk. split_and!; [by rewrite Hcid | lia |].
        move: Hhi Hcurstep Hcurb Hnw. rewrite /range_no_overflow /=. word.
Qed.

(** [Transaction.applyDeleteSpans] at the pool: apply a batch of decoded
    spans on top of the buffered ones and keep the ones that did not land in
    full. The pool steps by [pool_after_delete]. Which spans stay buffered is
    existential, but no id is lost ([deletions_applied]): after the pass no
    live char has an id of the buffered or received spans, each of these ids
    is tombstoned here or still buffered, and no other char is tombstoned by
    the pass.

    The buffer's own spans and the batch's are both consumed as VALUES (a
    span is a triple of machine words), so the batch comes back untouched
    and the new buffer is a fresh slice. *)
#[local] Lemma wp_Transaction__applyDeleteSpans_state (tr s : loc) (state : store_state)
    (sp_sl : slice.t) (dq : dfrac) (spans : list delete_span)
    (inserted tombstoned : gset YjsId) (changed : gset loc) :
  tombstoned ⊆ pool_tombstoned (ss_pool state) ->
  (∀ sp, sp ∈ ss_pending_deletes state ++ spans -> delete_span_no_overflow sp) ->
  {{{ is_pkg_init yjs ∗ own_store_state s 1 state ∗ own_delete_spans sp_sl dq spans ∗
      own_transaction_changes tr s inserted tombstoned changed }}}
    tr @! (go.PointerType yjs.Transaction) @! "applyDeleteSpans" #sp_sl
  {{{ (p' : pool) (locs' : gmap loc (list loc)) (rest : list delete_span)
      (tombstoned' : gset YjsId) (changed' : gset loc), RET #();
      own_store_state s 1 (state <| ss_pool := p' |> <| ss_locs := locs' |>
                            <| ss_pending_deletes := rest |>) ∗
      own_delete_spans sp_sl dq spans ∗
      own_transaction_changes tr s inserted tombstoned' changed' ∗
      ⌜pool_after_delete (ss_pool state) p'⌝ ∗
      ⌜deletions_applied (delete_batch_ids (ss_pending_deletes state ++ spans))
         (delete_batch_ids rest) (all_runs (ss_pool state)) (all_runs p')⌝ ∗
      (* the transaction's record of the sweep, as [wp_Transaction__deleteRange] *)
      ⌜tombstone_pass (pool_tombstoned (ss_pool state)) tombstoned (pool_tombstoned p') tombstoned'⌝ ∗
      ⌜changed ⊆ changed'⌝ ∗
      ⌜ids_in_types p' (tombstoned' ∖ tombstoned) changed'⌝ ∗
      ⌜∀ q, q ∈ changed' -> q ∈ changed ∨ is_Some (p' !! q)⌝ }}}.
Proof using Type*.
  move=> Hsub Hfits.
  iIntros (Φ) "(#Hpkg & Hruns & Hsp & Hchanges) HΦ".
  destruct state as [client0 k0 locs p bind pend pdel]. simpl in *.
  iDestruct "Hruns" as "(Hfields0 & %Hinvs0)".
  iEval (simpl) in "Hfields0".
  have Hrpi0 : pool_invs p := proj1 Hinvs0.
  have Hreg0 : pool_registry_coh bind p := proj1 (proj2 Hinvs0).
  have Hcontig0 : pool_clocks_contiguous p := proj2 (proj2 Hinvs0).
  iDestruct "Hfields0" as "(Hclient & Hclock & HdeletedSet & Hitems & Hregistry & Htypes & Hpending & Hpdeletes)".
  iDestruct "Hpdeletes" as (pdel_sl) "(Hpddelf & Hpddel)".
  (* open the pure model: the decoded structs live only inside this proof *)
  iDestruct "Hpddel" as (pdel_vs) "(Hspsl & Hspcap & %Hpdelmodel)".
  iDestruct "Hsp" as (spans_vs) "(Hspsl2 & Hspcap2 & %Hspansmodel)".
  simpl in Hpdelmodel.
  (* the pure lists ARE the denotations of the concrete ones; substituting
     them away keeps the rest of the proof over the structs the loop walks *)
  subst pdel spans. rewrite -fmap_app in Hfits.
  iDestruct (own_transaction_changes_store_acc with "Hchanges") as "[Htrstore Hchangesback]".
  wp_method_call. wp_call. wp_call. wp_auto.
  iDestruct ("Hchangesback" with "Htrstore") as "Hchanges".
  (* ---- loop 1: [all] accumulates the buffer plus the batch ---- *)
  iAssert (∃ (i : w64) (all_sl : slice.t),
    "Hi" ∷ i_ptr ↦ i ∗
    "Hallp" ∷ all_ptr ↦ all_sl ∗
    "Hall" ∷ all_sl ↦* (pdel_vs ++ take (uint.nat i) spans_vs) ∗
    "Hallcap" ∷ own_slice_cap yjs.deleteSpan.t all_sl (DfracOwn 1) ∗
    "Hspsl2" ∷ sp_sl ↦*{dq} spans_vs ∗
    "%Hib" ∷ ⌜(uint.nat i <= length spans_vs)%nat⌝)%I
    with "[i all Hspsl Hspcap Hspsl2]" as "IH".
  { iExists (W64 0), pdel_sl.
    rewrite (_ : uint.nat (W64 0) = 0%nat); last word.
    rewrite take_0 app_nil_r.
    iFrame "i all Hspsl Hspcap Hspsl2". iPureIntro. lia. }
  wp_for "IH".
  iDestruct (own_slice_len with "Hspsl2") as %[Hsplen _].
  wp_if_destruct; last first.
  { (* the batch is copied: [all] is the buffer plus the batch. Loop 2
       applies each span and keeps the ones that did not land. *)
    have Hiend : uint.nat i = length spans_vs by word.
    rewrite Hiend take_ge; last lia.
    wp_apply wp_slice_literal. iSplitR; first done.
    iIntros "%rsl0 [Hrest Hrestcap]". wp_auto.
    iAssert (∃ (j : w64) (rest_sl : slice.t) (rest_vs : list yjs.deleteSpan.t)
               (locs_j : gmap loc (list loc)) (p_j : pool) (Dj : gset YjsId)
               (tombstoned_j : gset YjsId) (changed_j : gset loc),
      "Hj" ∷ i_ptr ↦ j ∗
      "Hrestp" ∷ rest_ptr ↦ rest_sl ∗
      "Hrest" ∷ rest_sl ↦* rest_vs ∗
      "Hrestcap" ∷ own_slice_cap yjs.deleteSpan.t rest_sl (DfracOwn 1) ∗
      "Hall" ∷ all_sl ↦* (pdel_vs ++ spans_vs) ∗
      "Hruns" ∷ own_store_state s 1 (MkStoreState client0 k0 locs_j p_j bind pend []) ∗
      "Hchanges" ∷ own_transaction_changes tr s inserted tombstoned_j changed_j ∗
      "%Hjb" ∷ ⌜(uint.nat j <= length (pdel_vs ++ spans_vs))%nat⌝ ∗
      "%HdelDj" ∷ ⌜ids_tombstoned Dj (all_runs p_j)⌝ ∗
      "%HspanDj" ∷ ⌜delete_batch_ids (delete_span_of_val <$> take (uint.nat j) (pdel_vs ++ spans_vs))
            ⊆ Dj ∪ delete_batch_ids (delete_span_of_val <$> rest_vs)⌝ ∗
      "%Hrestj" ∷ ⌜delete_batch_ids (delete_span_of_val <$> rest_vs)
            ⊆ delete_batch_ids (delete_span_of_val <$> take (uint.nat j) (pdel_vs ++ spans_vs))⌝ ∗
      "%Hdeadj" ∷ ⌜delete_set_tombstoned
            (delete_batch_ids (delete_span_of_val <$> take (uint.nat j) (pdel_vs ++ spans_vs)))
            (all_runs p_j)⌝ ∗
      "%Honlyj" ∷ ⌜pool_tombstoned p_j ⊆ pool_tombstoned p
            ∪ delete_batch_ids (delete_span_of_val <$> take (uint.nat j) (pdel_vs ++ spans_vs))⌝ ∗
      "%Hfactsj" ∷ ⌜pool_after_delete p p_j⌝ ∗
      "%Htsubj" ∷ ⌜tombstoned ⊆ tombstoned_j⌝ ∗
      "%Hcsubj" ∷ ⌜changed ⊆ changed_j⌝ ∗
      "%Htombj" ∷ ⌜pool_tombstoned p_j = pool_tombstoned p ∪ tombstoned_j⌝ ∗
      "%Hfreshj" ∷ ⌜(tombstoned_j ∖ tombstoned) ## pool_tombstoned p⌝ ∗
      "%Hcoverj" ∷ ⌜ids_in_types p_j (tombstoned_j ∖ tombstoned) changed_j⌝ ∗
      "%Hckeysj" ∷ ⌜∀ q, q ∈ changed_j -> q ∈ changed ∨ is_Some (p_j !! q)⌝)%I
      with "[i rest Hrest Hrestcap Hall Hclient Hclock HdeletedSet Hitems Hregistry Htypes Hpending Hpddelf Hchanges]" as "IH".
    { iExists (W64 0), _, [], locs, p, (∅ : gset YjsId), tombstoned, changed.
      iFrame "i rest Hrest Hrestcap Hall Hchanges".
      iSplitL.
      { iSplitL; last (iPureIntro; split_and!; [exact Hrpi0 | exact Hreg0 | exact Hcontig0]).
        rewrite /own_store_fields /=.
        iFrame "Hclient Hclock HdeletedSet Hitems Hregistry Htypes Hpending".
        iExists slice.nil. iFrame "Hpddelf". iExists [].
        iSplitL; [iApply own_slice_nil | iSplitL; [iApply own_slice_cap_nil | done]]. }
      iPureIntro.
      rewrite (_ : uint.nat (W64 0) = 0%nat); last word.
      rewrite take_0 /delete_batch_ids /=.
      split_and!; [lia | (move=> i0 Hi0; exfalso; set_solver) | apply empty_subseteq | done
                  | (move=> r _ y _ Hin; exfalso; set_solver) | apply union_subseteq_l
                  | exact (pool_after_delete_refl p) | done | done
                  | (symmetry; rewrite union_comm_L; exact (subseteq_union_1_L _ _ Hsub))
                  | (rewrite difference_diag_L; apply disjoint_empty_l)
                  | (rewrite difference_diag_L; apply ids_in_types_empty) | (move=> q Hq; by left)]. }
    wp_for "IH".
    iDestruct (own_slice_len with "Hall") as %[Halllen _].
    iDestruct "Hruns" as "(Hfieldsj & %Hinvsj)".
    iEval (simpl) in "Hfieldsj".
    have Hrpij : pool_invs p_j := proj1 Hinvsj.
    have Hregj : pool_registry_coh bind p_j := proj1 (proj2 Hinvsj).
    have Hcontigj : pool_clocks_contiguous p_j := proj2 (proj2 Hinvsj).
    iDestruct "Hfieldsj" as "(Hclient & Hclock & HdeletedSet & Hitems & Hregistry & Htypes & Hpending & Hpdeletes)".
    iDestruct "Hpdeletes" as (pd_sl) "(Hpddelf & Hpdnil)".
    wp_if_destruct; last first.
    { (* every span has been retried: install the leftover as the new buffer,
         and hand the whole thing back over the PURE model *)
      iApply ("HΦ" $! p_j locs_j (delete_span_of_val <$> rest_vs) tombstoned_j changed_j).
      iAssert (own_pending_deletes_field (s .[(yjs.store.t), "pendingDeletes"]) 1 (delete_span_of_val <$> rest_vs))%I
        with "[Hpddelf Hrest Hrestcap]" as "Hpdeletes".
      { iExists rest_sl. iFrame "Hpddelf". iExists rest_vs. by iFrame "Hrest Hrestcap". }
      iSplitL "Hclient Hclock HdeletedSet Hitems Hregistry Htypes Hpending Hpdeletes".
      { simpl. iSplitL; last (iPureIntro; split_and!; [exact Hrpij | exact Hregj | exact Hcontigj]).
        rewrite /own_store_fields /=.
        iFrame "Hclient Hclock HdeletedSet Hitems Hregistry Htypes Hpending Hpdeletes". }
      iSplitL "Hspsl2 Hspcap2"; first (iExists spans_vs; by iFrame "Hspsl2 Hspcap2").
      iSplitL "Hchanges"; first iExact "Hchanges".
      (* the loop has seen the whole batch *)
      rewrite take_ge in HspanDj Hrestj Hdeadj Honlyj; last word.
      iPureIntro. rewrite -fmap_app.
      split_and!; [exact Hfactsj | | exact (conj Htsubj (conj Htombj Hfreshj)) | exact Hcsubj
                  | exact Hcoverj | exact Hckeysj].
      split_and!; [exact Hdeadj | | exact Hrestj | exact Honlyj].
      move=> i0 /elem_of_difference [Hi0 Hkept].
      destruct (proj1 (elem_of_union _ _ _) (HspanDj i0 Hi0)) as [HD | Hrest0];
        [exact (HdelDj i0 HD) | by destruct (Hkept Hrest0)]. }
    (* retry one span *)
    destruct ((pdel_vs ++ spans_vs) !! uint.nat j) as [sp|] eqn:Hsp; last first.
    { exfalso. apply lookup_ge_None in Hsp. word. }
    iDestruct (own_slice_elem_acc (sint.Z j) sp all_sl (DfracOwn 1) _ with "Hall")
      as "[Hel Hgive]".
    { word. }
    { replace (Z.to_nat (sint.Z j)) with (uint.nat j) by word. exact Hsp. }
    rewrite decide_True; last word.
    wp_auto.
    iDestruct ("Hgive" with "Hel") as "Hall".
    rewrite list_insert_id; last first.
    { replace (Z.to_nat (sint.Z j)) with (uint.nat j) by word. exact Hsp. }
    have Hsubj : tombstoned_j ⊆ pool_tombstoned p_j by (rewrite Htombj; apply union_subseteq_r).
    wp_apply (wp_Transaction__deleteRange tr s (MkStoreState client0 k0 locs_j p_j bind pend []) _ _ _
                inserted tombstoned_j changed_j Hsubj
                with "[Hclient Hclock HdeletedSet Hitems Hregistry Htypes Hpending Hpddelf Hpdnil Hchanges]").
    { iFrame "# Hchanges". iSplitL; last (iPureIntro; split_and!; [exact Hrpij | exact Hregj | exact Hcontigj]).
      rewrite /own_store_fields /=.
      iFrame "Hclient Hclock HdeletedSet Hitems Hregistry Htypes Hpending".
      iExists pd_sl. iFrame "Hpddelf Hpdnil". }
    iIntros (p_j' locs_j' cov tombstoned_j' changed_j')
      "(Hruns & Hchanges & %Hfactsj' & %Hcovj' & %Hpass' & %Hcsub' & %Hcover' & %Hckeys')".
    destruct Hpass' as (Htsub' & Htomb' & Hfresh').
    iEval (simpl) in "Hruns".
    have Hfactsj'' : pool_after_delete p p_j'
      := pool_after_delete_trans _ _ _ Hfactsj Hfactsj'.
    (* the transaction's record across this span *)
    have Htsubj' : tombstoned ⊆ tombstoned_j' by (move=> x Hx; exact (Htsub' x (Htsubj x Hx))).
    have Hcsubj' : changed ⊆ changed_j' by (move=> x Hx; exact (Hcsub' x (Hcsubj x Hx))).
    have Htombj' : pool_tombstoned p_j' = pool_tombstoned p ∪ tombstoned_j'.
    { rewrite Htomb' Htombj -(assoc_L (∪)). f_equal. exact (subseteq_union_1_L _ _ Htsub'). }
    have Hfreshj' : (tombstoned_j' ∖ tombstoned) ## pool_tombstoned p.
    { rewrite elem_of_disjoint => x0 Hx0 Hx0p. apply elem_of_difference in Hx0 as [Hx0 Hnx0].
      destruct (decide (x0 ∈ tombstoned_j)) as [Hin | Hnin].
      - exact (proj1 (elem_of_disjoint _ _) Hfreshj x0 (proj2 (elem_of_difference _ _ _) (conj Hin Hnx0)) Hx0p).
      - apply (proj1 (elem_of_disjoint _ _) Hfresh' x0).
        + apply elem_of_difference. split; assumption.
        + rewrite Htombj. apply elem_of_union_l. exact Hx0p. }
    have Hcoverj' : ids_in_types p_j' (tombstoned_j' ∖ tombstoned) changed_j'.
    { apply (ids_in_types_mono p_j' ((tombstoned_j ∖ tombstoned) ∪ (tombstoned_j' ∖ tombstoned_j))
               (tombstoned_j' ∖ tombstoned) changed_j' changed_j'); [| done |].
      { move=> x /elem_of_difference [Hx1 Hx2]. apply elem_of_union.
        destruct (decide (x ∈ tombstoned_j)) as [Hin | Hnin]; [left | right];
          apply elem_of_difference; done. }
      apply ids_in_types_union.
      - apply (ids_in_types_mono p_j' (tombstoned_j ∖ tombstoned) (tombstoned_j ∖ tombstoned) changed_j changed_j');
          [done | exact Hcsub' |].
        exact (ids_in_types_same_docs _ _ _ _ (proj1 (proj2 Hfactsj')) (proj1 Hfactsj') Hcoverj).
      - exact Hcover'. }
    have Hckeysj' : ∀ q, q ∈ changed_j' -> q ∈ changed ∨ is_Some (p_j' !! q).
    { move=> q Hq. destruct (Hckeys' q Hq) as [Hq0 | Hs]; last by right.
      destruct (Hckeysj q Hq0) as [Hq1 | Hs]; first by left. right.
      exact (proj1 (proj2 Hfactsj') q Hs). }
    (* the tombstone record of everything applied so far moves to the new pool *)
    have Hdkj' : dead_kept p_j p_j' := proj1 (proj2 (proj2 (proj2 Hfactsj'))).
    have Hmove : ∀ D : gset YjsId,
        ids_tombstoned D (all_runs p_j) -> ids_tombstoned D (all_runs p_j')
      := λ D, ids_tombstoned_dead_kept D _ _ Hdkj'.
    have Htakestep : take (uint.nat (w64_word_instance.(word.add) j (W64 1)))
                          (pdel_vs ++ spans_vs)
                   = take (uint.nat j) (pdel_vs ++ spans_vs) ++ [sp].
    { rewrite (_ : uint.nat (w64_word_instance.(word.add) j (W64 1))
                 = S (uint.nat j)); last word.
      apply (take_S_r _ _ sp). exact Hsp. }
    have Hnw : delete_span_no_overflow (delete_span_of_val sp).
    { apply Hfits. apply list_elem_of_fmap. exists sp. split; [done | exact (list_elem_of_lookup_2 _ _ _ Hsp)]. }
    destruct (Hcovj' Hnw) as (Hdead' & Hcovered' & _ & Honly').
    have Hidsstep : delete_batch_ids (delete_span_of_val <$> take (uint.nat (w64_word_instance.(word.add) j (W64 1)))
                                        (pdel_vs ++ spans_vs))
                  = delete_batch_ids (delete_span_of_val <$> take (uint.nat j) (pdel_vs ++ spans_vs))
                      ∪ delete_span_ids (delete_span_of_val sp).
    { by rewrite Htakestep fmap_app delete_batch_ids_snoc. }
    (* no live char has an id of a span seen so far: the old spans' ids by the
       refinement, this one's by the report *)
    have Hdeadj' : delete_set_tombstoned
        (delete_batch_ids (delete_span_of_val <$> take (uint.nat (w64_word_instance.(word.add) j (W64 1)))
                             (pdel_vs ++ spans_vs))) (all_runs p_j').
    { rewrite Hidsstep. apply delete_set_tombstoned_union; [| exact Hdead'].
      exact (delete_set_tombstoned_refine _ p_j p_j' (proj1 (proj2 (proj2 Hfactsj'))) Hdeadj). }
    (* what the pass tombstoned so far has an id of a span seen so far *)
    have Honlyj' : pool_tombstoned p_j' ⊆ pool_tombstoned p
        ∪ delete_batch_ids (delete_span_of_val <$> take (uint.nat (w64_word_instance.(word.add) j (W64 1)))
                             (pdel_vs ++ spans_vs)).
    { rewrite Hidsstep (assoc_L (∪)). etrans; [exact Honly' |]. apply union_mono; [exact Honlyj | done]. }
    destruct cov.
    - (* the span landed in full: drop it, and record its ids *)
      wp_auto. wp_for_post.
      iFrame "HΦ s tr Hspsl2 Hspcap2 Hallp Hallcap".
      iExists (w64_word_instance.(word.add) j (W64 1)), rest_sl, rest_vs, locs_j', p_j',
        (Dj ∪ delete_span_ids (delete_span_of_val sp)),
        tombstoned_j', changed_j'.
      iFrame "Hj Hrestp Hrest Hrestcap Hall Hruns Hchanges".
      iPureIntro. split_and!; [word | | | | exact Hdeadj' | exact Honlyj' | exact Hfactsj'' | exact Htsubj' | exact Hcsubj' | exact Htombj' | exact Hfreshj' | exact Hcoverj' | exact Hckeysj'].
      + move=> i0 /elem_of_union [Hi0 | Hi0]; first exact (Hmove Dj HdelDj i0 Hi0).
        exact (Hcovered' i0 (proj2 (elem_of_difference _ _ _) (conj Hi0 (not_elem_of_empty i0)))).
      + rewrite Hidsstep. clear -HspanDj. set_solver.
      + rewrite Hidsstep. clear -Hrestj. set_solver.
    - (* not covered yet: keep it buffered *)
      wp_auto.
      wp_apply wp_slice_literal. iSplitR; first done.
      iIntros "%ssl [Hssl _]". wp_auto.
      wp_apply (wp_slice_append with "[$Hrest $Hrestcap $Hssl]").
      iIntros (rest_sl') "(Hrest & Hrestcap & _)".
      wp_auto. wp_for_post.
      iFrame "HΦ s tr Hspsl2 Hspcap2 Hallp Hallcap".
      iExists (w64_word_instance.(word.add) j (W64 1)), rest_sl', (rest_vs ++ [sp]), locs_j', p_j',
        Dj, tombstoned_j', changed_j'.
      iFrame "Hj Hrestp Hrest Hrestcap Hall Hruns Hchanges".
      iPureIntro.
      rewrite (fmap_app delete_span_of_val rest_vs [sp]) delete_batch_ids_snoc.
      split_and!; [word | exact (Hmove Dj HdelDj) | | | exact Hdeadj' | exact Honlyj' | exact Hfactsj'' | exact Htsubj' | exact Hcsubj' | exact Htombj' | exact Hfreshj' | exact Hcoverj' | exact Hckeysj'].
      + rewrite Hidsstep. clear -HspanDj. set_solver.
      + rewrite Hidsstep. clear -Hrestj. set_solver. }
  (* copy one span into [all] *)
  destruct (spans_vs !! uint.nat i) as [sp|] eqn:Hsp; last first.
  { exfalso. apply lookup_ge_None in Hsp. word. }
  iDestruct (own_slice_elem_acc (sint.Z i) sp sp_sl dq _ with "Hspsl2") as "[Hel Hgive]".
  { word. }
  { replace (Z.to_nat (sint.Z i)) with (uint.nat i) by word. exact Hsp. }
  rewrite decide_True; last word.
  wp_auto.
  iDestruct ("Hgive" with "Hel") as "Hspsl2".
  rewrite list_insert_id; last first.
  { replace (Z.to_nat (sint.Z i)) with (uint.nat i) by word. exact Hsp. }
  wp_apply wp_slice_literal. iSplitR; first done.
  iIntros "%sl0 [Hsl0 _]". wp_auto.
  wp_apply (wp_slice_append with "[$Hall $Hallcap $Hsl0]").
  iIntros (all_sl') "(Hall & Hallcap & _)".
  wp_auto. wp_for_post.
  iFrame "HΦ s tr spans Hclient Hclock HdeletedSet Hitems Hregistry Htypes Hpending Hpddelf Hspcap2 Hchanges".
  iExists (w64_word_instance.(word.add) i (W64 1)), all_sl'.
  iFrame "Hi Hallp Hallcap Hspsl2".
  rewrite (_ : uint.nat (w64_word_instance.(word.add) i (W64 1))
             = S (uint.nat i)); last word.
  rewrite (take_S_r spans_vs (uint.nat i) sp Hsp) app_assoc.
  iFrame "Hall". iPureIntro. word.
Qed.

(** The wire delete step over the store's data and the transaction's record,
    both in and both out: the tombstone state grown by exactly what the
    record says, the fresh tombstones live before (what the transaction's
    start relation needs, [transaction_start_tombstone]).
    Deletes are model no-ops in the insert-only document model (they only
    flip tombstone bits and split runs), which is why the rest of the data
    predicate is preserved: the per-type item lists [tm_arr] do not move, so
    the registry coherence, the item-set authority and the counter clause all
    transfer verbatim, and the pool invariants come back from the loop. The
    types the sweep marked get their names from the registry (a marked type
    is a pool key), so the record's [changed] grows by exactly those names
    and the record's coverage clause survives.

    The delete set grows by every buffered and every received id
    ([own_delete_set_sweep], issue #133), those that are still buffered
    included: the ones that are here were just tombstoned, and the buffer
    answers for the others. The certificate of the received ids is what lets
    the buffer hold them ([is_delete_set_certified]). *)
#[local] Lemma wp_Transaction__applyDeleteSpans_data (tr s_loc : loc) (γs : store_names)
    (γh : history_names) (c : ClientId) (h : list Ev) (m : DocModel)
    (pend : list (TId * IntegrateInput (A := A)))
    (deleted inserted tombstoned : gset YjsId) (changed : gset P)
    (sp_sl : slice.t) (dq : dfrac) (spans : list delete_span) :
  {{{ is_pkg_init yjs ∗
      own_store_data_when false s_loc γs γh c h m pend deleted ∗
      own_transaction_record tr s_loc γs m deleted inserted tombstoned changed ∗
      own_delete_spans sp_sl dq spans ∗
      is_delete_set_certified (A := A) (P := P) γh (delete_batch_ids spans) }}}
    tr @! (go.PointerType yjs.Transaction) @! "applyDeleteSpans" #sp_sl
  {{{ (deleted' tombstoned' : gset YjsId) (changed' : gset P), RET #();
      own_store_data s_loc γs γh c h m pend deleted' ∗
      own_transaction_record tr s_loc γs m deleted' inserted tombstoned' changed' ∗
      own_delete_spans sp_sl dq spans ∗
      ⌜tombstone_pass deleted tombstoned deleted' tombstoned'⌝ ∗ ⌜changed ⊆ changed'⌝ ∗
      is_delete_set_lb γs (delete_batch_ids spans) }}}.
Proof using Type*.
  iIntros (Φ) "(#Hpkg & Hstore & Hrecord & Hsp & #Hspcert) HΦ".
  iApply wp_fupd.
  iDestruct "Hrecord" as (changed_locs) "Hrecord". iNamed "Hrecord". iNamed "Hstore".
  have Hsub : tombstoned ⊆ pool_tombstoned p by (rewrite -Hdeleted; exact Htombstoned_sub).
  (* the old marks name their types: read the bindings off the registry
     while the authority is at hand *)
  iDestruct (changed_types_bound_registered with "HtypesAuth Hchanged_bound") as %Hlocs_bound.
  (* the certificate of everything the pass goes through *)
  iAssert (is_delete_set_certified (A := A) (P := P) γh (delete_batch_ids (pdel ++ spans)))
    as "#Hallcert".
  { rewrite delete_batch_ids_app. iDestruct "Hbuffercert" as "[_ Hwaitingcert]".
    iApply (is_delete_set_certified_union with "Hwaitingcert Hspcert"). }
  iAssert (⌜∀ i, i ∈ delete_batch_ids (pdel ++ spans) -> (Z.of_nat (clock i) + 1 < 2^64)%Z⌝)%I
    as %Hclocks; first by iDestruct "Hallcert" as "[$ _]".
  wp_apply (wp_Transaction__applyDeleteSpans_state tr s_loc (MkStoreState client k locs p bind pend pdel) sp_sl dq spans
              inserted tombstoned changed_locs Hsub (delete_batch_ids_no_overflow _ Hclocks)
              with "[$Hpkg $Hstate $Hsp $Hchanges]").
  iIntros (p' locs' rest tombstoned' changed_locs')
    "(Hstate & Hsp & Hchanges & %Hfacts & %Happlied & %Hpass & %Hcsub & %Hcover & %Hckeys)".
  iEval (simpl) in "Hstate". simpl in Happlied, Hpass.
  have Happlied0 := Happlied. destruct Happlied as (_ & Hswept & Hrest & _). destruct Hpass as (Htsub & Htomb & Hfresh).
  have Hlr : live_refine p p' := proj1 (proj2 (proj2 Hfacts)).
  (* equal domains and equal model lists, so the item-set authority is
     literally the same map *)
  iEval (rewrite -(pool_after_delete_seq_map p p' Hfacts)) in "Hseq".
  (* the registry still describes the same documents *)
  have Hregmodel' : pool_registry_models m bind p'
    := pool_registry_models_after_delete m bind p p' Hfacts Hregmodel.
  have Hctr' : pool_next_clock p' c (uint.nat k)
    := pool_next_clock_same_docs p p' c (uint.nat k) (proj1 Hfacts) (proj1 (proj2 Hfacts)) Hctr.
  iDestruct (own_store_state_run_pool_invs with "Hstate") as %Hrpi'.
  iDestruct (own_store_state_registry_coh with "Hstate") as %Hreg'.
  simpl in Hrpi', Hreg'.
  (* every id of the pass is an item of the document or still buffered *)
  have Hsweptcoh : delete_set_coh (delete_batch_ids (pdel ++ spans)) m (delete_batch_ids rest).
  { move=> i Hi. destruct (decide (i ∈ delete_batch_ids rest)) as [Hkept | Hkept]; [by right | left].
    apply (pool_has_doc_model_has m bind p' i Hreg' Hregmodel').
    destruct (Hswept i (proj2 (elem_of_difference _ _ _) (conj Hi Hkept))) as (r & Hr & _ & Hir).
    exact (all_runs_pool_has p' r i Hr Hir). }
  iMod (own_delete_set_sweep γs m p p' _ (delete_batch_ids rest) (delete_batch_ids (pdel ++ spans))
          Hlr ltac:(rewrite delete_batch_ids_app; apply union_subseteq_l) Happlied0 Hsweptcoh
          with "Hdelete_set") as "[Hdelete_set #Hlball]".
  iAssert (is_update_certified γh (expand_inputs pend) (delete_batch_ids rest)) as "#Hbuffercert'".
  { iSplit; first by iDestruct "Hbuffercert" as "[$ _]".
    iApply (is_delete_set_certified_subseteq _ _ _ Hrest with "Hallcert"). }
  set (changed' := changed ∪ bound_names bind changed_locs').
  have Hnames : ∀ q, q ∈ changed_locs' -> ∃ nm, nm ∈ changed' ∧ bind !! nm = Some q.
  { move=> q Hq. destruct (Hckeys q Hq) as [Hold | Hsome].
    - destruct (Hlocs_bound q Hold) as (nm & Hnm & Hb). exists nm. split; [apply elem_of_union_l; exact Hnm | exact Hb].
    - destruct (proj2 (proj2 Hreg') q Hsome) as [nm Hb]. exists nm. split; [| exact Hb].
      apply elem_of_union. right. apply elem_of_bound_names. by exists q. }
  iMod (state_frag_update γs _ with "Hstate_agree") as "Hstate_agree".
  iModIntro.
  iApply ("HΦ" $! (pool_tombstoned p') tombstoned' changed'). iFrame "Hsp".
  iSplitL "Hstate Hseq HtypesAuth Hhist Hacc Hdelete_set Hstate_agree".
  { iExists client, k, rest, locs', p', bind, acc.
    iFrame "Hstate Hseq HtypesAuth Hhist Hacc Hdelete_set Hstate_agree".
    iFrame "Hclientpin Hbuffercert' Hbinds".
    iPureIntro. split_and!;
      [exact Hclientc | exact Hpendroot | exact Hpendbnd | exact Hregmodel' | exact Hhcoh
      | exact Hctr' | exact Hacccoh | reflexivity]. }
  iSplitL "Hchanges"; last first.
  { iSplit.
    { iPureIntro. split_and!; [exact Htsub | rewrite Htomb Hdeleted // | rewrite Hdeleted; exact Hfresh]. }
    iSplit; first (iPureIntro; apply union_subseteq_l).
    rewrite delete_batch_ids_app /is_delete_set_lb.
    iApply (auth_gset_frag_mono _ _ _ (union_subseteq_r _ _) with "Hlball"). }
  iExists changed_locs'. iFrame "Hchanges".
  iSplitR.
  { iApply (changed_types_bound_grow _ _ _ _ bind Hcsub with "Hbinds Hchanged_bound").
    move=> q Hq. destruct (Hckeys q Hq) as [Hold | Hsome]; [by left | right].
    exact (proj2 (proj2 Hreg') q Hsome). }
  iPureIntro. split_and!.
  - exact Hinserted_dom.
  - rewrite Htomb. apply union_subseteq_r.
  - (* every recorded id sits in a changed type: the old ones did, the new
       tombstones sit in the types this sweep marked *)
    move=> i Hi.
    destruct (decide (i ∈ inserted ∪ tombstoned)) as [Hold | Hnew].
    + destruct (Hrecorded i Hold) as (name & x & Hn & Hx & Hid).
      exists name, x. split_and!; [apply elem_of_union_l; exact Hn | exact Hx | exact Hid].
    + apply (ids_in_types_model m bind p' _ _ changed' Hregmodel' Hcover Hnames).
      apply elem_of_difference. split; [| move=> Ht; apply Hnew; apply elem_of_union_r; exact Ht].
      apply elem_of_union in Hi as [Hi | Hi]; [exfalso; apply Hnew; apply elem_of_union_l; exact Hi | exact Hi].
Qed.

(** [Transaction.applyDeleteSpans] over the transaction whole (issue #219):
    the transaction as [integrateStructs] left it
    ([own_transaction_before_deletes]) in, [own_transaction] out. Deletes
    replay no history and move no model, so the replica history passes
    through untouched at the same [h] and [m]; what the pass does to the
    tombstone bookkeeping is one predicate, [tombstone_pass], which is also
    what carries the start relation across it
    ([transaction_start_tombstone]). The batch comes with the certificate
    of its ids, and the store promises in return that no read shows a
    character it names ([is_delete_set_lb], issue #133). Private to
    [Transaction]: its one caller is [applyUpdate]. *)
Lemma wp_Transaction__applyDeleteSpans (tr s_loc : loc) (γs : store_names)
    (γh : history_names) (origin : go_string) (c : ClientId) (h : list Ev) (m : DocModel)
    (pend : list (TId * IntegrateInput (A := A)))
    (deleted inserted tombstoned received_deletes : gset YjsId) (changed : gset P)
    (sp_sl : slice.t) (dq : dfrac) :
  {{{ is_pkg_init yjs ∗
      own_transaction_before_deletes tr s_loc γs γh origin c h m pend deleted inserted tombstoned changed ∗
      own_delete_ids sp_sl dq received_deletes ∗
      is_delete_set_certified (A := A) (P := P) γh received_deletes }}}
    tr @! (go.PointerType yjs.Transaction) @! "applyDeleteSpans" #sp_sl
  {{{ (deleted' tombstoned' : gset YjsId) (changed' : gset P), RET #();
      own_transaction tr s_loc γs γh origin c h m pend deleted' inserted tombstoned' changed' ∗
      own_delete_ids sp_sl dq received_deletes ∗
      ⌜tombstone_pass deleted tombstoned deleted' tombstoned'⌝ ∗ ⌜changed ⊆ changed'⌝ ∗
      is_delete_set_lb γs received_deletes }}}.
Proof using Type*.
  iIntros (Φ) "(#Hpkg & Htx & Hsp & #Hspcert) HΦ".
  iDestruct "Hsp" as (spans) "[Hsp <-]".
  iDestruct "Htx" as (m0 deleted0) "Htx". iNamed "Htx".
  wp_apply (wp_Transaction__applyDeleteSpans_data tr s_loc γs γh c h m pend
              deleted inserted tombstoned changed sp_sl dq spans
              with "[$Hpkg $Hdata $Hrecord $Hsp $Hspcert]").
  iIntros (deleted' tombstoned' changed')
    "(Hdata & Hrecord & Hsp & %Hpass & %Hcsub & #Hlb)".
  iApply ("HΦ" $! deleted' tombstoned' changed').
  iFrame "Hlb". iSplitR "Hsp"; last (iSplitL; [iExists spans; by iFrame "Hsp" | done]).
  iDestruct (own_store_data_split with "Hdata") as (state' ds') "(%Hface' & Hcore' & Hreplica_history')". destruct Hface' as [Hpend' Hdel'].
  iExists state', ds', m0, deleted0.
  iSplitR; first (iPureIntro; split; [exact Hpend' | exact Hdel']).
  iSplitL "Hcore' Hobservers"; first iFrame "Hcore' Hobservers".
  iFrame "Hreplica_history' Horigin Hrecord".
  iPureIntro.
  exact (transaction_start_tombstone m deleted deleted' inserted tombstoned tombstoned' m0 deleted0
           Hstart Hpass).
Qed.

End transaction_deleteRange.
