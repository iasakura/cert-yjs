(** The [store], PURE model layer: the document model and the wire it replays.
    No Go values, no Iris.

    Definitions
    - [expand_input] / [expand_inputs]: one wire item expands to its per-char
      integrate inputs, which is how a update refines the
      per-char model.
    - what a decoded batch must satisfy: [input_fits] per struct,
      [pending_item_rooted] / [is_pending_rooted], bundled as [update_wf];
      [input_has_origin] and [same_encoded_struct], two type-tagged inputs
      that are one struct on the wire (issue #131);
      [structs_expand_to_items], the characters of a batch are exactly items of
      the document.
    - the wire-level drain: [wire_integrate] applies one ready item,
      [wire_pass] one sweep over the pending list, [wire_drain(_aux)] the fixed
      point, [WireReplay] the resulting replay relation and [wire_ready_total]
      the readiness gate.
    - [run_tombstoned_ids] / [runs_tombstoned] / [pool_tombstoned]: the EXACT
      tombstone state of a run list / of the pool (what [own_store_data]'s
      [deleted] denotes), and how a step moves it: a split or an integrate
      splice keeps it, a flip adds the run's chars, a fresh type adds
      nothing, a sweep never clears one ([runs_tombstoned_split] /
      [_integrate] / [_flip], [pool_tombstoned_insert_empty] /
      [_dead_kept]), read per type by [pool_tombstoned_lookup] / [_insert].
    - [type_snapshot m deleted name]: a type's tombstone-tagged char sequence
      as a function of the public model ([type_snapshot_fst] /
      [type_snapshot_tombstoned_bit] / [elem_of_type_snapshot]); the
      transaction's start relation over it is [transaction/model.v]'s.
      [live_run_chars_not_tombstoned] / [fresh_tombstones_flip]: a sweep
      records only live chars.
    - [accepted_coh] / [pending_id_set] / [input_accounted]: which delivered
      ids a replica has accounted for, either integrated or still pending. This
      is what the no-loss spec is stated with.
    - the pending inputs and the doc model only mention registered root types
      ([store/value_cells]'s [pool_registry_coh] states this at the pool).

    Laws
    - [elem_of_pending_id_set]: membership in the pending id set is exactly
      "some pending input has that id".
    - [accepted_coh] survives history growth ([accepted_coh_hist_grow]) and the
      applyUpdate step ([accepted_coh_applyUpdate]): the two state-transition
      laws the no-loss argument runs on.

    The address-level bookkeeping over this model is [store/value.v].

    The type pool: [pool], every registered type at its [type_model]
    (the address map pairs it with the types' node addresses); [all_runs]
    and the clock-sorted [client_runs]; [pool_invs], the pool invariants
    the model does not determine (the addresses' [NoDup] is not among them:
    it is a heap fact, [locs_wf]); [pool_covers], the [k]-th run of a
    type holds an id;
    [pool_starts_at] / [pool_ends_at], the run at an index begins /
    ends at an id; [live_refine] / [dead_kept], the pool-level
    live-character refinement and tombstone preservation; [pool_after_split],
    what one [splitNode] leaves of the pool
    ([pool_after_repair] the same for [store.repair]'s at most two splits,
    [pool_after_delete] for the wire delete path's unbounded sweep);
    [pool_clock_below], the integrated item is its client's newest
    ([pool_clock_below_of_arrs] reads it off a per-type clock bound on
    the flattened lists, [pool_clock_below_arrs] the bound back);
    [pool_has], a char is in some type's document; [pool_clocks_contiguous],
    every client's clocks are gap-free from 0, and [pool_next_clock], a
    client's next clock ([pool_next_clock_below] is its run reading); both
    survive a step that keeps every type's document
    ([pool_clocks_contiguous_same_docs] / [pool_next_clock_same_docs], over
    [pool_has_same_docs]; one type at a time, [_ext] over [pool_has_ext], and
    a char survives one type's growth, [pool_has_grow_one]), a fresh empty
    type ([_insert_empty]) and an
    integrate splice at the client's next clock
    ([pool_clocks_contiguous_integrate] / [pool_next_clock_integrate_same] /
    [pool_next_clock_integrate_other], over [pool_has_integrate]);
    [all_runs] under a registry insert or lookup ([all_runs_insert] /
    [all_runs_lookup], two types at once [all_runs_lookup_two], membership
    across one slot [elem_of_all_runs_insert] / [elem_of_all_runs_lookup]);
    one id lives in one slot ([pool_covers_unique], [pool_item_unique]) and [pool_invs] surviving one node
    split ([pool_invs_split]), one integrate splice
    ([pool_invs_integrate]) and one tombstoning
    ([pool_invs_flip]), and any reshuffle of the runs
    ([pool_invs_perm], with [pool_invs_insert_empty] for a fresh
    empty type); [pool_after_delete] is a preorder containing
    one split and one tombstoning ([pool_after_delete_refl] /
    [pool_after_delete_trans] / [pool_after_split_delete] /
    [pool_after_delete_flip]), and the tombstone record survives a step
    that keeps dead chars dead ([ids_tombstoned_dead_kept]);
    [delete_set_matches], the deleted bits of the runs are the delete set,
    with one law per move of the store ([delete_set_matches_bit] / [_refine] /
    [_perm] / [_snoc] / [_flip]); its first half
    [delete_set_tombstoned], no live run holds an id of the set, refined
    along [live_refine] ([delete_set_tombstoned_refine]), a flip
    ([delete_set_tombstoned_flip]) and
    transported along a permutation, a growth by a fresh run, a set union
    or shrink, and read off a delete loop's own record of what it tombstoned
    ([delete_set_tombstoned_of_ids_tombstoned], where one id living in one
    slot rules out a live run holding it); [pool_item_sets_eq], two pools
    whose types keep their documents carry the same item-set map (what
    closes the store's item-set authority over a split or a repair,
    issue #219);
    membership in [all_runs] is membership in some type
    ([elem_of_all_runs]) and [all_runs] around one split is the two halves
    in place of the split run ([all_runs_split_perm]); [pool_after_split]
    holds of no change and of one [split_runs] surgery
    ([pool_after_split_refl] / [pool_after_split_of_split_runs]). The apply
    path's step records: [runs_within_or_from] (every new run sits inside an old
    one or inside an integrated input's range; reflexive and composing
    across appended inputs, [runs_within_or_from_refl] / [_trans]),
    [apply_live_refine] (live chars are old live chars or chars the
    model did not have; reflexive, transitive against a growing model,
    and following from one integrate step under the replay's client bound,
    [apply_live_refine_refl] / [_trans] / [_of_integrate]) and
    [integrate_live_refine] (what one integrate step reports;
    transitive, implied by [live_refine], and holding of a splice
    whose new run carries the item's own chars,
    [integrate_live_refine_trans] / [_of_live_refine] / [_snoc]);
    [runs_within] is the origin-free half of [runs_within_or_from]
    ([runs_within_or_from_of_within]); [all_runs] around an integrate
    splice and a fresh empty type ([all_runs_splice_perm] /
    [all_runs_insert_empty]); the per-client clock bound survives a step
    whose runs sit inside old ones ([pool_clock_below_within]). *)
From New.proof Require Import proof_prelude.
From New.code.github_com.iasakura.cert_yjs Require Import yjs.
From New.generatedproof.github_com.iasakura.cert_yjs Require Import yjs.
From New.proof Require Import core prelude algebra network_model.
From iris.algebra Require Import auth gmap gset.
From stdpp Require Import sorting.
From New.proof.item Require Import run_theory model value heap.
From New.proof.ytype Require Import model value heap.
From New.proof.delta Require Import model.
Local Open Scope Z_scope.

Section store_model.

Set Default Proof Using "Type*".

Notation A := (list w16).

Notation P := go_string.

Local Notation TId := (TypeId P).

Local Notation Op := (TId * @YjsOperation A)%type.

Local Notation Ev := (@Event Op).

Local Notation DocModel := (gmap TId (list (YjsItem A))).

(* ===== definitions ======================================================== *)

(** The type pool: every registered type at its [type_model], keyed by the
    yType's address (the key only names the type; no pure lemma computes
    with it). *)
Definition pool := gmap loc type_model.


(** All runs across all types (the document-global item pool). *)
Definition all_runs (p : pool) : list ItemRun :=
  concat (tm_runs <$> (map_to_list p).*2).

(** [client_runs p c]: client [c]'s runs across every type, clock-sorted:
    the loc-free model of the [store.items] run list. *)
Definition client_runs (p : pool) (c : nat) : list ItemRun :=
  merge_sort run_le (filter (λ r, run_client r = c) (all_runs p)).

(** [pool_starts_at p parent k d] / [pool_ends_at p parent k d]:
    the [k]-th run of the type at [parent] starts (ends) at the id [d]. The
    run is named by its slot; its node address is the address list's [k]-th
    entry. *)
Definition pool_starts_at (p : pool) (parent : loc) (k : nat) (d : YjsId) : Prop :=
  ∃ tm, p !! parent = Some tm ∧ runs_start_at (tm_runs tm) k d.

Definition pool_ends_at (p : pool) (parent : loc) (k : nat) (d : YjsId) : Prop :=
  ∃ tm, p !! parent = Some tm ∧ runs_end_at (tm_runs tm) k d.

(** [pool_invs p]: the pure pool invariants: every
    run's clock range fits a word, same-client ranges are disjoint (runs
    told apart by index), and every head's same-client origin is older. The
    [NoDup] of node addresses is a heap fact and stays with the heap layer
    ([locs_wf]). *)
(** [live_refine p p'] / [dead_kept p p']: the tombstone-side
    refinements (the loc-free [live_refine] /
    [dead_chars_kept]): every live char of [p'] was live in [p], and every
    dead char of [p] stays dead in [p']. *)
Definition live_refine (p p' : pool) : Prop :=
  ∀ r', r' ∈ all_runs p' -> run_deleted r' = false ->
    ∃ r, r ∈ all_runs p ∧ run_deleted r = false ∧
         (∀ y, y ∈ run_items r' -> y ∈ run_items r).

Definition dead_kept (p p' : pool) : Prop :=
  ∀ r, r ∈ all_runs p -> run_deleted r = true -> ∀ y, y ∈ run_items r ->
    ∃ r', r' ∈ all_runs p' ∧ run_deleted r' = true ∧ y ∈ run_items r'.

(** [delete_set_tombstoned delete_set runs]: no live run of [runs]
    holds a char whose id is in [delete_set]: the tombstone-set clause,
    the first half of [delete_set_matches]. *)
Definition delete_set_tombstoned (delete_set : gset YjsId) (runs : list ItemRun) : Prop :=
  ∀ r, r ∈ runs -> ∀ y, y ∈ run_items r -> item_id y ∈ delete_set -> run_deleted r = true.

(** [run_tombstoned_ids r]: the char ids of [r] when it is tombstoned, none
    when it is live; [runs_tombstoned runs] and [pool_tombstoned p] collect
    them over a run list and over the whole pool. This is the EXACT tombstone
    state of a store ([delete_set_matches] relates the ghost delete set to it), what
    [own_store_data]'s [deleted] parameter denotes; a step of the store moves it
    by the laws below: a split or an integrate splice keeps it
    ([runs_tombstoned_split] / [runs_tombstoned_integrate]), a flip adds the
    flipped run's chars ([runs_tombstoned_flip]), a fresh empty type adds
    nothing ([pool_tombstoned_insert_empty]), and a sweep never clears a
    tombstone ([pool_tombstoned_dead_kept]). *)
Definition run_tombstoned_ids (r : ItemRun) : gset YjsId :=
  if run_deleted r then char_ids (run_items r) else ∅.

Definition runs_tombstoned (runs : list ItemRun) : gset YjsId :=
  ⋃ (run_tombstoned_ids <$> runs).

Definition pool_tombstoned (p : pool) : gset YjsId :=
  runs_tombstoned (all_runs p).

(** [delete_set_matches delete_set waiting runs]: the deleted bits of [runs]
    are the delete set [delete_set]: a char whose id is in it is tombstoned,
    and a tombstoned char's id is in it. Only the first half has an
    exception, the ids [waiting]: a char may be live though its deletion is
    known, between the integration of a received update and the application
    of its deletions. What the store's invariant says of its delete set
    ([own_store_core], [own_delete_set]). *)
Definition delete_set_matches (delete_set waiting : gset YjsId) (runs : list ItemRun) : Prop :=
  delete_set_tombstoned (delete_set ∖ waiting) runs ∧ runs_tombstoned runs ⊆ delete_set.

(** [deletions_applied ids waiting runs runs']: what applying the deletions of
    the ids [ids] to [runs] leaves in [runs'], with [waiting] the ids it keeps
    for a later pass: no live char has an id of [ids], every id that is not
    kept is a tombstoned char's, only ids of [ids] are kept, and no char but
    those of [ids] is newly tombstoned. *)
Definition deletions_applied (ids waiting : gset YjsId) (runs runs' : list ItemRun) : Prop :=
  delete_set_tombstoned ids runs' ∧ ids_tombstoned (ids ∖ waiting) runs' ∧ waiting ⊆ ids ∧
  runs_tombstoned runs' ⊆ runs_tombstoned runs ∪ ids.

(** [pool_after_split p p' parent k]: [p'] is [p] after one node split at
    the [k]-th run of the type at [parent], the split spot named by its slot
    instead of a node address. Each
    type's document and flatten survive, no type disappears, every run away from the split spot survives,
    a covered clock stays covered in the same type (the covering run is the
    survivor, or a half of the split run; which half is an address-map
    matter the spec states on [ss_locs]), a type of
    one-char runs is untouched, every new run sits inside an old one's
    range, and live and dead chars refine. *)
Definition pool_after_split (p p' : pool) (parent : loc) (k : nat) : Prop :=
  (∀ q tm', p' !! q = Some tm' ->
     ∃ tm, p !! q = Some tm ∧ tm_arr tm' = tm_arr tm) ∧
  (∀ q, is_Some (p !! q) -> is_Some (p' !! q)) ∧
  (∀ q tm k' r, p !! q = Some tm -> tm_runs tm !! k' = Some r ->
     ¬ (q = parent ∧ k' = k) -> r ∈ all_runs p') ∧
  (∀ (ccl clk : nat) q tm k0 r, p !! q = Some tm -> tm_runs tm !! k0 = Some r ->
     run_client r = ccl -> (run_clock r <= clk)%nat ->
     (clk < run_clock r + length (run_items r))%nat ->
     ∃ tm' k' r', p' !! q = Some tm' ∧ tm_runs tm' !! k' = Some r' ∧
       run_client r' = ccl ∧ (run_clock r' <= clk)%nat ∧
       (clk < run_clock r' + length (run_items r'))%nat ∧
       (r' = r ∨ (q = parent ∧ k0 = k ∧ (1 < length (run_items r))%nat))) ∧
  (∀ q tm tm', p !! q = Some tm -> p' !! q = Some tm' ->
     Forall (λ r, length (run_items r) = 1%nat) (tm_runs tm) -> tm' = tm) ∧
  runs_within (all_runs p) (all_runs p') ∧
  live_refine p p' ∧
  dead_kept p p'.

(** [pool_after_repair p p']: [p'] is [p] after [store.repair]'s at most two
    node splits. The same clauses as
    [pool_after_split] minus the ones about a single split spot: each type's
    document and flatten survive, no type disappears, a client's run list
    grows by at most two, a type of one-char runs is untouched, every new
    run sits inside an old one's range, and live chars refine. *)
Definition pool_after_repair (p p' : pool) : Prop :=
  (∀ q tm', p' !! q = Some tm' ->
     ∃ tm, p !! q = Some tm ∧ tm_arr tm' = tm_arr tm) ∧
  (∀ q, is_Some (p !! q) -> is_Some (p' !! q)) ∧
  (∀ q tm tm', p !! q = Some tm -> p' !! q = Some tm' ->
     Forall (λ r, length (run_items r) = 1%nat) (tm_runs tm) -> tm' = tm) ∧
  runs_within (all_runs p) (all_runs p') ∧
  live_refine p p'.

(** [pool_after_delete p p']: [p'] is [p] after a sweep of the wire delete
    path ([deleteRange] / [applyDeleteSpans]). Each type's document survives, no type
    disappears, live and dead chars refine, and every new run sits inside an
    old one's range. No run-count bound: the delete loop splits an unbounded
    number of times. *)
Definition pool_after_delete (p p' : pool) : Prop :=
  (∀ q tm', p' !! q = Some tm' -> ∃ tm, p !! q = Some tm ∧ tm_arr tm' = tm_arr tm) ∧
  (∀ q, is_Some (p !! q) -> is_Some (p' !! q)) ∧
  live_refine p p' ∧
  dead_kept p p' ∧
  runs_within (all_runs p) (all_runs p').

(** [pool_covers p parent k d]: the [k]-th run of the type at [parent]
    has the char with id [d]. *)
Definition pool_covers (p : pool) (parent : loc) (k : nat) (d : YjsId) : Prop :=
  ∃ tm r, p !! parent = Some tm ∧ tm_runs tm !! k = Some r ∧ run_covers r d.

Definition pool_invs (p : pool) : Prop :=
  (∀ r, r ∈ all_runs p -> run_invs r) ∧
  runs_disjoint (all_runs p).

(** [all_runs] under a registry insert or lookup: one type's runs out, the
    rest untouched. *)
Lemma all_runs_insert (p : pool) (parent : loc) (tm tm' : type_model) :
  p !! parent = Some tm ->
  all_runs (<[parent := tm']> p) ≡ₚ tm_runs tm' ++ all_runs (delete parent p).
Proof.
  move=> Hp. rewrite /all_runs.
  apply (concat_perm (tm_runs <$> (map_to_list (<[parent := tm']> p)).*2)
                     (tm_runs tm' :: (tm_runs <$> (map_to_list (delete parent p)).*2))).
  rewrite (map_to_list_insert_existing p parent tm tm' Hp). simpl. reflexivity.
Qed.

Lemma all_runs_lookup (p : pool) (parent : loc) (tm : type_model) :
  p !! parent = Some tm ->
  all_runs p ≡ₚ tm_runs tm ++ all_runs (delete parent p).
Proof.
  move=> Hp.
  pose proof (all_runs_insert p parent tm tm Hp) as H.
  rewrite (insert_id p parent tm Hp) in H. exact H.
Qed.

(** Two types' runs decompose [all_runs] into two blocks and a rest. *)
Lemma all_runs_lookup_two (p : pool) (q1 q2 : loc) (tm1 tm2 : type_model) :
  q1 ≠ q2 ->
  p !! q1 = Some tm1 -> p !! q2 = Some tm2 ->
  ∃ rest, all_runs p ≡ₚ tm_runs tm1 ++ tm_runs tm2 ++ rest.
Proof.
  move=> Hne Hq1 Hq2.
  have Hq2' : delete q1 p !! q2 = Some tm2 by (rewrite lookup_delete_ne; [exact Hq2 | congruence]).
  exists (all_runs (delete q2 (delete q1 p))).
  rewrite (all_runs_lookup p q1 tm1 Hq1).
  apply Permutation_app_head.
  exact (all_runs_lookup (delete q1 p) q2 tm2 Hq2').
Qed.

(** One id lives in one slot: two slots of the pool covering the same id are
    the same slot. The runs of one type sit at distinct indices of
    [all_runs], and [runs_disjoint] keeps two same-client runs' clock ranges
    apart, so two runs both holding [d] must be the same run at the same
    slot. *)
Lemma pool_covers_unique (p : pool) (d : YjsId) (q1 q2 : loc) (k1 k2 : nat) :
  pool_invs p ->
  pool_covers p q1 k1 d ->
  pool_covers p q2 k2 d ->
  q1 = q2 ∧ k1 = k2.
Proof.
  move=> [_ Hdisj] Hc1 Hc2.
  destruct Hc1 as (tm1 & r1 & Hq1 & Hr1 & Hcov1).
  destruct Hc2 as (tm2 & r2 & Hq2 & Hr2 & Hcov2).
  have [Hcl1 [Hlo1 Hhi1]] := Hcov1.
  have [Hcl2 [Hlo2 Hhi2]] := Hcov2.
  have Hsamecl : run_client r1 = run_client r2 by rewrite Hcl1 Hcl2.
  destruct (decide (q1 = q2)) as [-> | Hqne].
  - (* one type: the two runs sit at [k1] and [k2] of its own run list *)
    rewrite Hq2 in Hq1. injection Hq1 as <-.
    split; first done.
    destruct (decide (k1 = k2)) as [-> | Hkne]; first done.
    exfalso.
    have Hperm : all_runs p ≡ₚ tm_runs tm2 ++ all_runs (delete q2 p)
      := all_runs_lookup p q2 tm2 Hq2.
    have Hdisj' : runs_disjoint (tm_runs tm2 ++ all_runs (delete q2 p))
      := runs_disjoint_perm _ _ Hperm Hdisj.
    have Hi1 : (tm_runs tm2 ++ all_runs (delete q2 p)) !! k1 = Some r1
      by rewrite lookup_app_l; [exact Hr1 | exact (lookup_lt_Some _ _ _ Hr1)].
    have Hi2 : (tm_runs tm2 ++ all_runs (delete q2 p)) !! k2 = Some r2
      by rewrite lookup_app_l; [exact Hr2 | exact (lookup_lt_Some _ _ _ Hr2)].
    destruct (Hdisj' k1 k2 r1 r2 Hi1 Hi2 Hkne Hsamecl) as [Hd | Hd]; lia.
  - (* two types: the runs sit in different blocks of [all_runs] *)
    exfalso.
    destruct (all_runs_lookup_two p q1 q2 tm1 tm2 Hqne Hq1 Hq2) as (rest & Hperm).
    have Hdisj' : runs_disjoint (tm_runs tm1 ++ tm_runs tm2 ++ rest)
      := runs_disjoint_perm _ _ Hperm Hdisj.
    have Hi1 : (tm_runs tm1 ++ tm_runs tm2 ++ rest) !! k1 = Some r1
      by rewrite lookup_app_l; [exact Hr1 | exact (lookup_lt_Some _ _ _ Hr1)].
    have Hi2 : (tm_runs tm1 ++ tm_runs tm2 ++ rest) !! (length (tm_runs tm1) + k2)%nat = Some r2.
    { rewrite lookup_app_r; last lia.
      have -> : (length (tm_runs tm1) + k2 - length (tm_runs tm1))%nat = k2 by lia.
      rewrite lookup_app_l; [exact Hr2 | exact (lookup_lt_Some _ _ _ Hr2)]. }
    have Hkne : k1 ≠ (length (tm_runs tm1) + k2)%nat.
    { have := lookup_lt_Some _ _ _ Hr1. lia. }
    destruct (Hdisj' k1 (length (tm_runs tm1) + k2)%nat r1 r2 Hi1 Hi2 Hkne Hsamecl) as [Hd | Hd]; lia.
Qed.

(** Membership in [all_runs] across one registry slot: a run of the new
    type model, or a run of another type. *)
Lemma elem_of_all_runs_insert (p : pool) (parent : loc) (tm tm' : type_model) (r : ItemRun) :
  p !! parent = Some tm ->
  r ∈ all_runs (<[parent := tm']> p) <-> r ∈ tm_runs tm' ∨ r ∈ all_runs (delete parent p).
Proof.
  move=> Hp. rewrite (all_runs_insert p parent tm tm' Hp) elem_of_app //.
Qed.

Lemma elem_of_all_runs_lookup (p : pool) (parent : loc) (tm : type_model) (r : ItemRun) :
  p !! parent = Some tm ->
  r ∈ all_runs p <-> r ∈ tm_runs tm ∨ r ∈ all_runs (delete parent p).
Proof.
  move=> Hp. rewrite (all_runs_lookup p parent tm Hp) elem_of_app //.
Qed.

(** Membership in [all_runs]: a run of some registered type. *)
Lemma elem_of_all_runs (p : pool) (r : ItemRun) :
  r ∈ all_runs p <-> ∃ q tm, p !! q = Some tm ∧ r ∈ tm_runs tm.
Proof.
  rewrite /all_runs list_elem_of_concat. split.
  - move=> [runs [Hr Hruns]].
    apply list_elem_of_fmap in Hruns as (tm & -> & Htm).
    apply list_elem_of_fmap in Htm as ([q tm'] & -> & Hq). simpl in *.
    apply elem_of_map_to_list in Hq. eauto.
  - move=> [q [tm [Hq Hr]]]. exists (tm_runs tm). split; first exact Hr.
    apply list_elem_of_fmap. exists tm. split; first done.
    apply list_elem_of_fmap. exists (q, tm). split; first done.
    by apply elem_of_map_to_list.
Qed.

(** Every item of a type of a pool fits the machine words ([item_fits]):
    read off [pool_invs], the run invariants of every run of the pool. *)
Lemma pool_invs_item_fits (p : pool) (parent : loc) (tm : type_model) (x : YjsItem A) :
  pool_invs p -> p !! parent = Some tm -> x ∈ runs_flatten (tm_runs tm) -> item_fits x.
Proof.
  move=> [Hinvs _] Hp Hx.
  rewrite /runs_flatten list_elem_of_join in Hx.
  destruct Hx as (items & Hx & Hitems).
  apply list_elem_of_fmap in Hitems as (r & -> & Hr).
  apply (run_invs_item_fits r x); last exact Hx.
  apply Hinvs. apply elem_of_all_runs. by exists parent, tm.
Qed.

(** One id, one item: two items of the pool with the same id are one item
    of one type ([pool_covers_unique] at the item level). *)
Lemma pool_item_unique (p : pool) (q1 q2 : loc) (tm1 tm2 : type_model) (x y : YjsItem A) :
  pool_invs p ->
  p !! q1 = Some tm1 -> x ∈ tm_arr tm1 ->
  p !! q2 = Some tm2 -> y ∈ tm_arr tm2 ->
  item_id x = item_id y ->
  q1 = q2 ∧ x = y.
Proof.
  move=> Hinvs Hq1 Hx Hq2 Hy Hid.
  have Hwf : ∀ r, r ∈ all_runs p -> run_wf (run_items r).
  { move=> r Hr. exact (proj1 (proj1 Hinvs r Hr)). }
  apply list_elem_of_lookup_1 in Hx as [n1 Hn1].
  apply list_elem_of_lookup_1 in Hy as [n2 Hn2].
  destruct (runs_flatten_lookup_run (tm_runs tm1) n1 x Hn1) as (k1 & o1 & r1 & Hk1 & Ho1 & _).
  destruct (runs_flatten_lookup_run (tm_runs tm2) n2 y Hn2) as (k2 & o2 & r2 & Hk2 & Ho2 & _).
  have Hr1 : r1 ∈ all_runs p.
  { apply elem_of_all_runs. exists q1, tm1.
    split; [exact Hq1 | exact (list_elem_of_lookup_2 _ _ _ Hk1)]. }
  have Hr2 : r2 ∈ all_runs p.
  { apply elem_of_all_runs. exists q2, tm2.
    split; [exact Hq2 | exact (list_elem_of_lookup_2 _ _ _ Hk2)]. }
  have Hcov1 : run_covers r1 (item_id x).
  { apply (char_ids_run_covers r1 _ (Hwf r1 Hr1)).
    rewrite /char_ids elem_of_list_to_set list_elem_of_fmap.
    exists x. split; [reflexivity | exact (list_elem_of_lookup_2 _ _ _ Ho1)]. }
  have Hcov2 : run_covers r2 (item_id x).
  { rewrite Hid. apply (char_ids_run_covers r2 _ (Hwf r2 Hr2)).
    rewrite /char_ids elem_of_list_to_set list_elem_of_fmap.
    exists y. split; [reflexivity | exact (list_elem_of_lookup_2 _ _ _ Ho2)]. }
  have Hc1 : pool_covers p q1 k1 (item_id x) by exists tm1, r1.
  have Hc2 : pool_covers p q2 k2 (item_id x) by exists tm2, r2.
  destruct (pool_covers_unique p (item_id x) q1 q2 k1 k2 Hinvs Hc1 Hc2) as [Hqq Hkk].
  subst q2 k2.
  rewrite Hq1 in Hq2. injection Hq2 as <-.
  rewrite Hk1 in Hk2. injection Hk2 as <-.
  split; first done.
  (* one run: the offsets agree, a run's clocks being its head's plus the offset *)
  have Hid1 := run_wf_char_id (run_items r1) o1 x (Hwf r1 Hr1) Ho1.
  have Hid2 := run_wf_char_id (run_items r1) o2 y (Hwf r1 Hr1) Ho2.
  have Hoo : o1 = o2.
  { rewrite Hid1 Hid2 in Hid. injection Hid as Heq. lia. }
  subst o2. rewrite Ho1 in Ho2. injection Ho2 as <-. done.
Qed.

(** [pool_invs] survives one node split: the pure half of the
    [splitNode] surgery (fits, range disjointness and origin-clock in one
    bundle; runs are told apart by index, so no address [NoDup] premise). *)
Lemma pool_invs_split (p : pool) (parent : loc) (tm : type_model)
    (k o : nat) (r : ItemRun) :
  p !! parent = Some tm ->
  tm_runs tm !! k = Some r ->
  run_wf (run_items r) ->
  (0 < o < length (run_items r))%nat ->
  pool_invs p ->
  pool_invs (<[parent := MkTypeModel (split_runs (tm_runs tm) k o)]> p).
Proof.
  move=> Hp Hrk Hwf Ho [Hinvall Hdisj].
  have Hwfall : ∀ r0, r0 ∈ all_runs p -> run_wf (run_items r0)
    := λ r0 Hr0, proj1 (Hinvall r0 Hr0).
  have Hfits : ∀ r0, r0 ∈ all_runs p -> run_fits r0
    := λ r0 Hr0, proj1 (proj2 (Hinvall r0 Hr0)).
  have Hclfits : ∀ r0, r0 ∈ all_runs p -> (Z.of_nat (run_client r0) < 2^64)%Z
    := λ r0 Hr0, proj1 (proj2 (proj2 (Hinvall r0 Hr0))).
  have Hoclk : ∀ r0, r0 ∈ all_runs p -> run_origin_clk r0
    := λ r0 Hr0, proj2 (proj2 (proj2 (Hinvall r0 Hr0))).
  destruct (split_run_facts r o Hwf Ho)
    as (Hheadl & Hlenl & Hlenr & Hclientl & Hclientr & Hclockl & Hclockr).
  set (rest := take k (tm_runs tm) ++ drop (S k) (tm_runs tm) ++ all_runs (delete parent p)).
  have Hsplit : split_runs (tm_runs tm) k o
              = take k (tm_runs tm)
                ++ [split_run_left r o; split_run_right r o] ++ drop (S k) (tm_runs tm).
  { rewrite /split_runs Hrk //. }
  have Hmid := take_drop_middle (tm_runs tm) k r Hrk.
  have Hnew : all_runs (<[parent := MkTypeModel (split_runs (tm_runs tm) k o)]> p)
            ≡ₚ split_run_left r o :: split_run_right r o :: rest.
  { rewrite (all_runs_insert p parent tm _ Hp) /= Hsplit /rest.
    rewrite -!app_assoc /=.
    rewrite -Permutation_middle.
    rewrite -Permutation_middle //. }
  have Hold : all_runs p ≡ₚ r :: rest.
  { rewrite (all_runs_lookup p parent tm Hp) /rest.
    rewrite -{1}Hmid -app_assoc /=.
    rewrite -Permutation_middle //. }
  have Hrmem : r ∈ all_runs p by (rewrite Hold; apply list_elem_of_here).
  have Hrfits := Hfits r Hrmem.
  have Hrcl := Hclfits r Hrmem.
  split_and!.
  - (* every run: the two halves, then the rest untouched *)
    move=> r0 Hr0. rewrite Hnew in Hr0.
    apply elem_of_cons in Hr0 as [-> | Hr0]; last
      (apply elem_of_cons in Hr0 as [-> | Hr0]; last
        (apply Hinvall; rewrite Hold; apply elem_of_cons; by right)).
    + (* left half *)
      split_and!.
      * rewrite /split_run_left /=. apply run_wf_take; [lia | exact Hwf].
      * rewrite /run_fits Hclockl Hlenl. move: Hrfits. rewrite /run_fits. lia.
      * rewrite Hclientl. exact Hrcl.
      * rewrite /run_origin_clk Hheadl Hclientl Hclockl. exact (Hoclk r Hrmem).
    + (* right half *)
      split_and!.
      * rewrite /split_run_right /=. apply run_wf_drop; [lia | exact Hwf].
      * rewrite /run_fits Hclockr Hlenr. move: Hrfits. rewrite /run_fits. lia.
      * rewrite Hclientr. exact Hrcl.
      * (* the right half's head is a char of [r], so its own origin is the
           char just before it, one clock earlier *)
        rewrite /run_origin_clk.
        have Hrun0 : run_items r !! 0%nat = Some (run_head_item r).
        { rewrite /run_head_item. destruct Hwf as [Hne _].
          destruct (run_items r) as [|a r']; [done | reflexivity]. }
        destruct (run_items r !! o) as [yo|] eqn:Hyo;
          last by (apply lookup_ge_None in Hyo; lia).
        destruct (run_items r !! (o - 1)%nat) as [yp|] eqn:Hyp;
          last by (apply lookup_ge_None in Hyp; lia).
        have Hheadr' : run_head_item (split_run_right r o) = yo.
        { rewrite /run_head_item /split_run_right /=.
          exact (hd_inhabitant_drop _ o yo Hyo). }
        have Hso : S (o - 1)%nat = o by lia.
        have Hstep := proj2 Hwf (o - 1)%nat yp yo Hyp ltac:(rewrite Hso //).
        destruct Hstep as (Hidyo & Horigyo & _).
        have Hidyp := run_wf_lookup_clock (run_items r) (o - 1)%nat
                        (run_head_item r) yp Hwf Hrun0 Hyp.
        move=> originId Hoid Hcl.
        rewrite Hheadr' Horigyo /= in Hoid.
        injection Hoid as <-.
        rewrite /run_clock Hheadr' Hidyo Hidyp /=. lia.
  - (* disjoint *)
    have Hdisj1 : runs_disjoint (r :: rest) := runs_disjoint_perm _ _ Hold Hdisj.
    have Hsub : ∀ j' r2, rest !! j' = Some r2 -> run_client r2 = run_client r ->
        (run_clock r2 + length (run_items r2) <= run_clock r)%nat ∨
        (run_clock r + length (run_items r) <= run_clock r2)%nat.
    { move=> j' r2 Hj' Hcl2.
      have := Hdisj1 (S j') 0%nat r2 r ltac:(rewrite /= Hj' //) ltac:(done)
                ltac:(lia) Hcl2.
      move=> [Hl | Hr2]; [by left | by right]. }
    apply (runs_disjoint_perm (split_run_left r o :: split_run_right r o :: rest));
      [by symmetry |].
    move=> i j r1 r2 Hi Hj Hij Hcl.
    destruct i as [|[|i']]; destruct j as [|[|j']]; simpl in Hi, Hj; simplify_eq.
    + (* left vs right *)
      left. rewrite Hclockl Hlenl Hclockr. lia.
    + (* left vs rest *)
      have := Hsub j' r2 Hj ltac:(by rewrite -Hcl Hclientl).
      move=> [Hle | Hge].
      * right. rewrite Hclockl. lia.
      * left. rewrite Hclockl Hlenl. lia.
    + (* right vs left *)
      right. rewrite Hclockl Hlenl Hclockr. lia.
    + (* right vs rest *)
      have := Hsub j' r2 Hj ltac:(by rewrite -Hcl Hclientr).
      move=> [Hle | Hge].
      * right. rewrite Hclockr. lia.
      * left. rewrite Hclockr Hlenr. lia.
    + (* rest vs left *)
      have := Hsub i' r1 Hi ltac:(by rewrite Hcl Hclientl).
      move=> [Hle | Hge].
      * left. rewrite Hclockl. lia.
      * right. rewrite Hclockl Hlenl. lia.
    + (* rest vs right *)
      have := Hsub i' r1 Hi ltac:(by rewrite Hcl Hclientr).
      move=> [Hle | Hge].
      * left. rewrite Hclockr. lia.
      * right. rewrite Hclockr Hlenr. lia.
    + (* rest vs rest *)
      have := Hdisj1 (S i') (S j') r1 r2 ltac:(rewrite /= Hi //) ltac:(rewrite /= Hj //)
                ltac:(lia) Hcl.
      done.
Qed.

(** [pool_invs] survives one integrate splice: the new run fits, its
    same-client origin precedes it, and every same-client run of the pool
    ends at or before its clock (the pure half of [store.Integrate]'s
    [addNode] step). *)
Lemma pool_invs_integrate (p : pool) (parent : loc) (tm : type_model)
    (idx : nat) (r : ItemRun) (arr' : list (YjsItem A)) :
  p !! parent = Some tm ->
  run_invs r ->
  (∀ r0, r0 ∈ all_runs p -> run_client r0 = run_client r ->
     (run_clock r0 + length (run_items r0) <= run_clock r)%nat) ->
  pool_invs p ->
  pool_invs (<[parent := MkTypeModel (take idx (tm_runs tm) ++ r :: drop idx (tm_runs tm))]> p).
Proof.
  move=> Hp Hinvr Hbelow [Hinvall Hdisj].
  have Hnew : all_runs (<[parent := MkTypeModel (take idx (tm_runs tm) ++ r :: drop idx (tm_runs tm))]> p)
            ≡ₚ r :: all_runs p.
  { rewrite (all_runs_insert p parent tm _ Hp) /= (all_runs_lookup p parent tm Hp).
    rewrite -app_assoc /=.
    rewrite -{3}(take_drop idx (tm_runs tm)) -app_assoc.
    symmetry. apply Permutation_middle. }
  have Hmem : ∀ r0, r0 ∈ all_runs (<[parent := MkTypeModel (take idx (tm_runs tm) ++ r :: drop idx (tm_runs tm))]> p)
                 -> r0 = r ∨ r0 ∈ all_runs p.
  { move=> r0 Hr0. rewrite Hnew in Hr0. apply elem_of_cons in Hr0. exact Hr0. }
  split_and!.
  - move=> r0 Hr0. destruct (Hmem r0 Hr0) as [-> | Hr0']; [exact Hinvr | exact (Hinvall r0 Hr0')].
  - apply (runs_disjoint_perm (r :: all_runs p)); [by symmetry |].
    move=> i j r1 r2 Hi Hj Hij Hcl.
    destruct i as [|i']; destruct j as [|j']; simpl in Hi, Hj; simplify_eq.
    + right. apply Hbelow; [exact (list_elem_of_lookup_2 _ _ _ Hj) | symmetry; exact Hcl].
    + left. apply Hbelow; [exact (list_elem_of_lookup_2 _ _ _ Hi) | exact Hcl].
    + exact (Hdisj i' j' r1 r2 Hi Hj ltac:(lia) Hcl).
Qed.

(** [pool_invs] survives one tombstoning: a flip changes no run's id,
    client, clock, or chars. *)
Lemma pool_invs_flip (p : pool) (parent : loc) (tm : type_model) (k : nat) (r : ItemRun) :
  p !! parent = Some tm ->
  tm_runs tm !! k = Some r ->
  pool_invs p ->
  pool_invs (<[parent := MkTypeModel (<[k := flip_run r]> (tm_runs tm))]> p).
Proof.
  move=> Hp Hrk [Hinvall Hdisj].
  set (rest := take k (tm_runs tm) ++ drop (S k) (tm_runs tm) ++ all_runs (delete parent p)).
  have Hk : (k < length (tm_runs tm))%nat := lookup_lt_Some _ _ _ Hrk.
  have Hmid := take_drop_middle (tm_runs tm) k r Hrk.
  have Hnew : all_runs (<[parent := MkTypeModel (<[k := flip_run r]> (tm_runs tm))]> p)
            ≡ₚ flip_run r :: rest.
  { rewrite (all_runs_insert p parent tm _ Hp) /= /rest.
    rewrite insert_take_drop; last exact Hk.
    rewrite -app_assoc /=.
    rewrite -Permutation_middle //. }
  have Hold : all_runs p ≡ₚ r :: rest.
  { rewrite (all_runs_lookup p parent tm Hp) /rest.
    rewrite -{1}Hmid -app_assoc /=.
    rewrite -Permutation_middle //. }
  have Hrmem : r ∈ all_runs p by (rewrite Hold; apply list_elem_of_here).
  have Hcl : run_client (flip_run r) = run_client r by rewrite /run_client /run_head_item flip_run_items.
  have Hck : run_clock (flip_run r) = run_clock r by rewrite /run_clock /run_head_item flip_run_items.
  have Hhd : run_head_item (flip_run r) = run_head_item r by rewrite /run_head_item flip_run_items.
  split_and!.
  - (* every run: a flip changes no char and no id *)
    move=> r0 Hr0. rewrite Hnew in Hr0.
    apply elem_of_cons in Hr0 as [-> | Hr0];
      last (apply Hinvall; rewrite Hold; apply elem_of_cons; by right).
    have [Hwfr [Hfitsr [Hclr Hoclkr]]] := Hinvall r Hrmem.
    split_and!.
    + rewrite flip_run_items. exact Hwfr.
    + rewrite /run_fits Hck flip_run_items. exact Hfitsr.
    + rewrite Hcl. exact Hclr.
    + rewrite /run_origin_clk Hhd Hcl Hck. exact Hoclkr.
  - (* disjoint *)
    have Hdisj1 : runs_disjoint (r :: rest) := runs_disjoint_perm _ _ Hold Hdisj.
    apply (runs_disjoint_perm (flip_run r :: rest)); [by symmetry |].
    move=> i j r1 r2 Hi Hj Hij Hcl12.
    destruct i as [|i']; destruct j as [|j']; simpl in Hi, Hj; simplify_eq.
    + (* flipped vs rest *)
      have := Hdisj1 0%nat (S j') r r2 ltac:(done) ltac:(rewrite /= Hj //) ltac:(lia)
                ltac:(by rewrite -Hcl).
      rewrite Hck flip_run_items. done.
    + (* rest vs flipped *)
      have := Hdisj1 (S i') 0%nat r1 r ltac:(rewrite /= Hi //) ltac:(done) ltac:(lia)
                ltac:(by rewrite Hcl12 Hcl).
      rewrite Hck flip_run_items. done.
    + (* rest vs rest *)
      exact (Hdisj1 (S i') (S j') r1 r2 ltac:(rewrite /= Hi //) ltac:(rewrite /= Hj //)
               ltac:(lia) Hcl12).
Qed.

(** [pool_invs] only sees the multiset of runs, so it survives any
    reshuffle, in particular registering a fresh empty type. *)
Lemma pool_invs_perm (p p' : pool) :
  all_runs p' ≡ₚ all_runs p -> pool_invs p -> pool_invs p'.
Proof.
  move=> Hperm [Hinvall Hdisj]. split.
  - move=> r Hr. rewrite Hperm in Hr. exact (Hinvall r Hr).
  - exact (runs_disjoint_perm _ _ (Permutation_sym Hperm) Hdisj).
Qed.


Lemma live_refine_trans (p1 p2 p3 : pool) :
  live_refine p1 p2 -> live_refine p2 p3 -> live_refine p1 p3.
Proof.
  move=> H12 H23 r3 Hr3 Hlive3.
  destruct (H23 r3 Hr3 Hlive3) as (r2 & Hr2 & Hlive2 & Hsub23).
  destruct (H12 r2 Hr2 Hlive2) as (r1 & Hr1 & Hlive1 & Hsub12).
  exists r1. split_and!; [exact Hr1 | exact Hlive1 | move=> y Hy; exact (Hsub12 y (Hsub23 y Hy))].
Qed.

(** [pool_after_delete] is a preorder, contains one split, and contains
    one tombstoning: the laws the delete loops step their invariant by. *)
Lemma pool_after_delete_refl (p : pool) : pool_after_delete p p.
Proof.
  split_and!.
  - move=> q tm' Hq. exists tm'. done.
  - done.
  - move=> r' Hr' Hd. exists r'. done.
  - move=> r Hr Hd y Hy. exists r. done.
  - apply runs_within_refl.
Qed.

Lemma pool_after_delete_trans (p1 p2 p3 : pool) :
  pool_after_delete p1 p2 -> pool_after_delete p2 p3 -> pool_after_delete p1 p3.
Proof.
  move=> [A1 [A2 [A3 [A4 A5]]]] [B1 [B2 [B3 [B4 B5]]]].
  split_and!.
  - move=> q tm3 Hq. destruct (B1 q tm3 Hq) as (tm2 & Hq2 & Harr2).
    destruct (A1 q tm2 Hq2) as (tm1 & Hq1 & Harr1).
    exists tm1. split; [exact Hq1 | congruence].
  - move=> q Hq. apply B2, A2, Hq.
  - move=> r3 Hr3 Hd3. destruct (B3 r3 Hr3 Hd3) as (r2 & Hr2 & Hd2 & Hin2).
    destruct (A3 r2 Hr2 Hd2) as (r1 & Hr1 & Hd1 & Hin1).
    exists r1. split_and!; [exact Hr1 | exact Hd1 | move=> y Hy; apply Hin1, Hin2, Hy].
  - move=> r1 Hr1 Hd1 y Hy. destruct (A4 r1 Hr1 Hd1 y Hy) as (r2 & Hr2 & Hd2 & Hy2).
    exact (B4 r2 Hr2 Hd2 y Hy2).
  - exact (runs_within_trans _ _ _ A5 B5).
Qed.

Lemma pool_after_split_delete (p p' : pool) (parent : loc) (k : nat) :
  pool_after_split p p' parent k -> pool_after_delete p p'.
Proof.
  move=> [H1 [H2 [_ [_ [_ [H7 [H8 H9]]]]]]].
  split_and!; [| exact H2 | exact H8 | exact H9 | exact H7].
  move=> q tm' Hq. destruct (H1 q tm' Hq) as (tm & Hq0 & Harr). eauto.
Qed.

(** [all_runs] around one split: the two halves in place of the split run,
    everything else untouched. *)
Lemma all_runs_split_perm (p : pool) (parent : loc) (tm : type_model) (k o : nat) (r : ItemRun) :
  p !! parent = Some tm ->
  tm_runs tm !! k = Some r ->
  all_runs (<[parent := MkTypeModel (split_runs (tm_runs tm) k o)]> p)
    ≡ₚ split_run_left r o :: split_run_right r o
       :: (take k (tm_runs tm) ++ drop (S k) (tm_runs tm) ++ all_runs (delete parent p)) ∧
  all_runs p ≡ₚ r :: (take k (tm_runs tm) ++ drop (S k) (tm_runs tm) ++ all_runs (delete parent p)).
Proof.
  move=> Hp Hrk.
  have Hmid := take_drop_middle (tm_runs tm) k r Hrk.
  have Hsplit : split_runs (tm_runs tm) k o
              = take k (tm_runs tm)
                ++ [split_run_left r o; split_run_right r o] ++ drop (S k) (tm_runs tm).
  { rewrite /split_runs Hrk //. }
  split.
  - rewrite (all_runs_insert p parent tm _ Hp) /= Hsplit.
    rewrite -!app_assoc /=.
    rewrite -Permutation_middle.
    rewrite -Permutation_middle //.
  - rewrite (all_runs_lookup p parent tm Hp).
    rewrite -{1}Hmid -app_assoc /=.
    rewrite -Permutation_middle //.
Qed.

(** [pool_after_split] holds of no change, and of one [split_runs] surgery
    at a proper offset of a chained run: what the direct
    proofs of the split helpers report. *)
Lemma pool_after_split_refl (p : pool) (parent : loc) (k : nat) :
  pool_after_split p p parent k.
Proof.
  split_and!.
  - move=> q tm' Hq. exists tm'. done.
  - done.
  - move=> q tm k' r Hq Hr _. apply (elem_of_all_runs p r). eauto using list_elem_of_lookup_2.
  - move=> ccl clk q tm k0 r Hq Hr Hcl Hlo Hhi. exists tm, k0, r. split_and!; try done. by left.
  - move=> q tm tm' Hq Hq' _. congruence.
  - apply runs_within_refl.
  - move=> r' Hr' Hd. exists r'. done.
  - move=> r Hr Hd y Hy. exists r. done.
Qed.

Lemma pool_after_split_of_split_runs (p : pool) (parent : loc) (tm : type_model)
    (k o : nat) (r : ItemRun) :
  p !! parent = Some tm ->
  tm_runs tm !! k = Some r ->
  run_wf (run_items r) ->
  (0 < o < length (run_items r))%nat ->
  pool_after_split p (<[parent := MkTypeModel (split_runs (tm_runs tm) k o)]> p) parent k.
Proof.
  move=> Hp Hrk Hwf Ho.
  set (tm' := MkTypeModel (split_runs (tm_runs tm) k o)).
  set (rest := take k (tm_runs tm) ++ drop (S k) (tm_runs tm) ++ all_runs (delete parent p)).
  destruct (all_runs_split_perm p parent tm k o r Hp Hrk) as [Hnew Hold].
  destruct (split_run_facts r o Hwf Ho)
    as (Hheadl & Hlenl & Hlenr & Hclientl & Hclientr & Hclockl & Hclockr).
  have Hrmem : r ∈ all_runs p by (rewrite Hold; apply list_elem_of_here).
  have Hrestin : ∀ r0, r0 ∈ rest -> r0 ∈ all_runs p.
  { move=> r0 Hr0. rewrite Hold. apply elem_of_cons. by right. }
  have Hitemsl : run_items (split_run_left r o) = take o (run_items r) by done.
  have Hitemsr : run_items (split_run_right r o) = drop o (run_items r) by done.
  have Hdell : run_deleted (split_run_left r o) = run_deleted r by done.
  have Hdelr : run_deleted (split_run_right r o) = run_deleted r by done.
  split_and!.
  - (* documents and flattens survive *)
    move=> q tmq Hq. destruct (decide (parent = q)) as [<- | Hne].
    + rewrite lookup_insert_eq in Hq. injection Hq as <-. exists tm.
      split; [done | exact (split_runs_flatten _ _ _ _ Hrk)].
    + rewrite lookup_insert_ne in Hq; last exact Hne. exists tmq. done.
  - (* no type disappears *)
    move=> q Hq. destruct (decide (parent = q)) as [<- | Hne].
    + rewrite lookup_insert_eq. done.
    + rewrite lookup_insert_ne; [exact Hq | exact Hne].
  - (* every run away from the split spot survives *)
    move=> q tmq k' r' Hq Hr' Hnot.
    apply (elem_of_all_runs_insert p parent tm tm' r' Hp).
    destruct (decide (parent = q)) as [<- | Hne].
    + left. rewrite Hq in Hp. injection Hp as <-. simpl.
      destruct (decide (k' < k)%nat) as [Hlt | Hge].
      * apply list_elem_of_lookup. exists k'. rewrite (split_runs_lookup_before _ _ _ _ _ Hrk Hlt) //.
      * have Hgt : (k < k')%nat.
        { destruct (decide (k' = k)) as [-> | Hne']; [exfalso; apply Hnot; done | lia]. }
        apply list_elem_of_lookup. exists (S k'). rewrite (split_runs_lookup_after _ _ _ _ _ Hrk Hgt) //.
    + right. apply (elem_of_all_runs (delete parent p) r'). exists q, tmq.
      rewrite lookup_delete_ne; [| exact Hne]. split; [exact Hq | exact (list_elem_of_lookup_2 _ _ _ Hr')].
  - (* a covered clock stays covered in the same type *)
    move=> ccl clk q tmq k0 r0 Hq Hr0 Hcl Hlo Hhi.
    destruct (decide (parent = q)) as [<- | Hne]; last first.
    { exists tmq, k0, r0. rewrite lookup_insert_ne; last exact Hne. split_and!; try done. by left. }
    rewrite Hq in Hp. injection Hp as <-.
    exists tm'. rewrite lookup_insert_eq.
    destruct (decide (k0 = k)) as [-> | Hnek]; last first.
    { destruct (decide (k0 < k)%nat) as [Hlt | Hge].
      - exists k0, r0. rewrite /tm' /= (split_runs_lookup_before _ _ _ _ _ Hrk Hlt).
        split_and!; try done. by left.
      - have Hgt : (k < k0)%nat by lia.
        exists (S k0), r0. rewrite /tm' /= (split_runs_lookup_after _ _ _ _ _ Hrk Hgt).
        split_and!; try done. by left. }
    rewrite Hrk in Hr0. injection Hr0 as <-.
    have Hlen1 : (1 < length (run_items r))%nat by lia.
    destruct (decide (clk < run_clock r + o)%nat) as [Hleft | Hright].
    + exists k, (split_run_left r o).
      split_and!.
      * done.
      * exact (split_runs_lookup_left _ _ _ _ Hrk).
      * rewrite Hclientl. exact Hcl.
      * rewrite Hclockl. lia.
      * rewrite Hclockl Hlenl. lia.
      * right. done.
    + exists (S k), (split_run_right r o).
      split_and!.
      * done.
      * exact (split_runs_lookup_right _ _ _ _ Hrk).
      * rewrite Hclientr. exact Hcl.
      * rewrite Hclockr. lia.
      * rewrite Hclockr Hlenr. lia.
      * right. done.
  - (* a type of one-char runs is untouched *)
    move=> q tmq tmq' Hq Hq' Hunit.
    destruct (decide (parent = q)) as [<- | Hne].
    + rewrite Hq in Hp. injection Hp as <-.
      exfalso. have Hu := Forall_lookup_1 _ _ _ _ Hunit Hrk. lia.
    + rewrite lookup_insert_ne in Hq'; last exact Hne.
      rewrite Hq in Hq'. by injection Hq' as ->.
  - (* every new run sits inside an old one *)
    move=> r' Hr'. rewrite Hnew in Hr'.
    apply elem_of_cons in Hr' as [-> | Hr'].
    { exists r. split_and!; [exact Hrmem | exact Hclientl | rewrite Hclockl; lia | rewrite Hclockl Hlenl; lia]. }
    apply elem_of_cons in Hr' as [-> | Hr'].
    { exists r. split_and!; [exact Hrmem | exact Hclientr | rewrite Hclockr; lia | rewrite Hclockr Hlenr; lia]. }
    exists r'. split_and!; [exact (Hrestin r' Hr') | done | lia | lia].
  - (* live chars refine *)
    move=> r' Hr' Hlive. rewrite Hnew in Hr'.
    apply elem_of_cons in Hr' as [-> | Hr'].
    { exists r. split_and!; [exact Hrmem | rewrite -Hdell // |].
      move=> y Hy. rewrite Hitemsl in Hy. apply elem_of_take in Hy as (i & Hi & _).
      exact (list_elem_of_lookup_2 _ _ _ Hi). }
    apply elem_of_cons in Hr' as [-> | Hr'].
    { exists r. split_and!; [exact Hrmem | rewrite -Hdelr // |].
      move=> y Hy. rewrite Hitemsr in Hy. apply list_elem_of_lookup in Hy as (i & Hi).
      rewrite lookup_drop in Hi. exact (list_elem_of_lookup_2 _ _ _ Hi). }
    exists r'. split_and!; [exact (Hrestin r' Hr') | exact Hlive | done].
  - (* dead chars stay dead *)
    move=> r0 Hr0 Hdead y Hy. rewrite Hold in Hr0.
    apply elem_of_cons in Hr0 as [-> | Hr0].
    { rewrite -(take_drop o (run_items r)) in Hy. apply elem_of_app in Hy as [Hy | Hy].
      - exists (split_run_left r o). split_and!;
          [rewrite Hnew; apply list_elem_of_here | rewrite Hdell // | rewrite Hitemsl //].
      - exists (split_run_right r o). split_and!;
          [rewrite Hnew; apply elem_of_cons; right; apply list_elem_of_here | rewrite Hdelr // | rewrite Hitemsr //]. }
    exists r0. split_and!; [| exact Hdead | exact Hy].
    rewrite Hnew. apply elem_of_cons; right. apply elem_of_cons; right. exact Hr0.
Qed.

(** [pool_after_repair] is reflexive, transitive, and contains one
    split: what composes [store.repair]'s at most two split steps. *)
Lemma pool_after_repair_refl (p : pool) : pool_after_repair p p.
Proof.
  split_and!.
  - move=> q tm' Hq. exists tm'. done.
  - done.
  - move=> q tm tm' Hq Hq' _. congruence.
  - apply runs_within_refl.
  - move=> r' Hr' Hd. exists r'. done.
Qed.

Lemma pool_after_repair_of_split (p p' : pool) (parent : loc) (k : nat) :
  pool_after_split p p' parent k -> pool_after_repair p p'.
Proof.
  move=> [H1 [H2 [_ [_ [H6 [H7 [H8 _]]]]]]].
  split_and!; [exact H1 | exact H2 | exact H6 | exact H7 | exact H8].
Qed.

Lemma pool_after_repair_trans (p1 p2 p3 : pool) :
  pool_after_repair p1 p2 -> pool_after_repair p2 p3 -> pool_after_repair p1 p3.
Proof.
  move=> [A1 [A2 [A3 [A4 A5]]]] [B1 [B2 [B3 [B4 B5]]]].
  split_and!.
  - move=> q tm3 Hq. destruct (B1 q tm3 Hq) as (tm2 & Hq2 & Harr2).
    destruct (A1 q tm2 Hq2) as (tm1 & Hq1 & Harr1).
    exists tm1. split; [exact Hq1 | congruence].
  - move=> q Hq. apply B2, A2, Hq.
  - move=> q tm tm' Hq Hq' Hunit.
    destruct (A2 q (mk_is_Some _ _ Hq)) as [tm2 Hq2].
    have Heq2 : tm2 = tm := A3 q tm tm2 Hq Hq2 Hunit.
    subst tm2. exact (B3 q tm tm' Hq2 Hq' Hunit).
  - exact (runs_within_trans _ _ _ A4 B4).
  - move=> r3 Hr3 Hd3. destruct (B5 r3 Hr3 Hd3) as (r2 & Hr2 & Hd2 & Hin2).
    destruct (A5 r2 Hr2 Hd2) as (r1 & Hr1 & Hd1 & Hin1).
    exists r1. split_and!; [exact Hr1 | exact Hd1 | move=> y Hy; apply Hin1, Hin2, Hy].
Qed.


Lemma pool_after_delete_flip (p : pool) (parent : loc) (tm : type_model) (k : nat) (r : ItemRun) :
  p !! parent = Some tm ->
  tm_runs tm !! k = Some r ->
  pool_after_delete p (<[parent := MkTypeModel (<[k := flip_run r]> (tm_runs tm))]> p).
Proof.
  move=> Hp Hrk.
  set (tm' := MkTypeModel (<[k := flip_run r]> (tm_runs tm))).
  have Hmem : ∀ r', r' ∈ all_runs (<[parent := tm']> p) ->
      r' = flip_run r ∨ r' ∈ all_runs p.
  { move=> r' Hr'. apply (elem_of_all_runs_insert p parent tm tm' r' Hp) in Hr'.
    destruct Hr' as [Hr' | Hr'].
    - simpl in Hr'. apply elem_of_list_insert_inv in Hr' as [-> | Hr']; [by left |].
      right. apply (elem_of_all_runs_lookup p parent tm r' Hp). by left.
    - right. apply (elem_of_all_runs_lookup p parent tm r' Hp). by right. }
  split_and!.
  - move=> q tmq Hq. destruct (decide (parent = q)) as [<- | Hne].
    + rewrite lookup_insert_eq in Hq. injection Hq as <-. exists tm.
      split; [done | rewrite /tm' /tm_arr /= (runs_flatten_flip_run (tm_runs tm) k r Hrk) //].
    + rewrite lookup_insert_ne in Hq; last exact Hne. exists tmq. done.
  - move=> q Hq. destruct (decide (parent = q)) as [<- | Hne].
    + rewrite lookup_insert_eq. done.
    + rewrite lookup_insert_ne; last exact Hne. exact Hq.
  - move=> r' Hr' Hd. destruct (Hmem r' Hr') as [-> | Hr0].
    + rewrite /flip_run /= in Hd. discriminate.
    + exists r'. done.
  - move=> r0 Hr0 Hd y Hy.
    apply (elem_of_all_runs_lookup p parent tm r0 Hp) in Hr0.
    destruct Hr0 as [Hr0 | Hr0]; last first.
    { exists r0. split_and!; [| exact Hd | exact Hy].
      apply (elem_of_all_runs_insert p parent tm tm' _ Hp). by right. }
    apply list_elem_of_lookup in Hr0 as (i & Hi).
    destruct (decide (k = i)) as [<- | Hne].
    + rewrite Hi in Hrk. injection Hrk as Heq. subst r0.
      exists (flip_run r). split_and!.
      * apply (elem_of_all_runs_insert p parent tm tm' _ Hp). left. simpl.
        apply list_elem_of_insert. apply lookup_lt_Some in Hi. exact Hi.
      * done.
      * rewrite flip_run_items. exact Hy.
    + exists r0. split_and!; [| exact Hd | exact Hy].
      apply (elem_of_all_runs_insert p parent tm tm' _ Hp). left. simpl.
      apply list_elem_of_lookup. exists i.
      rewrite list_lookup_insert_ne; [exact Hi | exact Hne].
  - move=> r' Hr'. destruct (Hmem r' Hr') as [-> | Hr0].
    + exists r. split_and!;
        [| rewrite /run_client /run_head_item flip_run_items //
         | rewrite /run_clock /run_head_item flip_run_items //
         | rewrite /run_clock /run_head_item flip_run_items //].
      apply (elem_of_all_runs_lookup p parent tm r Hp). left.
      exact (list_elem_of_lookup_2 _ _ _ Hrk).
    + exists r'. split_and!; [exact Hr0 | reflexivity | lia | lia].
Qed.

(** The tombstone record survives a step that keeps dead chars dead. *)
Lemma ids_tombstoned_dead_kept (ids : gset YjsId) (p p' : pool) :
  dead_kept p p' ->
  ids_tombstoned ids (all_runs p) ->
  ids_tombstoned ids (all_runs p').
Proof.
  move=> Hkept H i Hi. destruct (H i Hi) as (r & Hr & Hd & Hin).
  rewrite /char_ids elem_of_list_to_set in Hin.
  apply list_elem_of_fmap in Hin as (y & Hid & Hy).
  destruct (Hkept r Hr Hd y Hy) as (r' & Hr' & Hd' & Hy').
  exists r'. split_and!; [exact Hr' | exact Hd' |].
  rewrite /char_ids elem_of_list_to_set. apply list_elem_of_fmap. eauto.
Qed.

(** The apply path's step records: where a step's runs
    come from, and the live-character refinement each store method reports.

    [runs_within_or_from inputs before after]: every run of [after] sits
    inside a run of [before] or inside the clock range of one of the
    integrated [inputs]. [apply_live_refine m before after]: every char
    of a live run of [after] sat in a live run of [before] or is an id the
    model [m] did not have (a char this apply integrated).
    [integrate_live_refine input before after]: the same with "is one
    of [input]'s own chars" as the escape, what one integrate step reports.
    Used as: the loop invariant and the postcondition of
    [wp_Transaction__integrateStructs_unlocked] and the postcondition of
    [wp_Transaction__integrateDecoded]. *)
Definition runs_within_or_from (inputs : list (TId * IntegrateInput (A := A)))
    (before after : list ItemRun) : Prop :=
  ∀ r, r ∈ after ->
    (∃ r0, r0 ∈ before ∧ run_client r = run_client r0 ∧
       (run_clock r0 <= run_clock r)%nat ∧
       (run_clock r + length (run_items r) <= run_clock r0 + length (run_items r0))%nat) ∨
    (∃ typedInput : TId * IntegrateInput (A := A), typedInput ∈ inputs ∧
       run_client r = clientId (in_id typedInput.2) ∧
       (clock (in_id typedInput.2) <= run_clock r)%nat ∧
       (run_clock r + length (run_items r) <=
        clock (in_id typedInput.2) + length (in_content typedInput.2))%nat).

Definition apply_live_refine (m : DocModel) (before after : list ItemRun) : Prop :=
  ∀ r', r' ∈ after -> run_deleted r' = false -> ∀ y, y ∈ run_items r' ->
    (∃ r, r ∈ before ∧ run_deleted r = false ∧ y ∈ run_items r)
    ∨ doc_model_has m (item_id y) = false.

Definition integrate_live_refine (input : IntegrateInput (A := A))
    (before after : list ItemRun) : Prop :=
  ∀ r', r' ∈ after -> run_deleted r' = false -> ∀ y, y ∈ run_items r' ->
    (∃ r, r ∈ before ∧ run_deleted r = false ∧ y ∈ run_items r)
    ∨ (clientId (item_id y) = clientId (in_id input) ∧
       (clock (in_id input) <= clock (item_id y))%nat).

(** [runs_within_or_from] is reflexive and composes across a step whose
    inputs are appended; [apply_live_refine] is reflexive, transitive
    against a growing model, and follows from one integrate step under the
    replay's client bound. *)
Lemma runs_within_or_from_refl (inputs : list (TId * IntegrateInput (A := A)))
    (runs : list ItemRun) :
  runs_within_or_from inputs runs runs.
Proof.
  move=> r Hr. left. exists r. split_and!; [exact Hr | reflexivity | lia | lia].
Qed.

Lemma runs_within_or_from_trans (inputs1 inputs2 : list (TId * IntegrateInput (A := A)))
    (r1 r2 r3 : list ItemRun) :
  runs_within_or_from inputs1 r1 r2 ->
  runs_within_or_from inputs2 r2 r3 ->
  runs_within_or_from (inputs1 ++ inputs2) r1 r3.
Proof.
  move=> H12 H23 r Hr.
  destruct (H23 r Hr) as [(rb & Hrb & Hcl & Hlo & Hhi) | (ti & Hti & Hcl & Hlo & Hhi)].
  - destruct (H12 rb Hrb) as [(ra & Hra & Hcl' & Hlo' & Hhi') | (ti & Hti & Hcl' & Hlo' & Hhi')].
    + left. exists ra. split_and!; [exact Hra | congruence | lia | lia].
    + right. exists ti. split_and!; [apply elem_of_app; by left | congruence | lia | lia].
  - right. exists ti. split_and!; [apply elem_of_app; by right | exact Hcl | exact Hlo | exact Hhi].
Qed.

Lemma apply_live_refine_refl (m : DocModel) (runs : list ItemRun) :
  apply_live_refine m runs runs.
Proof. move=> r' Hr' Hlive y Hy. left. by exists r'. Qed.

Lemma apply_live_refine_trans (m m1 : DocModel) (r0 r1 r2 : list ItemRun) :
  (∀ i, doc_model_has m i = true -> doc_model_has m1 i = true) ->
  apply_live_refine m r0 r1 ->
  apply_live_refine m1 r1 r2 ->
  apply_live_refine m r0 r2.
Proof.
  move=> Hmono H01 H12 r Hr Hlive y Hy.
  destruct (H12 r Hr Hlive y Hy) as [(r' & Hr' & Hlive' & Hy') | Hfresh].
  - exact (H01 r' Hr' Hlive' y Hy').
  - right. destruct (doc_model_has m (item_id y)) eqn:Hm; last done.
    rewrite (Hmono _ Hm) in Hfresh. discriminate.
Qed.

Lemma apply_live_refine_of_integrate (input : IntegrateInput (A := A))
    (mc : DocModel) (before after : list ItemRun) :
  (∀ (t' : TId) x, x ∈ doc_model_get mc t' ->
     clientId (item_id x) = clientId (in_id input) ->
     (clock (item_id x) < clock (in_id input))%nat) ->
  integrate_live_refine input before after ->
  apply_live_refine mc before after.
Proof.
  move=> Hbound Hilr r Hr Hlive y Hy.
  destruct (Hilr r Hr Hlive y Hy) as [Hold | [Hcl Hclk]]; [by left | right].
  destruct (doc_model_has mc (item_id y)) eqn:Hm; last done.
  exfalso. apply docm_has_spec in Hm as (t' & x & Hx & Hid).
  have Hcx : clientId (item_id x) = clientId (in_id input) by rewrite Hid.
  have := Hbound t' x Hx Hcx. rewrite Hid. lia.
Qed.

(** [all_runs] around one integrate splice: the fresh run and the old pool. *)
Lemma all_runs_splice_perm (p : pool) (parent : loc) (tm : type_model) (idx : nat)
    (r : ItemRun) (arr' : list (YjsItem A)) :
  p !! parent = Some tm ->
  all_runs (<[parent := MkTypeModel (take idx (tm_runs tm) ++ r :: drop idx (tm_runs tm))]> p)
    ≡ₚ r :: all_runs p.
Proof.
  move=> Hp.
  rewrite (all_runs_insert p parent tm _ Hp) /= (all_runs_lookup p parent tm Hp).
  rewrite -app_assoc /=.
  rewrite -Permutation_middle.
  apply Permutation_cons; first done.
  rewrite app_assoc take_drop //.
Qed.

(** A fresh empty type adds no run. *)
Lemma all_runs_insert_empty (p : pool) (q : loc) (arr : list (YjsItem A)) :
  p !! q = None ->
  all_runs (<[q := MkTypeModel []]> p) ≡ₚ all_runs p.
Proof.
  move=> Hq. rewrite /all_runs.
  apply (concat_perm (tm_runs <$> (map_to_list (<[q := MkTypeModel []]> p)).*2)
                     ([] :: (tm_runs <$> (map_to_list p).*2))).
  rewrite (map_to_list_insert p q _ Hq) /=. reflexivity.
Qed.

(** ... hence [pool_invs] survives registering a fresh empty type. *)
Lemma pool_invs_insert_empty (p : pool) (q : loc) :
  p !! q = None ->
  pool_invs p -> pool_invs (<[q := MkTypeModel []]> p).
Proof. move=> Hq. apply pool_invs_perm. exact (all_runs_insert_empty p q [] Hq). Qed.

(** [integrate_live_refine] composes, follows from [live_refine],
    and holds of a splice whose new run carries the item's own chars. *)
Lemma integrate_live_refine_trans (input : IntegrateInput (A := A))
    (r0 r1 r2 : list ItemRun) :
  integrate_live_refine input r0 r1 ->
  integrate_live_refine input r1 r2 ->
  integrate_live_refine input r0 r2.
Proof.
  move=> H01 H12 r Hr Hlive y Hy.
  destruct (H12 r Hr Hlive y Hy) as [(r' & Hr' & Hlive' & Hy') | Hnew]; last by right.
  exact (H01 r' Hr' Hlive' y Hy').
Qed.

Lemma integrate_live_refine_of_live_refine (input : IntegrateInput (A := A)) (p p' : pool) :
  live_refine p p' ->
  integrate_live_refine input (all_runs p) (all_runs p').
Proof.
  move=> Hlr r' Hr' Hlive y Hy. left.
  destruct (Hlr r' Hr' Hlive) as (r & Hr & Hliver & Hin).
  exists r. split_and!; [exact Hr | exact Hliver | exact (Hin y Hy)].
Qed.

Lemma integrate_live_refine_snoc (input : IntegrateInput (A := A))
    (runs runs' : list ItemRun) (r : ItemRun) :
  runs' ≡ₚ r :: runs ->
  (∀ y, y ∈ run_items r -> clientId (item_id y) = clientId (in_id input) ∧
     (clock (in_id input) <= clock (item_id y))%nat) ->
  integrate_live_refine input runs runs'.
Proof.
  move=> Hperm Hnew r' Hr' Hlive y Hy. rewrite Hperm in Hr'.
  apply elem_of_cons in Hr' as [-> | Hr'].
  - right. exact (Hnew y Hy).
  - left. by exists r'.
Qed.

(** [runs_within] is the origin-free half of [runs_within_or_from]. *)
Lemma runs_within_or_from_of_within (inputs : list (TId * IntegrateInput (A := A)))
    (before after : list ItemRun) :
  runs_within before after ->
  runs_within_or_from inputs before after.
Proof.
  move=> Hw r Hr. destruct (Hw r Hr) as (r0 & Hr0 & Hcl & Hlo & Hhi).
  left. exists r0. split_and!; [exact Hr0 | exact Hcl | exact Hlo | exact Hhi].
Qed.

(** [pool_clock_below p id]: every run of [id]'s client in the pool ends
    at or below [id]'s clock, i.e. the item about to be integrated is its
    client's newest (a run is nonempty, so the strict head bound follows). *)
Definition pool_clock_below (p : pool) (id : YjsId) : Prop :=
  ∀ r, r ∈ all_runs p -> run_client r = clientId id ->
    (run_clock r + length (run_items r) <= clock id)%nat.

(** [pool_has p d]: some type's document has the char with id [d]. *)
Definition pool_has (p : pool) (d : YjsId) : Prop :=
  ∃ q tm x, p !! q = Some tm ∧ x ∈ tm_arr tm ∧ item_id x = d.

(** A run's characters are characters of its type's document. *)
Lemma all_runs_pool_has (p : pool) (r : ItemRun) (i : YjsId) :
  r ∈ all_runs p -> i ∈ char_ids (run_items r) -> pool_has p i.
Proof.
  move=> /elem_of_all_runs [q [tm [Hq Hr]]] Hi.
  rewrite /char_ids elem_of_list_to_set in Hi. apply list_elem_of_fmap in Hi as (y & -> & Hy).
  exists q, tm, y. split_and!; [exact Hq | | done].
  rewrite /tm_arr /runs_flatten. apply list_elem_of_join. exists (run_items r).
  split; [exact Hy | by apply list_elem_of_fmap_2].
Qed.

(** [pool_clocks_contiguous p]: a client's clocks in the pool are gap-free
    from 0: below any char a client has, every clock of that client is
    taken. What [depsArrived]'s predecessor clause and the local clock
    counter maintain (Yjs's [StructStore.addStruct] assertion, y-octo's
    [state.contains] gate); what lets a state vector stand for the set of
    observed ids (issue #198). *)
Definition pool_clocks_contiguous (p : pool) : Prop :=
  ∀ d, pool_has p d -> ∀ j, (j < clock d)%nat -> pool_has p (MkYjsId (clientId d) j).

(** [pool_next_clock p c n]: [n] is client [c]'s next clock in the pool:
    every char of [c] is below it, and the clock just below it is taken
    unless [n] is 0 (with [pool_clocks_contiguous], [c] holds exactly the
    clocks below [n]). The lock body's counter clause, and what an integrate
    asks of its item's id. *)
Definition pool_next_clock (p : pool) (c n : nat) : Prop :=
  (∀ q tm x, p !! q = Some tm -> x ∈ tm_arr tm -> clientId (item_id x) = c ->
     (clock (item_id x) < n)%nat) ∧
  (n = 0%nat ∨ pool_has p (MkYjsId c (n - 1))).

(** Per-char op expansion of a wire batch (issue #28 U7c), lifted here from
    [store/GetNode] (which had defined it downstream). The pending-buffer
    certificate [Hbuffercert] must be stated PER-CHAR
    ([is_pending_certified (expand_inputs pend)]): the ghost op history holds
    one certificate per character, so a multi-char wire item's head-id op is
    not itself in the log, only its per-char ops are. The bulk of the
    [expand_input] theory (lookup / length / singleton / chunk chaining) stays
    in [store/GetNode]; only the two definitions live here so [own_store_data] and
    the lock body can name them. *)
Definition expand_input (typedInput : TId * IntegrateInput (A := A)) : list (TId * IntegrateInput (A := A)) :=
  (λ op, (typedInput.1, op)) <$> ops_of_input typedInput.2 (explode (in_content typedInput.2)).

Definition expand_inputs (inputs : list (TId * IntegrateInput (A := A))) : list (TId * IntegrateInput (A := A)) :=
  mjoin (expand_input <$> inputs).

(** [input_fits input]: the wire item's chars fit a word of clocks (the 2^64
    no-wrap seam per struct); what lets its run satisfy [run_fits]. *)
Definition input_fits (input : IntegrateInput (A := A)) : Prop :=
  (Z.of_nat (clock (in_id input)) + Z.of_nat (length (in_content input)) < 2^64)%Z.

(** [pending_item_rooted]/[is_pending_rooted] (issue #40, weakened in #54):
    every HEAD struct of a decoded buffer (both origins absent, so it carries
    its root's name on the wire) targets a named root [RootId nm]. Issue #49
    additionally required that root to be ALREADY REGISTERED ([is_root γs nm]);
    issue #54 LIFTS that pre-bound-roots restriction now that
    [getOrCreateYType]'s miss branch is verified -- a head struct may target a
    not-yet-created root, which [applyUpdate]'s drain registers on first use.
    All that remains is that the target is a root and not an [AnchorId]
    (Parent::Id / type-as-item is out of the verified subset, #43). With the
    registration ([is_root], the only resource-bearing conjunct) gone, this is
    a pure syntactic fact about the batch, so it is a [Prop] (carried as
    [⌜..⌝] where an [iProp] is expected) and mentions no store; the wire
    protocol ([is_certified_update_message], issue #107) states rootedness over
    it directly. Structs WITH an origin derive their binding from the origin's
    arrival at integration time, so carry no obligation here. *)
Definition pending_item_rooted
    (typedInput : TId * IntegrateInput (A := A)) : Prop :=
  if decide (in_originId typedInput.2 = None ∧ in_rightOriginId typedInput.2 = None)
  then (∃ nm : P, typedInput.1 = RootId nm)
  else True.

Definition is_pending_rooted
    (pending : list (TId * IntegrateInput (A := A))) : Prop :=
  ∀ typedInput, typedInput ∈ pending -> pending_item_rooted typedInput.

(** [update_wf inputs]: what a batch must satisfy to be applied: every
    struct's chars fit a word of clocks ([input_fits]) and origin-free structs
    name a root type ([is_pending_rooted]). Facts about the
    sender's output, so the wire protocol ([is_certified_update_message]) states
    them and [applyUpdate] / [Doc.ApplySyncUpdate] assume them. *)
Definition update_wf (inputs : list (TId * IntegrateInput (A := A))) : Prop :=
  (∀ typedInput : TId * IntegrateInput (A := A), typedInput ∈ inputs -> input_fits typedInput.2) ∧
  is_pending_rooted inputs.

(** [input_has_origin input]: the struct has an origin on at least one
    side. Such a struct carries no parent on the wire (its type is the type
    of the origin, found at integration time); a struct with no origin
    carries the name of its root. *)
Definition input_has_origin (input : IntegrateInput (A := A)) : Prop :=
  in_originId input ≠ None ∨ in_rightOriginId input ≠ None.

(** [structs_expand_to_items structs holds]: the characters a batch carries
    are exactly the items [holds] names: an input is in the batch's per-char
    expansion if and only if it is the input of an item [item] of the root
    named [name], for a pair [holds name item] (issue #131). [holds] says
    which items: the ones of a store's registry with an id of a span, the
    ones a transaction inserted, the ones one insert created. What the
    functions that read structs back from the store promise about them:
    every such item is in the batch, and nothing else is. *)
Definition structs_expand_to_items (structs : list (TId * IntegrateInput (A := A)))
    (holds : go_string -> YjsItem A -> Prop) : Prop :=
  ∀ input, input ∈ expand_inputs structs <->
    ∃ (name : go_string) (item : YjsItem A),
      holds name item ∧ input = (RootId name, input_of_item item).

(** [may_insert_anything]: the insert rule of a document that restricts
    nothing (issue #131): a transaction of any origin may insert any code
    unit. The rule of a document none of whose update observers needs to
    know anything about the content it is handed. *)
Definition may_insert_anything : go_string -> w16 -> Prop := λ _ _, True.

(** [structs_units_allowed allowed structs]: every code unit of every struct
    of the batch satisfies [allowed] (issue #131). What an update observer
    is told of the update it is handed, for the document's insert rule at
    the transaction's origin (the parameter [may_insert] of [is_Doc],
    doc/heap.v). *)
Definition structs_units_allowed (allowed : w16 -> Prop)
    (structs : list (TId * IntegrateInput (A := A))) : Prop :=
  ∀ struct, struct ∈ structs -> Forall allowed (in_content struct.2).

(** [same_encoded_struct decoded certified]: the two type-tagged inputs are one
    struct on the wire (issue #131): the same id, origins and content, and
    the same type unless the struct has an origin. The bytes of a struct
    with an origin do not say which type it belongs to, so what a decoder
    reports as its type is arbitrary, and the type it is certified under in
    the history is the sender's knowledge. The wire protocol
    ([is_certified_update_message]) relates the two lists by this, pointwise. *)
Definition same_encoded_struct (decoded certified : TId * IntegrateInput (A := A)) : Prop :=
  decoded.2 = certified.2 ∧ (input_has_origin decoded.2 ∨ decoded.1 = certified.1).

(* ----- accepted-id no-loss layer (this branch) ---------------------------- *)

(** The ids currently held in the pending buffer. *)
Definition pending_id_set (pend : list (TId * IntegrateInput (A := A))) : gset YjsId :=
  list_to_set ((λ x, in_id x.2) <$> pend).

(** The store invariant's no-loss coherence: every accepted id is either
    delivered into the history [h] or currently buffered in [pend]. Because
    [acc] only grows and the RHS is re-established by every store op, an
    accepted id is never dropped without being delivered. *)
Definition accepted_coh (acc : gset YjsId) (h : list Ev)
    (pend : list (TId * IntegrateInput (A := A))) : Prop :=
  acc ⊆ delivered_ids h ∪ pending_id_set pend.

(** [delete_set_coh delete_set m buffered] (issue #133): every id of the
    store's delete set is the id of an item of the document [m] or one of the
    ids [buffered], those of the deletions that wait for their characters
    ([ss_pending_deletes]). The delete set's counterpart of [accepted_coh]:
    a deletion the store was told of is never forgotten, whether or not its
    character has arrived. *)
Definition delete_set_coh (delete_set : gset YjsId) (m : DocModel)
    (buffered : gset YjsId) : Prop :=
  ∀ i, i ∈ delete_set -> doc_model_has m i = true ∨ i ∈ buffered.

(** The transport laws of [delete_set_coh]: the document grows, and the
    delete set grows by ids that are accounted for. *)
Lemma delete_set_coh_mono (delete_set : gset YjsId) (m m' : DocModel) (buffered : gset YjsId) :
  (∀ i, doc_model_has m i = true -> doc_model_has m' i = true) ->
  delete_set_coh delete_set m buffered -> delete_set_coh delete_set m' buffered.
Proof. move=> Hmono Hcoh i Hi. destruct (Hcoh i Hi) as [Hhas | Hbuffered]; [left; exact (Hmono i Hhas) | by right]. Qed.

Lemma delete_set_coh_union (delete_set S : gset YjsId) (m : DocModel) (buffered : gset YjsId) :
  delete_set_coh delete_set m buffered -> delete_set_coh S m buffered ->
  delete_set_coh (delete_set ∪ S) m buffered.
Proof.
  move=> Hcoh HS i /elem_of_union [Hi | Hi]; [exact (Hcoh i Hi) | exact (HS i Hi)].
Qed.

(** Growing ONE type's list (the [Text.Insert] step): ids present before are
    present after. *)
Lemma delete_set_coh_insert (delete_set : gset YjsId) (m : DocModel) (buffered : gset YjsId)
    (t : TId) (arr' : list (YjsItem A)) :
  (∀ x, x ∈ doc_model_get m t -> x ∈ arr') ->
  delete_set_coh delete_set m buffered -> delete_set_coh delete_set (<[t := arr']> m) buffered.
Proof.
  move=> Hgrow. apply delete_set_coh_mono => i /docm_has_spec [t0 [x [Hx Hid]]].
  apply docm_has_spec.
  destruct (decide (t0 = t)) as [-> | Hne].
  - exists t, x. rewrite docm_get_insert_eq. split; [exact (Hgrow x Hx) | exact Hid].
  - exists t0, x. rewrite docm_get_insert_ne //.
Qed.

Definition wire_integrate (m : DocModel) (typedInput : TId * IntegrateInput (A := A))
    : option (list (YjsItem A)) :=
  integrate_all (ops_of_input typedInput.2 (explode (in_content typedInput.2))) (doc_model_get m typedInput.1).

Fixpoint wire_pass (m : DocModel) (pending kept : list (TId * IntegrateInput (A := A)))
    : list (TId * IntegrateInput (A := A)) * list (TId * IntegrateInput (A := A)) * DocModel :=
  match pending with
  | [] => ([], kept, m)
  | typedInput :: tl =>
      if doc_model_has m (in_id typedInput.2) then wire_pass m tl kept
      else if input_ready m typedInput.2 then
        match wire_integrate m typedInput with
        | Some arr' =>
            let '(app, kept', m') := wire_pass (<[typedInput.1 := arr']> m) tl kept in
            (typedInput :: app, kept', m')
        | None => wire_pass m tl (pending_keep kept typedInput)
        end
      else wire_pass m tl (pending_keep kept typedInput)
  end.

Fixpoint wire_drain_aux (fuel : nat) (m : DocModel)
    (pending : list (TId * IntegrateInput (A := A)))
    : list (TId * IntegrateInput (A := A)) * list (TId * IntegrateInput (A := A)) * DocModel :=
  match fuel with
  | 0%nat => ([], pending, m)
  | S f =>
      let '(app, kept, m') := wire_pass m pending [] in
      match app with
      | [] => ([], kept, m')
      | _ :: _ =>
          let '(app2, rest, m'') := wire_drain_aux f m' kept in
          (app ++ app2, rest, m'')
      end
  end.

Definition wire_drain (m : DocModel) (pending : list (TId * IntegrateInput (A := A)))
    : list (TId * IntegrateInput (A := A)) * list (TId * IntegrateInput (A := A)) * DocModel :=
  wire_drain_aux (S (length pending)) m pending.

(** The wire-level replay view of a drain: each applied wire item was fresh and
    ready and its whole op chunk integrated ([wire_integrate]). Mirrors
    [PendingReplay] with [integrate] replaced by [wire_integrate]. *)
Inductive WireReplay : DocModel -> list (TId * IntegrateInput (A := A)) -> DocModel -> Prop :=
  | WireReplay_nil m : WireReplay m [] m
  | WireReplay_cons m typedInput arr' rest m' :
      doc_model_has m (in_id typedInput.2) = false ->
      input_ready m typedInput.2 = true ->
      wire_integrate m typedInput = Some arr' ->
      WireReplay (<[typedInput.1 := arr']> m) rest m' ->
      WireReplay m (typedInput :: rest) m'.

(** [wire_ready_total]: along the wire drain, a fresh, ready pending wire item
    always integrates its whole chunk (the exclusion of the ready-but-stuck
    branch: the Go loop integrates on [depsArrived], so its applied set is the
    ready set, which coincides with [wire_pass]'s only when this holds). The
    certificate layer supplies it (a ready certified chunk always folds). *)
Definition wire_ready_total (m : DocModel)
    (pending applied : list (TId * IntegrateInput (A := A))) : Prop :=
  ∀ pre suf mx (typedInput : TId * IntegrateInput (A := A)),
    applied = pre ++ suf -> WireReplay m pre mx ->
    typedInput ∈ pending ->
    doc_model_has mx (in_id typedInput.2) = false ->
    input_ready mx typedInput.2 = true ->
    is_Some (wire_integrate mx typedInput).

(** No-loss accounting for one input [x] after a drain, over the resulting
    delivered history [h'] and the leftover pending buffer [rest]: either [x]'s
    id was DELIVERED into [h'] (registered as some op there, whether freshly
    applied by this batch or already present from a prior delivery) or it is
    BUFFERED by id in [rest]. This is the per-input guarantee that no update is
    silently dropped. (Interference means we cannot pin down WHICH of the two
    happens, nor the exact op, only that one of them does: [wire_drain] dedups
    by id and skips already-integrated ids, so the guarantee is at the id
    level.) *)
Definition input_accounted (h' : list Ev)
    (rest : list (TId * IntegrateInput (A := A)))
    (x : TId * IntegrateInput (A := A)) : Prop :=
  (∃ (t : TId) (input : IntegrateInput (A := A)),
     (t, OpInsert input) ∈ delivered_ops h' ∧ in_id input = in_id x.2) ∨
  (∃ y, y ∈ rest ∧ in_id y.2 = in_id x.2).

Lemma elem_of_pending_id_set (pend : list (TId * IntegrateInput (A := A))) (i : YjsId) :
  i ∈ pending_id_set pend ↔ ∃ x, x ∈ pend ∧ in_id x.2 = i.
Proof.
  rewrite /pending_id_set elem_of_list_to_set list_elem_of_fmap.
  split; [move=> [x [-> Hx]] | move=> [x [Hx <-]]]; by exists x.
Qed.

(** History only grows: an op that appends to [h] (delivered ids only grow) and
    leaves [pend] preserves [accepted_coh]. This is the trivial transport that
    Insert/Delete apply at each store_inv rebuild. *)
Lemma accepted_coh_hist_grow (acc : gset YjsId) (h h' : list Ev)
    (pend : list (TId * IntegrateInput (A := A))) :
  accepted_coh acc h pend -> delivered_ids h ⊆ delivered_ids h' ->
  accepted_coh acc h' pend.
Proof.
  rewrite /accepted_coh => Hcoh Hsub.
  etrans; [exact Hcoh | apply union_mono; [exact Hsub | done]].
Qed.

(** The applyUpdate transport: the drain grows the history ([delivered_ids h ⊆
    delivered_ids h']) and moves each OLD pending id either into the history or
    into the NEW pending [rest]. So the accepted set stays coherent at the new
    (h', rest). *)
Lemma accepted_coh_applyUpdate (acc : gset YjsId) (h h' : list Ev)
    (pend rest : list (TId * IntegrateInput (A := A))) :
  accepted_coh acc h pend ->
  delivered_ids h ⊆ delivered_ids h' ->
  (∀ x, x ∈ pend -> in_id x.2 ∈ delivered_ids h' ∪ pending_id_set rest) ->
  accepted_coh acc h' rest.
Proof.
  rewrite /accepted_coh. move=> Hcoh Hdsub Hpend i Hi.
  destruct (elem_of_union (delivered_ids h) (pending_id_set pend) i) as [Hsplit _].
  destruct (Hsplit (elem_of_weaken _ _ _ Hi Hcoh)) as [Hd | Hp].
  - apply elem_of_union_l. by apply Hdsub.
  - apply elem_of_pending_id_set in Hp as [x [Hx Hxid]]. rewrite -Hxid. exact (Hpend x Hx).
Qed.

(** The per-client clock bound survives a step whose runs sit inside old
    ones. *)
Lemma pool_clock_below_within (p p' : pool) (d : YjsId) :
  runs_within (all_runs p) (all_runs p') ->
  pool_clock_below p d ->
  pool_clock_below p' d.
Proof.
  move=> Hw Hb r' Hr' Hcl.
  destruct (Hw r' Hr') as (r & Hr & Hcl0 & Hlo & Hhi).
  have := Hb r Hr ltac:(congruence). lia.
Qed.

(** The per-client clock bound of a pool, from the
    model-level bound on every type's document: a run's last char is its
    head clock plus its length minus one ([run_wf_char_id]), and it sits in
    the type's flatten. What [Text.Insert] feeds [wp_store__Integrate]. *)
Lemma pool_clock_below_of_arrs (p : pool) (c k : nat) :
  (∀ r, r ∈ all_runs p -> run_wf (run_items r)) ->
  (∀ q tm x, p !! q = Some tm -> x ∈ tm_arr tm -> clientId (item_id x) = c ->
     (clock (item_id x) < k)%nat) ->
  pool_clock_below p (MkYjsId c k).
Proof.
  move=> Hwf Hb r Hr Hcl.
  have Hwfr := Hwf r Hr.
  destruct (proj1 (elem_of_all_runs p r) Hr) as (q & tm & Hq & Hrtm).
  have Hlen1 : (1 <= length (run_items r))%nat.
  { destruct (run_items r) eqn:Hrc; [exact (False_ind _ (proj1 Hwfr eq_refl)) | simpl; lia]. }
  destruct (lookup_lt_is_Some_2 (run_items r) (length (run_items r) - 1)%nat ltac:(lia)) as [li Hli].
  apply list_elem_of_lookup_1 in Hrtm as [i Hi].
  have Hin : li ∈ tm_arr tm.
  { rewrite /tm_arr.
    exact (list_elem_of_lookup_2 _ _ _ (runs_flatten_lookup_of_run (tm_runs tm) i _ r li Hi Hli)). }
  have Hid := run_wf_char_id (run_items r) _ li Hwfr Hli.
  have Hcl' : clientId (item_id (hd inhabitant (run_items r))) = c := Hcl.
  have Hclid : clientId (item_id li) = c by rewrite Hid; exact Hcl'.
  have Hlt := Hb q tm li Hq Hin Hclid.
  have Hlt' : (clock (item_id (hd inhabitant (run_items r))) + (length (run_items r) - 1) < k)%nat
    by rewrite Hid in Hlt; exact Hlt.
  change ((clock (item_id (hd inhabitant (run_items r))) + length (run_items r) <= k)%nat). lia.
Qed.

(** [pool_clock_below] from [pool_next_clock]'s per-type bound, and that
    bound back from [pool_clock_below] (a char's clock is below its run's
    end): the two readings of "the client's newest" agree under [run_wf]. *)
Lemma pool_next_clock_below (p : pool) (c n : nat) :
  (∀ r, r ∈ all_runs p -> run_wf (run_items r)) ->
  pool_next_clock p c n -> pool_clock_below p (MkYjsId c n).
Proof. move=> Hwf [Hb _]. exact (pool_clock_below_of_arrs p c n Hwf Hb). Qed.

Lemma pool_clock_below_arrs (p : pool) (c n : nat) :
  (∀ r, r ∈ all_runs p -> run_wf (run_items r)) ->
  pool_clock_below p (MkYjsId c n) ->
  ∀ q tm x, p !! q = Some tm -> x ∈ tm_arr tm -> clientId (item_id x) = c ->
    (clock (item_id x) < n)%nat.
Proof.
  move=> Hwf Hb q tm x Hq Hx Hcx.
  apply list_elem_of_lookup_1 in Hx as [kn Hkn].
  destruct (runs_flatten_lookup_run (tm_runs tm) kn x Hkn) as (k & o & r & Hk & Ho & _).
  have Hrall : r ∈ all_runs p.
  { apply elem_of_all_runs. exists q, tm. split; [exact Hq | exact (list_elem_of_lookup_2 _ _ _ Hk)]. }
  have Hwfr := Hwf r Hrall.
  have Hid := run_wf_char_id (run_items r) o x Hwfr Ho.
  have Hlt : (o < length (run_items r))%nat := lookup_lt_Some _ _ _ Ho.
  have Hcl : run_client r = c.
  { have Hcx' : clientId (item_id x) = c := Hcx. rewrite Hid /= in Hcx'. exact Hcx'. }
  have Hend : (run_clock r + length (run_items r) <= n)%nat := Hb r Hrall Hcl.
  have Hclk : clock (item_id x) = (run_clock r + o)%nat by rewrite Hid //.
  lia.
Qed.

(** The chars of a pool across a step that keeps every type's document (a
    split, a repair, a delete sweep): the same; so contiguity and a client's
    next clock survive it. *)
Lemma pool_has_same_docs (p p' : pool) (d : YjsId) :
  (∀ q tm', p' !! q = Some tm' -> ∃ tm, p !! q = Some tm ∧ tm_arr tm' = tm_arr tm) ->
  (∀ q, is_Some (p !! q) -> is_Some (p' !! q)) ->
  pool_has p' d <-> pool_has p d.
Proof.
  move=> Hsame Hdom. split.
  - intros (q & tm' & x & Hq' & Hx & Hid).
    destruct (Hsame q tm' Hq') as (tm & Hq & Harr).
    exists q, tm, x. rewrite -Harr. done.
  - intros (q & tm & x & Hq & Hx & Hid).
    destruct (Hdom q (ex_intro _ tm Hq)) as [tm' Hq'].
    destruct (Hsame q tm' Hq') as (tm0 & Hq0 & Harr).
    rewrite Hq in Hq0. injection Hq0 as <-.
    exists q, tm', x. rewrite Harr. done.
Qed.

Lemma pool_clocks_contiguous_same_docs (p p' : pool) :
  (∀ q tm', p' !! q = Some tm' -> ∃ tm, p !! q = Some tm ∧ tm_arr tm' = tm_arr tm) ->
  (∀ q, is_Some (p !! q) -> is_Some (p' !! q)) ->
  pool_clocks_contiguous p -> pool_clocks_contiguous p'.
Proof.
  move=> Hsame Hdom Hcontig d Hd j Hj.
  rewrite (pool_has_same_docs p p' d Hsame Hdom) in Hd.
  rewrite (pool_has_same_docs p p' _ Hsame Hdom).
  exact (Hcontig d Hd j Hj).
Qed.

Lemma pool_next_clock_same_docs (p p' : pool) (c n : nat) :
  (∀ q tm', p' !! q = Some tm' -> ∃ tm, p !! q = Some tm ∧ tm_arr tm' = tm_arr tm) ->
  (∀ q, is_Some (p !! q) -> is_Some (p' !! q)) ->
  pool_next_clock p c n -> pool_next_clock p' c n.
Proof.
  move=> Hsame Hdom [Hb Hprev]. split.
  - move=> q tm' x Hq' Hx Hcx.
    destruct (Hsame q tm' Hq') as (tm & Hq & Harr). rewrite Harr in Hx.
    exact (Hb q tm x Hq Hx Hcx).
  - destruct Hprev as [-> | Hprev]; [by left | right].
    by rewrite (pool_has_same_docs p p' _ Hsame Hdom).
Qed.

(** One type rebuilt with the same document (a split, a flip) keeps the
    chars; one type rebuilt with a larger document keeps every char it had.
    The hypotheses are [pool_arr_pointwise_ext]'s. *)
Lemma pool_has_ext (p p' : pool) (parent : loc) (tm tm' : type_model) (d : YjsId) :
  (∀ q, q ≠ parent -> p' !! q = p !! q) ->
  p !! parent = Some tm -> p' !! parent = Some tm' -> tm_arr tm' = tm_arr tm ->
  pool_has p' d <-> pool_has p d.
Proof.
  move=> Hext Hp Hp' Harr. split.
  - intros (q & tmq & x & Hq & Hx & Hid).
    destruct (decide (q = parent)) as [-> | Hne].
    + rewrite Hp' in Hq. injection Hq as <-. rewrite Harr in Hx. by exists parent, tm, x.
    + rewrite (Hext q Hne) in Hq. by exists q, tmq, x.
  - intros (q & tmq & x & Hq & Hx & Hid).
    destruct (decide (q = parent)) as [-> | Hne].
    + rewrite Hp in Hq. injection Hq as <-. exists parent, tm', x. rewrite Harr. done.
    + exists q, tmq, x. rewrite (Hext q Hne). done.
Qed.

Lemma pool_clocks_contiguous_ext (p p' : pool) (parent : loc) (tm tm' : type_model) :
  (∀ q, q ≠ parent -> p' !! q = p !! q) ->
  p !! parent = Some tm -> p' !! parent = Some tm' -> tm_arr tm' = tm_arr tm ->
  pool_clocks_contiguous p -> pool_clocks_contiguous p'.
Proof.
  move=> Hext Hp Hp' Harr Hcontig d Hd j Hj.
  rewrite (pool_has_ext p p' parent tm tm' d Hext Hp Hp' Harr) in Hd.
  rewrite (pool_has_ext p p' parent tm tm' _ Hext Hp Hp' Harr).
  exact (Hcontig d Hd j Hj).
Qed.

Lemma pool_next_clock_ext (p p' : pool) (parent : loc) (tm tm' : type_model) (c n : nat) :
  (∀ q, q ≠ parent -> p' !! q = p !! q) ->
  p !! parent = Some tm -> p' !! parent = Some tm' -> tm_arr tm' = tm_arr tm ->
  pool_next_clock p c n -> pool_next_clock p' c n.
Proof.
  move=> Hext Hp Hp' Harr [Hb Hprev]. split.
  - move=> q tmq x Hq Hx Hcx.
    destruct (decide (q = parent)) as [-> | Hne].
    + rewrite Hp' in Hq. injection Hq as <-. rewrite Harr in Hx. exact (Hb parent tm x Hp Hx Hcx).
    + rewrite (Hext q Hne) in Hq. exact (Hb q tmq x Hq Hx Hcx).
  - destruct Hprev as [-> | Hprev]; [by left | right].
    by rewrite (pool_has_ext p p' parent tm tm' _ Hext Hp Hp' Harr).
Qed.

Lemma pool_has_grow_one (p p' : pool) (parent : loc) (tm tm' : type_model) (d : YjsId) :
  (∀ q, q ≠ parent -> p' !! q = p !! q) ->
  p !! parent = Some tm -> p' !! parent = Some tm' ->
  (∀ x, x ∈ tm_arr tm -> x ∈ tm_arr tm') ->
  pool_has p d -> pool_has p' d.
Proof.
  move=> Hext Hp Hp' Hgrow. intros (q & tmq & x & Hq & Hx & Hid).
  destruct (decide (q = parent)) as [-> | Hne].
  - rewrite Hp in Hq. injection Hq as <-. exists parent, tm', x. split_and!; [done | exact (Hgrow x Hx) | done].
  - exists q, tmq, x. rewrite (Hext q Hne). done.
Qed.

(** A fresh empty type adds no char. *)
Lemma pool_has_insert_empty (p : pool) (q : loc) (d : YjsId) :
  p !! q = None ->
  pool_has (<[q := MkTypeModel []]> p) d <-> pool_has p d.
Proof.
  move=> Hq. split.
  - intros (q' & tm & x & Hq' & Hx & Hid).
    destruct (decide (q' = q)) as [-> | Hne].
    + rewrite lookup_insert_eq in Hq'. injection Hq' as <-.
      exfalso. move: Hx. rewrite /tm_arr /= runs_flatten_nil elem_of_nil //.
    + rewrite lookup_insert_ne in Hq'; last done. by exists q', tm, x.
  - intros (q' & tm & x & Hq' & Hx & Hid).
    exists q', tm, x. split_and!; [| done | done].
    rewrite lookup_insert_ne; first done. move=> Heq. rewrite Heq in Hq. rewrite Hq in Hq'. done.
Qed.

Lemma pool_clocks_contiguous_insert_empty (p : pool) (q : loc) :
  p !! q = None -> pool_clocks_contiguous p -> pool_clocks_contiguous (<[q := MkTypeModel []]> p).
Proof.
  move=> Hq Hcontig d Hd j Hj.
  rewrite (pool_has_insert_empty p q d Hq) in Hd. rewrite (pool_has_insert_empty p q _ Hq).
  exact (Hcontig d Hd j Hj).
Qed.

Lemma pool_next_clock_insert_empty (p : pool) (q : loc) (c n : nat) :
  p !! q = None -> pool_next_clock p c n -> pool_next_clock (<[q := MkTypeModel []]> p) c n.
Proof.
  move=> Hq [Hb Hprev]. split.
  - move=> q' tm x Hq' Hx Hcx.
    destruct (decide (q' = q)) as [-> | Hne].
    + rewrite lookup_insert_eq in Hq'. injection Hq' as <-.
      exfalso. move: Hx. rewrite /tm_arr /= runs_flatten_nil elem_of_nil //.
    + rewrite lookup_insert_ne in Hq'; last done. exact (Hb q' tm x Hq' Hx Hcx).
  - destruct Hprev as [-> | Hprev]; [by left | right]. by rewrite (pool_has_insert_empty p q _ Hq).
Qed.

(** The chars of a pool after an integrate splice of [run] into the type at
    [parent]: the old ones and the run's. Contiguity survives the splice
    when the run starts at its client's next clock (its chars are
    consecutive from there and everything below was already in), and the
    next clock moves past the run for its client and stays put for every
    other. *)
Lemma pool_has_integrate (p : pool) (parent : loc) (tm : type_model)
    (idx : nat) (run : list (YjsItem A)) (runs' : list ItemRun) (arr' : list (YjsItem A))
    (d : YjsId) :
  p !! parent = Some tm ->
  runs_integrate_splice_at idx (tm_runs tm) (tm_arr tm) run runs' arr' ->
  pool_has (<[parent := MkTypeModel runs']> p) d <->
    pool_has p d ∨ ∃ x, x ∈ run ∧ item_id x = d.
Proof.
  move=> Hp Hsp.
  have Hflat : tm_arr (MkTypeModel runs') = arr'.
  { rewrite /tm_arr /=. exact (runs_integrate_splice_at_flatten idx _ _ _ _ Hsp). }
  have Harr' : ∀ x, x ∈ arr' <-> x ∈ tm_arr tm ∨ x ∈ run.
  { destruct Hsp as (_ & _ & _ & Heq). move=> x. rewrite Heq !elem_of_app.
    set (n := length (runs_flatten (take idx (tm_runs tm)))).
    split.
    - move=> [Hx | [Hx | Hx]]; [left | by right | left].
      + exact (elem_of_submseteq _ _ _ Hx (sublist_submseteq _ _ (sublist_take _ _))).
      + exact (elem_of_submseteq _ _ _ Hx (sublist_submseteq _ _ (sublist_drop _ _))).
    - move=> [Hx | Hx]; [| by right; left].
      rewrite -(take_drop n (tm_arr tm)) elem_of_app in Hx.
      destruct Hx as [Hx | Hx]; [by left | by right; right]. }
  split.
  - intros (q & tm' & x & Hq & Hx & Hid).
    destruct (decide (q = parent)) as [-> | Hne].
    + rewrite lookup_insert_eq in Hq. injection Hq as <-. rewrite Hflat in Hx.
      apply Harr' in Hx as [Hx | Hx].
      * left. by exists parent, tm, x.
      * right. by exists x.
    + rewrite lookup_insert_ne in Hq; last done. left. by exists q, tm', x.
  - intros [(q & tm' & x & Hq & Hx & Hid) | (x & Hx & Hid)].
    + destruct (decide (q = parent)) as [-> | Hne].
      * rewrite Hp in Hq. injection Hq as <-.
        exists parent, (MkTypeModel runs'), x. rewrite lookup_insert_eq Hflat.
        split_and!; [done | apply Harr'; by left | done].
      * exists q, tm', x. rewrite lookup_insert_ne; last done. done.
    + exists parent, (MkTypeModel runs'), x. rewrite lookup_insert_eq Hflat.
      split_and!; [done | apply Harr'; by right | done].
Qed.

Lemma pool_clocks_contiguous_integrate (p : pool) (parent : loc) (tm : type_model)
    (idx : nat) (run : list (YjsItem A)) (runs' : list ItemRun) (arr' : list (YjsItem A))
    (c n : nat) :
  p !! parent = Some tm ->
  runs_integrate_splice_at idx (tm_runs tm) (tm_arr tm) run runs' arr' ->
  run_wf run ->
  item_id (hd inhabitant run) = MkYjsId c n ->
  (n = 0%nat ∨ pool_has p (MkYjsId c (n - 1))) ->
  pool_clocks_contiguous p ->
  pool_clocks_contiguous (<[parent := MkTypeModel runs']> p).
Proof.
  move=> Hp Hsp Hwf Hhead Hprev Hcontig d Hd j Hj.
  apply (pool_has_integrate p parent tm idx run runs' arr' _ Hp Hsp).
  apply (pool_has_integrate p parent tm idx run runs' arr' _ Hp Hsp) in Hd.
  destruct Hd as [Hold | (x & Hx & Hid)].
  - left. exact (Hcontig d Hold j Hj).
  - apply list_elem_of_lookup_1 in Hx as [o Ho].
    have Hido := run_wf_char_id run o x Hwf Ho. rewrite Hhead /= in Hido.
    rewrite -Hid Hido /=. rewrite -Hid Hido /= in Hj.
    destruct (decide (n <= j)%nat) as [Hge | Hlt].
    + right.
      have Hlt' : (o < length run)%nat := lookup_lt_Some _ _ _ Ho.
      destruct (lookup_lt_is_Some_2 run (j - n)%nat ltac:(lia)) as [y Hy].
      exists y. split; [exact (list_elem_of_lookup_2 _ _ _ Hy) |].
      rewrite (run_wf_char_id run (j - n) y Hwf Hy) Hhead /=. f_equal. lia.
    + left.
      destruct Hprev as [Hn0 | Hpred]; first lia.
      destruct (decide (j = n - 1)%nat) as [-> | Hne]; first exact Hpred.
      have Hj' : (j < clock (MkYjsId c (n - 1)))%nat by simpl; lia.
      exact (Hcontig _ Hpred j Hj').
Qed.

Lemma pool_next_clock_integrate_same (p : pool) (parent : loc) (tm : type_model)
    (idx : nat) (run : list (YjsItem A)) (runs' : list ItemRun) (arr' : list (YjsItem A))
    (c n : nat) :
  p !! parent = Some tm ->
  runs_integrate_splice_at idx (tm_runs tm) (tm_arr tm) run runs' arr' ->
  run_wf run ->
  item_id (hd inhabitant run) = MkYjsId c n ->
  pool_next_clock p c n ->
  pool_next_clock (<[parent := MkTypeModel runs']> p) c (n + length run).
Proof.
  move=> Hp Hsp Hwf Hhead [Hb Hprev].
  have Hiff := pool_has_integrate p parent tm idx run runs' arr'.
  split.
  - move=> q tm' x Hq Hx Hcx.
    have Hhas : pool_has (<[parent := MkTypeModel runs']> p) (item_id x) by exists q, tm', x.
    apply (Hiff _ Hp Hsp) in Hhas.
    destruct Hhas as [(q0 & tm0 & y & Hq0 & Hy & Hid) | (y & Hy & Hid)].
    + have Hcy : clientId (item_id y) = c by rewrite Hid.
      have Hy' := Hb q0 tm0 y Hq0 Hy Hcy. rewrite Hid in Hy'. lia.
    + apply list_elem_of_lookup_1 in Hy as [o Ho].
      have Hido := run_wf_char_id run o y Hwf Ho. rewrite Hhead /= in Hido.
      have Hlt := lookup_lt_Some _ _ _ Ho.
      rewrite -Hid Hido /=. lia.
  - right. apply (Hiff _ Hp Hsp). right.
    have Hne : run ≠ [] := proj1 Hwf.
    have Hlen : (1 <= length run)%nat by destruct run; [done | simpl; lia].
    destruct (lookup_lt_is_Some_2 run (length run - 1)%nat ltac:(lia)) as [y Hy].
    exists y. split; [exact (list_elem_of_lookup_2 _ _ _ Hy) |].
    rewrite (run_wf_char_id run _ y Hwf Hy) Hhead /=. f_equal. lia.
Qed.

Lemma pool_next_clock_integrate_other (p : pool) (parent : loc) (tm : type_model)
    (idx : nat) (run : list (YjsItem A)) (runs' : list ItemRun) (arr' : list (YjsItem A))
    (c n : nat) :
  p !! parent = Some tm ->
  runs_integrate_splice_at idx (tm_runs tm) (tm_arr tm) run runs' arr' ->
  (∀ x, x ∈ run -> clientId (item_id x) ≠ c) ->
  pool_next_clock p c n ->
  pool_next_clock (<[parent := MkTypeModel runs']> p) c n.
Proof.
  move=> Hp Hsp Hother [Hb Hprev].
  have Hiff := pool_has_integrate p parent tm idx run runs' arr'.
  split.
  - move=> q tm' x Hq Hx Hcx.
    have Hhas : pool_has (<[parent := MkTypeModel runs']> p) (item_id x) by exists q, tm', x.
    apply (Hiff _ Hp Hsp) in Hhas.
    destruct Hhas as [(q0 & tm0 & y & Hq0 & Hy & Hid) | (y & Hy & Hid)].
    + have Hcy : clientId (item_id y) = c by rewrite Hid.
      have Hy' := Hb q0 tm0 y Hq0 Hy Hcy. rewrite Hid in Hy'. exact Hy'.
    + exfalso. apply (Hother y Hy). rewrite Hid. exact Hcx.
  - destruct Hprev as [-> | Hprev]; [by left | right]. apply (Hiff _ Hp Hsp). by left.
Qed.

(** Two pools whose types all keep their documents carry the same
    item-set map (each type's items as a set): the transport the public
    split and repair specs close the store's item-set authority with
    (issue #219; [pool_after_split] / [pool_after_repair] hand over both
    premises). *)
Lemma pool_item_sets_eq (before after : pool) :
  (∀ q tm', after !! q = Some tm' -> ∃ tm, before !! q = Some tm ∧ tm_arr tm' = tm_arr tm) ->
  (∀ q, is_Some (before !! q) -> is_Some (after !! q)) ->
  ((λ tm, (list_to_set (tm_arr tm) : gset (YjsItem A))) <$> after)
  = ((λ tm, (list_to_set (tm_arr tm) : gset (YjsItem A))) <$> before).
Proof.
  move=> Hpres Hdom. apply map_eq => q. rewrite !lookup_fmap.
  destruct (after !! q) as [tm'|] eqn:Ha.
  - destruct (Hpres q tm' Ha) as (tm & Hb & Harr).
    rewrite Ha Hb /=. f_equal. f_equal. exact Harr.
  - destruct (before !! q) as [tm|] eqn:Hb.
    + exfalso. destruct (Hdom q (ex_intro _ tm Hb)) as [tm' Ha']. congruence.
    + rewrite Ha Hb //.
Qed.

(** The tombstone-set clause travels along [live_refine] (a split, a
    flip, a registry insert), a permutation of the runs, a growth by a run
    none of whose ids the set holds (an integrate), and a set union or
    shrink. *)
Lemma delete_set_tombstoned_refine (delete_set : gset YjsId) (p p' : pool) :
  live_refine p p' ->
  delete_set_tombstoned delete_set (all_runs p) ->
  delete_set_tombstoned delete_set (all_runs p').
Proof.
  move=> Hlr Ht r' Hr' y Hy Hd.
  destruct (run_deleted r') eqn:Hdel; [done |].
  destruct (Hlr r' Hr' Hdel) as (r & Hr & Hrdel & Hsub).
  have := Ht r Hr y (Hsub y Hy) Hd. congruence.
Qed.

(** The tombstone-set clause survives one flip: the flipped run is
    tombstoned, so its clause is vacuous, and every other run is
    unchanged. *)
Lemma delete_set_tombstoned_flip (ds : gset YjsId) (p : pool)
    (parent : loc) (tm : type_model) (k : nat) (r : ItemRun) :
  p !! parent = Some tm ->
  tm_runs tm !! k = Some r ->
  delete_set_tombstoned ds (all_runs p) ->
  delete_set_tombstoned ds
    (all_runs (<[parent := MkTypeModel (<[k := flip_run r]> (tm_runs tm))]> p)).
Proof.
  move=> Hp Hrk Ht r' Hr'.
  apply elem_of_all_runs in Hr' as (q & tm0 & Hq & Hr').
  destruct (decide (q = parent)) as [-> | Hne]; last first.
  { rewrite lookup_insert_ne // in Hq.
    apply (Ht r'). apply elem_of_all_runs. by exists q, tm0. }
  rewrite lookup_insert_eq in Hq. injection Hq as <-. simpl in Hr'.
  apply list_elem_of_lookup in Hr' as [j Hj].
  destruct (decide (j = k)) as [-> | Hjk].
  - rewrite list_lookup_insert_eq in Hj;
      last exact (lookup_lt_Some _ _ _ Hrk).
    injection Hj as <-. move=> y Hy Hd. done.
  - rewrite list_lookup_insert_ne // in Hj.
    apply (Ht r'). apply elem_of_all_runs. exists parent, tm. split; [exact Hp |].
    exact (list_elem_of_lookup_2 _ _ _ Hj).
Qed.

Lemma delete_set_tombstoned_perm (delete_set : gset YjsId) (runs runs' : list ItemRun) :
  runs' ≡ₚ runs ->
  delete_set_tombstoned delete_set runs -> delete_set_tombstoned delete_set runs'.
Proof. move=> Hperm Ht r Hr. apply Ht. by rewrite -Hperm. Qed.

Lemma delete_set_tombstoned_snoc (delete_set : gset YjsId) (runs runs' : list ItemRun) (r : ItemRun) :
  runs' ≡ₚ runs ++ [r] ->
  (∀ y, y ∈ run_items r -> item_id y ∉ delete_set) ->
  delete_set_tombstoned delete_set runs -> delete_set_tombstoned delete_set runs'.
Proof.
  move=> Hperm Hfresh Ht r0 Hr0 y Hy Hd. rewrite Hperm in Hr0.
  apply elem_of_app in Hr0 as [Hr0 | Hr0]; [exact (Ht r0 Hr0 y Hy Hd) |].
  apply list_elem_of_singleton in Hr0 as ->. exfalso. exact (Hfresh y Hy Hd).
Qed.

Lemma delete_set_tombstoned_union (delete_set S : gset YjsId) (runs : list ItemRun) :
  delete_set_tombstoned delete_set runs -> delete_set_tombstoned S runs ->
  delete_set_tombstoned (delete_set ∪ S) runs.
Proof.
  move=> H1 H2 r Hr y Hy Hin. apply elem_of_union in Hin as [Hin | Hin];
    [exact (H1 r Hr y Hy Hin) | exact (H2 r Hr y Hy Hin)].
Qed.

(** A delete's own record of what it tombstoned IS the tombstone-set clause:
    if every id of [ids] sits in some tombstoned run, then no LIVE run holds
    one, because one id lives in one slot ([pool_covers_unique]). This is what
    lets [own_delete_set_grow] take a delete loop's [ids_tombstoned] report and
    put those ids in the store's delete set. *)
Lemma delete_set_tombstoned_of_ids_tombstoned (ids : gset YjsId) (p : pool) :
  pool_invs p ->
  ids_tombstoned ids (all_runs p) ->
  delete_set_tombstoned ids (all_runs p).
Proof.
  move=> Hinvs Htomb r Hr y Hy Hid.
  have Hwf : ∀ r0, r0 ∈ all_runs p -> run_wf (run_items r0).
  { move=> r0 Hr0. exact (proj1 (proj1 Hinvs r0 Hr0)). }
  destruct (Htomb (item_id y) Hid) as (r' & Hr' & Hdel' & Hin').
  have Hcov : run_covers r (item_id y).
  { apply (char_ids_run_covers r _ (Hwf r Hr)).
    rewrite /char_ids elem_of_list_to_set list_elem_of_fmap.
    exists y. split; [reflexivity | exact Hy]. }
  have Hcov' : run_covers r' (item_id y) := char_ids_run_covers r' _ (Hwf r' Hr') Hin'.
  destruct (proj1 (elem_of_all_runs p r) Hr) as (q & tm & Hq & Hrtm).
  destruct (proj1 (elem_of_all_runs p r') Hr') as (q' & tm' & Hq' & Hrtm').
  apply list_elem_of_lookup_1 in Hrtm as [k Hk].
  apply list_elem_of_lookup_1 in Hrtm' as [k' Hk'].
  have Hc : pool_covers p q k (item_id y) by exists tm, r.
  have Hc' : pool_covers p q' k' (item_id y) by exists tm', r'.
  destruct (pool_covers_unique p (item_id y) q q' k k' Hinvs Hc Hc') as [Hqq Hkk].
  subst q' k'.
  rewrite Hq in Hq'. injection Hq' as <-.
  rewrite Hk in Hk'. injection Hk' as <-.
  exact Hdel'.
Qed.

(* ----- the exact tombstone state (issue #198 Part II, #206 T1) ------------ *)

Lemma elem_of_runs_tombstoned (runs : list ItemRun) (i : YjsId) :
  i ∈ runs_tombstoned runs <->
    ∃ r, r ∈ runs ∧ run_deleted r = true ∧ i ∈ char_ids (run_items r).
Proof.
  rewrite /runs_tombstoned elem_of_union_list. split.
  - move=> [S [HS Hi]]. apply list_elem_of_fmap in HS as (r & -> & Hr).
    rewrite /run_tombstoned_ids in Hi. destruct (run_deleted r) eqn:Hd; last set_solver.
    by exists r.
  - move=> [r [Hr [Hd Hi]]]. exists (run_tombstoned_ids r). split.
    + apply list_elem_of_fmap. by exists r.
    + by rewrite /run_tombstoned_ids Hd.
Qed.

Lemma runs_tombstoned_cons (r : ItemRun) (runs : list ItemRun) :
  runs_tombstoned (r :: runs) = run_tombstoned_ids r ∪ runs_tombstoned runs.
Proof. done. Qed.

Lemma runs_tombstoned_app (runs1 runs2 : list ItemRun) :
  runs_tombstoned (runs1 ++ runs2) = runs_tombstoned runs1 ∪ runs_tombstoned runs2.
Proof. by rewrite /runs_tombstoned fmap_app union_list_app_L. Qed.

Lemma runs_tombstoned_perm (runs runs' : list ItemRun) :
  runs ≡ₚ runs' -> runs_tombstoned runs = runs_tombstoned runs'.
Proof.
  move=> Hperm. apply set_eq => i. rewrite !elem_of_runs_tombstoned.
  split; move=> [r [Hr Hrest]]; exists r; (split; [| exact Hrest]).
  - by rewrite -Hperm.
  - by rewrite Hperm.
Qed.

Lemma pool_tombstoned_lookup (p : pool) (parent : loc) (tm : type_model) :
  p !! parent = Some tm ->
  pool_tombstoned p = runs_tombstoned (tm_runs tm) ∪ pool_tombstoned (delete parent p).
Proof.
  move=> Hp.
  rewrite /pool_tombstoned (runs_tombstoned_perm _ _ (all_runs_lookup p parent tm Hp)).
  apply runs_tombstoned_app.
Qed.

Lemma pool_tombstoned_insert (p : pool) (parent : loc) (tm tm' : type_model) :
  p !! parent = Some tm ->
  pool_tombstoned (<[parent := tm']> p) =
    runs_tombstoned (tm_runs tm') ∪ pool_tombstoned (delete parent p).
Proof.
  move=> Hp.
  rewrite /pool_tombstoned (runs_tombstoned_perm _ _ (all_runs_insert p parent tm tm' Hp)).
  apply runs_tombstoned_app.
Qed.

Lemma run_tombstoned_ids_split (r : ItemRun) (o : nat) :
  run_tombstoned_ids (split_run_left r o) ∪ run_tombstoned_ids (split_run_right r o) =
    run_tombstoned_ids r.
Proof.
  rewrite /run_tombstoned_ids /split_run_left /split_run_right /=.
  destruct (run_deleted r); last set_solver.
  by rewrite /char_ids -{3}(take_drop o (run_items r)) fmap_app list_to_set_app_L.
Qed.

Lemma runs_tombstoned_split (runs : list ItemRun) (k o : nat) (r : ItemRun) :
  runs !! k = Some r ->
  runs_tombstoned (split_runs runs k o) = runs_tombstoned runs.
Proof.
  move=> Hk. rewrite /split_runs Hk -[X in _ = runs_tombstoned X](take_drop_middle runs k r Hk).
  rewrite !runs_tombstoned_app /= !runs_tombstoned_cons.
  rewrite -(run_tombstoned_ids_split r o).
  have -> : runs_tombstoned [] = (∅ : gset YjsId) by done.
  set_solver.
Qed.

Lemma runs_tombstoned_integrate (idx : nat) (runs : list ItemRun) (run : list (YjsItem A)) :
  runs_tombstoned (take idx runs ++ MkItemRun run false :: drop idx runs) = runs_tombstoned runs.
Proof.
  rewrite runs_tombstoned_app runs_tombstoned_cons {1}/run_tombstoned_ids /= (left_id_L ∅ (∪)).
  by rewrite -runs_tombstoned_app take_drop.
Qed.

Lemma runs_tombstoned_flip (runs : list ItemRun) (k : nat) (r : ItemRun) :
  runs !! k = Some r ->
  runs_tombstoned (<[k := flip_run r]> runs) = runs_tombstoned runs ∪ char_ids (run_items r).
Proof.
  move=> Hk.
  rewrite insert_take_drop; last by apply lookup_lt_Some in Hk.
  rewrite -[X in _ = runs_tombstoned X ∪ _](take_drop_middle runs k r Hk).
  rewrite !runs_tombstoned_app !runs_tombstoned_cons.
  rewrite {1}/run_tombstoned_ids /flip_run /= /run_tombstoned_ids.
  destruct (run_deleted r); set_solver.
Qed.

Lemma pool_tombstoned_insert_empty (p : pool) (parent : loc) :
  p !! parent = None ->
  pool_tombstoned (<[parent := MkTypeModel []]> p) = pool_tombstoned p.
Proof.
  move=> Hp. apply set_eq => i. rewrite !elem_of_runs_tombstoned.
  split; move=> [r [Hr Hrest]]; exists r; (split; [| exact Hrest]); move: Hr;
    rewrite !elem_of_all_runs.
  - move=> [q [tm [Hq Hr]]]. destruct (decide (q = parent)) as [-> | Hne].
    + rewrite lookup_insert_eq in Hq. injection Hq as <-. simpl in Hr. by apply elem_of_nil in Hr.
    + rewrite lookup_insert_ne // in Hq. by exists q, tm.
  - move=> [q [tm [Hq Hr]]]. exists q, tm. split; [| done].
    rewrite lookup_insert_ne //. move=> Heq. subst q. by rewrite Hp in Hq.
Qed.

Lemma pool_tombstoned_dead_kept (p p' : pool) :
  dead_kept p p' -> pool_tombstoned p ⊆ pool_tombstoned p'.
Proof.
  move=> Hdk i. rewrite !elem_of_runs_tombstoned. move=> [r [Hr [Hd Hi]]].
  rewrite /char_ids elem_of_list_to_set list_elem_of_fmap in Hi. destruct Hi as (y & -> & Hy).
  destruct (Hdk r Hr Hd y Hy) as (r' & Hr' & Hd' & Hy').
  exists r'. split_and!; [done | done |].
  rewrite /char_ids elem_of_list_to_set list_elem_of_fmap. by exists y.
Qed.


Lemma pool_tombstoned_flip (p : pool) (parent : loc) (tm : type_model) (k : nat) (r : ItemRun) :
  p !! parent = Some tm ->
  tm_runs tm !! k = Some r ->
  pool_tombstoned (<[parent := MkTypeModel (<[k := flip_run r]> (tm_runs tm))]> p) =
    pool_tombstoned p ∪ char_ids (run_items r).
Proof.
  move=> Hp Hk.
  rewrite (pool_tombstoned_insert p parent tm _ Hp) /= (runs_tombstoned_flip _ _ _ Hk).
  rewrite (pool_tombstoned_lookup p parent tm Hp). set_solver.
Qed.

Lemma pool_tombstoned_split (p : pool) (parent : loc) (tm : type_model) (k o : nat) (r : ItemRun) :
  p !! parent = Some tm ->
  tm_runs tm !! k = Some r ->
  pool_tombstoned (<[parent := MkTypeModel (split_runs (tm_runs tm) k o)]> p) = pool_tombstoned p.
Proof.
  move=> Hp Hk.
  rewrite (pool_tombstoned_insert p parent tm _ Hp) /= (runs_tombstoned_split _ _ o _ Hk).
  by rewrite (pool_tombstoned_lookup p parent tm Hp).
Qed.

(** [ids_in_types p S C]: every id of [S] is the id of a char of one of the
    types [C] in [p]. What the transaction record's coverage says: a
    recorded id sits in a recorded type, so a type the record does not name
    has none of the recorded ids. *)
Definition ids_in_types (p : pool) (S : gset YjsId) (C : gset loc) : Prop :=
  ∀ i, i ∈ S -> ∃ q tm x, q ∈ C ∧ p !! q = Some tm ∧ x ∈ tm_arr tm ∧ item_id x = i.

Lemma ids_in_types_empty (p : pool) (C : gset loc) : ids_in_types p ∅ C.
Proof. move=> i Hi. set_solver. Qed.

Lemma ids_in_types_union (p : pool) (S1 S2 : gset YjsId) (C : gset loc) :
  ids_in_types p S1 C -> ids_in_types p S2 C -> ids_in_types p (S1 ∪ S2) C.
Proof. move=> H1 H2 i /elem_of_union [Hi | Hi]; [exact (H1 i Hi) | exact (H2 i Hi)]. Qed.

Lemma ids_in_types_mono (p : pool) (S S' : gset YjsId) (C C' : gset loc) :
  S' ⊆ S -> C ⊆ C' -> ids_in_types p S C -> ids_in_types p S' C'.
Proof.
  move=> HS HC H i Hi. destruct (H i (HS i Hi)) as (q & tm & x & Hq & Hp & Hx & Hid).
  exists q, tm, x. split_and!; [exact (HC q Hq) | exact Hp | exact Hx | exact Hid].
Qed.

(** A step that keeps every type's document keeps the coverage. *)
Lemma ids_in_types_same_docs (p p' : pool) (S : gset YjsId) (C : gset loc) :
  (∀ q, is_Some (p !! q) -> is_Some (p' !! q)) ->
  (∀ q tm', p' !! q = Some tm' -> ∃ tm, p !! q = Some tm ∧ tm_arr tm' = tm_arr tm) ->
  ids_in_types p S C -> ids_in_types p' S C.
Proof.
  move=> Hdom Harr H i Hi. destruct (H i Hi) as (q & tm & x & Hq & Hp & Hx & Hid).
  destruct (Hdom q (ex_intro _ tm Hp)) as [tm' Hp'].
  destruct (Harr q tm' Hp') as (tm0 & Hp0 & Heq). rewrite Hp in Hp0. injection Hp0 as <-.
  exists q, tm', x. split_and!; [exact Hq | exact Hp' | by rewrite Heq | exact Hid].
Qed.

(** The chars of the [k]-th run of the type at [parent] are in [parent]. *)
Lemma ids_in_types_run (p : pool) (parent : loc) (tm : type_model) (k : nat) (r : ItemRun)
    (C : gset loc) :
  p !! parent = Some tm ->
  tm_runs tm !! k = Some r ->
  parent ∈ C ->
  ids_in_types p (char_ids (run_items r)) C.
Proof.
  move=> Hp Hk Hin i Hi.
  have Hi' : i ∈ char_ids (tm_arr tm) := char_ids_flatten (tm_runs tm) k r Hk i Hi.
  rewrite /char_ids elem_of_list_to_set list_elem_of_fmap in Hi'. destruct Hi' as (x & -> & Hx).
  exists parent, tm, x. split_and!; [exact Hin | exact Hp | exact Hx | done].
Qed.


(** The two record steps of a tombstoning loop, on the pool's tombstone set
    and on the record's coverage: a flip of a live run adds the run's chars
    and marks its type, a flip of a tombstoned run records nothing. *)
Lemma pool_tombstoned_flip_record (p : pool) (parent : loc) (tm : type_model) (k : nat) (r : ItemRun)
    (base T : gset YjsId) :
  p !! parent = Some tm -> tm_runs tm !! k = Some r ->
  pool_tombstoned p = base ∪ T ->
  pool_tombstoned (<[parent := MkTypeModel (<[k := flip_run r]> (tm_runs tm))]> p)
    = base ∪ (if run_deleted r then T else T ∪ char_ids (run_items r)).
Proof.
  move=> Hp Hk Heq. rewrite (pool_tombstoned_flip p parent tm k r Hp Hk) Heq.
  destruct (run_deleted r) eqn:Hd; last set_solver.
  have Hsub : char_ids (run_items r) ⊆ pool_tombstoned p.
  { move=> i Hi. apply elem_of_runs_tombstoned. exists r. split_and!; [| exact Hd | exact Hi].
    apply (elem_of_all_runs_lookup p parent tm r Hp). left. exact (list_elem_of_lookup_2 _ _ _ Hk). }
  rewrite Heq in Hsub. set_solver.
Qed.

Lemma ids_in_types_flip_record (p : pool) (parent : loc) (tm : type_model) (k : nat) (r : ItemRun)
    (T0 T : gset YjsId) (C : gset loc) :
  p !! parent = Some tm -> tm_runs tm !! k = Some r ->
  ids_in_types p (T ∖ T0) C ->
  ids_in_types (<[parent := MkTypeModel (<[k := flip_run r]> (tm_runs tm))]> p)
    ((if run_deleted r then T else T ∪ char_ids (run_items r)) ∖ T0)
    (if run_deleted r then C else C ∪ {[parent]}).
Proof.
  move=> Hp Hk Hcov.
  set (p' := <[parent := MkTypeModel (<[k := flip_run r]> (tm_runs tm))]> p).
  have Hstep : pool_after_delete p p' := pool_after_delete_flip p parent tm k r Hp Hk.
  have Hcov' : ids_in_types p' (T ∖ T0) C
    := ids_in_types_same_docs p p' _ _ (proj1 (proj2 Hstep)) (proj1 Hstep) Hcov.
  destruct (run_deleted r) eqn:Hd; first exact Hcov'.
  apply (ids_in_types_mono p' ((T ∖ T0) ∪ char_ids (run_items r)) _ (C ∪ {[parent]}));
    [set_solver | done |].
  apply ids_in_types_union.
  - apply (ids_in_types_mono p' (T ∖ T0) (T ∖ T0) C (C ∪ {[parent]})); [done | set_solver | exact Hcov'].
  - rewrite -(flip_run_items r).
    apply (ids_in_types_run p' parent (MkTypeModel (<[k := flip_run r]> (tm_runs tm))) k (flip_run r));
      [apply lookup_insert_eq | simpl; apply list_lookup_insert_eq; exact (lookup_lt_Some _ _ _ Hk) | set_solver].
Qed.


Lemma pool_tombstoned_integrate_splice (p : pool) (parent : loc) (tm : type_model) (idx : nat)
    (runs' : list ItemRun) (run : list (YjsItem A)) :
  p !! parent = Some tm ->
  runs' = take idx (tm_runs tm) ++ MkItemRun run false :: drop idx (tm_runs tm) ->
  pool_tombstoned (<[parent := MkTypeModel runs']> p) = pool_tombstoned p.
Proof.
  move=> Hp ->.
  rewrite (pool_tombstoned_insert p parent tm _ Hp) /= runs_tombstoned_integrate.
  by rewrite (pool_tombstoned_lookup p parent tm Hp).
Qed.

(** [input_char_ids input]: the ids of a wire item's chars, its head id and
    the following clocks; what a transaction records for an integrated
    item ([run_denotes_char_ids] in [store/value_cells]). *)
Definition input_char_ids (input : IntegrateInput (A := A)) : gset YjsId :=
  list_to_set ((λ o, MkYjsId (clientId (in_id input)) (clock (in_id input) + o)%nat)
                 <$> seq 0 (length (in_content input))).

Lemma elem_of_input_char_ids (input : IntegrateInput (A := A)) (i : YjsId) :
  i ∈ input_char_ids input <->
    clientId i = clientId (in_id input) ∧
    (clock (in_id input) <= clock i)%nat ∧ (clock i < clock (in_id input) + length (in_content input))%nat.
Proof.
  rewrite /input_char_ids elem_of_list_to_set list_elem_of_fmap. split.
  - move=> [o [-> Ho]]. apply elem_of_seq in Ho. simpl. split_and!; [done | lia | lia].
  - move=> [Hcid [Hle Hlt]]. exists (clock i - clock (in_id input))%nat. split.
    + destruct i as [ci ki]. simpl in *. f_equal; [done | lia].
    + apply elem_of_seq. lia.
Qed.


(** [inputs_char_ids l]: the char ids of a batch of wire items, what a
    transaction records for the items an apply integrated. *)
Definition inputs_char_ids (l : list (TId * IntegrateInput (A := A))) : gset YjsId :=
  ⋃ ((λ x, input_char_ids x.2) <$> l).

Lemma inputs_char_ids_nil : inputs_char_ids [] = ∅.
Proof. done. Qed.

Lemma inputs_char_ids_app (l1 l2 : list (TId * IntegrateInput (A := A))) :
  inputs_char_ids (l1 ++ l2) = inputs_char_ids l1 ∪ inputs_char_ids l2.
Proof. by rewrite /inputs_char_ids fmap_app union_list_app_L. Qed.

Lemma inputs_char_ids_singleton (x : TId * IntegrateInput (A := A)) :
  inputs_char_ids [x] = input_char_ids x.2.
Proof. rewrite /inputs_char_ids /= (right_id_L ∅ (∪)) //. Qed.

Lemma elem_of_inputs_char_ids (l : list (TId * IntegrateInput (A := A))) (i : YjsId) :
  i ∈ inputs_char_ids l <-> ∃ x, x ∈ l ∧ i ∈ input_char_ids x.2.
Proof.
  rewrite /inputs_char_ids elem_of_union_list. split.
  - move=> [S [HS Hi]]. apply list_elem_of_fmap in HS as (x & -> & Hx). by exists x.
  - move=> [x [Hx Hi]]. exists (input_char_ids x.2). split; [| exact Hi].
    apply list_elem_of_fmap. by exists x.
Qed.

(** A wire item's char ids are the ids of its per-char ops. *)
Lemma input_char_ids_expand (x : TId * IntegrateInput (A := A)) (i : YjsId) :
  i ∈ input_char_ids x.2 -> ∃ op, op ∈ expand_input x ∧ in_id op.2 = i.
Proof.
  rewrite elem_of_input_char_ids. move=> [Hcid [Hle Hlt]].
  set (k := (clock i - clock (in_id x.2))%nat).
  have Hklt : (k < length (explode (in_content x.2)))%nat by (rewrite explode_length /k; lia).
  have Hlen : length (ops_of_input x.2 (explode (in_content x.2))) = length (explode (in_content x.2))
    := ops_from_length _ _ _ _ _.
  destruct (lookup_lt_is_Some_2 (ops_of_input x.2 (explode (in_content x.2))) k ltac:(lia)) as [op Hop].
  exists (x.1, op). split.
  - rewrite /expand_input. apply list_elem_of_fmap. exists op. split; [done | exact (list_elem_of_lookup_2 _ _ _ Hop)].
  - simpl. rewrite (proj1 (ops_from_lookup _ _ _ _ _ _ _ Hop)).
    destruct i as [ci ki]. simpl in *. f_equal; [done | rewrite /k; lia].
Qed.


(** Every struct of a per-char expansion carries one code unit. *)
Lemma expand_inputs_unit_content (inputs : list (TId * IntegrateInput (A := A)))
    (op : TId * IntegrateInput (A := A)) :
  op ∈ expand_inputs inputs -> length (in_content op.2) = 1%nat.
Proof.
  rewrite /expand_inputs list_elem_of_join. move=> [l [Hop Hl]].
  apply list_elem_of_fmap in Hl as [x [-> Hx]].
  move: Hop. rewrite /expand_input list_elem_of_fmap. move=> [o [-> Ho]]. simpl.
  apply list_elem_of_lookup in Ho as [k Hk].
  destruct (ops_from_lookup _ _ _ _ _ _ _ Hk) as (_ & _ & Hchar & _).
  move: Hchar. rewrite /explode list_lookup_fmap.
  destruct (in_content x.2 !! k) as [b |]; last done.
  simpl. by move=> [= <-].
Qed.

(** An item of the pool has a clock whose successor fits a machine word:
    its run does ([run_fits]). What lets the item go on the wire as a
    one-unit struct ([input_fits]). *)
Lemma pool_item_clock_fits (p : pool) (parent : loc) (tm : type_model) (item : YjsItem A) :
  pool_invs p -> p !! parent = Some tm -> item ∈ tm_arr tm ->
  (Z.of_nat (clock (item_id item)) + 1 < 2^64)%Z.
Proof.
  move=> Hinvs Hp Hitem. apply list_elem_of_lookup_1 in Hitem as [n Hn].
  destruct (runs_flatten_lookup_run (tm_runs tm) n item Hn) as (slot & offset & r & Hslot & Hoffset & _).
  have Hr_all : r ∈ all_runs p.
  { apply elem_of_all_runs. exists parent, tm. split; [exact Hp | exact (list_elem_of_lookup_2 _ _ _ Hslot)]. }
  destruct (proj1 Hinvs r Hr_all) as (Hwf & Hfits & _).
  rewrite (run_wf_char_id _ _ _ Hwf Hoffset).
  move: Hfits. rewrite /run_fits /run_clock /run_head_item /=.
  have := lookup_lt_Some _ _ _ Hoffset. lia.
Qed.

(** Every code unit of a batch is the content of one struct of its per-char
    expansion. *)
Lemma expand_inputs_content_unit (inputs : list (TId * IntegrateInput (A := A)))
    (input : TId * IntegrateInput (A := A)) (unit : w16) :
  input ∈ inputs -> unit ∈ in_content input.2 ->
  ∃ op, op ∈ expand_inputs inputs ∧ in_content op.2 = [unit].
Proof.
  move=> Hinput Hunit. apply list_elem_of_lookup in Hunit as [k Hk].
  have Hlen : length (ops_of_input input.2 (explode (in_content input.2))) = length (explode (in_content input.2))
    := ops_from_length _ _ _ _ _.
  have Hk_lt : (k < length (ops_of_input input.2 (explode (in_content input.2))))%nat.
  { rewrite Hlen /explode length_fmap. exact (lookup_lt_Some _ _ _ Hk). }
  destruct (lookup_lt_is_Some_2 _ k Hk_lt) as [op Hop].
  exists (input.1, op). split.
  - rewrite /expand_inputs list_elem_of_join. exists (expand_input input). split.
    + rewrite /expand_input. apply list_elem_of_fmap. exists op.
      split; [done | exact (list_elem_of_lookup_2 _ _ _ Hop)].
    + apply list_elem_of_fmap. by exists input.
  - simpl. destruct (ops_from_lookup _ _ _ _ _ _ _ Hop) as (_ & _ & Hchar & _).
    move: Hchar. rewrite /explode list_lookup_fmap Hk /=. by move=> [= <-].
Qed.

(** [same_encoded_struct] is reflexive. *)
Lemma same_encoded_struct_refl (inputs : list (TId * IntegrateInput (A := A))) :
  Forall2 same_encoded_struct inputs inputs.
Proof. apply Forall2_same_length_lookup. split; first done. move=> i x y Hx Hy. rewrite Hx in Hy. injection Hy as <-. split; [done | by right]. Qed.

(** A struct with no origin is the same encoded struct only as itself. *)
Lemma same_encoded_struct_no_origin_singleton (x : TId * IntegrateInput (A := A))
    (inputs : list (TId * IntegrateInput (A := A))) :
  in_originId x.2 = None -> in_rightOriginId x.2 = None ->
  Forall2 same_encoded_struct [x] inputs -> inputs = [x].
Proof.
  move=> Hleft Hright Hsame.
  apply Forall2_cons_inv_l in Hsame as (y & rest & [Hinput Htype] & Hrest & ->).
  apply Forall2_nil_inv_l in Hrest as ->.
  destruct Htype as [[Horigin | Horigin] | Htype]; [done | done |].
  destruct x, y. simpl in *. by subst.
Qed.

(** What a batch must satisfy to be applied ([update_wf]) does not depend
    on the types of the structs that have an origin, so it holds of a
    decoded batch when it holds of the batch the sender certified. *)
Lemma update_wf_same_encoded_struct (decoded certified : list (TId * IntegrateInput (A := A))) :
  Forall2 same_encoded_struct decoded certified -> update_wf certified -> update_wf decoded.
Proof.
  move=> Hsame [Hfits Hrooted]. split.
  - move=> x Hx. apply list_elem_of_lookup in Hx as [i Hi].
    destruct (Forall2_lookup_l _ _ _ _ _ Hsame Hi) as (y & Hy & Heq & _).
    rewrite Heq. exact (Hfits y (list_elem_of_lookup_2 _ _ _ Hy)).
  - move=> x Hx. apply list_elem_of_lookup in Hx as [i Hi].
    destruct (Forall2_lookup_l _ _ _ _ _ Hsame Hi) as (y & Hy & Heq & Htype).
    have Hy_rooted := Hrooted y (list_elem_of_lookup_2 _ _ _ Hy).
    move: Hy_rooted. rewrite /pending_item_rooted -Heq.
    case_decide as Hno_origin; last done.
    destruct Htype as [[Hleft | Hright] | Htype].
    + by destruct Hno_origin.
    + by destruct Hno_origin.
    + by rewrite Htype.
Qed.

(** A wire item's per-char ops carry its char ids, so a batch's char ids are
    the ids its per-char replay inserts ([replay_ids]). *)
Lemma expand_input_char_ids (x op : TId * IntegrateInput (A := A)) :
  op ∈ expand_input x -> in_id op.2 ∈ input_char_ids x.2.
Proof.
  rewrite /expand_input list_elem_of_fmap. move=> [o [-> Ho]]. simpl.
  apply list_elem_of_lookup in Ho as [k Hk].
  have Hlen : length (ops_of_input x.2 (explode (in_content x.2))) = length (explode (in_content x.2))
    := ops_from_length _ _ _ _ _.
  have Hklt : (k < length (in_content x.2))%nat.
  { have := lookup_lt_Some _ _ _ Hk. rewrite Hlen explode_length. lia. }
  rewrite (proj1 (ops_from_lookup _ _ _ _ _ _ _ Hk)).
  apply elem_of_input_char_ids. simpl. split_and!; [done | lia | lia].
Qed.

Lemma inputs_char_ids_replay (l : list (TId * IntegrateInput (A := A))) :
  inputs_char_ids l = replay_ids (expand_inputs l).
Proof.
  apply set_eq => i. rewrite elem_of_inputs_char_ids /replay_ids elem_of_list_to_set list_elem_of_fmap. split.
  - move=> [x [Hx Hi]]. destruct (input_char_ids_expand x i Hi) as (op & Hop & Hid).
    exists op. split; [by rewrite Hid |].
    rewrite /expand_inputs list_elem_of_join. exists (expand_input x). split; [exact Hop |].
    apply list_elem_of_fmap. by exists x.
  - move=> [op [-> Hop]]. rewrite /expand_inputs list_elem_of_join in Hop.
    destruct Hop as [l0 [Hop Hl0]]. apply list_elem_of_fmap in Hl0 as [x [-> Hx]].
    exists x. split; [exact Hx | exact (expand_input_char_ids x op Hop)].
Qed.

(** The laws of [delete_set_matches], one per move of the store: a bit is read
    as membership ([delete_set_matches_bit]); a split or a repair keeps the
    match ([_refine]), as does a permutation of the runs ([_perm]) and a new
    live run whose ids are not in the delete set ([_snoc]); a flip keeps it
    when the flipped run's ids join the delete set ([_flip]). *)
Lemma delete_set_matches_tombstoned (delete_set : gset YjsId) (runs : list ItemRun) :
  delete_set_matches delete_set ∅ runs -> delete_set_tombstoned delete_set runs.
Proof. rewrite /delete_set_matches difference_empty_L. by move=> [H _]. Qed.

Lemma delete_set_matches_bit (delete_set : gset YjsId) (runs : list ItemRun) (r : ItemRun) (x : YjsItem A) :
  delete_set_matches delete_set ∅ runs -> r ∈ runs -> x ∈ run_items r ->
  run_deleted r = bool_decide (item_id x ∈ delete_set).
Proof.
  move=> Hmatches Hr Hx. symmetry. case_bool_decide as Hin.
  - symmetry. exact (delete_set_matches_tombstoned _ _ Hmatches r Hr x Hx Hin).
  - destruct (run_deleted r) eqn:Hdeleted; last done. exfalso. apply Hin.
    apply (proj2 Hmatches). apply elem_of_runs_tombstoned. exists r.
    split_and!; [exact Hr | exact Hdeleted | apply elem_of_char_ids; by exists x].
Qed.

Lemma delete_set_matches_refine (delete_set : gset YjsId) (p p' : pool) :
  live_refine p p' -> pool_tombstoned p' = pool_tombstoned p ->
  delete_set_matches delete_set ∅ (all_runs p) -> delete_set_matches delete_set ∅ (all_runs p').
Proof.
  move=> Hrefine Htombstoned [Hlive Hdead]. split.
  - exact (delete_set_tombstoned_refine _ p p' Hrefine Hlive).
  - rewrite -/(pool_tombstoned p') Htombstoned. exact Hdead.
Qed.

Lemma delete_set_matches_perm (delete_set : gset YjsId) (runs runs' : list ItemRun) :
  runs' ≡ₚ runs ->
  delete_set_matches delete_set ∅ runs -> delete_set_matches delete_set ∅ runs'.
Proof.
  move=> Hperm [Hlive Hdead]. split; [exact (delete_set_tombstoned_perm _ _ _ Hperm Hlive) |].
  by rewrite (runs_tombstoned_perm _ _ Hperm).
Qed.

Lemma delete_set_matches_snoc (delete_set : gset YjsId) (runs runs' : list ItemRun) (r : ItemRun) :
  runs' ≡ₚ runs ++ [r] -> run_deleted r = false ->
  (∀ y, y ∈ run_items r -> item_id y ∉ delete_set) ->
  delete_set_matches delete_set ∅ runs -> delete_set_matches delete_set ∅ runs'.
Proof.
  move=> Hperm Hr Hfresh [Hlive Hdead]. split.
  - apply (delete_set_tombstoned_snoc _ runs runs' r Hperm); [| exact Hlive].
    move=> y Hy. rewrite difference_empty_L. exact (Hfresh y Hy).
  - rewrite (runs_tombstoned_perm _ _ Hperm) runs_tombstoned_app runs_tombstoned_cons /run_tombstoned_ids Hr.
    rewrite /runs_tombstoned /= !right_id_L. exact Hdead.
Qed.

Lemma delete_set_matches_flip (delete_set : gset YjsId) (p : pool)
    (parent : loc) (tm : type_model) (k : nat) (r : ItemRun) :
  pool_invs p -> p !! parent = Some tm -> tm_runs tm !! k = Some r ->
  delete_set_matches delete_set ∅ (all_runs p) ->
  delete_set_matches (delete_set ∪ char_ids (run_items r)) ∅
    (all_runs (<[parent := MkTypeModel (<[k := flip_run r]> (tm_runs tm))]> p)).
Proof.
  move=> Hinvs Hp Hk Hmatches.
  have Hlive := delete_set_matches_tombstoned _ _ Hmatches. split.
  - rewrite difference_empty_L. apply delete_set_tombstoned_union.
    + exact (delete_set_tombstoned_flip delete_set p parent tm k r Hp Hk Hlive).
    + apply delete_set_tombstoned_of_ids_tombstoned; first exact (pool_invs_flip p parent tm k r Hp Hk Hinvs).
      move=> i Hi. exists (flip_run r). split_and!; [| done | by rewrite flip_run_items].
      apply (elem_of_all_runs_insert p parent tm _ _ Hp). left. simpl.
      apply list_elem_of_insert. exact (lookup_lt_Some _ _ _ Hk).
  - rewrite -/(pool_tombstoned (<[parent := _]> p)) (pool_tombstoned_flip p parent tm k r Hp Hk).
    apply union_mono; [exact (proj2 Hmatches) | done].
Qed.

(** The exact snapshot of a type, read off the public model: its items tagged
    by membership in the tombstone set. [runs_model_tombstoned] is the bridge
    to the run view a walk sees: a run's bit is the membership of any of its
    chars, by covering-slot uniqueness ([run_deleted_tombstoned]). *)
Definition type_snapshot (m : DocModel) (deleted : gset YjsId) (name : P) : list (YjsItem A * bool) :=
  (λ x, (x, bool_decide (item_id x ∈ deleted))) <$> doc_model_get m (RootId name).

Lemma type_snapshot_fst (m : DocModel) (deleted : gset YjsId) (name : P) :
  (type_snapshot m deleted name).*1 = doc_model_get m (RootId name).
Proof.
  rewrite /type_snapshot -list_fmap_compose -{2}(list_fmap_id (doc_model_get m (RootId name))).
  apply list_fmap_ext. move=> i x _. reflexivity.
Qed.

Lemma type_snapshot_tombstoned_bit (m : DocModel) (deleted : gset YjsId) (name : P) (x : YjsItem A * bool) :
  x ∈ type_snapshot m deleted name -> item_id x.1 ∈ deleted -> x.2 = true.
Proof.
  rewrite /type_snapshot list_elem_of_fmap. move=> [y [-> Hy]] Hd. simpl in *.
  apply bool_decide_eq_true_2. exact Hd.
Qed.

Lemma elem_of_type_snapshot (m : DocModel) (deleted : gset YjsId) (name : P) (x : YjsItem A) (b : bool) :
  (x, b) ∈ type_snapshot m deleted name <->
  x ∈ doc_model_get m (RootId name) ∧ b = bool_decide (item_id x ∈ deleted).
Proof.
  rewrite /type_snapshot list_elem_of_fmap. split.
  - move=> [y [Heq Hy]]. injection Heq as <- <-. done.
  - move=> [Hx ->]. by exists x.
Qed.

Lemma run_deleted_tombstoned (p : pool) (parent : loc) (tm : type_model) (k : nat) (r : ItemRun)
    (x : YjsItem A) :
  pool_invs p -> p !! parent = Some tm -> tm_runs tm !! k = Some r -> x ∈ run_items r ->
  run_deleted r = bool_decide (item_id x ∈ pool_tombstoned p).
Proof.
  move=> Hinvs Hp Hk Hx.
  have Hrmem : r ∈ all_runs p.
  { apply (elem_of_all_runs_lookup p parent tm r Hp). left. exact (list_elem_of_lookup_2 _ _ _ Hk). }
  have Hwf : run_wf (run_items r) := proj1 (proj1 Hinvs r Hrmem).
  have Hxc : item_id x ∈ char_ids (run_items r).
  { rewrite /char_ids elem_of_list_to_set list_elem_of_fmap. by exists x. }
  case_bool_decide as Hd.
  - apply elem_of_runs_tombstoned in Hd as (r' & Hr' & Hd' & Hi').
    apply elem_of_all_runs in Hr' as (q & tm' & Hq & Hr').
    apply list_elem_of_lookup in Hr' as [k' Hk'].
    have Hr'mem : r' ∈ all_runs p.
    { apply (elem_of_all_runs_lookup p q tm' r' Hq). left. exact (list_elem_of_lookup_2 _ _ _ Hk'). }
    have Hwf' : run_wf (run_items r') := proj1 (proj1 Hinvs r' Hr'mem).
    have Hc1 : pool_covers p parent k (item_id x).
    { exists tm, r. split_and!; [exact Hp | exact Hk | exact (char_ids_run_covers r _ Hwf Hxc)]. }
    have Hc2 : pool_covers p q k' (item_id x).
    { exists tm', r'. split_and!; [exact Hq | exact Hk' | exact (char_ids_run_covers r' _ Hwf' Hi')]. }
    destruct (pool_covers_unique p (item_id x) parent q k k' Hinvs Hc1 Hc2) as [Hqq Hkk].
    subst q k'. rewrite Hp in Hq. injection Hq as <-. rewrite Hk in Hk'. injection Hk' as <-. exact Hd'.
  - destruct (run_deleted r) eqn:Hdr; last done. exfalso. apply Hd.
    apply elem_of_runs_tombstoned. exists r. split_and!; [exact Hrmem | exact Hdr | exact Hxc].
Qed.

Lemma runs_model_tombstoned (p : pool) (parent : loc) (tm : type_model) :
  pool_invs p -> p !! parent = Some tm ->
  runs_model (tm_runs tm) = (λ x, (x, bool_decide (item_id x ∈ pool_tombstoned p))) <$> tm_arr tm.
Proof.
  move=> Hinvs Hp. rewrite /tm_arr.
  have Hgen : ∀ (k : nat) (runs : list ItemRun),
      (∀ j r, runs !! j = Some r -> tm_runs tm !! (k + j)%nat = Some r) ->
      runs_model runs = (λ x, (x, bool_decide (item_id x ∈ pool_tombstoned p))) <$> runs_flatten runs.
  { move=> k runs. elim: runs k => [| r runs IH] k Hlk; first done.
    rewrite /runs_model /= -/(runs_model runs) runs_flatten_cons fmap_app. f_equal.
    - have Hk := Hlk 0%nat r eq_refl. rewrite Nat.add_0_r in Hk.
      rewrite /run_models. apply list_fmap_ext. move=> i x Hx. f_equal.
      exact (run_deleted_tombstoned p parent tm k r x Hinvs Hp Hk (list_elem_of_lookup_2 _ _ _ Hx)).
    - apply (IH (S k)). move=> j r' Hj.
      replace (S k + j)%nat with (k + S j)%nat by lia. exact (Hlk (S j) r' Hj). }
  apply (Hgen 0%nat). move=> j r Hj. rewrite Nat.add_0_l. exact Hj.
Qed.


(** The chars of a live run are not tombstoned: what a flip adds to the
    record is fresh. *)
Lemma live_run_chars_not_tombstoned (p : pool) (parent : loc) (tm : type_model) (k : nat) (r : ItemRun) :
  pool_invs p -> p !! parent = Some tm -> tm_runs tm !! k = Some r -> run_deleted r = false ->
  char_ids (run_items r) ## pool_tombstoned p.
Proof.
  move=> Hinv Hp Hk Hd. rewrite elem_of_disjoint => i Hi Hip.
  apply elem_of_char_ids in Hi as (x & Hx & <-).
  have := run_deleted_tombstoned p parent tm k r x Hinv Hp Hk Hx.
  rewrite Hd bool_decide_eq_true_2 //.
Qed.

(** A sweep's record stays fresh over a flip: the flipped run was live. *)
Lemma fresh_tombstones_flip (p p2 : pool) (parent : loc) (tm : type_model) (k : nat) (r : ItemRun)
    (tombstoned tombstoned_i : gset YjsId) :
  pool_invs p2 -> p2 !! parent = Some tm -> tm_runs tm !! k = Some r -> run_deleted r = false ->
  pool_tombstoned p ⊆ pool_tombstoned p2 ->
  (tombstoned_i ∖ tombstoned) ## pool_tombstoned p ->
  ((tombstoned_i ∪ char_ids (run_items r)) ∖ tombstoned) ## pool_tombstoned p.
Proof.
  move=> Hinv Hp Hk Hd Hsub Hfresh. rewrite elem_of_disjoint => i Hi Hip.
  apply elem_of_difference in Hi as [Hi Hni].
  apply elem_of_union in Hi as [Hi | Hi].
  - exact (proj1 (elem_of_disjoint _ _) Hfresh i (proj2 (elem_of_difference _ _ _) (conj Hi Hni)) Hip).
  - exact (proj1 (elem_of_disjoint _ _) (live_run_chars_not_tombstoned p2 parent tm k r Hinv Hp Hk Hd) i Hi (Hsub i Hip)).
Qed.

End store_model.
