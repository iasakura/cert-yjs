(** The [store], Iris layer: ghost state, the lock body, and the public store
    predicate.

    Definitions
    - [store_names]: the per-store ghost names (item-set authority, root-type
      registry, write-lock witness, the RWMutex reader accounting, the accepted
      set).
    - [own_item_map_key_pairs]: the heap [map[Client][]*item] over a
      (client, clock, address) key list, which [own_item_map] is over a
      state's entries.
    - the type pool and the store-data predicate:
      [own_type_pool dq locs p] (over [store/value_cells]'s [locs_wf]);
      [own_store_state s q state], the store's data fields at a
      [store_state], at fraction [q] (every field but [mu] and
      [observers], [own_store_fields] / [own_items_field] /
      [own_store_items], with [store_invs]; non-public, what the
      state-level second specs of the store methods are stated over for
      the private update paths, and what a concurrent reader walks the
      pool through at [rfrac]), and what it
      reads back ([own_store_state_run_pool_invs] /
      [own_store_state_run_wf] / [own_store_state_arr_inv] /
      [own_store_state_registry_coh], the document reader also on the pool,
      [own_type_pool_arr_inv]), the node borrows
      ([own_type_pool_node_acc] / [own_store_state_node_acc], with the
      neighbour addresses and the flag byte in the [_links] forms, and the
      node whole at any fraction in the [_item_node_acc] forms; a whole
      type as its run view for a read, [own_store_state_ytype_acc]; the
      clock and client fields, [own_store_state_clock_acc] /
      [own_store_state_client_acc]) and
      covering-slot uniqueness ([own_store_state_covers_unique]).
      [own_store_data] is the lock layer's closure of [own_store_state] over the
      public model; [own_store_core] (what every store method preserves:
      the state with the client pin, the item-set, registry and delete-set
      authorities, the deleted bits being the delete set) and [own_replica_history] (what
      only the lock's holder re-establishes: the history with its
      coherences, the counter tie, the accepted set, the pending
      certificates, the delete set's coherence) are its issue #219
      split, [own_store_data_core_replica_history], with the single-wand
      corollaries [own_store_data_build] / [own_store_data_split] that
      the lock wrappers' callers convert with;
      [own_store_core_registry_coh] reads the registry coherence off the
      core, [own_store_text_deletions] reads what the delete set says of
      one type's characters ([is_text_deletions], the deletion half of a
      read's postcondition), and [own_store_bound_root_lb] mints a bound
      root's empty item-set lower bound off the public store.
    - the ghost delete set: [is_delete_set_lb] (the persistent lower bound that
      a delete and a received update hand out) and [own_delete_set] (its
      authority, coherent with the document and the buffered deletions, the
      deleted bits of the runs being the set), with its transports
      ([own_delete_set_refine] / [_snoc] / [_apply] / [_insert]) and the two
      laws that grow it, [own_delete_set_grow] and [own_delete_set_sweep].
    - the lock body (issue #219 M4): [tie_store] (the core at the readers'
      complement fraction [frac_of n] beside the replica history) and
      [tie_body], with [frac_of] the RWMutex reader-count accounting
      (issue #22);
      [state_frag], the whole-cell-state agreement a reader's share and
      the invariant recombine through.
    - [own_store_data s c h m pend deleted]: the data half of the store, one
      exclusive predicate over its public model, the tombstone state
      [deleted] exact ([pool_tombstoned]); [own_observers s q m0 deleted0]
      the observers half (the [observers] field and its registry, at
      fraction [q]); [own_store s q state ds m0 deleted0] THE public
      predicate of the store (issue #219): [own_store_core] beside the
      observers told up to [(m0, deleted0)], a free parameter, all at
      fraction [q] (a reader holds [rfrac] of it, a writer the whole).
    - the observers (issue #198 Part II): [own_observed γo s] (one half of an
      observer's token), [is_text_snapshot γs γh name s] (what a read
      certifies about a snapshot, over store witnesses), [is_text_callback
      γs γh name cb γo] (a callback's contract), [is_text_observed γs name γo]
      (the registration witness), [own_type_observers γs γh name told cbs_sl
      γos] (one root's observers, every one told [told]),
      [own_observer_registry observers_mref γs γh m deleted] (the observers
      map's contents: every observer told everything up to its type's
      snapshot at [(m, deleted)]); [tie_store] is the lock body's data part.
    - the update observers (issue #131): [sn_may_insert], the document's
      insert rule, a field of [store_names] that is not a ghost name;
      [own_id_spans sl dq ids] (a slice of id spans as the
      set of ids it denotes, the form of a transaction's insert set and
      delete set); [encoder_spec encode encoder] (the Go encoder value
      meets the abstract [encode], over a batch of structs and a delete
      set); [own_emitted_update may_insert γh encode update_slice structs
      deleted origin] (what an update observer is called with);
      [is_update_callback may_insert γh encode callback] (the
      contract of a callback registered with [Doc.ObserveUpdate]);
      [is_update_observer] (one registration) and
      [own_store_update_observers s γs γh q] (the store's [updateObservers]
      field and its slice, part of [own_observers]).
    - [store_of_ref], the embedded store's address under a [storeRef]
      (issue #219: the lock left the store struct);
    - the persistent witnesses [is_store_ref] (over the [storeRef]'s address),
      [is_type_binding], [is_root],
      [is_type_lb], [is_root_lb], [is_applied_root_lb] / [is_applied_certs],
      [is_accepted],
      [is_update_item], and the read capability [own_read_cap].
    - the Integrate-side predicates [own_linked_item]
      ([own_linked_item_as_node]: it is [item/heap]'s [own_item_node] at
      [DfracOwn 1], live, with a nonempty content; its internal raw half
      [own_fresh_item_raw] appears in no spec, only opened or built inside
      proofs) and the loop invariant [integrate_loop_inv].

    Laws
    - [store_tie_init]: how to build the lock body from the raw points-tos;
      [own_store_data_hist_coh] / [own_store_accepted_sound] /
      [own_replica_history_registry_models] /
      [own_store_core_replica_history_certified]: what you may read back
      out of it.
    - the fractions (issue #219 M4): everything under [own_store] splits at
      equal indices ([own_store_state_split] / [own_store_core_split] /
      [own_observers_split] / [own_store_update_observers_split], with
      [own_map_dfrac_split] / [_agree] and the
      slice-bundle splits underneath); [own_store_core_agree] pins a
      reader's state and delete set to the invariant's, and
      [own_observers_combine] realigns the observers across told states
      ([observers_agree_update] moves the registry agreement with a
      registration).
    - the pool's laws: borrow one node ([own_type_pool_node_acc], with
      its links [_node_acc_links]), read its pure content off
      ([own_type_pool_run_wf] / [_id_bounds] / [_arr] / [_arr_inv]), a
      fresh node or type is absent from it ([own_type_pool_fresh] /
      [_fresh_concat] / [_fresh_type]).
    - [own_store_data_accept_batch]: the state-transition law for accepting a
      delivered batch.
    - the observers' tokens: [own_observed_alloc] / [_agree] / [_update]
      (both halves move together); [elem_of_registered_tokens];
      [registered_bindings_lookup] (the registered names are bound to their
      addresses); [registered_tokens_register] / [observers_register] (one
      more observer of a type, in the token set and at the authority);
      [own_store_data_text_snapshot] (the store mints a root's snapshot
      certificate, what [notify] hands a callback);
      the transaction's predicates over these ([own_transaction], its record
      and the observer agreement) are [transaction/heap.v]'s.
    - the reader fractions form a chain: [frac_of_0] and [frac_of_split].
    - [state_frag] splits, agrees and moves with the writer ([state_frag_split], [state_frag_agree], [state_frag_update]);
      [is_type_binding] is functional ([is_type_binding_agree]).
    - the item index only sees its key list up to permutation
      ([own_item_map_key_pairs_keys_perm]).

    The lock wrappers are [store/wp_private.v]; the method proofs are
    [store/Integrate], [store/GetNode], [store/splitNode], [store/repair] and
    [store/deleteNode], each reopening the same [Section] boilerplate; the
    update path that calls them is [transaction/integrateStructs].
    Downstream files Require the [store/store] facade. *)
From New.proof Require Import proof_prelude.
From New.code.github_com.iasakura.cert_yjs Require Import yjs.
From New.generatedproof.github_com.iasakura.cert_yjs Require Import yjs.
From New.proof Require Import core.
From New.proof Require Import algebra.
From New.proof Require Import prelude.
From New.proof Require Import history.
From New.proof.sync_proof Require Import base mutex rwmutex rwmutex_guard.
                                                      (* store lock: rwmutex.is_RWMutex + LP Lock/Unlock
                                                         (y-octo Arc<RwLock<DocStore>>); the
                                                         guard's rfrac + tok_set reader accounting *)
From New.proof Require Import tok_set.
From iris.algebra Require Import auth gmap gset.
From iris.algebra.lib Require Import dfrac_agree.
From iris.bi.lib Require Import fractional.
From stdpp Require Import sorting.
(* iris.algebra / stdpp.sorting push [nat_scope], retuning the default [<] / [≤].
   The verified WP proofs write [Z] comparisons (e.g. [sint.Z i < …]) unannotated
   and annotate [nat] ones with [%nat], so restore [Z_scope] as the default. *)
Local Open Scope Z_scope.
From New.proof.store Require Import model value.
From New.proof.id Require Import value heap.
From New.proof.item Require Import run_theory model value heap.
From New.proof.ytype Require Import model value heap.
From New.proof.delta Require Import model value heap.

Section store_heap.

Context `{hG: heapGS Σ, !ffi_semantics _ _}.

Context {sem : go.Semantics} {package_sem : yjs.Assumptions}.

Set Default Proof Using "Type*".

Notation A := (list w16).

(* The ghost op-history types ([history] / [network_model]) at the
   document content type; type names are Go strings (issue #49). *)
Notation P := go_string.

Local Notation TId := (TypeId P).

Local Notation Op := (TId * @YjsOperation A)%type.

Local Notation Ev := (@Event Op).

Local Notation DocModel := (gmap TId (list (YjsItem A))).

(** Store lock = a [sync.Mutex]. The per-type item SET lives in a grow-only ghost
    (below), keyed by the type's [parent] loc. *)

Context {sync_pkg : sync.Assumptions}.

(** Item-SET RA: [auth (gmap loc (gset (YjsItem A)))] — the AUTH wraps the whole
    map (NOT [gmap (auth gset)], where a per-key frag would be valid even for an
    absent key and so would NOT witness registration). The authority [● m] (per
    type-loc item set) sits in [store_inv]; a persistent fragment
    [◯ {[parent := S]}] held by [is_Text] gives, when combined with [● m],
    gmap-inclusion [{[parent := S]} ≼ m] = [∃ S', m !! parent = Some S' ∧ S ⊆ S']
    — i.e. it BOTH witnesses [parent ∈ dom m] (= the type is registered) AND
    bounds [S ⊆ S'] (the lower bound). Insert only adds items (delete just flips a
    flag), so each item set grows monotonically under [⊆]; a recorded lower bound
    stays valid forever.

    We track full ITEMS, not just ids: a membership bound [x ∈ S ⊆ tm_arr tm]
    then pins [x] to a *genuine* document item (same structure, not merely the
    same id), which is what lets [Text.Insert] expose the post as a real
    [sublist L L'] rather than only an id-set inclusion. [gset (YjsItem A)] needs
    [Countable (YjsItem A)] (derived in [prelude] via [gen_tree]). Order is not
    tracked in the ghost (recoverable from origins / from [YjsArrInvariant]). *)

Notation seqUR := (authR (gmapUR loc (gsetUR (YjsItem A)))).

Context {seq_inG : inG Σ seqUR}.

(** Accepted-id RA (this branch): a GROW-ONLY set of ids the store has
    "accepted", i.e. promised not to lose. [authR (gsetUR YjsId)] — the
    authority [● acc] sits in [store_inv], and a persistent lower-bound
    fragment [◯ {[i]}] (gset elements are core-id) is the [is_accepted]
    receipt every applyUpdate hands back per input. The store invariant ties
    [acc ⊆ delivered_ids h ∪ pending ids], so an accepted id is forever
    delivered-or-buffered: this is what makes "no input is lost" an
    ENFORCEABLE guarantee (a discarding implementation could not mint the
    receipt), unlike a bare existential over the pending list. *)

Notation accUR := (authR (gsetUR YjsId)).

Context {acc_inG : inG Σ accUR}.

Context {ftypes_inG : inG Σ (dfrac_agreeR (leibnizO store_state))}.

(** The observers (issue #198 Part II): an observer's token is a
    [ghost_var] over snapshots, one half in the registry and one with the
    application; the set of registered tokens is a grow-only auth whose
    fragments are the registration witnesses [is_text_observed]. *)
Context {observed_inG : ghost_varG Σ (list (YjsItem A * bool))}.

Notation observersUR := (authR (gsetUR (gname * go_string))).

Context {observers_inG : inG Σ observersUR}.

(** The registered observer entries as one agreement value (issue #219
    M4): per registered type, its root name and its observers' tokens in
    slice order. A reader's fraction of [own_observers] and the lock
    invariant's remainder agree on it, which is what lets the two
    recombine at [runlock] with the per-token [ghost_var] fractions
    aligned (the flattened token-set authority alone does not pin the
    lists). The [observers] map's contents need no agreement of their
    own: the heap pins them ([own_map_dfrac_agree]). *)
Definition registered_entries : Type :=
  gmap loc (go_string * list gname).

Notation observersAgreeUR := (dfrac_agreeR (leibnizO registered_entries)).

Context {observers_agree_inG : inG Σ observersAgreeUR}.

(* The [∷] (named) wrapper blocks [Timeless] TC resolution; unfold it (as
   [New.proof.sync_proof.rwmutex] does) so the [Timeless] instances below go
   through the named conjuncts of [own_item_map_key_pairs] / the lock body. *)

#[local] Hint Extern 100 (Timeless (?n ∷ ?P)) =>
  (change (n ∷ P) with P) : typeclass_instances.

(* ===== definitions ======================================================== *)


(** ---------- reader-count accounting (concurrent read API) ----------------
    The tie invariant carries [rwmutex_guard]-style accounting so multiple readers
    can each hold an [rfrac] fraction of the public [own_store] (issue #219 M4):
    - [own_tok_auth γs.(sn_rrlocked) n]: the active reader count [n];
    - [own_toks γs.(sn_rmax) n] bounded by the persistent
      [own_tok_auth_dfrac γs.(sn_rmax) □ (max)]: [n ≤ actualMaxReaders], so the
      per-reader fraction stays positive;
    - [state_frag] ([dfrac_agree] on the whole [store_state], inside
      [own_store_core]) ties the readers' share to the store's current state
      (needed to recombine at RUnlock: the heap fractions alone do not
      determine the type pool, and an update struct with a nil parent name
      does not determine the pending buffer's type tags);
    - the replica history whole + the core and observers at the remaining
      fraction [frac_of n]. The write [Lock] linearizes at [RLocked 0]
      (fraction 1); each read [RLock] peels off one [rfrac] share. The
      fraction arithmetic mirrors [rwmutex_guard.rfrac]. ------------------- *)

Definition frac_of (n : nat) : Qp :=
  (pos_to_Qp (Z.to_pos (rwmutex.actualMaxReaders + 1 - Z.of_nat n)) * rwmutex_guard.rfrac)%Qp.


(** Needed to commute [▷ ∃ st : rwmutex, …] when opening the tie invariant. *)
#[local] Instance rwmutex_inhabited : Inhabited rwmutex := populate Locked.


Lemma frac_of_0 : frac_of 0 = 1%Qp.
Proof.
  rewrite /frac_of rwmutex_guard.rfrac_unseal /rwmutex_guard.rfrac_def.
  replace (rwmutex.actualMaxReaders + 1 - Z.of_nat 0)%Z with (rwmutex.actualMaxReaders + 1)%Z by lia.
  rewrite Qp.mul_inv_r //.
Qed.


Lemma frac_of_split (n : nat) : (Z.of_nat n < rwmutex.actualMaxReaders)%Z →
  frac_of n = (rwmutex_guard.rfrac + frac_of (S n))%Qp.
Proof.
  intros Hn. rewrite /frac_of.
  rewrite -{2}(Qp.mul_1_l rwmutex_guard.rfrac) -Qp.mul_add_distr_r. f_equal.
  replace (Z.to_pos (rwmutex.actualMaxReaders + 1 - n))
    with (1 + Z.to_pos (rwmutex.actualMaxReaders + 1 - S n))%positive by lia.
  rewrite pos_to_Qp_add. f_equal.
Qed.

(* [own_slice_cap] (a sealed disjunction of pure facts and a [↦{dq}] array) is
   timeless, but the New.golang slice library ships no such instance; provide it
   here (candidate upstream addition) so [own_item_map_key_pairs] / [store_inv] are
   timeless. *)
#[global] Instance own_slice_cap_timeless (V : Type) `{!ZeroVal V} `{!TypedPointsto V} (s : slice.t) (dq : dfrac) :
  Timeless (own_slice_cap V s dq).
Proof. rewrite own_slice_cap_unseal /own_slice_cap_def. apply _. Qed.

(** [own_item_map_key_pairs mref dq key_pairs]: the item index over a (client, clock,
    address) key list: the map header at [mref] (Go [store.items]) and, per
    client, the backing slice holding [key_pair_client_locs client key_pairs] (+ cap);
    every client with a key has a slice, and the keys are [key_pairs_clock_unique].
    [own_item_map] is this over a state's entries. *)
Definition own_item_map_key_pairs (mref : loc) (dq : dfrac) (key_pairs : list (w64 * (Z * loc))) : iProp Σ :=
  ∃ (gm : gmap w64 slice.t),
    "Hmap" ∷ own_map mref dq gm ∗
    "Hruns" ∷ ([∗ map] client ↦ s ∈ gm,
        "Hslice" ∷ s ↦*{dq} key_pair_client_locs client key_pairs ∗
        "Hcap"   ∷ own_slice_cap loc s dq) ∗
    "%Hcomplete" ∷ ⌜∀ c, c ∈ key_pairs.*1 → is_Some (gm !! c)⌝ ∗
    "%Hclockunique" ∷ ⌜key_pairs_clock_unique key_pairs⌝.

#[global] Instance own_item_map_key_pairs_timeless mref dq key_pairs : Timeless (own_item_map_key_pairs mref dq key_pairs).
Proof. rewrite /own_item_map_key_pairs. apply _. Qed.

(** The index only sees the key multiset. *)
Lemma own_item_map_key_pairs_keys_perm (mref : loc) (dq : dfrac) (key_pairs1 key_pairs2 : list (w64 * (Z * loc))) :
  key_pairs1 ≡ₚ key_pairs2 -> own_item_map_key_pairs mref dq key_pairs1 -∗ own_item_map_key_pairs mref dq key_pairs2.
Proof.
  iIntros (Hperm) "H". iNamed "H". iExists gm. iFrame "Hmap". iSplitL "Hruns".
  - iApply (big_sepM_impl with "Hruns"). iIntros "!>" (client s Hgm) "H". iNamed "H".
    rewrite (key_pair_client_locs_perm client key_pairs1 key_pairs2 Hclockunique Hperm). iFrame "Hslice Hcap".
  - iPureIntro. split.
    + move=> c Hc. apply Hcomplete. by rewrite Hperm.
    + move=> a b Ha Hb. apply Hclockunique; by rewrite Hperm.
Qed.

(** [own_item_map mref dq locs p]: the store's item index,
    [own_item_map_key_pairs] over the pool's entries. *)
Definition own_item_map (mref : loc) (dq : dfrac) (locs : gmap loc (list loc)) (p : pool) : iProp Σ :=
  own_item_map_key_pairs mref dq (entry_key_pair <$> pool_entries locs p).

(* The DLL predicate stack is timeless too (heap points-to + pure + persistent
   origin handles); register the instances so [store_inv] is timeless. *)
#[global] Instance is_origin_id_timeless p originId : Timeless (is_origin_id p originId).
Proof. rewrite /is_origin_id. by destruct originId; apply _. Qed.

#[global] Instance own_item_node_timeless l dq input deleted parent prev nxt :
  Timeless (own_item_node l dq input deleted parent prev nxt).
Proof. rewrite /own_item_node. apply _. Qed.

#[global] Instance own_dll_timeless dq parent l last prev next ls runs :
  Timeless (own_dll dq parent l last prev next ls runs).
Proof.
  revert runs l prev.
  induction ls as [|lc ls IH]; intros [|r runs] l prev; simpl; apply _.
Qed.

#[global] Instance own_ytype_timeless parent dq ls tm :
  Timeless (own_ytype parent dq ls tm).
Proof. rewrite /own_ytype. apply _. Qed.

(* ----- per-store ghost names and the root-type registry ------------------ *)

(** Per-store ghost names: the item-set authority ([is_type_lb]'s auth) and
    the name↔loc bindings of the root-type registry ([store.types], issue
    #49): a [ghost_map] whose persisted elements are the per-name binding
    witnesses every [is_Text] handle carries. *)
Record store_names := StoreNames {
  sn_seq : gname;    (* authR (gmapUR loc (gsetUR (YjsItem A)))  *)
  sn_types : gname;  (* ghost_map go_string loc                  *)
  sn_wl : gname;     (* [own_wlock]: the exclusive write-lock witness (ghost_var _ 1 ()) *)
  (* --- RWMutex lock layer (reader-count accounting for the concurrent read API) --- *)
  sn_rw : RWMutex_names; (* the logically-atomic RWMutex ghost names             *)
  sn_rmax : gname;   (* own_toks bound: # readers ≤ actualMaxReaders            *)
  sn_rrlocked : gname; (* own_tok_auth: the active reader count                 *)
  sn_state_agree : gname; (* dfrac_agree on the whole cell state (reader/inv agreement, issue #219 M4) *)
  sn_accepted : gname; (* authR (gsetUR YjsId): grow-only accepted-id set (no-loss) *)
  sn_client : gname; (* agreeR (leibnizO ClientId): the store's client pin, [is_store_client] *)
  sn_delete_set : gname;     (* authR (gsetUR YjsId): the monotone delete set (plan-delete-set.md D1) *)
  sn_observers : gname;      (* authR (gsetUR (gname * P)): the registered observer tokens, by root name (issue #198 Part II) *)
  sn_observers_agree : gname; (* dfrac_agree on the observer registry's contents (reader/inv alignment, issue #219 M4) *)
  (* Not a ghost name: the document's insert rule (issue #131).
     [sn_may_insert origin unit] says that a transaction opened with the
     origin [origin] may insert the code unit [unit]. Fixed when the store
     is created. The handles [is_Doc] and [is_Text] take the rule as a
     parameter and say that it is this field, so a specification names the
     rule through its handle; only the store's own predicates, which have
     no handle to read it from, read the field ([own_store_update_observers],
     [wp_transact], [wp_Transaction__notifyUpdate]). *)
  sn_may_insert : go_string -> w16 -> Prop;
}.

(** The root-type binding: [name] is bound to the type at [p], forever
    (bindings are insert-only — [getOrCreateYType] never rebinds a name).
    Persistent (a discarded ghost-map element), so both [store_inv] and every
    [is_Text] handle carry a copy; combining them under the lock identifies
    the handle's type with the one the registry binds to its name. *)
Definition is_type_binding (γ : gname) (name : P) (p : loc) : iProp Σ :=
  name ↪[γ]□ p.

#[global] Instance is_type_binding_persistent γ name p : Persistent (is_type_binding γ name p).
Proof. apply _. Qed.

(* ----- the lock invariant ----------------------------------------------- *)

(* ----- the decoded update buffer (issue #40) --------------------------------
   [own_update_structs] abstracts a heap slice of decoded structs to the model list of
   type-tagged integrate inputs. It lives here (moved from the update proofs)
   because the lock invariant now owns the store's pending buffer through it. *)

(** A decoded parent name is either absent (Parent::None: borrow from a
    neighbour in [store.repair]) or a read-only string cell (Parent::String).
    Mirrors [is_origin_id]. *)
Definition is_parent_name (p : loc) (opn : option go_string) : iProp Σ :=
  match opn with
  | None => ⌜p = null⌝
  | Some nm => ⌜p ≠ null⌝ ∗ p ↦□ nm
  end.

Global Instance is_parent_name_persistent p opn : Persistent (is_parent_name p opn).
Proof. rewrite /is_parent_name. by destruct opn; apply _. Qed.

(** [is_update_item updateItemVal typedInput]: the decoded heap struct [updateItemVal] (a [updateItem])
    translates to the model doc-op payload [typedInput = (tid, input)] -- its id /
    content / both origin pointers map across (origins via [is_origin_id],
    persistent; the content slice as the persistent, read-only share [↦*□] of
    its code units, which the item built from the struct keeps, yjs/update.go),
    its content is a nonempty run (issue #28 U7c: the single-char
    [Hulen = 1] restriction is dropped so a wire item can carry a whole run of
    chained per-char ops), and its decoded parent name
    (when present) is the name of the root type [tid] (issue #49; when absent
    the batch-level well-formedness pins [tid] through the origins). The
    name is present exactly when the struct has no origin ([Hborrow], an
    equivalence since issue #131): that is what the wire carries, and it is
    what lets one heap struct denote any input that is the same encoded struct
    ([own_update_structs_same_encoded_struct]). *)
Definition is_update_item (updateItemVal : yjs.updateItem.t)
    (typedInput : TId * IntegrateInput (A := A)) : iProp Σ :=
  ∃ (oleft oright : option yjs.id.t) (opn : option go_string),
    "HisL" ∷ is_origin_id updateItemVal.(yjs.updateItem.originLeftId') oleft ∗
    "HisR" ∷ is_origin_id updateItemVal.(yjs.updateItem.originRightId') oright ∗
    "HisPN" ∷ is_parent_name updateItemVal.(yjs.updateItem.parentName') opn ∗
    "%Hin_l" ∷ ⌜(toYjsId <$> oleft) = in_originId typedInput.2⌝ ∗
    "%Hin_r" ∷ ⌜(toYjsId <$> oright) = in_rightOriginId typedInput.2⌝ ∗
    "%Hin_id" ∷ ⌜toYjsId updateItemVal.(yjs.updateItem.id') = in_id typedInput.2⌝ ∗
    "#Hin_c" ∷ updateItemVal.(yjs.updateItem.content') ↦*□ in_content typedInput.2 ∗
    "%Hunonempty" ∷ ⌜(1 <= length (in_content typedInput.2))%nat⌝ ∗
    "%Htid" ∷ ⌜∀ nm, opn = Some nm -> typedInput.1 = RootId nm⌝ ∗
    "%Hborrow" ∷ ⌜opn = None <-> input_has_origin typedInput.2⌝.

#[global] Instance is_update_item_persistent updateItemVal typedInput : Persistent (is_update_item updateItemVal typedInput).
Proof. rewrite /is_update_item. apply _. Qed.

(** [own_update_structs sl dq inputs]: the heap slice of decoded structs at [sl] (Go
    [Update.structs]) abstracts to the model list [inputs] of type-tagged
    integrate inputs. Owns the backing array (+ cap) at [dq] — [applyUpdate]
    only reads it, so any fraction works — and, per element, the persistent
    [is_update_item]. *)
Definition own_update_structs (sl : slice.t) (dq : dfrac)
    (inputs : list (TId * IntegrateInput (A := A))) : iProp Σ :=
  ∃ (uivs : list yjs.updateItem.t),
    "Hsl" ∷ sl ↦*{dq} uivs ∗
    "Hcap" ∷ own_slice_cap yjs.updateItem.t sl dq ∗
    "Hitems" ∷ ([∗ list] updateItemVal;typedInput ∈ uivs;inputs, is_update_item updateItemVal typedInput).

(** [own_delete_spans sl dq spans]: the heap slice of decoded delete spans at
    [sl] (the store's [pendingDeletes] buffer, and the batch [applyDeleteSpans]
    is handed). A span is a plain triple of machine words with no heap
    references, so unlike [own_update_structs] the model IS the value list;
    the capacity comes along because the buffer is appended to. *)
(** [own_delete_spans sl dq spans]: the delete-span slice over its PURE model,
    a list of [delete_span]. The decoded structs the slice actually holds are
    existentially quantified: nothing outside this proof file needs to know
    that a span is a goose record, and a spec that mentioned one would be
    mixing the model with the representation.

    Used as: the store's [pendingDeletes] buffer in [own_store_state], the
    argument and the leftover of [wp_Transaction__applyDeleteSpans_state], and (through
    [own_delete_ids], which forgets down to the union of the ids) every public
    spec that takes a delete batch. *)
Definition own_delete_spans (sl : slice.t) (dq : dfrac)
    (spans : list delete_span) : iProp Σ :=
  ∃ vs : list yjs.deleteSpan.t,
    "Hspsl" ∷ sl ↦*{dq} vs ∗
    "Hspcap" ∷ own_slice_cap yjs.deleteSpan.t sl dq ∗
    "%Hspmodel" ∷ ⌜delete_span_of_val <$> vs = spans⌝.

#[global] Instance own_delete_spans_timeless sl dq spans :
  Timeless (own_delete_spans sl dq spans).
Proof. rewrite /own_delete_spans. apply _. Qed.

(** [own_delete_ids sl dq D]: the same slice over its PURE model, the set of
    ids the batch denotes ([delete_batch_ids]). This is the form public specs
    take: [own_delete_spans] exposes the wire records, which are internal
    data, and a caller of [Doc.ApplySyncUpdate] has no business reasoning
    about the layout of a [deleteSpan]. It is also the form that lines up with
    what applying the batch leaves behind, since [is_delete_set_lb] speaks
    about a set of ids too. *)
Definition own_delete_ids (sl : slice.t) (dq : dfrac) (D : gset YjsId) : iProp Σ :=
  ∃ spans : list delete_span,
    own_delete_spans sl dq spans ∗ ⌜delete_batch_ids spans = D⌝.

#[global] Instance own_delete_ids_timeless sl dq D :
  Timeless (own_delete_ids sl dq D).
Proof. rewrite /own_delete_ids. apply _. Qed.

(** [own_id_spans sl dq ids]: the [[]idSpan] at [sl] denotes the char-id set
    [ids], the union of its spans' ids, every span fitting [w64] (what
    [containsId]'s range test needs). The form in which a transaction keeps
    what it inserted and what it deleted ([own_transaction_changes],
    [transaction/heap.v]), and in which an encoder is handed the delete set
    of an update ([encoder_spec]). *)
Definition own_id_spans (sl : slice.t) (dq : dfrac) (ids : gset YjsId) : iProp Σ :=
  ∃ (vs : list yjs.idSpan.t),
    "Hspans" ∷ sl ↦*{dq} vs ∗
    "%Hspans_wf" ∷ ⌜Forall span_no_overflow vs⌝ ∗
    "%Hspans_ids" ∷ ⌜ids = ⋃ (span_ids <$> vs)⌝.


(** [is_root γs name]: persistent witness that the root type [name] is
    registered in the store (bound in the registry to SOME type loc, which
    stays hidden). This is what the [applyUpdate] certificate spec asks for
    per target root, in place of a raw registry lookup; any holder of the
    binding (a [Text] handle, [getOrCreateYType]'s hit path) can mint it. *)
Definition is_root (γs : store_names) (name : P) : iProp Σ :=
  ∃ p : loc, is_type_binding γs.(sn_types) name p.

#[global] Instance is_root_persistent γs name : Persistent (is_root γs name).
Proof. apply _. Qed.


(** [is_accepted γs i]: the persistent receipt that id [i] has been accepted by
    the store (a lower bound on the grow-only accepted set). Combined with the
    store invariant it proves [i] is forever delivered-or-buffered. *)
Definition is_accepted (γs : store_names) (i : YjsId) : iProp Σ :=
  own γs.(sn_accepted) (◯ ({[i]} : gset YjsId) : accUR).

#[global] Instance is_accepted_persistent γs i : Persistent (is_accepted γs i).
Proof. rewrite /is_accepted. apply _. Qed.

#[global] Instance is_accepted_timeless γs i : Timeless (is_accepted γs i).
Proof. rewrite /is_accepted. apply _. Qed.

(** [is_delete_set_lb γs S]: the persistent lower bound on the store's delete
    set, which only grows: from now on no read of the store shows a character
    with an id in [S]. A character that is here is tombstoned; one that has
    not arrived will be, in the transaction that integrates it
    ([own_delete_set]). Same RA and idiom as [is_accepted]. [Text.Delete]
    hands these out for what it deleted, and [Doc.ApplySyncUpdate] for the
    delete set it received. *)
Definition is_delete_set_lb (γs : store_names) (S : gset YjsId) : iProp Σ :=
  own γs.(sn_delete_set) (◯ S : accUR).

#[global] Instance is_delete_set_lb_persistent γs S : Persistent (is_delete_set_lb γs S).
Proof. rewrite /is_delete_set_lb. apply _. Qed.

#[global] Instance is_delete_set_lb_timeless γs S : Timeless (is_delete_set_lb γs S).
Proof. rewrite /is_delete_set_lb. apply _. Qed.

Lemma is_delete_set_lb_union (γs : store_names) (S T : gset YjsId) :
  is_delete_set_lb γs S -∗ is_delete_set_lb γs T -∗ is_delete_set_lb γs (S ∪ T).
Proof. iApply auth_gset_frag_union. Qed.

Lemma is_delete_set_lb_empty (γs : store_names) : ⊢ |==> is_delete_set_lb γs ∅.
Proof. iApply auth_gset_frag_empty. Qed.

(** [is_text_deletions γs known s]: what a read certifies about the deleted
    tags of its snapshot [s], for a reader that knew the ids [known] deleted:
    there is a lower bound of the store's delete set that has [known], and
    [s] tags a character deleted exactly when its id is in it
    ([deleted_tags_match]). So the text read is the items of [s] minus that
    set ([visible_items_of_tags]). The delete set's counterpart of
    [is_text_state], which fixes the items and not the tags. Persistent. *)
Definition is_text_deletions (γs : store_names) (known : gset YjsId)
    (s : list (YjsItem A * bool)) : iProp Σ :=
  ∃ delete_set : gset YjsId,
    "%Htext_deletions_known" ∷ ⌜known ⊆ delete_set⌝ ∗
    "#Htext_deletions_lb" ∷ is_delete_set_lb γs delete_set ∗
    "%Htext_deletions_tags" ∷ ⌜deleted_tags_match delete_set s⌝.

#[global] Instance is_text_deletions_persistent γs known s :
  Persistent (is_text_deletions γs known s).
Proof. apply _. Qed.

(** The ids a snapshot tags deleted are in the store's delete set. *)
Lemma is_text_deletions_deleted_ids (γs : store_names) (known : gset YjsId)
    (s : list (YjsItem A * bool)) :
  is_text_deletions γs known s -∗ is_delete_set_lb γs (snapshot_deleted_ids s).
Proof.
  iIntros "H". iNamed "H". iApply (auth_gset_frag_mono with "Htext_deletions_lb").
  move=> i /elem_of_snapshot_deleted_ids [x [Hx <-]].
  exact (bool_decide_eq_true_1 _ (eq_sym (Htext_deletions_tags x true Hx))).
Qed.

(** No character that the reader knew deleted is shown. *)
Lemma is_text_deletions_excludes (γs : store_names) (known : gset YjsId)
    (s : list (YjsItem A * bool)) :
  is_text_deletions γs known s -∗ ⌜visible_excludes known s⌝.
Proof.
  iIntros "H". iNamed "H". iPureIntro.
  exact (visible_excludes_of_tags _ _ _ Htext_deletions_known Htext_deletions_tags).
Qed.

(** [own_delete_set γs m runs buffered deletes_applied]: the authority of the
    store's delete set, over a document [m] whose items sit in [runs], with
    the deletions of the ids [buffered] waiting for their characters.
    Every id of the delete set is an item of [m] or buffered
    ([delete_set_coh]), and the deleted bits of [runs] are the delete set
    ([delete_set_matches]): a character is tombstoned exactly when its id is
    in it. A character whose deletion arrived before it is tombstoned in the
    transaction that integrates it. Inside that transaction, between the
    integration and the deletion ([Transaction.applyUpdate]),
    [deletes_applied] is [false] and a character with a buffered id may be
    live; everywhere else it is [true]. *)
Definition own_delete_set (γs : store_names) (m : DocModel) (runs : list ItemRun)
    (buffered : gset YjsId) (deletes_applied : bool) : iProp Σ :=
  ∃ delete_set : gset YjsId,
    "Hdelete_set_auth" ∷ own γs.(sn_delete_set) (● delete_set : accUR) ∗
    "%Hdelete_set_coh" ∷ ⌜delete_set_coh delete_set m buffered⌝ ∗
    "%Hdelete_set_matches" ∷ ⌜delete_set_matches delete_set
       (if deletes_applied then ∅ else buffered) runs⌝.

#[global] Instance own_delete_set_timeless γs m runs buffered deletes_applied :
  Timeless (own_delete_set γs m runs buffered deletes_applied).
Proof. rewrite /own_delete_set. apply _. Qed.

(** A tombstoned character's id is in the delete set, so its lower bound is
    there for the taking. *)
Lemma own_delete_set_tombstoned_lb (γs : store_names) (m : DocModel) (runs : list ItemRun)
    (buffered S : gset YjsId) (deletes_applied : bool) :
  S ⊆ runs_tombstoned runs ->
  own_delete_set γs m runs buffered deletes_applied ==∗
    own_delete_set γs m runs buffered deletes_applied ∗ is_delete_set_lb γs S.
Proof.
  iIntros (Hsub) "H". iNamed "H".
  iMod (auth_gset_frag_alloc _ _ delete_set S with "Hdelete_set_auth") as "[Hauth $]".
  { etrans; [exact Hsub | exact (proj2 Hdelete_set_matches)]. }
  iModIntro. iExists delete_set. by iFrame "Hauth".
Qed.

(** A split moves no deleted bit. *)
Lemma own_delete_set_refine (γs : store_names) (m : DocModel) (p p' : pool)
    (buffered : gset YjsId) :
  live_refine p p' -> pool_tombstoned p' = pool_tombstoned p ->
  own_delete_set γs m (all_runs p) buffered true -∗ own_delete_set γs m (all_runs p') buffered true.
Proof.
  iIntros (Hlr Htombstoned) "H". iNamed "H". iExists delete_set. iFrame "Hdelete_set_auth".
  iPureIntro. split; [exact Hdelete_set_coh | exact (delete_set_matches_refine delete_set p p' Hlr Htombstoned Hdelete_set_matches)].
Qed.

(** One more live run, a local insert's: its characters are new to the
    document, and no buffered deletion is waiting for them (their ids are
    this client's next ones, [history_fresh_id_uncertified]). *)
Lemma own_delete_set_snoc (γs : store_names) (m : DocModel) (runs runs' : list ItemRun)
    (r : ItemRun) (buffered : gset YjsId) :
  runs' ≡ₚ runs ++ [r] -> run_deleted r = false ->
  (∀ y, y ∈ run_items r -> doc_model_has m (item_id y) = false ∧ item_id y ∉ buffered) ->
  own_delete_set γs m runs buffered true -∗ own_delete_set γs m runs' buffered true.
Proof.
  iIntros (Hperm Hlive Hfresh) "H". iNamed "H". iExists delete_set. iFrame "Hdelete_set_auth".
  iPureIntro. split; [exact Hdelete_set_coh |].
  apply (delete_set_matches_snoc delete_set runs runs' r Hperm Hlive); [| exact Hdelete_set_matches].
  move=> y Hy Hin. destruct (Hfresh y Hy) as [Hnew Hunbuffered].
  destruct (Hdelete_set_coh _ Hin) as [Hhas | Hbuffered]; [congruence | exact (Hunbuffered Hbuffered)].
Qed.

(** The integration of a received batch: the document grows from [m] to
    [m'], no character is tombstoned, and a live character is an old one or
    one that is new to the document. A new one may have its deletion in the
    buffer: that is where [deletes_applied] turns [false]. *)
Lemma own_delete_set_apply (γs : store_names) (m m' : DocModel) (runs runs' : list ItemRun)
    (buffered : gset YjsId) :
  (∀ i, doc_model_has m i = true -> doc_model_has m' i = true) ->
  apply_live_refine m runs runs' -> runs_tombstoned runs' = runs_tombstoned runs ->
  own_delete_set γs m runs buffered true -∗ own_delete_set γs m' runs' buffered false.
Proof.
  iIntros (Hmono Halr Htombstoned) "H". iNamed "H". iExists delete_set. iFrame "Hdelete_set_auth".
  iPureIntro. split; [exact (delete_set_coh_mono delete_set m m' buffered Hmono Hdelete_set_coh) |].
  split; last (rewrite Htombstoned; exact (proj2 Hdelete_set_matches)).
  have Hlive_old := delete_set_matches_tombstoned _ _ Hdelete_set_matches.
  move=> r' Hr' y Hy /elem_of_difference [Hin Hunbuffered].
  destruct (run_deleted r') eqn:Hlive; first done. exfalso.
  destruct (Halr r' Hr' Hlive y Hy) as [(r & Hr & Hliver & Hy') | Hfresh].
  - by rewrite (Hlive_old r Hr y Hy' Hin) in Hliver.
  - destruct (Hdelete_set_coh _ Hin) as [Hhas | Hbuffered]; [congruence | exact (Hunbuffered Hbuffered)].
Qed.

(** The deletions of a received batch: the buffered ids and the received
    ones, together [deleted], are applied to the characters that are here
    and to no others, and the ones whose character is missing are the new
    buffer [buffered'] ([deletions_applied]). The store promises [deleted]
    from now on, whether or not its characters have arrived. This and
    [own_delete_set_grow] are the two moves that grow the delete set. *)
Lemma own_delete_set_sweep (γs : store_names) (m : DocModel) (p p' : pool)
    (buffered buffered' deleted : gset YjsId) :
  live_refine p p' ->
  buffered ⊆ deleted ->
  deletions_applied deleted buffered' (all_runs p) (all_runs p') ->
  delete_set_coh deleted m buffered' ->
  own_delete_set γs m (all_runs p) buffered false ==∗
    own_delete_set γs m (all_runs p') buffered' true ∗ is_delete_set_lb γs deleted.
Proof.
  iIntros (Hlr Hsub (Htomb & _ & _ & Honly) Hcoh) "H". iNamed "H".
  destruct Hdelete_set_matches as [Hlive Hdead].
  iMod (auth_gset_grow _ delete_set deleted with "Hdelete_set_auth") as "[Hauth Hfrag]".
  iModIntro. iSplitL "Hauth".
  - iExists (delete_set ∪ deleted). iFrame "Hauth". iPureIntro. split; last split.
    + apply delete_set_coh_union; [| exact Hcoh].
      move=> i Hi. destruct (Hdelete_set_coh i Hi) as [Hhas | Hbuffered]; [by left |].
      exact (Hcoh i (Hsub i Hbuffered)).
    + rewrite difference_empty_L. move=> r Hr y Hy Hin.
      destruct (decide (item_id y ∈ deleted)) as [Hdel | Hdel]; [exact (Htomb r Hr y Hy Hdel) |].
      apply elem_of_union in Hin as [Hin | Hin]; [| by exfalso].
      apply (delete_set_tombstoned_refine _ p p' Hlr Hlive r Hr y Hy).
      apply elem_of_difference. split; [exact Hin |].
      move=> Hbuffered. exact (Hdel (Hsub _ Hbuffered)).
    + etrans; [exact Honly |]. apply union_mono; [exact Hdead | done].
  - rewrite /is_delete_set_lb.
    iApply (auth_gset_frag_mono _ (delete_set ∪ deleted) deleted (union_subseteq_r _ _) with "Hfrag").
Qed.

Lemma own_delete_set_insert (γs : store_names) (m : DocModel) (runs : list ItemRun)
    (buffered : gset YjsId) (t : TId) (arr' : list (YjsItem A)) :
  (∀ x, x ∈ doc_model_get m t -> x ∈ arr') ->
  own_delete_set γs m runs buffered true -∗ own_delete_set γs (<[t := arr']> m) runs buffered true.
Proof.
  iIntros (Hgrow) "H". iNamed "H". iExists delete_set. iFrame "Hdelete_set_auth".
  iPureIntro. split; [exact (delete_set_coh_insert delete_set m buffered t arr' Hgrow Hdelete_set_coh) | exact Hdelete_set_matches].
Qed.

(** A local delete: from [p] to [p'] the characters [S] of the document were
    tombstoned ([ids_tombstoned], each id sitting in a run whose deleted bit
    is now set) and no others. Their ids join the store's delete set, and
    the caller keeps the lower bound.

    The pool invariants are what make the report enough: one id lives in one
    slot, so a tombstoned id cannot also sit in a live run
    ([delete_set_tombstoned_of_ids_tombstoned]). *)
Lemma own_delete_set_grow (γs : store_names) (m : DocModel) (p p' : pool) (S : gset YjsId)
    (buffered : gset YjsId) :
  pool_invs p' ->
  live_refine p p' ->
  (∀ i, i ∈ S -> doc_model_has m i = true) ->
  ids_tombstoned S (all_runs p') ->
  pool_tombstoned p' ⊆ pool_tombstoned p ∪ S ->
  own_delete_set γs m (all_runs p) buffered true ==∗
    own_delete_set γs m (all_runs p') buffered true ∗ is_delete_set_lb γs S.
Proof.
  iIntros (Hinvs Hlr Hdom Htomb Honly) "H". iNamed "H".
  destruct Hdelete_set_matches as [Hlive Hdead]. rewrite difference_empty_L in Hlive.
  iMod (auth_gset_grow _ delete_set S with "Hdelete_set_auth") as "[Hauth Hfrag]".
  iModIntro. iSplitL "Hauth".
  - iExists (delete_set ∪ S). iFrame "Hauth". iPureIntro. split; last split.
    + apply delete_set_coh_union; [exact Hdelete_set_coh |]. move=> i Hi. left. exact (Hdom i Hi).
    + rewrite difference_empty_L.
      exact (delete_set_tombstoned_union delete_set S (all_runs p')
               (delete_set_tombstoned_refine _ p p' Hlr Hlive)
               (delete_set_tombstoned_of_ids_tombstoned S p' Hinvs Htomb)).
    + etrans; [exact Honly |]. apply union_mono; [exact Hdead | done].
  - rewrite /is_delete_set_lb.
    iApply (auth_gset_frag_mono _ (delete_set ∪ S) S (union_subseteq_r _ _) with "Hfrag").
Qed.

(** [is_store_client γs c]: the persistent witness that this store IS client
    [c] (the [store.client] field, set once at [newStore] and never written).
    An [agree] ghost: any two witnesses agree, and [own_store_data] carries one, so
    a spec over a store it only holds handles to can name the store's client
    instead of leaving it existential (the server proofs pin the server
    replica's [ClientId] this way, issue #107). *)
Definition is_store_client (γs : store_names) (c : ClientId) : iProp Σ :=
  own γs.(sn_client) (to_agree (c : leibnizO ClientId)).

#[global] Instance is_store_client_persistent γs c : Persistent (is_store_client γs c).
Proof. rewrite /is_store_client. apply _. Qed.

#[global] Instance is_store_client_timeless γs c : Timeless (is_store_client γs c).
Proof. rewrite /is_store_client. apply _. Qed.

Lemma is_store_client_agree γs c1 c2 :
  is_store_client γs c1 -∗ is_store_client γs c2 -∗ ⌜c1 = c2⌝.
Proof.
  iIntros "H1 H2". iCombine "H1 H2" gives %Hv.
  iPureIntro. by apply to_agree_op_valid_L in Hv.
Qed.

(** [own_type_pool dq locs p]: the whole type pool: every registered
    type's [own_ytype] at its address list, over the address map
    [locs_wf]. The [(locs, p)] pair is what every store spec carries. *)
Definition own_type_pool (dq : dfrac)
    (locs : gmap loc (list loc)) (p : pool) : iProp Σ :=
  "%Hlocswf" ∷ ⌜locs_wf locs p⌝ ∗
  "Hpool" ∷ [∗ map] parent ↦ tm ∈ p,
    ∃ ls, ⌜locs !! parent = Some ls⌝ ∗
          own_ytype parent dq ls tm ∗ ⌜YjsArrInvariant (tm_arr tm)⌝.

(** The type and pool are fractional: the read path holds a
    share of the pool (inside its [own_store] fraction) while the write path
    holds it whole. *)
#[global] Instance own_ytype_fractional parent ls tm :
  Fractional (λ q, own_ytype parent (DfracOwn q) ls tm).
Proof.
  intros q1 q2. iSplit.
  - iIntros "H". iDestruct "H" as (yt tl) "(Hpar & Hdll & %Hlen)".
    iDestruct "Hpar" as "[Hp1 Hp2]".
    iDestruct (own_dll_fractional with "Hdll") as "[Hd1 Hd2]".
    iSplitL "Hp1 Hd1"; iExists yt, tl; iFrame; done.
  - iIntros "[H1 H2]".
    iDestruct "H1" as (yt1 tl1) "(Hp1 & Hd1 & %Hlen)".
    iDestruct "H2" as (yt2 tl2) "(Hp2 & Hd2 & _)".
    iCombine "Hp1 Hp2" gives %Hyt. subst yt2.
    iDestruct (own_dll_lastptr with "Hd1") as "[%Htl1 Hd1]".
    iDestruct (own_dll_lastptr with "Hd2") as "[%Htl2 Hd2]".
    have Htl : tl2 = tl1 by rewrite Htl1 Htl2.
    rewrite Htl.
    iCombine "Hp1 Hp2" as "Hp".
    iDestruct (own_dll_fractional with "[$Hd1 $Hd2]") as "Hdll".
    iExists yt1, tl1. iFrame "Hp Hdll". done.
Qed.

#[global] Instance own_type_pool_fractional locs p :
  Fractional (λ q, own_type_pool (DfracOwn q) locs p).
Proof.
  intros q1 q2. rewrite /own_type_pool /named. iSplit.
  - iIntros "(%Hwf & Hpool)".
    iAssert ([∗ map] parent ↦ tm ∈ p,
        (∃ ls, ⌜locs !! parent = Some ls⌝ ∗ own_ytype parent (DfracOwn q1) ls tm ∗ ⌜YjsArrInvariant (tm_arr tm)⌝) ∗
        (∃ ls, ⌜locs !! parent = Some ls⌝ ∗ own_ytype parent (DfracOwn q2) ls tm ∗ ⌜YjsArrInvariant (tm_arr tm)⌝))%I
      with "[Hpool]" as "Hpool".
    { iApply (big_sepM_impl with "Hpool"). iIntros "!>" (parent tm Hp) "H".
      iDestruct "H" as (ls) "(%Hls & Hyt & %Hinv)".
      iDestruct (own_ytype_fractional parent ls tm q1 q2 with "Hyt") as "[H1 H2]".
      iSplitL "H1"; iExists ls; iFrame; by iSplit; iPureIntro. }
    rewrite big_sepM_sep. iDestruct "Hpool" as "[H1 H2]".
    iSplitL "H1"; iFrame; by iPureIntro.
  - iIntros "[(%Hwf & H1) (_ & H2)]". iSplitR; first by iPureIntro.
    iCombine "H1 H2" as "H". rewrite -big_sepM_sep.
    iApply (big_sepM_impl with "H"). iIntros "!>" (parent tm Hp) "[Ha Hb]".
    iDestruct "Ha" as (ls1) "(%Hls1 & Hyt1 & %Hinv)". iDestruct "Hb" as (ls2) "(%Hls2 & Hyt2 & _)".
    rewrite Hls1 in Hls2. injection Hls2 as <-.
    iExists ls1. iSplitR; first by iPureIntro. iSplitL; last by iPureIntro.
    iApply (own_ytype_fractional parent ls1 tm q1 q2). iFrame "Hyt1 Hyt2".
Qed.

(* ----- laws of the type pool --------------------------------------------- *)

(** Every run head's id components round-trip through [w64] heap fields:
    [own_type_pool_id_bounds], off the run spine. *)
Lemma own_type_pool_id_bounds (locs : gmap loc (list loc)) (p : pool) :
  own_type_pool (DfracOwn 1) locs p -∗
  ⌜∀ r, r ∈ all_runs p ->
     (Z.of_nat (run_client r) < 2^64)%Z ∧ (Z.of_nat (run_clock r) < 2^64)%Z⌝.
Proof.
  iIntros "(_ & Hpool)".
  iAssert ([∗ map] parent ↦ tm ∈ p,
      ⌜∀ r, r ∈ tm_runs tm -> (Z.of_nat (run_client r) < 2^64)%Z ∧
                              (Z.of_nat (run_clock r) < 2^64)%Z⌝)%I with "[Hpool]" as "H".
  { iApply (big_sepM_impl with "Hpool").
    iIntros "!#" (parent tm Hp) "H".
    iDestruct "H" as (ls) "(_ & Hyt & _)".
    iDestruct "Hyt" as (yt tl) "(_ & Hdll & _)".
    iApply (own_dll_id_bounds with "Hdll"). }
  iDestruct (big_sepM_pure with "H") as %Hall.
  iPureIntro. move=> r Hr.
  apply elem_of_all_runs in Hr as (parent & tm & Hp & Hr).
  exact (Hall parent tm Hp r Hr).
Qed.

(** Every run of the pool is chained ([run_wf]), off the run
    spine. *)
Lemma own_type_pool_run_wf (dq : dfrac) (locs : gmap loc (list loc)) (p : pool) :
  own_type_pool dq locs p -∗
  ⌜∀ r, r ∈ all_runs p -> run_wf (run_items r)⌝.
Proof.
  iIntros "(_ & Hpool)".
  iAssert ([∗ map] parent ↦ tm ∈ p, ⌜∀ r, r ∈ tm_runs tm -> run_wf (run_items r)⌝)%I
    with "[Hpool]" as "H".
  { iApply (big_sepM_impl with "Hpool").
    iIntros "!#" (parent tm Hp) "H".
    iDestruct "H" as (ls) "(_ & Hyt & _)".
    iDestruct "Hyt" as (yt tl) "(_ & Hdll & _)".
    iApply (own_dll_run_wf with "Hdll"). }
  iDestruct (big_sepM_pure with "H") as %Hall.
  iPureIntro. move=> r Hr.
  apply elem_of_all_runs in Hr as (parent & tm & Hp & Hr).
  exact (Hall parent tm Hp r Hr).
Qed.

(** A fully owned node struct's address is not an address of a type, nor
    of any type of the pool: the source of [locs_wf]'s
    [NoDup] when a freshly allocated node is spliced in. *)
Lemma own_ytype_fresh (q : loc) (v : yjs.item.t) (parent : loc) (dq : dfrac)
    (ls : list loc) (tm : type_model) :
  q ↦ v -∗ own_ytype parent dq ls tm -∗ ⌜q ∉ ls⌝.
Proof.
  iIntros "Hq Hyt". iDestruct "Hyt" as (yt tl) "(_ & Hdll & _)".
  iApply (own_dll_fresh with "Hq Hdll").
Qed.

Lemma own_type_pool_fresh (q : loc) (v : yjs.item.t) (dq : dfrac)
    (locs : gmap loc (list loc)) (p : pool) :
  q ↦ v -∗
  ([∗ map] parent ↦ tm ∈ p,
     ∃ ls, ⌜locs !! parent = Some ls⌝ ∗ own_ytype parent dq ls tm ∗ ⌜YjsArrInvariant (tm_arr tm)⌝) -∗
  ⌜∀ parent ls tm, locs !! parent = Some ls -> p !! parent = Some tm -> q ∉ ls⌝.
Proof.
  iIntros "Hq Hpool". iIntros (parent ls tm Hls Hp).
  iDestruct (big_sepM_lookup _ _ parent tm Hp with "Hpool") as (ls0) "(%Hls0 & Hyt & _)".
  rewrite Hls in Hls0. injection Hls0 as <-.
  iApply (own_ytype_fresh with "Hq Hyt").
Qed.

(** The same, over the whole pool: an owned node address is absent from
    every address list of the map. *)
Lemma own_type_pool_fresh_concat (q : loc) (v : yjs.item.t) (dq : dfrac)
    (locs : gmap loc (list loc)) (p : pool) :
  q ↦ v -∗ own_type_pool dq locs p -∗ ⌜q ∉ concat ((map_to_list locs).*2)⌝.
Proof.
  iIntros "Hq (%Hlocswf & Hpool)".
  iDestruct (own_type_pool_fresh with "Hq Hpool") as %Hfr.
  iPureIntro. destruct Hlocswf as (Hdom & _ & _).
  move=> Hin. apply list_elem_of_concat in Hin as (lsq & Hin & Hlsq).
  apply list_elem_of_fmap in Hlsq as ([parent lsq'] & -> & Hq). simpl in Hin.
  apply elem_of_map_to_list in Hq.
  have Hqp : is_Some (p !! parent).
  { apply elem_of_dom. rewrite -Hdom. apply elem_of_dom. by exists lsq'. }
  destruct Hqp as [tmq Htmq].
  exact (Hfr parent lsq' tmq Hq Htmq Hin).
Qed.

(** A separately owned type is not in the pool: the run form of
    the cell-level freshness law, what [getOrCreateYType]'s miss branch
    registers a fresh [newYType] with. *)
Lemma own_type_pool_fresh_type (q : loc) (ls0 : list loc) (tm0 : type_model)
    (locs : gmap loc (list loc)) (p : pool) :
  own_ytype q (DfracOwn 1) ls0 tm0 -∗
  own_type_pool (DfracOwn 1) locs p -∗
  own_ytype q (DfracOwn 1) ls0 tm0 ∗
  own_type_pool (DfracOwn 1) locs p ∗
  ⌜p !! q = None⌝.
Proof.
  iIntros "Hnew (%Hlocswf & Hpool)".
  destruct (p !! q) as [tm|] eqn:Hq; last by iFrame.
  iExFalso.
  iDestruct (big_sepM_lookup_acc _ _ q _ Hq with "Hpool") as "[Hc _]".
  iDestruct "Hc" as (ls) "(_ & Hc & _)".
  iDestruct "Hnew" as (yt tl) "(Hpp & _)".
  iDestruct "Hc" as (yt' tl') "(Hpp' & _)".
  iDestruct (typed_pointsto_split with "Hpp") as "(Hs1 & _)".
  iDestruct (typed_pointsto_split with "Hpp'") as "(Hs2 & _)".
  iEval (rewrite typed_pointsto_unseal_eq /=) in "Hs1".
  iEval (rewrite typed_pointsto_unseal_eq /=) in "Hs2".
  iDestruct "Hs1" as "[Hs1 _]". iDestruct "Hs2" as "[Hs2 _]".
  iCombine "Hs1 Hs2" gives %[Hvalid _].
  by destruct (exclusive_l (DfracOwn 1) (DfracOwn 1) Hvalid).
Qed.

(* ----- the store's heap state --------------------------------------------- *)

Definition own_registry_field (l : loc) (q : Qp) (bind : gmap P loc) : iProp Σ :=
  ∃ types_mref : loc,
    "Htypesf" ∷ l ↦{#q} types_mref ∗
    "Htypesmap" ∷ own_map types_mref (DfracOwn q) bind.

Definition own_pending_field (l : loc) (q : Qp)
    (pend : list (TId * IntegrateInput (A := A))) : iProp Σ :=
  ∃ pend_sl : slice.t,
    "Hpendf" ∷ l ↦{#q} pend_sl ∗
    "Hpend"  ∷ own_update_structs pend_sl (DfracOwn q) pend.

Definition own_pending_deletes_field (l : loc) (q : Qp) (pdel : list delete_span) : iProp Σ :=
  ∃ pdel_sl : slice.t,
    "Hpddelf" ∷ l ↦{#q} pdel_sl ∗
    "Hpddel"  ∷ own_delete_spans pdel_sl (DfracOwn q) pdel.

Definition own_deleted_set_field (l : loc) (q : Qp) : iProp Σ :=
  ∃ deletedSetVal : yjs.deletedSet.t, l ↦{#q} deletedSetVal.

(** The store's data fields: the client id and clock, the deleted-set struct
    (not modeled: no verified method reads it through the field; the delete
    set's ghost model is [own_delete_set]), the item index
    ([store.items] and the per-client run map it points to), the root registry
    ([store.types] and its name -> type-loc map), the type pool, and the two
    buffers ([store.pending], [store.pendingDeletes]) over their model lists.
    [mu] and [observers] are not here ([is_store_ref] / [own_observers]).
    The field pointers and buffer slices are existential: no spec names them,
    and no field has a predicate of its own, so a spec can only take these
    fields together ([own_store_state]). *)

(** [own_items_field l locs p]: the [items] field, the index over the
    pool's entries ([own_item_map]). *)
Definition own_items_field (l : loc) (q : Qp) (locs : gmap loc (list loc)) (p : pool) : iProp Σ :=
  ∃ items_mref : loc,
    "Hitemsf" ∷ l ↦{#q} items_mref ∗
    "Hitemmap" ∷ own_item_map items_mref (DfracOwn q) locs p.

(** [own_store_items s locs p]: the same, anchored at the store's address
    (the receiver), so a spec that needs just the item index never names
    the field path (spec-shape "Everything a spec says about a value goes
    through a model parameter"); what [wp_store__addNode] is stated
    over. *)
Definition own_store_items (s : loc) (q : Qp) (locs : gmap loc (list loc)) (p : pool) : iProp Σ :=
  own_items_field (s .[(yjs.store.t), "items"]) q locs p.

(** [own_store_fields s state]: the store's data fields (every field but
    [mu] and [observers]) at its state: the item index over the pool's
    entries and the type pool as [own_type_pool]. *)
Definition own_store_fields (s : loc) (q : Qp) (state : store_state) : iProp Σ :=
  "Hclient" ∷ (s .[(yjs.store.t), "client"]) ↦{#q} ss_client state ∗
  "Hclock" ∷ (s .[(yjs.store.t), "clock"]) ↦{#q} ss_clock state ∗
  "HdeletedSet" ∷ own_deleted_set_field (s .[(yjs.store.t), "deletedSet"]) q ∗
  "Hitems" ∷ own_store_items s q (ss_locs state) (ss_pool state) ∗
  "Hregistry" ∷ own_registry_field (s .[(yjs.store.t), "types"]) q (ss_bind state) ∗
  "Htypes" ∷ own_type_pool (DfracOwn q) (ss_locs state) (ss_pool state) ∗
  "Hpending" ∷ own_pending_field (s .[(yjs.store.t), "pending"]) q (ss_pending state) ∗
  "Hpdeletes" ∷ own_pending_deletes_field (s .[(yjs.store.t), "pendingDeletes"]) q (ss_pending_deletes state).

(** [store_invs state]: the invariants every store method preserves: the
    pure pool invariants ([pool_invs]), the registry's coherence, and every
    client's clocks gap-free from 0 ([pool_clocks_contiguous], issue #198).
    The address [NoDup] is not here; it is [own_type_pool]'s [locs_wf]. *)
Definition store_invs (state : store_state) : Prop :=
  pool_invs (ss_pool state) ∧ pool_registry_coh (ss_bind state) (ss_pool state) ∧
  pool_clocks_contiguous (ss_pool state).

(** [own_store_state s q state]: the store's data fields at [state]: every
    field of the struct but [mu] (owned by the RWMutex handle, [is_store_ref])
    and [observers] ([own_observers]), with the invariants every store
    method preserves ([store_invs]). Non-public (it holds part of the
    store's resources); the state-level stepping stones of the store
    method specs ([wp_store__GetNode_state] and its siblings) are stated
    over it until every caller moves to the public [own_store]
    (issue #219). *)
Definition own_store_state (s : loc) (q : Qp) (state : store_state) : iProp Σ :=
  "Hfields" ∷ own_store_fields s q state ∗
  "%Hinvs" ∷ ⌜store_invs state⌝.

(** The pool invariants, read off the store. *)
Lemma own_store_state_run_pool_invs (s : loc) (q : Qp) (state : store_state) :
  own_store_state s q state -∗ ⌜pool_invs (ss_pool state)⌝.
Proof.
  iIntros "(_ & %Hinvs)". iPureIntro. exact (proj1 Hinvs).
Qed.

(** The address map is aligned with the pool: read off the store. *)
Lemma own_store_state_aligned (s : loc) (q : Qp) (state : store_state) :
  own_store_state s q state -∗ ⌜locs_aligned (ss_locs state) (ss_pool state)⌝.
Proof.
  iIntros "(Hfields & _)".
  iDestruct "Hfields" as "(_ & _ & _ & _ & _ & Htypes & _ & _)".
  iDestruct "Htypes" as "(%Hlocswf & _)".
  iPureIntro. destruct Hlocswf as (Hdom & _ & Hlens). split; [exact Hdom | exact Hlens].
Qed.

(** Every run of the store is chained ([run_wf]): the heap pin of the run
    spine, read off the store. *)
Lemma own_store_state_run_wf (s : loc) (q : Qp) (state : store_state) :
  own_store_state s q state -∗ ⌜∀ r, r ∈ all_runs (ss_pool state) -> run_wf (run_items r)⌝.
Proof.
  iIntros "(Hfields & _)".
  iDestruct "Hfields" as "(_ & _ & _ & _ & _ & Htypes & _ & _)".
  iApply (own_type_pool_run_wf with "Htypes").
Qed.


(** Every registered type's document is a valid document: the yType body's
    invariant, read off the pool and off the whole store. *)
Lemma own_type_pool_arr_inv (dq : dfrac) (locs : gmap loc (list loc)) (p : pool) :
  own_type_pool dq locs p -∗
  ⌜∀ parent tm, p !! parent = Some tm -> YjsArrInvariant (tm_arr tm)⌝.
Proof.
  iIntros "(%Hlocswf & Hpool)".
  iAssert ([∗ map] parent ↦ tm ∈ p, ⌜YjsArrInvariant (tm_arr tm)⌝)%I
    with "[Hpool]" as "H".
  { iApply (big_sepM_impl with "Hpool").
    iIntros "!#" (parent tm Hp) "H".
    iDestruct "H" as (ls) "(_ & _ & %Hinv)". by iPureIntro. }
  iDestruct (big_sepM_pure with "H") as %Hall.
  iPureIntro. move=> parent tm Hp. exact (Hall parent tm Hp).
Qed.

(** Every registered type's document satisfies the array invariant, and the
    registry is coherent with the pool: read off the store. *)
Lemma own_store_state_arr_inv (s : loc) (q : Qp) (state : store_state) :
  own_store_state s q state -∗
  ⌜∀ parent tm, ss_pool state !! parent = Some tm -> YjsArrInvariant (tm_arr tm)⌝.
Proof.
  iIntros "(Hfields & _)".
  iDestruct "Hfields" as "(_ & _ & _ & _ & _ & Htypes & _ & _)".
  iApply (own_type_pool_arr_inv with "Htypes").
Qed.

Lemma own_store_state_registry_coh (s : loc) (q : Qp) (state : store_state) :
  own_store_state s q state -∗ ⌜pool_registry_coh (ss_bind state) (ss_pool state)⌝.
Proof.
  iIntros "(_ & %Hinvs)". iPureIntro. exact (proj1 (proj2 Hinvs)).
Qed.

(** Every client's clocks are gap-free: read off the store. *)
Lemma own_store_state_clocks_contiguous (s : loc) (q : Qp) (state : store_state) :
  own_store_state s q state -∗ ⌜pool_clocks_contiguous (ss_pool state)⌝.
Proof.
  iIntros "(_ & %Hinvs)". iPureIntro. exact (proj2 (proj2 Hinvs)).
Qed.

(** Borrow the [k]-th node of the type at [parent] out of a
    pool, exposing its heap struct with the id and content length the
    loop reads (the cell borrow). *)
Lemma own_type_pool_node_acc (locs : gmap loc (list loc)) (p : pool) (parent : loc)
    (ls : list loc) (tm : type_model) (k : nat) (lc : loc) (r : ItemRun) :
  locs !! parent = Some ls ->
  p !! parent = Some tm ->
  ls !! k = Some lc ->
  tm_runs tm !! k = Some r ->
  own_type_pool (DfracOwn 1) locs p -∗
  ∃ itemVal : yjs.item.t,
    "%Haccid" ∷ ⌜item_id (run_head_item r) = toYjsId itemVal.(yjs.item.id')⌝ ∗
    "#Hacccontent" ∷ is_content itemVal.(yjs.item.content') (items_string (run_items r)) ∗
    "%Haccle" ∷ ⌜length (items_string (run_items r)) = length (run_items r)⌝ ∗
    "%Haccpar" ∷ ⌜itemVal.(yjs.item.parent') = parent⌝ ∗
    "Haccval" ∷ lc ↦ itemVal ∗
    "Haccback" ∷ (lc ↦ itemVal -∗ own_type_pool (DfracOwn 1) locs p).
Proof.
  move=> Hls Hp Hlk Hrk. iIntros "(%Hlocswf & Hpool)".
  iDestruct (big_sepM_delete _ _ parent _ Hp with "Hpool") as "[Hpc Hrest]".
  iDestruct "Hpc" as (ls0) "(%Hls0 & Hyt & %Harrinv)".
  rewrite Hls in Hls0. injection Hls0 as <-.
  iDestruct "Hyt" as (yt tl) "(Hparent & Hdll & %Hlen)".
  iDestruct (own_dll_acc (DfracOwn 1) parent _ tl ls (tm_runs tm) k lc r Hlk Hrk
               with "Hdll")
    as (prev' nxt') "(%Hcl & %Hcr & %Hrun & %Hperchar & %Hclen & Hnode & Hback)".
  iDestruct "Hnode" as (itemVal olid orid)
    "(Hval & Hol & Hor & %Hinl & %Hinr & %Hid & #Hcont & %Hparf & %Hprevf & %Hnextf & %Hflags)".
  have Haccid : item_id (run_head_item r) = toYjsId itemVal.(yjs.item.id').
  { symmetry. exact Hid. }
  iExists itemVal. iFrame "Hval".
  iSplitR; first (iPureIntro; exact Haccid).
  iSplitR; first (iEval (rewrite /input_of_run /=) in "Hcont"; iExact "Hcont").
  iSplitR; first (iPureIntro; exact Hclen).
  iSplitR; first (iPureIntro; exact Hparf).
  iIntros "Hval".
  iAssert (own_item_node lc (DfracOwn 1) (input_of_run r) (run_deleted r) parent prev' nxt')
    with "[Hval Hol Hor]" as "Hnode".
  { iExists itemVal, olid, orid. iFrame "Hval Hol Hor Hcont".
    iPureIntro. split_and!;
      [exact Hinl | exact Hinr | exact Hid | exact Hparf
      | exact Hprevf | exact Hnextf | exact Hflags]. }
  iDestruct ("Hback" with "Hnode") as "Hdll".
  iSplitR; first (iPureIntro; exact Hlocswf).
  iApply big_sepM_delete; first exact Hp.
  iFrame "Hrest". iExists ls. iSplitR; first (iPureIntro; exact Hls).
  iSplitL; last (iPureIntro; exact Harrinv).
  iExists yt, tl. iFrame "Hparent Hdll". iPureIntro. exact Hlen.
Qed.

(** Borrow the [k]-th node of the type at [parent] out of the store, exposing
    its heap struct with the id and content length the delete loop reads
    ([own_type_pool_node_acc] behind the store's lift and lower). *)
Lemma own_store_state_node_acc (s : loc) (state : store_state)
    (parent : loc) (ls : list loc) (tm : type_model) (k : nat) (lc : loc) (r : ItemRun) :
  ss_locs state !! parent = Some ls ->
  ss_pool state !! parent = Some tm ->
  ls !! k = Some lc ->
  tm_runs tm !! k = Some r ->
  own_store_state s 1 state -∗
  ∃ itemVal : yjs.item.t,
    "%Haccid" ∷ ⌜item_id (run_head_item r) = toYjsId itemVal.(yjs.item.id')⌝ ∗
    "#Hacccontent" ∷ is_content itemVal.(yjs.item.content') (items_string (run_items r)) ∗
    "%Haccle" ∷ ⌜length (items_string (run_items r)) = length (run_items r)⌝ ∗
    "%Haccpar" ∷ ⌜itemVal.(yjs.item.parent') = parent⌝ ∗
    "Haccval" ∷ lc ↦ itemVal ∗
    "Haccback" ∷ (lc ↦ itemVal -∗ own_store_state s 1 state).
Proof.
  move=> Hls Hp Hlk Hrk.
  destruct state as [client0 k0 locs p bind pend pdel]. simpl in *.
  iIntros "(Hfields & %Hinvs)".
  iDestruct "Hfields" as "(Hclient & Hclock & HdeletedSet & Hitems & Hregistry & Htypes & Hpending & Hpdeletes)".
  iEval (simpl) in "Htypes".
  iDestruct (own_type_pool_node_acc locs p parent ls tm k lc r Hls Hp Hlk Hrk with "Htypes") as (itemVal) "H".
  iNamed "H".
  iExists itemVal. iFrame "Haccval".
  iSplitR; first (iPureIntro; exact Haccid).
  iSplitR; first iExact "Hacccontent".
  iSplitR; first (iPureIntro; exact Haccle).
  iSplitR; first (iPureIntro; exact Haccpar).
  iIntros "Haccval".
  iDestruct ("Haccback" with "Haccval") as "Htypes".
  iSplitL; last (iPureIntro; exact Hinvs).
  rewrite /own_store_fields /=.
  iFrame "Hclient Hclock HdeletedSet Hitems Hregistry Htypes Hpending Hpdeletes".
Qed.

(** Borrow the [k]-th node of the type at [parent] out of the
    pool with its links: [own_type_pool_node_acc] plus the neighbour
    addresses read off the address list and the flag byte read off the
    run's tombstone bit. What a cursor walk ([Text.Delete]) reads. *)
Lemma own_type_pool_node_acc_links (locs : gmap loc (list loc)) (p : pool) (parent : loc)
    (ls : list loc) (tm : type_model) (k : nat) (lc : loc) (r : ItemRun) :
  locs !! parent = Some ls ->
  p !! parent = Some tm ->
  ls !! k = Some lc ->
  tm_runs tm !! k = Some r ->
  own_type_pool (DfracOwn 1) locs p -∗
  ∃ itemVal : yjs.item.t,
    "%Haccid" ∷ ⌜item_id (run_head_item r) = toYjsId itemVal.(yjs.item.id')⌝ ∗
    "#Hacccontent" ∷ is_content itemVal.(yjs.item.content') (items_string (run_items r)) ∗
    "%Haccle" ∷ ⌜length (items_string (run_items r)) = length (run_items r)⌝ ∗
    "%Haccpar" ∷ ⌜itemVal.(yjs.item.parent') = parent⌝ ∗
    "%Haccleft" ∷ ⌜itemVal.(yjs.item.left') = loc_at ls (Z.of_nat k - 1)⌝ ∗
    "%Haccright" ∷ ⌜itemVal.(yjs.item.right') = loc_at ls (Z.of_nat k + 1)⌝ ∗
    "%Haccflags" ∷ ⌜itemVal.(yjs.item.flags') = (if run_deleted r then W8 6 else W8 2)⌝ ∗
    "Haccval" ∷ lc ↦ itemVal ∗
    "Haccback" ∷ (lc ↦ itemVal -∗ own_type_pool (DfracOwn 1) locs p).
Proof.
  move=> Hls Hp Hlk Hrk. iIntros "(%Hlocswf & Hpool)".
  iDestruct (big_sepM_delete _ _ parent _ Hp with "Hpool") as "[Hpc Hrest]".
  iDestruct "Hpc" as (ls0) "(%Hls0 & Hyt & %Harrinv)".
  rewrite Hls in Hls0. injection Hls0 as <-.
  iDestruct "Hyt" as (yt tl) "(Hparent & Hdll & %Hlen)".
  iDestruct (own_dll_acc (DfracOwn 1) parent _ tl ls (tm_runs tm) k lc r Hlk Hrk
               with "Hdll")
    as (prev' nxt') "(%Hcl & %Hcr & %Hrun & %Hperchar & %Hclen & Hnode & Hback)".
  iDestruct "Hnode" as (itemVal olid orid)
    "(Hval & Hol & Hor & %Hinl & %Hinr & %Hid & #Hcont & %Hparf & %Hprevf & %Hnextf & %Hflags)".
  have Haccid : item_id (run_head_item r) = toYjsId itemVal.(yjs.item.id').
  { symmetry. exact Hid. }
  iExists itemVal. iFrame "Hval".
  iSplitR; first (iPureIntro; exact Haccid).
  iSplitR; first (iEval (rewrite /input_of_run /=) in "Hcont"; iExact "Hcont").
  iSplitR; first (iPureIntro; exact Hclen).
  iSplitR; first (iPureIntro; exact Hparf).
  iSplitR; first (iPureIntro; rewrite Hprevf Hcl //).
  iSplitR; first (iPureIntro; rewrite Hnextf Hcr //).
  iSplitR; first (iPureIntro; exact Hflags).
  iIntros "Hval".
  iAssert (own_item_node lc (DfracOwn 1) (input_of_run r) (run_deleted r) parent prev' nxt')
    with "[Hval Hol Hor]" as "Hnode".
  { iExists itemVal, olid, orid. iFrame "Hval Hol Hor Hcont".
    iPureIntro. split_and!;
      [exact Hinl | exact Hinr | exact Hid | exact Hparf
      | exact Hprevf | exact Hnextf | exact Hflags]. }
  iDestruct ("Hback" with "Hnode") as "Hdll".
  iSplitR; first (iPureIntro; exact Hlocswf).
  iApply big_sepM_delete; first exact Hp.
  iFrame "Hrest". iExists ls. iSplitR; first (iPureIntro; exact Hls).
  iSplitL; last (iPureIntro; exact Harrinv).
  iExists yt, tl. iFrame "Hparent Hdll". iPureIntro. exact Hlen.
Qed.

(** Borrow one node of the pool whole ([own_item_node]), at any fraction. *)
Lemma own_type_pool_item_node_acc (q : Qp) (locs : gmap loc (list loc)) (p : pool)
    (parent : loc) (ls : list loc) (tm : type_model) (k : nat) (lc : loc) (r : ItemRun) :
  locs !! parent = Some ls ->
  p !! parent = Some tm ->
  ls !! k = Some lc ->
  tm_runs tm !! k = Some r ->
  own_type_pool (DfracOwn q) locs p -∗
  ∃ (prev nxt : loc),
    ⌜run_wf (run_items r)⌝ ∗ ⌜run_per_char r⌝ ∗
    ⌜length (items_string (run_items r)) = length (run_items r)⌝ ∗
    own_item_node lc (DfracOwn q) (input_of_run r) (run_deleted r) parent prev nxt ∗
    (own_item_node lc (DfracOwn q) (input_of_run r) (run_deleted r) parent prev nxt -∗
     own_type_pool (DfracOwn q) locs p).
Proof.
  move=> Hls Hp Hlk Hrk.
  iIntros "(%Hlocswf & Hpool)".
  iDestruct (big_sepM_delete _ _ parent _ Hp with "Hpool") as "[Htype Hrest]".
  iDestruct "Htype" as (ls0) "(%Hls0 & Hyt & %Harrinv)".
  rewrite Hls in Hls0. injection Hls0 as <-.
  iDestruct "Hyt" as (yt tl) "(Hparent & Hdll & %Hlen)".
  iDestruct (own_dll_acc (DfracOwn q) parent _ tl ls (tm_runs tm) k lc r Hlk Hrk with "Hdll")
    as (prev nxt) "(_ & _ & %Hrun & %Hper_char & %Hcontent_length & Hnode & Hback)".
  iExists prev, nxt. iFrame "Hnode".
  iSplitR; first done. iSplitR; first done. iSplitR; first done.
  iIntros "Hnode". iDestruct ("Hback" with "Hnode") as "Hdll".
  iSplitR; first done.
  iApply big_sepM_delete; first exact Hp.
  iFrame "Hrest". iExists ls. iSplitR; first done. iSplitL; last done.
  iExists yt, tl. iFrame "Hparent Hdll". done.
Qed.

(** The same out of the store's data fields: the borrow that exposes a
    node's origin cells, which the narrower ones above do not. *)
Lemma own_store_state_item_node_acc (s : loc) (q : Qp) (state : store_state)
    (parent : loc) (ls : list loc) (tm : type_model) (k : nat) (lc : loc) (r : ItemRun) :
  ss_locs state !! parent = Some ls ->
  ss_pool state !! parent = Some tm ->
  ls !! k = Some lc ->
  tm_runs tm !! k = Some r ->
  own_store_state s q state -∗
  ∃ (prev nxt : loc),
    ⌜run_wf (run_items r)⌝ ∗ ⌜run_per_char r⌝ ∗
    ⌜length (items_string (run_items r)) = length (run_items r)⌝ ∗
    own_item_node lc (DfracOwn q) (input_of_run r) (run_deleted r) parent prev nxt ∗
    (own_item_node lc (DfracOwn q) (input_of_run r) (run_deleted r) parent prev nxt -∗
     own_store_state s q state).
Proof.
  move=> Hls Hp Hlk Hrk.
  destruct state as [client0 clock0 locs p bind pend pdel]. simpl in *.
  iIntros "(Hfields & %Hinvs)".
  iDestruct "Hfields" as "(Hclient & Hclock & HdeletedSet & Hitems & Hregistry & Htypes & Hpending & Hpdeletes)".
  iEval (simpl) in "Htypes".
  iDestruct "Htypes" as "(%Hlocswf & Hpool)".
  iDestruct (big_sepM_delete _ _ parent _ Hp with "Hpool") as "[Htype Hrest]".
  iDestruct "Htype" as (ls0) "(%Hls0 & Hyt & %Harrinv)".
  rewrite Hls in Hls0. injection Hls0 as <-.
  iDestruct "Hyt" as (yt tl) "(Hparent & Hdll & %Hlen)".
  iDestruct (own_dll_acc (DfracOwn q) parent _ tl ls (tm_runs tm) k lc r Hlk Hrk with "Hdll")
    as (prev nxt) "(_ & _ & %Hrun & %Hper_char & %Hcontent_length & Hnode & Hback)".
  iExists prev, nxt. iFrame "Hnode".
  iSplitR; first done. iSplitR; first done. iSplitR; first done.
  iIntros "Hnode". iDestruct ("Hback" with "Hnode") as "Hdll".
  iSplitL; last done. rewrite /own_store_fields /=.
  iFrame "Hclient Hclock HdeletedSet Hitems Hregistry Hpending Hpdeletes".
  iSplitR; first done.
  iApply big_sepM_delete; first exact Hp.
  iFrame "Hrest". iExists ls. iSplitR; first done. iSplitL; last done.
  iExists yt, tl. iFrame "Hparent Hdll". done.
Qed.

(** [own_type_pool_node_acc_links] behind the store's lift and lower. *)
Lemma own_store_state_node_acc_links (s : loc) (state : store_state)
    (parent : loc) (ls : list loc) (tm : type_model) (k : nat) (lc : loc) (r : ItemRun) :
  ss_locs state !! parent = Some ls ->
  ss_pool state !! parent = Some tm ->
  ls !! k = Some lc ->
  tm_runs tm !! k = Some r ->
  own_store_state s 1 state -∗
  ∃ itemVal : yjs.item.t,
    "%Haccid" ∷ ⌜item_id (run_head_item r) = toYjsId itemVal.(yjs.item.id')⌝ ∗
    "#Hacccontent" ∷ is_content itemVal.(yjs.item.content') (items_string (run_items r)) ∗
    "%Haccle" ∷ ⌜length (items_string (run_items r)) = length (run_items r)⌝ ∗
    "%Haccpar" ∷ ⌜itemVal.(yjs.item.parent') = parent⌝ ∗
    "%Haccleft" ∷ ⌜itemVal.(yjs.item.left') = loc_at ls (Z.of_nat k - 1)⌝ ∗
    "%Haccright" ∷ ⌜itemVal.(yjs.item.right') = loc_at ls (Z.of_nat k + 1)⌝ ∗
    "%Haccflags" ∷ ⌜itemVal.(yjs.item.flags') = (if run_deleted r then W8 6 else W8 2)⌝ ∗
    "Haccval" ∷ lc ↦ itemVal ∗
    "Haccback" ∷ (lc ↦ itemVal -∗ own_store_state s 1 state).
Proof.
  move=> Hls Hp Hlk Hrk.
  destruct state as [client0 k0 locs p bind pend pdel]. simpl in *.
  iIntros "(Hfields & %Hinvs)".
  iDestruct "Hfields" as "(Hclient & Hclock & HdeletedSet & Hitems & Hregistry & Htypes & Hpending & Hpdeletes)".
  iEval (simpl) in "Htypes".
  iDestruct (own_type_pool_node_acc_links locs p parent ls tm k lc r Hls Hp Hlk Hrk with "Htypes") as (itemVal) "H".
  iNamed "H".
  iExists itemVal. iFrame "Haccval".
  iSplitR; first (iPureIntro; exact Haccid).
  iSplitR; first iExact "Hacccontent".
  iSplitR; first (iPureIntro; exact Haccle).
  iSplitR; first (iPureIntro; exact Haccpar).
  iSplitR; first (iPureIntro; exact Haccleft).
  iSplitR; first (iPureIntro; exact Haccright).
  iSplitR; first (iPureIntro; exact Haccflags).
  iIntros "Haccval".
  iDestruct ("Haccback" with "Haccval") as "Htypes".
  iSplitL; last (iPureIntro; exact Hinvs).
  rewrite /own_store_fields /=.
  iFrame "Hclient Hclock HdeletedSet Hitems Hregistry Htypes Hpending Hpdeletes".
Qed.

(** Borrow the type at [parent] out of the store as its run view, for a
    read that leaves it as it is ([yType.findPos], the [len] field). *)
Lemma own_store_state_ytype_acc (s : loc) (q : Qp) (state : store_state)
    (parent : loc) (ls : list loc) (tm : type_model) :
  ss_locs state !! parent = Some ls ->
  ss_pool state !! parent = Some tm ->
  own_store_state s q state -∗
  own_ytype parent (DfracOwn q) ls tm ∗
  (own_ytype parent (DfracOwn q) ls tm -∗ own_store_state s q state).
Proof.
  move=> Hls Hp.
  destruct state as [client0 k0 locs p bind pend pdel]. simpl in *.
  iIntros "(Hfields & %Hinvs)".
  iDestruct "Hfields" as "(Hclient & Hclock & HdeletedSet & Hitems & Hregistry & Htypes & Hpending & Hpdeletes)".
  iEval (simpl) in "Htypes".
  iDestruct "Htypes" as "(%Hlocswf & Hpool)".
  iDestruct (big_sepM_lookup_acc _ _ parent _ Hp with "Hpool") as "[Hpc Hclose]".
  iDestruct "Hpc" as (ls0) "(%Hls0 & Hyt & %Hinv)".
  rewrite Hls in Hls0. injection Hls0 as <-.
  iFrame "Hyt".
  iIntros "Hyt".
  iDestruct ("Hclose" with "[Hyt]") as "Hpool".
  { iExists ls. iFrame "Hyt". iPureIntro. split; [exact Hls | exact Hinv]. }
  iSplitL; last (iPureIntro; exact Hinvs).
  rewrite /own_store_fields /=.
  iFrame "Hclient Hclock HdeletedSet Hitems Hregistry Hpending Hpdeletes Hpool".
  by iPureIntro.
Qed.

(** The store's clock and client fields, borrowed out of the
    store: the clock may be rewritten (the store invariants say nothing
    about it; [Text.Insert] bumps it per inserted item), the client is
    read. *)
Lemma own_store_state_clock_acc (s : loc) (state : store_state) :
  own_store_state s 1 state -∗
  (s .[(yjs.store.t), "clock"]) ↦ ss_clock state ∗
  (∀ k' : w64, (s .[(yjs.store.t), "clock"]) ↦ k' -∗ own_store_state s 1 (state <| ss_clock := k' |>)).
Proof.
  destruct state as [client0 k0 locs p bind pend pdel]. simpl.
  iIntros "(Hfields & %Hinvs)".
  iDestruct "Hfields" as "(Hclient & Hclock & HdeletedSet & Hitems & Hregistry & Htypes & Hpending & Hpdeletes)".
  iFrame "Hclock".
  iIntros (k') "Hclock".
  iSplitL; last (iPureIntro; exact Hinvs).
  rewrite /own_store_fields /=.
  iFrame "Hclient Hclock HdeletedSet Hitems Hregistry Htypes Hpending Hpdeletes".
Qed.

Lemma own_store_state_client_acc (s : loc) (q : Qp) (state : store_state) :
  own_store_state s q state -∗
  (s .[(yjs.store.t), "client"]) ↦{#q} ss_client state ∗
  ((s .[(yjs.store.t), "client"]) ↦{#q} ss_client state -∗ own_store_state s q state).
Proof.
  destruct state as [client0 k0 locs p bind pend pdel]. simpl.
  iIntros "(Hfields & %Hinvs)".
  iDestruct "Hfields" as "(Hclient & Hclock & HdeletedSet & Hitems & Hregistry & Htypes & Hpending & Hpdeletes)".
  iFrame "Hclient".
  iIntros "Hclient".
  iSplitL; last (iPureIntro; exact Hinvs).
  rewrite /own_store_fields /=.
  iFrame "Hclient Hclock HdeletedSet Hitems Hregistry Htypes Hpending Hpdeletes".
Qed.

(** One id lives in one slot: two covering slots of the store's pool are
    the same slot ([pool_covers_unique] off the pool invariants). What
    lets a split helper's caller identify the node [GetNode] returned with
    the slot it holds. *)
Lemma own_store_state_covers_unique (s : loc) (q : Qp) (state : store_state) :
  own_store_state s q state -∗
  ⌜∀ (d : YjsId) (q1 q2 : loc) (k1 k2 : nat),
     pool_covers (ss_pool state) q1 k1 d ->
     pool_covers (ss_pool state) q2 k2 d ->
     q1 = q2 ∧ k1 = k2⌝.
Proof.
  iIntros "H".
  iDestruct (own_store_state_run_pool_invs with "H") as %Hrpi.
  iPureIntro. move=> d q1 q2 k1 k2 Hcov1 Hcov2.
  exact (pool_covers_unique (ss_pool state) d q1 q2 k1 k2 Hrpi Hcov1 Hcov2).
Qed.



(** ---------------------------------------------------------------------------
    Store lock = a [sync.RWMutex] (y-octo's [Arc<RwLock<DocStore>>]).

    Writers (Insert/Delete/GetOrCreateText/applyUpdate) take the write lock; the pure
    readers (String/Len) take the read lock, so concurrent reads are allowed.
    [is_store_ref] is a PERSISTENT handle built over Perennial's logically-atomic
    RWMutex ([New.proof.sync_proof.rwmutex]): a tying [inv] relates the RWMutex's
    abstract lock state to [store_inv]. The RWMutex ghost names [γrw] are hidden
    (existential) inside [is_store_ref], so [is_store_ref]'s signature is unchanged.

    Write path (this port): the write [Lock] linearizes only at [RLocked 0] (no
    readers outstanding), where it can take the WHOLE [store_inv]; [Unlock]
    returns it. So [store_lock_res] maps [RLocked _ ↦ store_inv ∗ own_wlock] and
    [Locked ↦ True]; a writer never observes [RLocked (S _)]. [own_wlock] is the
    exclusive "I hold the write lock" witness (like [own_Mutex]); it makes the
    [Unlock] proof's "not actually locked" case a clean [ghost_var] clash.
    Concurrent readers (the verified String/Len read API) only REFINE the
    [RLocked (S _)] branch to a fractional share of [store_inv]; that is a
    follow-on and does not touch these write proofs. --------------------------- *)

(** [is_type_lb γ parent S]: a persistent SUBSET (membership) lower bound on the
    type at [parent] — [S ⊆] its current item set (of full [YjsItem]s) — AND the
    registration witness (the key [parent] exists in the store's auth). [Insert]
    combines it with [store_inv]'s [Hseq] (auth) under the lock to (a) learn
    [parent ∈ dom types] and extract its DLL, and (b) grow the lower bound. Each
    [x ∈ S] is thereby pinned to a genuine document item, so the sorted [S]
    yields a [sublist] (hence string) lower bound. *)
Definition is_type_lb (γ : gname) (parent : loc) (S : gset (YjsItem A)) : iProp Σ :=
  own γ (◯ {[ parent := S ]} : seqUR).

(* ----- the observers (issue #198 Part II) ------------------------------- *)

Local Notation snapshot := (list (YjsItem A * bool)).

(** [own_observed γo s]: one half of observer [γo]'s token: the snapshot the
    observer was last told. The store's half sits in the registry
    ([own_observer_registry]), the application's wherever it keeps its state;
    a callback moves both to the snapshot it was told. *)
Definition own_observed (γo : gname) (s : snapshot) : iProp Σ := ghost_var γo (1/2) s.

(** [own_observed_share γo q s]: the registry's share of observer [γo]'s
    token, at the registry's fraction [q] (issue #219 M4): the registry's
    half of the [ghost_var] splits with the registry, so a reader's
    fraction of the store carries [q/2] of each token while the
    application's half (the other [1/2], [own_observed]) stays whole. At
    [q = 1] this is exactly [own_observed]. *)
Definition own_observed_share (γo : gname) (q : Qp) (s : snapshot) : iProp Σ :=
  ghost_var γo (q / 2) s.

(** [is_text_snapshot γs γh name s]: what a read of root [name] certifies
    about the snapshot [s] (what [Text.CodeUnits] and [Poll] say), over the
    store's witnesses alone so that it can sit inside the store's lock: the
    root is bound, its items are known to the store, its tombstoned ids are
    in the store's delete set, [s] is a valid document, and it holds every
    insert into [name] that a history prefix of this replica delivered.
    Minted by the writer when it notifies; persistent. Never mentions
    [is_Text], whose [is_store_ref] would contain this predicate (a cycle); an
    application pairs it with its own handle. *)
Definition is_text_snapshot (γs : store_names) (γh : history_names) (name : P) (s : snapshot) : iProp Σ :=
  ∃ (parent : loc) (c : ClientId) (h : list Ev),
    "#Hsnapshot_bind" ∷ is_type_binding γs.(sn_types) name parent ∗
    "#Hsnapshot_items" ∷ is_type_lb γs.(sn_seq) parent (list_to_set s.*1) ∗
    "#Hsnapshot_client" ∷ is_store_client γs c ∗
    "#Hsnapshot_history" ∷ is_history_lb γh c h ∗
    "#Hsnapshot_deleted" ∷ is_delete_set_lb γs (snapshot_deleted_ids s) ∗
    "%Hsnapshot_invariant" ∷ ⌜YjsArrInvariant s.*1⌝ ∗
    "%Hsnapshot_reflected" ∷ ⌜history_reflected h name s⌝.

#[global] Instance is_text_snapshot_persistent γs γh name s : Persistent (is_text_snapshot γs γh name s).
Proof. rewrite /is_text_snapshot. apply _. Qed.

(** [is_text_callback γs γh name cb γo]: the contract of a callback registered
    on root [name] with token [γo] ([Text.Observe]): told the delta from the
    snapshot it last saw (its token) to the current one, certified
    ([is_text_snapshot]) and reached by growth ([snapshot_grows_to]), it gives
    the delta's slice back with its token moved to the current snapshot.
    Persistent: the store calls it at the end of every transaction that
    changed [name] ([store.notify]). *)
Definition is_text_callback (γs : store_names) (γh : history_names) (name : P)
    (cb : func.t) (γo : gname) : iProp Σ :=
  ∀ (sl : slice.t) (dq : dfrac) (observed current : snapshot),
    {{{ own_observed γo observed ∗ own_delta sl dq (text_delta observed current) ∗
        ⌜snapshot_grows_to observed current⌝ ∗ is_text_snapshot γs γh name current }}}
      #cb #sl
    {{{ RET #(); own_observed γo current ∗ own_delta sl dq (text_delta observed current) }}}.

#[global] Instance is_text_callback_persistent γs γh name cb γo : Persistent (is_text_callback γs γh name cb γo).
Proof. rewrite /is_text_callback. apply _. Qed.

(** [is_text_observed γs name γo]: [γo] is a registered observer of root
    [name], forever (the registry only grows). What an application keeps to
    find its token's other half inside a transaction
    ([own_transaction_observed_agree]). *)
Definition is_text_observed (γs : store_names) (name : P) (γo : gname) : iProp Σ :=
  own γs.(sn_observers) (◯ {[(γo, name)]} : observersUR).

#[global] Instance is_text_observed_persistent γs name γo : Persistent (is_text_observed γs name γo).
Proof. rewrite /is_text_observed. apply _. Qed.

(** The registry's shape: per registered type (by address), its root name
    and its observers' tokens; [registered_tokens] is the set of (token,
    name) pairs the authority holds. *)
Definition registered_tokens (registered : gmap loc (P * list gname)) : gset (gname * P) :=
  list_to_set (mjoin ((λ e : loc * (P * list gname), (λ γo, (γo, e.2.1)) <$> e.2.2) <$> map_to_list registered)).

(** [own_type_observers γs γh name told cbs_sl γos]: the observers of root
    [name] registered in the callback slice at [cbs_sl], their tokens [γos]
    in the slice's order: per callback its contract and the store's half of
    its token, every one told everything up to the snapshot [told]. *)
Definition own_type_observers (γs : store_names) (γh : history_names) (name : P)
    (q : Qp) (told : snapshot) (cbs_sl : slice.t) (γos : list gname) : iProp Σ :=
  ∃ (cbs : list func.t),
    "Hentry_slice" ∷ cbs_sl ↦*{#q} cbs ∗
    "Hentry_cap" ∷ own_slice_cap func.t cbs_sl (DfracOwn q) ∗
    "Hentry_callbacks" ∷ ([∗ list] cb; γo ∈ cbs; γos,
       is_text_callback γs γh name cb γo ∗ own_observed_share γo q told).

(** [own_observer_registry observers_mref γs γh m deleted]: the store's
    observers, every one told everything up to its type's snapshot at
    [(m, deleted)]: the contents of the [observers] map at [observers_mref]
    (the field itself is [own_observers]'s), per registered type (by
    address, bound to its root name) its observers ([own_type_observers]) at
    that snapshot; the registered tokens' authority. Held, through
    [own_observers], by the lock between transactions ([tie_body]) beside
    the data at the data's state, and by the writer during one
    ([own_transaction]) at the transaction's start state, until
    [store.notify] moves it. *)
Definition own_observer_registry (observers_mref : loc) (γs : store_names) (γh : history_names)
    (q : Qp) (m : DocModel) (deleted : gset YjsId) : iProp Σ :=
  ∃ (registry : gmap loc slice.t) (registered : gmap loc (P * list gname)),
    "Hobserversmap" ∷ own_map observers_mref (DfracOwn q) registry ∗
    "Hobserversauth" ∷ own γs.(sn_observers) (●{#q} registered_tokens registered : observersUR) ∗
    "Hregagree" ∷ own γs.(sn_observers_agree)
       (to_frac_agree q (registered : leibnizO registered_entries)) ∗
    "#Hregistered_bind" ∷ ([∗ map] parent ↦ entry ∈ registered,
       is_type_binding γs.(sn_types) entry.1 parent) ∗
    "Hobservers" ∷ ([∗ map] parent ↦ cbs_sl; entry ∈ registry; registered,
       own_type_observers γs γh entry.1 q (type_snapshot m deleted entry.1) cbs_sl entry.2).

(** [store_of_ref ref]: the address of the store embedded in the [storeRef]
    at [ref] (yjs/store.go: [storeRef] is y-octo's [StoreRef =
    Arc<RwLock<DocStore>>], the store held by value next to the lock, issue
    #219). A pure field-reference computation; every store predicate below
    is stated at this address. *)
Definition store_of_ref (ref : loc) : loc := ref .[(yjs.storeRef.t), "store"].

(** The exclusive write-lock witness (mirrors [own_Mutex]). *)
Definition own_wlock (γs : store_names) : iProp Σ :=
  ghost_var γs.(sn_wl) 1 ().

(** Fractional agreement on the store's whole cell state between a
    reader's share and the lock invariant (issue #219 M4): what lets the
    two recombine at [runlock] although the heap fractions alone cannot
    pin every component (an update struct with a nil parent name does not
    determine its type tag, so the pending buffer is not heap-determined).
    A mutating method moves it with the state (full fraction,
    [state_frag_update]). *)
Definition state_frag (γs : store_names) (q : Qp) (state : store_state) : iProp Σ :=
  own γs.(sn_state_agree) (to_frac_agree q (state : leibnizO store_state)).

Lemma state_frag_split (γs : store_names) (q1 q2 : Qp) (state : store_state) :
  state_frag γs (q1 + q2) state ⊣⊢ state_frag γs q1 state ∗ state_frag γs q2 state.
Proof. rewrite /state_frag -own_op -frac_agree_op //. Qed.

Lemma state_frag_agree (γs : store_names) (q1 q2 : Qp) (state1 state2 : store_state) :
  state_frag γs q1 state1 -∗ state_frag γs q2 state2 -∗ ⌜state1 = state2⌝.
Proof.
  iIntros "H1 H2". iCombine "H1 H2" gives %Hv.
  iPureIntro. by apply frac_agree_op_valid_L in Hv as [_ Heq].
Qed.

Lemma state_frag_update (γs : store_names) (state' state : store_state) :
  state_frag γs 1 state ==∗ state_frag γs 1 state'.
Proof.
  iIntros "H". iMod (own_update with "H") as "$"; last done.
  apply cmra_update_exclusive. done.
Qed.

(** The observer registry's agreement moves with the writer, like
    [state_frag_update]: registering a callback ([Text.Observe]) holds
    the whole fraction. *)
Lemma observers_agree_update (γs : store_names) (v' v : registered_entries) :
  own γs.(sn_observers_agree) (to_frac_agree 1 (v : leibnizO registered_entries)) ==∗
  own γs.(sn_observers_agree) (to_frac_agree 1 (v' : leibnizO registered_entries)).
Proof.
  iIntros "H". iMod (own_update with "H") as "$"; last done.
  apply cmra_update_exclusive. done.
Qed.

Definition storeN : namespace := nroot .@ "yjs_store".

(* ----- the update observers (issue #131) --------------------------------- *)

(** The Go encoder value [encoder] meets the abstract [encode]: on any
    struct slice and any slice of id spans, the two parts of an update (its
    structs and its delete set), it returns a fresh byte slice holding the
    encoding of the batch and of the id set the two slices denote, and leaves
    both as they were. The encoder is trusted code (yjs/codec.go, outside the
    verified core), so this is a hypothesis of whoever registers an update
    observer ([wp_Doc__ObserveUpdate]). *)
Definition encoder_spec
    (encode : list (TId * IntegrateInput (A := A)) -> gset YjsId -> list u8)
    (encoder : func.t) : iProp Σ :=
  □ (∀ (structs_slice deletes_slice : slice.t) (dq dq_deletes : dfrac)
       (structs : list (TId * IntegrateInput (A := A))) (deleted : gset YjsId),
      {{{ own_update_structs structs_slice dq structs ∗
          own_id_spans deletes_slice dq_deletes deleted }}}
        #encoder #structs_slice #deletes_slice
      {{{ (bytes_slice : slice.t), RET #bytes_slice;
          own_update_structs structs_slice dq structs ∗
          own_id_spans deletes_slice dq_deletes deleted ∗
          bytes_slice ↦* encode structs deleted ∗ own_slice_cap w8 bytes_slice (DfracOwn 1) }}}).

(** [own_emitted_update may_insert γh encode update_slice structs deleted
    origin]: what an update observer is called with (issue #131), for a
    transaction of origin [origin] on a document whose insert rule is
    [may_insert]: the byte slice [update_slice] holds the encoding of a
    batch [structs] and a delete set [deleted], and the callee owns it; the
    characters of the batch are well formed ([update_wf]) and the update is
    certified ([is_update_certified]), so it can be sent; and every code
    unit of the batch is one the rule allows for [origin]. *)
Definition own_emitted_update (may_insert : go_string -> w16 -> Prop) (γh : history_names)
    (encode : list (TId * IntegrateInput (A := A)) -> gset YjsId -> list u8)
    (update_slice : slice.t)
    (structs : list (TId * IntegrateInput (A := A))) (deleted : gset YjsId)
    (origin : go_string) : iProp Σ :=
  "Hupdate" ∷ update_slice ↦* encode structs deleted ∗
  "Hupdate_cap" ∷ own_slice_cap w8 update_slice (DfracOwn 1) ∗
  "%Hupdate_wf" ∷ ⌜update_wf (expand_inputs structs)⌝ ∗
  "#Hupdate_certified" ∷ is_update_certified γh (expand_inputs structs) deleted ∗
  "%Hupdate_units" ∷ ⌜structs_units_allowed (may_insert origin) structs⌝.

(** [is_update_callback may_insert γh encode callback]: the contract of a
    callback registered with [Doc.ObserveUpdate] and the encoder [encode],
    on a document whose insert rule is [may_insert]. The store calls it at
    the end of a transaction that integrated or deleted something, with the
    transaction's update and origin ([own_emitted_update]). It owes
    nothing back. Persistent: the store keeps the callback and calls it for
    every such transaction. The callback's own resources are not here: it
    reaches them through a lock or an invariant of its own, as the
    callbacks of [Text.Observe] do. *)
Definition is_update_callback (may_insert : go_string -> w16 -> Prop) (γh : history_names)
    (encode : list (TId * IntegrateInput (A := A)) -> gset YjsId -> list u8)
    (callback : func.t) : iProp Σ :=
  ∀ (update_slice : slice.t) (structs : list (TId * IntegrateInput (A := A)))
    (deleted : gset YjsId) (origin : go_string),
    {{{ own_emitted_update may_insert γh encode update_slice structs deleted origin }}}
      #callback #update_slice #origin
    {{{ RET #(); True }}}.

(** [is_update_observer may_insert γh observer]: one registration of
    [Doc.ObserveUpdate] on a document whose insert rule is [may_insert]:
    its encoder meets some abstract [encode] ([encoder_spec]), its callback
    meets [is_update_callback] for that [encode] and that rule, and the
    global history's invariant, which the store needs to certify the update
    it hands over. Persistent. *)
Definition is_update_observer (may_insert : go_string -> w16 -> Prop) (γh : history_names)
    (observer : yjs.updateObserver.t) : iProp Σ :=
  ∃ (encode : list (TId * IntegrateInput (A := A)) -> gset YjsId -> list u8),
    "#Hobserver_history" ∷ is_history (A := A) (P := P) γh ∗
    "#Hobserver_encoder" ∷ encoder_spec encode observer.(yjs.updateObserver.encode') ∗
    "#Hobserver_callback" ∷ is_update_callback may_insert γh encode observer.(yjs.updateObserver.callback').

(** [own_store_update_observers s_loc γs γh q]: the store's [updateObservers]
    field and the slice it holds, every registration with its contract
    ([is_update_observer]) for the document's insert rule
    ([sn_may_insert]). Part of [own_observers]. *)
Definition own_store_update_observers (s_loc : loc) (γs : store_names) (γh : history_names)
    (q : Qp) : iProp Σ :=
  ∃ (observers_slice : slice.t) (observers : list yjs.updateObserver.t),
    "Hupdate_observers_field" ∷ (s_loc .[(yjs.store.t), "updateObservers"]) ↦{#q} observers_slice ∗
    "Hupdate_observers_slice" ∷ observers_slice ↦*{#q} observers ∗
    "Hupdate_observers_cap" ∷ own_slice_cap yjs.updateObserver.t observers_slice (DfracOwn q) ∗
    "#Hupdate_observers_specs" ∷
      ([∗ list] observer ∈ observers, is_update_observer γs.(sn_may_insert) γh observer).

(** [own_observers s γs γh m0 deleted0]: the store's [observers] field and
    the map it holds, every registered observer told everything up to its
    type's snapshot at [(m0, deleted0)], and the store's update observers
    ([own_store_update_observers]). The observers' half of [own_store];
    beside the data in the lock body at the data's state, and in
    [own_transaction] at the state the transaction started from. *)
Definition own_observers (s_loc : loc) (γs : store_names) (γh : history_names)
    (q : Qp) (m0 : DocModel) (deleted0 : gset YjsId) : iProp Σ :=
  ∃ (observers_mref : loc),
    "Hobserversf" ∷ (s_loc .[(yjs.store.t), "observers"]) ↦{#q} observers_mref ∗
    "Hregistry" ∷ own_observer_registry observers_mref γs γh q m0 deleted0 ∗
    "Hupdate_observers" ∷ own_store_update_observers s_loc γs γh q.


#[global] Instance own_wlock_timeless γs : Timeless (own_wlock γs).
Proof. apply _. Qed.

#[global] Instance is_type_lb_persistent γ parent S : Persistent (is_type_lb γ parent S).
Proof. apply _. Qed.

(* ----- name-keyed public witnesses + the cohesive store-state predicate --- *)

(** [is_root_lb γs name S]: the name-keyed monotone content lower bound,
    i.e. the loc-keyed [is_type_lb] lifted through the persistent binding:
    [S] is a subset of the item set of the root named [name], now and at all
    future times (the item-set authority is grow-only). This is the "how the
    store grew" certificate [applyUpdate] hands back per delivered root. *)
Definition is_root_lb (γs : store_names) (name : P) (S : gset (YjsItem A)) : iProp Σ :=
  ∃ p : loc, is_type_binding γs.(sn_types) name p ∗ is_type_lb γs.(sn_seq) p S.

#[global] Instance is_root_lb_persistent γs name S : Persistent (is_root_lb γs name S).
Proof. apply _. Qed.

(** [is_applied_root_lb γs applied m]: one monotone content certificate per
    applied wire item (issue #97 names the [applyUpdate] postcondition). Each
    applied tagged input targets a root [RootId name], and [name]'s full item
    set in the post-delivery model [m] is a lower bound of the store's grow-only
    content for that root. This is what [applyUpdate] hands back so the caller
    learns "the store now contains at least this" per delivered root. *)
Definition is_applied_root_lb (γs : store_names)
    (applied : list (TId * IntegrateInput (A := A))) (m : DocModel) : iProp Σ :=
  [∗ list] typedInput ∈ applied, ∃ name : P, ⌜typedInput.1 = RootId name⌝ ∗
    is_root_lb γs name (list_to_set (doc_model_get m typedInput.1)).

#[global] Instance is_applied_root_lb_persistent γs applied m :
  Persistent (is_applied_root_lb γs applied m).
Proof. rewrite /is_applied_root_lb. apply _. Qed.

(** [is_applied_certs γs applied deleted m]: what applying an update with the
    delete set [deleted] leaves behind: for the wire items [applied] that
    were integrated, the root content certificates ([is_applied_root_lb])
    and the fact that every applied char is in the model [m] under its root;
    for the delete set, the promise that no read shows a character it names
    ([is_delete_set_lb], issue #133). The postcondition of [applyUpdate],
    [Doc.ApplySyncUpdate] and [Doc.ApplyEncodedUpdate]. *)
Definition is_applied_certs (γs : store_names)
    (applied : list (TId * IntegrateInput (A := A))) (deleted : gset YjsId) (m : DocModel) : iProp Σ :=
  is_applied_root_lb γs applied m ∗
  ⌜∀ x, x ∈ expand_inputs applied -> ∃ it, item_id it = in_id x.2 ∧ it ∈ doc_model_get m x.1⌝ ∗
  is_delete_set_lb γs deleted.

#[global] Instance is_applied_certs_persistent γs applied deleted m :
  Persistent (is_applied_certs γs applied deleted m).
Proof. rewrite /is_applied_certs. apply _. Qed.

(** [own_store_data_when deletes_applied s γs γh c h m pend deleted]: the body
    of [own_store_data] below, which is its [true] case. The [false] case is
    the store inside [Transaction.applyUpdate], between the integration of
    the received structs and the application of the deletions: a character
    that was just integrated may still be live though the buffer holds its
    deletion ([own_delete_set]). *)
Definition own_store_data_when (deletes_applied : bool)
    (s_loc : loc) (γs : store_names) (γh : history_names)
    (c : ClientId) (h : list Ev) (m : DocModel)
    (pend : list (TId * IntegrateInput (A := A))) (deleted : gset YjsId) : iProp Σ :=
  ∃ (client k : w64) (pdel : list delete_span)
    (locs : gmap loc (list loc)) (p : pool) (bind : gmap P loc) (acc : gset YjsId),
    "%Hclientc" ∷ ⌜uint.nat client = c⌝ ∗
    "#Hclientpin" ∷ is_store_client γs c ∗
    "Hstate" ∷ own_store_state s_loc 1 (MkStoreState client k locs p bind pend pdel) ∗
    "#Hbuffercert" ∷ is_update_certified γh (expand_inputs pend) (delete_batch_ids pdel) ∗
    "%Hpendroot" ∷ ⌜is_pending_rooted pend⌝ ∗
    "%Hpendbnd" ∷ ⌜∀ typedInput : TId * IntegrateInput (A := A), typedInput ∈ pend ->
                    (Z.of_nat (clock (in_id typedInput.2)) + Z.of_nat (length (in_content typedInput.2)) < 2^64)%Z⌝ ∗
    "Hseq"    ∷ own γs.(sn_seq) (● ((λ tm, (list_to_set (tm_arr tm) : gset (YjsItem A))) <$> p) : seqUR) ∗
    "HtypesAuth" ∷ ghost_map_auth γs.(sn_types) 1 bind ∗
    "#Hbinds" ∷ ([∗ map] name ↦ q ∈ bind, is_type_binding γs.(sn_types) name q) ∗
    "Hhist"   ∷ own_client_history γh c h ∗
    "%Hregmodel" ∷ ⌜pool_registry_models m bind p⌝ ∗
    "%Hhcoh"  ∷ ⌜history_state_coh h m⌝ ∗
    "%Hctr"   ∷ ⌜pool_next_clock p c (uint.nat k)⌝ ∗
    (* no-loss accepted-id layer: matches [own_replica_history] *)
    "Hacc" ∷ own γs.(sn_accepted) (● acc : accUR) ∗
    "Hdelete_set" ∷ own_delete_set γs m (all_runs p) (delete_batch_ids pdel) deletes_applied ∗
    (* the reader/invariant agreement on the whole cell state (issue #219
       M4): carried at full fraction by the writer so a mutating method can
       move it with the state ([state_frag_update]); a reader's fraction of
       [own_store_core] holds the share that pins its view to the lock
       invariant's *)
    "Hstate_agree" ∷ state_frag γs 1 (MkStoreState client k locs p bind pend pdel) ∗
    "%Hacccoh" ∷ ⌜accepted_coh acc h pend⌝ ∗
    (* the exact tombstone state (issue #198 Part II): [deleted] is the set
       of tombstoned char ids of the pool, which are the ids of the ghost
       delete set that are in the document; a type's snapshot is then a function of the public
       model, [type_snapshot m deleted name] *)
    "%Hdeleted" ∷ ⌜deleted = pool_tombstoned p⌝.

(** [own_store_data s γs γh c h m pend]: the WHOLE lock-protected store state, as
    one exclusive predicate over its public model: this replica is client
    [c] with ghost op history [h], whose replayed doc model is [m], and
    [pend] buffered wire items. Everything else (the state
    [own_store_state] with its addresses and pool, [bind], [pdel], the local
    clock) is existential. [store_inv] is exactly its model-existential closure
    ([store_inv_own_store_data] below), so the write lock hands out [own_store_data]
    ([wp_Store__wlock]) and takes it back ([wp_Store__wunlock]); every spec
    over store state is stated [own_store_data] in, [own_store_data] out.

    The pool invariants and the registry coherence live inside
    [own_store_state]. *)
Definition own_store_data (s_loc : loc) (γs : store_names) (γh : history_names)
    (c : ClientId) (h : list Ev) (m : DocModel)
    (pend : list (TId * IntegrateInput (A := A))) (deleted : gset YjsId) : iProp Σ :=
  own_store_data_when true s_loc γs γh c h m pend deleted.

(* ----- the issue #219 split of the store's data ------------------------- *)

(** [own_store_core s γs state ds]: the half of [own_store_data] that every
    store method preserves (docs/plan-issue-219-store-lock.md, section 3):
    the data fields at the cell model [state] with the pure [store_invs]
    ([own_store_state]), the client pin, the item-set authority at exactly
    the pool's item sets, the registry authority at exactly [ss_bind] with
    its persistent binding witnesses, and the delete-set authority at [ds]
    whose ids are exactly those of the pool's tombstoned characters and of
    characters that are not in the pool ([delete_set_matches]). The delete
    set's coherence with the doc model, which mentions the model, is
    [own_replica_history]'s. *)
Definition own_store_core (s_loc : loc) (γs : store_names) (q : Qp)
    (state : store_state) (ds : gset YjsId) : iProp Σ :=
  "Hstate" ∷ own_store_state s_loc q state ∗
  "#Hclientpin" ∷ is_store_client γs (uint.nat (ss_client state)) ∗
  "Hseq" ∷ own γs.(sn_seq) (●{#q} ((λ tm, (list_to_set (tm_arr tm) : gset (YjsItem A))) <$> ss_pool state) : seqUR) ∗
  "HtypesAuth" ∷ ghost_map_auth γs.(sn_types) q (ss_bind state) ∗
  "#Hbinds" ∷ ([∗ map] name ↦ tloc ∈ ss_bind state, is_type_binding γs.(sn_types) name tloc) ∗
  "Hdelete_set_auth" ∷ own γs.(sn_delete_set) (●{#q} ds : accUR) ∗
  "Hstate_agree" ∷ state_frag γs q state ∗
  "%Hds_matches" ∷ ⌜delete_set_matches ds ∅ (all_runs (ss_pool state))⌝.

(** [own_replica_history γs γh c h m state ds]: the half of [own_store_data]
    that only the lock's holder re-establishes before release, over the
    public doc model [m]: the client's ghost operation history with its
    coherences (the replayed model is [m], and [m] is the registry-replayed
    model of the state's pool), the clock-counter tie (every run of client
    [c] sits below the clock field, which [Integrate] breaks until the
    caller bumps the field), the accepted set with its no-loss coherence,
    the certificate of the two buffers, the waiting structs and the waiting
    deletions ([is_update_certified], issue #133), and the delete set's
    coherence with the document and the waiting deletions
    ([delete_set_coh]). What the redesigned lock invariant will hold beside
    [own_store_core] (issue #219). *)
Definition own_replica_history (γs : store_names) (γh : history_names)
    (c : ClientId) (h : list Ev) (m : DocModel)
    (state : store_state) (ds : gset YjsId) : iProp Σ :=
  ∃ (acc : gset YjsId),
    "%Hclient_is" ∷ ⌜uint.nat (ss_client state) = c⌝ ∗
    "Hhist" ∷ own_client_history γh c h ∗
    "%Hhcoh" ∷ ⌜history_state_coh h m⌝ ∗
    "%Hregmodel" ∷ ⌜pool_registry_models m (ss_bind state) (ss_pool state)⌝ ∗
    "%Hctr" ∷ ⌜pool_next_clock (ss_pool state) c (uint.nat (ss_clock state))⌝ ∗
    "#Hbuffercert" ∷ is_update_certified γh (expand_inputs (ss_pending state))
                      (delete_batch_ids (ss_pending_deletes state)) ∗
    "%Hpendroot" ∷ ⌜is_pending_rooted (ss_pending state)⌝ ∗
    "%Hpendbnd" ∷ ⌜∀ typedInput : TId * IntegrateInput (A := A), typedInput ∈ ss_pending state ->
                    (Z.of_nat (clock (in_id typedInput.2)) + Z.of_nat (length (in_content typedInput.2)) < 2^64)%Z⌝ ∗
    "Hacc" ∷ own γs.(sn_accepted) (● acc : accUR) ∗
    "%Hacccoh" ∷ ⌜accepted_coh acc h (ss_pending state)⌝ ∗
    "%Hds_coh" ∷ ⌜delete_set_coh ds m (delete_batch_ids (ss_pending_deletes state))⌝.

#[global] Instance own_store_core_timeless s_loc γs q state ds :
  Timeless (own_store_core s_loc γs q state ds).
Proof. rewrite /own_store_core. apply _. Qed.

#[global] Instance own_replica_history_timeless γs γh c h m state ds :
  Timeless (own_replica_history γs γh c h m state ds).
Proof. rewrite /own_replica_history /is_pending_certified /is_update_item. apply _. Qed.

(** [own_store s γs γh state ds m0 deleted0]: THE public predicate of the
    store (issue #219): every field of the lock-free struct at the cell
    state [state], with exactly the invariants every store method
    preserves ([own_store_core]: [store_invs], the client pin, the
    item-set, registry and delete-set authorities with the tombstone
    clause), and the observers told everything up to [(m0, deleted0)].
    The observers' state is a free parameter: no store method tells them
    anything, catching them up is the transaction's business
    ([store.notify] at its end) and their coincidence with the data is
    the lock invariant's clause, never a store method's obligation. *)
Definition own_store (s_loc : loc) (γs : store_names) (γh : history_names)
    (q : Qp) (state : store_state) (ds : gset YjsId)
    (m0 : DocModel) (deleted0 : gset YjsId) : iProp Σ :=
  "Hcore" ∷ own_store_core s_loc γs q state ds ∗
  "Hobservers" ∷ own_observers s_loc γs γh q m0 deleted0.


(** The split: [own_store_data] is exactly [own_store_core] beside
    [own_replica_history], at a shared cell state tied to the public
    [(pend, deleted)] by [state_pending_tombstoned]. The
    two sides of the issue #219 redesign: the core is what the store's
    methods will take and return whole, the replica history is what the
    lock invariant will demand back at release. *)
Lemma own_store_data_core_replica_history (s_loc : loc) (γs : store_names) (γh : history_names)
    (c : ClientId) (h : list Ev) (m : DocModel)
    (pend : list (TId * IntegrateInput (A := A))) (deleted : gset YjsId) :
  own_store_data s_loc γs γh c h m pend deleted ⊣⊢
  ∃ (state : store_state) (ds : gset YjsId),
    ⌜state_pending_tombstoned state pend deleted⌝ ∗
    own_store_core s_loc γs 1 state ds ∗ own_replica_history γs γh c h m state ds.
Proof.
  iSplit.
  - iIntros "Hdata". iNamed "Hdata".
    iDestruct "Hdelete_set" as (ds) "(Hdelete_set_auth & %Hds_coh & %Hds_matches)".
    iExists (MkStoreState client k locs p bind pend pdel), ds.
    iSplitR; first (iPureIntro; split; [done | exact Hdeleted]).
    rewrite /own_store_core /own_replica_history /= Hclientc.
    iFrame "Hstate Hclientpin Hseq HtypesAuth Hbinds Hdelete_set_auth Hstate_agree".
    iSplitR; first (iPureIntro; exact Hds_matches).
    iExists acc.
    iFrame "Hhist Hbuffercert Hacc".
    iPureIntro.
    split_and!; [done | exact Hhcoh | exact Hregmodel | exact Hctr
                | exact Hpendroot | exact Hpendbnd | exact Hacccoh | exact Hds_coh].
  - iIntros "Hsplit".
    iDestruct "Hsplit" as (state ds) "(%Hface & Hcore & Hreplica_history)".
    destruct Hface as [Hpend Hdeleted].
    iNamed "Hcore". iNamed "Hreplica_history".
    destruct state as [client k locs p bind pend' pdel]. simpl in *. subst pend'.
    iExists client, k, pdel, locs, p, bind, acc.
    rewrite Hclient_is.
    iFrame "Hstate Hclientpin Hseq HtypesAuth Hbinds Hhist Hacc Hbuffercert Hstate_agree".
    iSplitR; first done.
    iSplitR; first (iPureIntro; exact Hpendroot).
    iSplitR; first (iPureIntro; exact Hpendbnd).
    iSplitR; first (iPureIntro; exact Hregmodel).
    iSplitR; first (iPureIntro; exact Hhcoh).
    iSplitR; first (iPureIntro; exact Hctr).
    iSplitL "Hdelete_set_auth".
    { iExists ds. iFrame "Hdelete_set_auth". iPureIntro.
      split; [exact Hds_coh | exact Hds_matches]. }
    iPureIntro. split; [exact Hacccoh | exact Hdeleted].
Qed.

(** The two single-wand corollaries of the split, what the lock wrappers'
    callers convert with while the consumers still speak
    [own_store_data] (issue #219, M1): build the data from the halves at
    the state's own pending buffer and tombstones, and split it back. *)
Lemma own_store_data_build (s_loc : loc) (γs : store_names) (γh : history_names)
    (c : ClientId) (h : list Ev) (m : DocModel)
    (state : store_state) (ds : gset YjsId) :
  own_store_core s_loc γs 1 state ds -∗
  own_replica_history γs γh c h m state ds -∗
  own_store_data s_loc γs γh c h m (ss_pending state) (pool_tombstoned (ss_pool state)).
Proof.
  iIntros "Hcore Hreplica_history".
  iApply own_store_data_core_replica_history.
  iExists state, ds. iFrame "Hcore Hreplica_history".
  iPureIntro. split; reflexivity.
Qed.

Lemma own_store_data_split (s_loc : loc) (γs : store_names) (γh : history_names)
    (c : ClientId) (h : list Ev) (m : DocModel)
    (pend : list (TId * IntegrateInput (A := A))) (deleted : gset YjsId) :
  own_store_data s_loc γs γh c h m pend deleted -∗
  ∃ (state : store_state) (ds : gset YjsId),
    ⌜state_pending_tombstoned state pend deleted⌝ ∗
    own_store_core s_loc γs 1 state ds ∗ own_replica_history γs γh c h m state ds.
Proof. rewrite own_store_data_core_replica_history. auto. Qed.

(** The registry coherence read off the core, without opening it: every
    bound name's type is in the pool, bindings are injective, every type
    is bound ([pool_registry_coh], a [store_invs] component inside
    [own_store_state]). What a lock holder keeps of the entry state to
    transport the replica history's coherence across a registry-growing
    call. *)
Lemma own_store_core_registry_coh (s_loc : loc) (γs : store_names)
    (qf : Qp) (state : store_state) (ds : gset YjsId) :
  own_store_core s_loc γs qf state ds -∗
  ⌜pool_registry_coh (ss_bind state) (ss_pool state)⌝.
Proof.
  iIntros "Hcore". iNamed "Hcore".
  iApply (own_store_state_registry_coh with "Hstate").
Qed.

(** What a read says about deletions, off the public store at any fraction:
    the deleted tags of the type at [parent] are membership in the store's
    delete set, which has the ids [known] that the reader knew deleted
    ([is_text_deletions]). *)
Lemma own_store_text_deletions (s_loc : loc) (γs : store_names) (γh : history_names)
    (qf : Qp) (state : store_state) (ds : gset YjsId)
    (m0 : DocModel) (deleted0 known : gset YjsId) (parent : loc) (tm : type_model) :
  ss_pool state !! parent = Some tm ->
  is_delete_set_lb γs known -∗
  own_store s_loc γs γh qf state ds m0 deleted0 ==∗
  own_store s_loc γs γh qf state ds m0 deleted0 ∗
  is_text_deletions γs known (runs_model (tm_runs tm)).
Proof.
  iIntros (Hp) "#Hknown Hstore". iNamed "Hstore". iNamed "Hcore".
  iDestruct (auth_gset_frag_sub_dq with "Hdelete_set_auth Hknown") as %Hsub.
  iMod (auth_gset_frag_alloc _ _ ds ds with "Hdelete_set_auth") as "[Hdelete_set_auth #Hlb]"; first done.
  iModIntro. iSplitL.
  { rewrite /own_store /own_store_core.
    iFrame "Hobservers Hclientpin Hseq HtypesAuth Hbinds Hdelete_set_auth Hstate_agree Hstate".
    iPureIntro. exact Hds_matches. }
  iExists ds. iFrame "Hlb". iPureIntro.
  split; [exact Hsub | exact (delete_set_matches_tags ds (ss_pool state) parent tm Hp Hds_matches)].
Qed.

(** A bound root's empty item-set lower bound, off the public store: the
    registry coherence inside [own_store_state] says a bound name's type
    is in the pool, so the item-set authority holds an entry for it and
    the empty lower bound certificate is mintable
    ([auth_gmap_gset_frag_alloc]). What a fresh handle constructor
    ([Doc.GetOrCreateText]) hands out without opening the store. *)
Lemma own_store_bound_root_lb (s_loc : loc) (γs : store_names) (γh : history_names)
    (qf : Qp) (state : store_state) (ds : gset YjsId)
    (m0 : DocModel) (deleted0 : gset YjsId) (name : P) (q : loc) :
  ss_bind state !! name = Some q →
  own_store s_loc γs γh qf state ds m0 deleted0 ==∗
  own_store s_loc γs γh qf state ds m0 deleted0 ∗ is_type_lb γs.(sn_seq) q ∅.
Proof.
  iIntros (Hbound) "Hstore". iNamed "Hstore". iNamed "Hcore".
  iDestruct (own_store_state_registry_coh with "Hstate") as %Hreg.
  destruct (proj1 Hreg name q Hbound) as [type_model Htype].
  have Hmk : ((λ tm, (list_to_set (tm_arr tm) : gset (YjsItem A))) <$> ss_pool state) !! q
           = Some (list_to_set (tm_arr type_model)) by rewrite lookup_fmap Htype.
  iMod (auth_gmap_gset_frag_alloc γs.(sn_seq) (DfracOwn qf) _ q ∅ _
          Hmk (empty_subseteq _) with "Hseq") as "[Hseq Hlb]".
  iModIntro. iFrame "Hlb".
  rewrite /own_store /own_store_core.
  iFrame "Hobservers Hclientpin Hseq HtypesAuth Hbinds Hdelete_set_auth Hstate_agree Hstate".
  iPureIntro. exact Hds_matches.
Qed.

(* ---- fractions of the store (issue #219 M4): split, agree, combine ----
   The read lock peels [rfrac] of [own_store] off the lock invariant and
   [runlock] returns it. Splitting at equal indices is componentwise
   (everything under [own_store] is fractional); recombining first pins
   the indices: the cell state by [state_frag_agree], the delete set by
   the authority's validity, the observer registry's contents by its own
   agreement ghost, and each observer's told snapshot by the token's
   [ghost_var] agreement. *)

Lemma own_map_dfrac_split `{!ZeroVal K} `{!EqDecision K} `{!Countable K}
    `{!ZeroVal V} `{!go.IntoValInj K}
    (mref : loc) (q1 q2 : Qp) (m : gmap K V) :
  own_map mref (DfracOwn (q1 + q2)) m ⊣⊢
  own_map mref (DfracOwn q1) m ∗ own_map mref (DfracOwn q2) m.
Proof.
  rewrite own_map_unseal /own_map_def.
  iSplit.
  - iDestruct 1 as (mv mp) "(Hown & %His & %Hag & %Hdom & %Hdef)".
    iDestruct "Hown" as "[Hown1 Hown2]".
    iSplitL "Hown1"; iExists mv, mp; by iFrame "∗%".
  - iDestruct 1 as "[H1 H2]".
    iDestruct "H1" as (mv1 mp1) "(Hown1 & %His1 & %Hag1 & %Hdom1 & %Hdef1)".
    iDestruct "H2" as (mv2 mp2) "(Hown2 & %His2 & %Hag2 & %Hdom2 & %Hdef2)".
    iDestruct (heap_pointsto_agree with "[$Hown1 $Hown2]") as %<-.
    iCombine "Hown1 Hown2" as "Hown".
    iExists mv1, mp1. by iFrame "∗%".
Qed.

Lemma own_map_dfrac_agree `{!ZeroVal K} `{!EqDecision K} `{!Countable K}
    `{!ZeroVal V} `{!go.IntoValInj K} `{!go.IntoValInj V}
    (mref : loc) (dq1 dq2 : dfrac) (m1 m2 : gmap K V) :
  own_map mref dq1 m1 -∗ own_map mref dq2 m2 -∗ ⌜m1 = m2⌝.
Proof.
  rewrite own_map_unseal /own_map_def.
  iDestruct 1 as (mv1 mp1) "(Hown1 & %His1 & %Hag1 & %Hdom1 & %Hdef1)".
  iDestruct 1 as (mv2 mp2) "(Hown2 & %His2 & %Hag2 & %Hdom2 & %Hdef2)".
  iDestruct (heap_pointsto_agree with "[$Hown1 $Hown2]") as %<-.
  have Hmp : ∀ kv, mp1 kv = mp2 kv.
  { move=> kv. rewrite -(go.map_lookup_pure kv mv1 mp1 His1)
                        -(go.map_lookup_pure kv mv1 mp2 His2) //. }
  iPureIntro. apply map_eq => k.
  have H1 := Hag1 k. have H2 := Hag2 k. rewrite Hmp H2 in H1.
  destruct (m1 !! k) as [v1|] eqn:Hm1, (m2 !! k) as [v2|] eqn:Hm2;
    try discriminate H1; last done.
  injection H1 => Heq. by simplify_eq.
Qed.

Lemma own_item_map_key_pairs_split (mref : loc) (q1 q2 : Qp)
    (key_pairs : list (w64 * (Z * loc))) :
  own_item_map_key_pairs mref (DfracOwn (q1 + q2)) key_pairs ⊣⊢
  own_item_map_key_pairs mref (DfracOwn q1) key_pairs ∗
  own_item_map_key_pairs mref (DfracOwn q2) key_pairs.
Proof.
  rewrite /own_item_map_key_pairs.
  iSplit.
  - iDestruct 1 as (gm) "(Hmap & Hruns & %Hc & %Hu)".
    rewrite own_map_dfrac_split. iDestruct "Hmap" as "[Hm1 Hm2]".
    iAssert ([∗ map] client ↦ sl ∈ gm,
        (sl ↦*{#q1} key_pair_client_locs client key_pairs ∗
         own_slice_cap loc sl (DfracOwn q1)) ∗
        (sl ↦*{#q2} key_pair_client_locs client key_pairs ∗
         own_slice_cap loc sl (DfracOwn q2)))%I with "[Hruns]" as "Hruns".
    { iApply (big_sepM_impl with "Hruns"). iIntros "!>" (client sl Hgm) "H".
      iNamed "H".
      iDestruct "Hslice" as "[Hs1 Hs2]". iDestruct "Hcap" as "[Hc1 Hc2]".
      iFrame. }
    rewrite big_sepM_sep. iDestruct "Hruns" as "[HrA HrB]".
    iSplitL "Hm1 HrA"; iExists gm; by iFrame "∗%".
  - iDestruct 1 as "[H1 H2]".
    iDestruct "H1" as (gm1) "(Hmap1 & Hruns1 & %Hc1 & %Hu1)".
    iDestruct "H2" as (gm2) "(Hmap2 & Hruns2 & %Hc2 & %Hu2)".
    iDestruct (own_map_dfrac_agree with "Hmap1 Hmap2") as %<-.
    iCombine "Hmap1 Hmap2" as "Hmap".
    rewrite -own_map_dfrac_split.
    iExists gm1. iFrame "Hmap".
    iSplitL; last by iFrame "%".
    iCombine "Hruns1 Hruns2" as "Hruns".
    rewrite -big_sepM_sep.
    iApply (big_sepM_impl with "Hruns"). iIntros "!>" (client sl Hgm) "[H1 H2]".
    iNamed "H1".
    iDestruct "H2" as "(Hslice2 & Hcap2)".
    iCombine "Hslice Hslice2" as "Hs". iCombine "Hcap Hcap2" as "Hc".
    iFrame.
Qed.



Lemma own_update_structs_split (sl : slice.t) (q1 q2 : Qp)
    (inputs : list (TId * IntegrateInput (A := A))) :
  own_update_structs sl (DfracOwn (q1 + q2)) inputs ⊣⊢
  own_update_structs sl (DfracOwn q1) inputs ∗ own_update_structs sl (DfracOwn q2) inputs.
Proof.
  rewrite /own_update_structs.
  iSplit.
  - iDestruct 1 as (uivs) "(Hsl & Hcap & #Hitems)".
    iDestruct "Hsl" as "[Hsl1 Hsl2]". iDestruct "Hcap" as "[Hcap1 Hcap2]".
    iSplitL "Hsl1 Hcap1"; iExists uivs; by iFrame "∗#".
  - iDestruct 1 as "[H1 H2]".
    iDestruct "H1" as (uivs1) "(Hsl1 & Hcap1 & #Hitems)".
    iDestruct "H2" as (uivs2) "(Hsl2 & Hcap2 & _)".
    iDestruct (own_slice_agree with "Hsl1 Hsl2") as %<-.
    iCombine "Hsl1 Hsl2" as "Hsl". iCombine "Hcap1 Hcap2" as "Hcap".
    iExists uivs1. by iFrame "∗#".
Qed.

(** One heap struct denotes every input that is the same encoded struct: the
    struct pins its input's type only through its parent name, which it has
    only when the input has no origin, and [same_encoded_struct] leaves the type
    free only when it has one. So the batch a decoder hands over
    ([codec_spec]) is also the batch the sender certified
    ([is_certified_update_message]). *)
Lemma is_update_item_same_encoded_struct (updateItemVal : yjs.updateItem.t)
    (decoded certified : TId * IntegrateInput (A := A)) :
  same_encoded_struct decoded certified ->
  is_update_item updateItemVal decoded -∗ is_update_item updateItemVal certified.
Proof.
  move=> [Hinput Htype]. iIntros "H". iNamed "H".
  iExists oleft, oright, opn. rewrite -Hinput.
  iFrame "HisL HisR HisPN Hin_c". iPureIntro. split_and!; try done.
  move=> nm Hnm. destruct Htype as [Horigin | <-]; last exact (Htid nm Hnm).
  have Hnone := proj2 Hborrow Horigin. rewrite Hnone in Hnm. discriminate.
Qed.

Lemma own_update_structs_same_encoded_struct (sl : slice.t) (dq : dfrac)
    (decoded certified : list (TId * IntegrateInput (A := A))) :
  Forall2 same_encoded_struct decoded certified ->
  own_update_structs sl dq decoded -∗ own_update_structs sl dq certified.
Proof.
  move=> Hsame. iIntros "H". iNamed "H". iExists uivs. iFrame "Hsl Hcap".
  iDestruct (big_sepL2_length with "Hitems") as %Hlen.
  iApply big_sepL2_forall. iSplit.
  { iPureIntro. rewrite Hlen. exact (Forall2_length _ _ _ Hsame). }
  iIntros (i updateItemVal y Hu Hy).
  destruct (Forall2_lookup_r _ _ _ _ _ Hsame Hy) as (x & Hx & Hxy).
  iDestruct (big_sepL2_lookup _ _ _ i _ _ Hu Hx with "Hitems") as "Hitem".
  iApply (is_update_item_same_encoded_struct _ _ _ Hxy with "Hitem").
Qed.

Lemma own_delete_spans_split (sl : slice.t) (q1 q2 : Qp)
    (spans : list delete_span) :
  own_delete_spans sl (DfracOwn (q1 + q2)) spans ⊣⊢
  own_delete_spans sl (DfracOwn q1) spans ∗ own_delete_spans sl (DfracOwn q2) spans.
Proof.
  rewrite /own_delete_spans.
  iSplit.
  - iDestruct 1 as (vs) "(Hsl & Hcap & %Hm)".
    iDestruct "Hsl" as "[Hsl1 Hsl2]". iDestruct "Hcap" as "[Hcap1 Hcap2]".
    iSplitL "Hsl1 Hcap1"; iExists vs; by iFrame "∗%".
  - iDestruct 1 as "[H1 H2]".
    iDestruct "H1" as (vs1) "(Hsl1 & Hcap1 & %Hm1)".
    iDestruct "H2" as (vs2) "(Hsl2 & Hcap2 & %Hm2)".
    iDestruct (own_slice_agree with "Hsl1 Hsl2") as %<-.
    iCombine "Hsl1 Hsl2" as "Hsl". iCombine "Hcap1 Hcap2" as "Hcap".
    iExists vs1. by iFrame "∗%".
Qed.

Lemma own_store_state_split (s : loc) (q1 q2 : Qp) (state : store_state) :
  own_store_state s (q1 + q2) state ⊣⊢
  own_store_state s q1 state ∗ own_store_state s q2 state.
Proof.
  rewrite /own_store_state /own_store_fields /own_deleted_set_field
          /own_store_items /own_items_field /own_item_map
          /own_registry_field /own_pending_field /own_pending_deletes_field.
  rewrite (own_type_pool_fractional (ss_locs state) (ss_pool state) q1 q2).
  iSplit.
  - iIntros "((Hclient & Hclock & HdeletedSet & Hitems & Hregistry & Htypes & Hpending & Hpdeletes) & %Hinvs)".
    iDestruct "Hclient" as "[Hclient1 Hclient2]".
    iDestruct "Hclock" as "[Hclock1 Hclock2]".
    iDestruct "HdeletedSet" as (deletedSetVal) "[Hds1 Hds2]".
    iDestruct "Hitems" as (items_mref) "(Hif & Him)".
    iDestruct "Hif" as "[Hif1 Hif2]".
    rewrite own_item_map_key_pairs_split. iDestruct "Him" as "[Him1 Him2]".
    iDestruct "Hregistry" as (types_mref) "(Htf & Htm)".
    iDestruct "Htf" as "[Htf1 Htf2]".
    rewrite own_map_dfrac_split. iDestruct "Htm" as "[Htm1 Htm2]".
    iDestruct "Htypes" as "[Hty1 Hty2]".
    iDestruct "Hpending" as (pend_sl) "(Hpf & Hpe)".
    iDestruct "Hpf" as "[Hpf1 Hpf2]".
    rewrite own_update_structs_split. iDestruct "Hpe" as "[Hpe1 Hpe2]".
    iDestruct "Hpdeletes" as (pdel_sl) "(Hpdf & Hpd)".
    iDestruct "Hpdf" as "[Hpdf1 Hpdf2]".
    rewrite own_delete_spans_split. iDestruct "Hpd" as "[Hpd1 Hpd2]".
    iSplitL "Hclient1 Hclock1 Hds1 Hif1 Him1 Htf1 Htm1 Hty1 Hpf1 Hpe1 Hpdf1 Hpd1".
    + iFrame "Hclient1 Hclock1".
      iSplitR ""; last by iPureIntro.
      iSplitL "Hds1"; first by iExists deletedSetVal.
      iSplitL "Hif1 Him1"; first (iExists items_mref; by iFrame).
      iSplitL "Htf1 Htm1"; first (iExists types_mref; by iFrame).
      iFrame "Hty1". iSplitL "Hpf1 Hpe1"; first (iExists pend_sl; by iFrame).
      iExists pdel_sl. by iFrame.
    + iFrame "Hclient2 Hclock2".
      iSplitR ""; last by iPureIntro.
      iSplitL "Hds2"; first by iExists deletedSetVal.
      iSplitL "Hif2 Him2"; first (iExists items_mref; by iFrame).
      iSplitL "Htf2 Htm2"; first (iExists types_mref; by iFrame).
      iFrame "Hty2". iSplitL "Hpf2 Hpe2"; first (iExists pend_sl; by iFrame).
      iExists pdel_sl. by iFrame.
  - iIntros "[H1 H2]".
    iDestruct "H1" as "((Hclient1 & Hclock1 & HdeletedSet1 & Hitems1 & Hregistry1 & Htypes1 & Hpending1 & Hpdeletes1) & %Hinvs)".
    iDestruct "H2" as "((Hclient2 & Hclock2 & HdeletedSet2 & Hitems2 & Hregistry2 & Htypes2 & Hpending2 & Hpdeletes2) & %_Hinvs2)".
    iCombine "Hclient1 Hclient2" as "Hclient".
    iCombine "Hclock1 Hclock2" as "Hclock".
    iDestruct "HdeletedSet1" as (dsv1) "Hds1". iDestruct "HdeletedSet2" as (dsv2) "Hds2".
    iCombine "Hds1 Hds2" gives %<-.
    iCombine "Hds1 Hds2" as "Hds".
    iDestruct "Hitems1" as (imref1) "(Hif1 & Him1)".
    iDestruct "Hitems2" as (imref2) "(Hif2 & Him2)".
    iCombine "Hif1 Hif2" gives %<-.
    iCombine "Hif1 Hif2" as "Hif".
    iCombine "Him1 Him2" as "Him". rewrite -own_item_map_key_pairs_split.
    iDestruct "Hregistry1" as (tmref1) "(Htf1 & Htm1)".
    iDestruct "Hregistry2" as (tmref2) "(Htf2 & Htm2)".
    iCombine "Htf1 Htf2" gives %<-.
    iCombine "Htf1 Htf2" as "Htf".
    iCombine "Htm1 Htm2" as "Htm". rewrite -own_map_dfrac_split.
    iCombine "Htypes1 Htypes2" as "Hty".
    iDestruct "Hpending1" as (psl1) "(Hpf1 & Hpe1)".
    iDestruct "Hpending2" as (psl2) "(Hpf2 & Hpe2)".
    iCombine "Hpf1 Hpf2" gives %<-.
    iCombine "Hpf1 Hpf2" as "Hpf".
    iCombine "Hpe1 Hpe2" as "Hpe". rewrite -own_update_structs_split.
    iDestruct "Hpdeletes1" as (pdsl1) "(Hpdf1 & Hpd1)".
    iDestruct "Hpdeletes2" as (pdsl2) "(Hpdf2 & Hpd2)".
    iCombine "Hpdf1 Hpdf2" gives %<-.
    iCombine "Hpdf1 Hpdf2" as "Hpdf".
    iCombine "Hpd1 Hpd2" as "Hpd". rewrite -own_delete_spans_split.
    iFrame "Hclient Hclock".
    iSplitR ""; last by iPureIntro.
    iSplitL "Hds"; first by iExists dsv1.
    iSplitL "Hif Him"; first (iExists imref1; by iFrame).
    iSplitL "Htf Htm"; first (iExists tmref1; by iFrame).
    iFrame "Hty". iSplitL "Hpf Hpe"; first (iExists psl1; by iFrame).
    iExists pdsl1. by iFrame.
Qed.

Lemma own_store_core_split (s_loc : loc) (γs : store_names) (q1 q2 : Qp)
    (state : store_state) (ds : gset YjsId) :
  own_store_core s_loc γs (q1 + q2) state ds ⊣⊢
  own_store_core s_loc γs q1 state ds ∗ own_store_core s_loc γs q2 state ds.
Proof.
  rewrite /own_store_core.
  rewrite own_store_state_split state_frag_split.
  rewrite -!dfrac_op_own !auth_auth_dfrac_op !own_op.
  rewrite (fractional (Φ := λ q, ghost_map_auth γs.(sn_types) q (ss_bind state)) q1 q2).
  iSplit.
  - iIntros "((Hst1 & Hst2) & #Hpin & (Hseq1 & Hseq2) & (Hta1 & Hta2) & #Hbinds & (Hda1 & Hda2) & (Hsa1 & Hsa2) & %Htomb)".
    iSplitL "Hst1 Hseq1 Hta1 Hda1 Hsa1"; by iFrame "∗#%".
  - iIntros "[H1 H2]".
    iDestruct "H1" as "(Hst1 & #Hpin & Hseq1 & Hta1 & #Hbinds & Hda1 & Hsa1 & %Htomb)".
    iDestruct "H2" as "(Hst2 & _ & Hseq2 & Hta2 & _ & Hda2 & Hsa2 & _)".
    by iFrame "∗#%".
Qed.

(** Two shares of the core are at the SAME cell state and delete set:
    the whole-state agreement ghost pins the state, the delete-set
    authority's validity pins the set. What lets a reader's share
    recombine with the lock invariant's at [runlock]. *)
Lemma own_store_core_agree (s_loc : loc) (γs : store_names) (q1 q2 : Qp)
    (state1 state2 : store_state) (ds1 ds2 : gset YjsId) :
  own_store_core s_loc γs q1 state1 ds1 -∗ own_store_core s_loc γs q2 state2 ds2 -∗
  ⌜state1 = state2 ∧ ds1 = ds2⌝.
Proof.
  iIntros "H1 H2". iNamed "H1".
  iDestruct "H2" as "(_ & _ & _ & _ & _ & Hda2 & Hsa2 & _)".
  iDestruct (state_frag_agree with "Hstate_agree Hsa2") as %Heq.
  iCombine "Hdelete_set_auth Hda2" gives %Hv.
  iPureIntro. split; first exact Heq.
  apply auth_auth_dfrac_op_valid in Hv as (_ & Heqds & _).
  exact (leibniz_equiv _ _ Heqds).
Qed.

Lemma own_type_observers_split (γs : store_names) (γh : history_names) (name : P)
    (q1 q2 : Qp) (told : snapshot) (cbs_sl : slice.t) (γos : list gname) :
  own_type_observers γs γh name (q1 + q2) told cbs_sl γos ⊣⊢
  own_type_observers γs γh name q1 told cbs_sl γos ∗
  own_type_observers γs γh name q2 told cbs_sl γos.
Proof.
  rewrite /own_type_observers /own_observed_share.
  iSplit.
  - iDestruct 1 as (cbs) "(Hsl & Hcap & Hcbs)".
    iDestruct "Hsl" as "[Hsl1 Hsl2]". iDestruct "Hcap" as "[Hcap1 Hcap2]".
    iAssert ([∗ list] cb;γo ∈ cbs;γos,
        (is_text_callback γs γh name cb γo ∗ ghost_var γo (q1 / 2) told) ∗
        (is_text_callback γs γh name cb γo ∗ ghost_var γo (q2 / 2) told))%I
      with "[Hcbs]" as "Hcbs".
    { iApply (big_sepL2_impl with "Hcbs"). iIntros "!>" (k cb γo Hcb Hγo) "[#Hcb Hvar]".
      iEval (rewrite Qp.div_add_distr) in "Hvar".
      iDestruct "Hvar" as "[Hv1 Hv2]". iFrame "∗#". }
    rewrite big_sepL2_sep. iDestruct "Hcbs" as "[HcbsA HcbsB]".
    iSplitL "Hsl1 Hcap1 HcbsA"; iExists cbs; by iFrame.
  - iDestruct 1 as "[H1 H2]".
    iDestruct "H1" as (cbs1) "(Hsl1 & Hcap1 & Hcbs1)".
    iDestruct "H2" as (cbs2) "(Hsl2 & Hcap2 & Hcbs2)".
    iDestruct (own_slice_agree with "Hsl1 Hsl2") as %<-.
    iCombine "Hsl1 Hsl2" as "Hsl". iCombine "Hcap1 Hcap2" as "Hcap".
    iExists cbs1. iFrame "Hsl Hcap".
    iCombine "Hcbs1 Hcbs2" as "Hcbs". rewrite -big_sepL2_sep.
    iApply (big_sepL2_impl with "Hcbs"). iIntros "!>" (k cb γo Hcb Hγo) "[[#Hcb Hv1] [_ Hv2]]".
    iCombine "Hv1 Hv2" as "Hv". rewrite Qp.div_add_distr. iFrame "∗#".
Qed.

Lemma own_observer_registry_split (observers_mref : loc) (γs : store_names)
    (γh : history_names) (q1 q2 : Qp) (m : DocModel) (deleted : gset YjsId) :
  own_observer_registry observers_mref γs γh (q1 + q2) m deleted ⊣⊢
  own_observer_registry observers_mref γs γh q1 m deleted ∗
  own_observer_registry observers_mref γs γh q2 m deleted.
Proof.
  rewrite /own_observer_registry.
  iSplit.
  - iDestruct 1 as (registry registered) "(Hmap & Hauth & Hagree & #Hbind & Hobs)".
    rewrite own_map_dfrac_split. iDestruct "Hmap" as "[Hm1 Hm2]".
    rewrite -dfrac_op_own auth_auth_dfrac_op own_op. iDestruct "Hauth" as "[Ha1 Ha2]".
    rewrite frac_agree_op own_op. iDestruct "Hagree" as "[Hg1 Hg2]".
    iAssert ([∗ map] parent ↦ cbs_sl; entry ∈ registry; registered,
        own_type_observers γs γh entry.1 q1 (type_snapshot m deleted entry.1) cbs_sl entry.2 ∗
        own_type_observers γs γh entry.1 q2 (type_snapshot m deleted entry.1) cbs_sl entry.2)%I
      with "[Hobs]" as "Hobs".
    { iApply (big_sepM2_impl with "Hobs"). iIntros "!>" (parent cbs_sl entry H1 H2) "Hoto".
      rewrite own_type_observers_split. iFrame. }
    rewrite big_sepM2_sep. iDestruct "Hobs" as "[HobsA HobsB]".
    iSplitL "Hm1 Ha1 Hg1 HobsA"; iExists registry, registered; by iFrame "∗#".
  - iDestruct 1 as "[H1 H2]".
    iDestruct "H1" as (registry1 registered1) "(Hm1 & Ha1 & Hg1 & #Hbind & Hobs1)".
    iDestruct "H2" as (registry2 registered2) "(Hm2 & Ha2 & Hg2 & _ & Hobs2)".
    iCombine "Hg1 Hg2" gives %Hv.
    apply frac_agree_op_valid_L in Hv as [_ Hveq]. subst registered2.
    iDestruct (own_map_dfrac_agree with "Hm1 Hm2") as %<-.
    iExists registry1, registered1.
    rewrite own_map_dfrac_split.
    rewrite frac_agree_op own_op.
    rewrite -dfrac_op_own auth_auth_dfrac_op own_op.
    iFrame "Hm1 Hm2 Hg1 Hg2 Ha1 Ha2 Hbind".
    iCombine "Hobs1 Hobs2" as "Hobs". rewrite -big_sepM2_sep.
    iApply (big_sepM2_impl with "Hobs"). iIntros "!>" (parent cbs_sl entry HH1 HH2) "Hoto".
    rewrite own_type_observers_split. iFrame.
Qed.

Lemma own_store_update_observers_split (s_loc : loc) (γs : store_names) (γh : history_names)
    (q1 q2 : Qp) :
  own_store_update_observers s_loc γs γh (q1 + q2) ⊣⊢
  own_store_update_observers s_loc γs γh q1 ∗ own_store_update_observers s_loc γs γh q2.
Proof.
  rewrite /own_store_update_observers.
  iSplit.
  - iDestruct 1 as (observers_slice observers) "(Hf & Hsl & Hcap & #Hspecs)".
    iDestruct "Hf" as "[Hf1 Hf2]". iDestruct "Hsl" as "[Hsl1 Hsl2]".
    iDestruct "Hcap" as "[Hcap1 Hcap2]".
    iSplitL "Hf1 Hsl1 Hcap1"; iExists observers_slice, observers; by iFrame "∗#".
  - iDestruct 1 as "[H1 H2]".
    iDestruct "H1" as (slice1 observers1) "(Hf1 & Hsl1 & Hcap1 & #Hspecs)".
    iDestruct "H2" as (slice2 observers2) "(Hf2 & Hsl2 & Hcap2 & _)".
    iCombine "Hf1 Hf2" gives %<-.
    iDestruct (own_slice_agree with "Hsl1 Hsl2") as %<-.
    iCombine "Hf1 Hf2" as "Hf". iCombine "Hsl1 Hsl2" as "Hsl". iCombine "Hcap1 Hcap2" as "Hcap".
    iExists slice1, observers1. iFrame "Hf Hsl Hcap Hspecs".
Qed.

Lemma own_observers_split (s_loc : loc) (γs : store_names) (γh : history_names)
    (q1 q2 : Qp) (m0 : DocModel) (deleted0 : gset YjsId) :
  own_observers s_loc γs γh (q1 + q2) m0 deleted0 ⊣⊢
  own_observers s_loc γs γh q1 m0 deleted0 ∗ own_observers s_loc γs γh q2 m0 deleted0.
Proof.
  rewrite /own_observers.
  iSplit.
  - iDestruct 1 as (observers_mref) "(Hf & Hreg & Hupdate)".
    iDestruct "Hf" as "[Hf1 Hf2]".
    rewrite own_observer_registry_split. iDestruct "Hreg" as "[Hr1 Hr2]".
    rewrite own_store_update_observers_split. iDestruct "Hupdate" as "[Hu1 Hu2]".
    iSplitL "Hf1 Hr1 Hu1"; iExists observers_mref; by iFrame.
  - iDestruct 1 as "[H1 H2]".
    iDestruct "H1" as (mref1) "(Hf1 & Hr1 & Hu1)".
    iDestruct "H2" as (mref2) "(Hf2 & Hr2 & Hu2)".
    iCombine "Hf1 Hf2" gives %<-.
    iCombine "Hf1 Hf2" as "Hf".
    iCombine "Hr1 Hr2" as "Hr". rewrite -own_observer_registry_split.
    iCombine "Hu1 Hu2" as "Hu". rewrite -own_store_update_observers_split.
    iExists mref1. by iFrame.
Qed.

(** Recombining the observers across told states (issue #219 M4): a
    reader's share came off the lock invariant and no writer ran since
    (the reader holds heap fractions a writer would need whole), so the
    registry's contents agree through [sn_observers_agree] and each
    token's [ghost_var] agrees on the told snapshot; the result stands at
    the second (the invariant's) index. *)
Lemma own_observers_combine (s_loc : loc) (γs : store_names) (γh : history_names)
    (q1 q2 : Qp) (m1 : DocModel) (d1 : gset YjsId) (m2 : DocModel) (d2 : gset YjsId) :
  own_observers s_loc γs γh q1 m1 d1 -∗ own_observers s_loc γs γh q2 m2 d2 -∗
  own_observers s_loc γs γh (q1 + q2) m2 d2.
Proof.
  iIntros "H1 H2".
  iDestruct "H1" as (mref1) "(Hf1 & Hr1 & Hu1)".
  iDestruct "H2" as (mref2) "(Hf2 & Hr2 & Hu2)".
  iCombine "Hf1 Hf2" gives %<-.
  iCombine "Hf1 Hf2" as "Hf".
  iCombine "Hu1 Hu2" as "Hu". rewrite -own_store_update_observers_split.
  iExists mref1. iFrame "Hf Hu".
  rewrite /own_observer_registry.
  iDestruct "Hr1" as (registry1 registered1) "(Hm1 & Ha1 & Hg1 & #Hbind1 & Hobs1)".
  iDestruct "Hr2" as (registry2 registered2) "(Hm2 & Ha2 & Hg2 & #Hbind2 & Hobs2)".
  iCombine "Hg1 Hg2" gives %Hv.
  apply frac_agree_op_valid_L in Hv as [_ Hveq]. subst registered2.
  iDestruct (own_map_dfrac_agree with "Hm1 Hm2") as %<-.
  iExists registry1, registered1.
  rewrite own_map_dfrac_split.
  rewrite frac_agree_op own_op.
  rewrite -dfrac_op_own auth_auth_dfrac_op own_op.
  iFrame "Hm1 Hm2 Hg1 Hg2 Ha1 Ha2 Hbind2".
  iCombine "Hobs1 Hobs2" as "Hobs". rewrite -big_sepM2_sep.
  iApply (big_sepM2_impl with "Hobs"). iIntros "!>" (parent cbs_sl entry HH1 HH2) "[Hoto1 Hoto2]".
  rewrite /own_type_observers /own_observed_share.
  iDestruct "Hoto1" as (cbs1) "(Hsl1 & Hcap1 & Hcbs1)".
  iDestruct "Hoto2" as (cbs2) "(Hsl2 & Hcap2 & Hcbs2)".
  iDestruct (own_slice_agree with "Hsl1 Hsl2") as %<-.
  iCombine "Hsl1 Hsl2" as "Hsl". iCombine "Hcap1 Hcap2" as "Hcap".
  iExists cbs1. iFrame "Hsl Hcap".
  iCombine "Hcbs1 Hcbs2" as "Hcbs". rewrite -big_sepL2_sep.
  iApply (big_sepL2_impl with "Hcbs"). iIntros "!>" (k cb γo Hcb Hγo) "[[#Hcb Hv1] [_ Hv2]]".
  iDestruct (ghost_var_agree with "Hv1 Hv2") as %->.
  iCombine "Hv1 Hv2" as "Hv". rewrite Qp.div_add_distr. iFrame "∗#".
Qed.

(* ---------------------------------------------------------------------- *)

(* ---- the lock invariant over the issue #219 split (M4) ----------------- *)

(** [tie_store s γs γh n m deleted]: the data's state inside the lock
    invariant with [n] readers outstanding: the core at the readers'
    complement share ([frac_of n]) and the replica history, at the public
    model [(m, deleted)] the observers beside it are told up to. The reader
    fractions peeled off by [rlock] recombine against this remainder:
    the core's [state_frag] pins the cell state and the field shares
    pin the rest of the state. Sealed for typeclass resolution and
    timeless as one instance (see the compile-time note below). *)
Definition tie_store (s_loc : loc) (γs : store_names) (γh : history_names) (n : nat)
    (m : DocModel) (deleted : gset YjsId) : iProp Σ :=
  ∃ (c : ClientId) (h : list Ev) (state : store_state) (ds : gset YjsId),
    ⌜deleted = pool_tombstoned (ss_pool state)⌝ ∗
    own_store_core s_loc γs (frac_of n) state ds ∗
    own_replica_history γs γh c h m state ds.

Definition tie_body (s_loc : loc) (γs : store_names) (γh : history_names) (st : rwmutex) : iProp Σ :=
  match st with
  | Locked => own_tok_auth γs.(sn_rrlocked) 0
  | RLocked n =>
      own_tok_auth γs.(sn_rrlocked) n ∗ own_toks γs.(sn_rmax) n ∗ own_wlock γs ∗
      (∃ m deleted,
         tie_store s_loc γs γh n m deleted ∗
         own_observers s_loc γs γh (frac_of n) m deleted)
  end.

(** Store handle (persistent): the [sync.RWMutex] at [&ref.mu] with the
    reader-count accounting invariant, guarding the store embedded at
    [store_of_ref ref]. The lock ghost names live in [γs] (see
    [store_names]); ALL store-field / item-set / DLL references are sealed here or
    in the lock body. *)
Definition is_store_ref (ref : loc) (γs : store_names) (γh : history_names) : iProp Σ :=
  "#Hrw" ∷ rwmutex.is_RWMutex (ref .[(yjs.storeRef.t), "mu"]) γs.(sn_rw) (storeN .@ "rw") ∗
  "#Hmax" ∷ own_tok_auth_dfrac γs.(sn_rmax) DfracDiscarded (Z.to_nat rwmutex.actualMaxReaders) ∗
  "#Htie" ∷ inv (storeN .@ "tie") (∃ st, rwmutex.own_RWMutex γs.(sn_rw) st ∗ tie_body (store_of_ref ref) γs γh st).

(** The read capability (one reader slot) and the post-RLock reader state:
    the reader's slot token alone, since the reader's share of the store
    itself is a fraction of the public [own_store] (issue #219 M4). *)
Definition own_read_cap (γs : store_names) : iProp Σ :=
  rwmutex.own_RLock_token γs.(sn_rw) ∗ own_toks γs.(sn_rmax) 1.

Definition own_read_locked (γs : store_names) : iProp Σ :=
  own_toks γs.(sn_rrlocked) 1.

#[global] Instance is_store_ref_persistent s_loc γs γh : Persistent (is_store_ref s_loc γs γh).
Proof. apply _. Qed.

(* ---- lock-layer compile-time fix -------------------------------------------
   Opening the tie invariant at [RLocked n] hands back [▷ tie_body … (RLocked
   n)], whose payload nests the core beside the replica history (auths
   plus a [big_sepM] of the DLL fixpoint). Stripping the [▷] off the payload
   conjunct-by-conjunct with those predicates TRANSPARENT makes the [Timeless]
   search unfold that whole structure into its normal form: ~750 s per lock
   proof (wlock / rlock / runlock), i.e. essentially the entire ~37 min compile
   of this file. Instead we strip the later exactly ONCE, off the whole
   [tie_body], via a dedicated instance; sealing [tie_body] for typeclass
   resolution makes that strip a single instance lookup (never unfolding the
   store payload), and [cbn [tie_body]] afterwards still reduces the [match]
   (delta reduction ignores [Typeclasses Opaque]). Only [tie_body] is sealed for
   typeclass resolution (nothing frames into or [iNamed]s it, so this is safe);
   the payload predicates stay transparent so [iFrame] / [iNamed] on them keep
   working (store_inv_init, store_inv_own_store_data, Insert / Delete). The one-off
   [tie_body_timeless] proof decomposes the [∗]/[∃] by hand so each leaf
   [Timeless] goal is a flat instance lookup (own_store_core_timeless etc.);
   letting [apply _] tackle the whole nested goal instead costs ~85 s of TC
   backtracking. Each lock proof drops from ~750 s to sub-second, and the file
   from ~37 min to well under a minute. *)
#[global] Instance state_frag_timeless γs q state : Timeless (state_frag γs q state).
Proof. rewrite /state_frag. apply _. Qed.

#[local] Instance tie_store_timeless s_loc γs γh n m deleted :
  Timeless (tie_store s_loc γs γh n m deleted).
Proof.
  rewrite /tie_store;
    repeat first [ apply sep_timeless | apply exist_timeless; intros ? ]; apply _.
Qed.

#[global] Typeclasses Opaque tie_store.
#[global] Typeclasses Opaque tie_body.

(** A heap [[]idSpan] abstracts to a [gset YjsId]: the union of its spans'
    char ids is exactly [gs]. The Go set ops are [containsId] / [append] /
    reset to [[]]; the union makes membership (not order/duplicates) the
    observable, matching the pure [gset] with [∪] / [∈]. The representation
    carries [span_no_overflow] for every span so [containsId]'s [w64] range test is
    exact. Owning heap data, it takes a [dfrac] (appending needs
    [DfracOwn 1]). *)
Definition own_id_set (s : slice.t) (dq : dfrac) (gs : gset YjsId) : iProp Σ :=
  ∃ (vs : list yjs.idSpan.t),
    "Hsl" ∷ s ↦*{dq} vs ∗
    "Hcap" ∷ own_slice_cap yjs.idSpan.t s dq ∗
    "%Hwf" ∷ ⌜Forall span_no_overflow vs⌝ ∗
    "%Hset" ∷ ⌜⋃ (span_ids <$> vs) = gs⌝.

(** [integrate_loop_inv parent dq ls runs arr leftIdx rightIdx curR
    originLeftId originRightId newItemId loopResult conflict_l left_l
    right_l idsBeforeOrigin_l conflictIds_l offset cur curD idsBeforeOrigin
    conflictIds destIdx]: the loop invariant of [scanConflicts] (what
    [store/Integrate]'s [wp_scanConflicts] walks), coupling the Go loop
    state to a [set_find_integration_loop] run over the type at
    [(ls, runs, arr)], the anchor pointers read off the address list
    ([loc_at]) and the cursors coupled to model indices by the run prefix
    sum:
    - [conflict_l] (Go [conflict]) sits at the cursor RUN [cur], whose run
      starts at model index [leftIdx+offset] (the coupling [Hcur]);
    - [left_l] (Go [left]) is the anchor: the run just left of the insert
      boundary [curD], whose model boundary is [destIdx] ([HcurD]), so
      [item] is spliced after run [curD - 1];
    - [right_l] (Go [right]) is loop-constant at RUN [curR] (the right
      origin / [Last]), whose model boundary is [rightIdx] (a spec premise);
      the [conflict == right] break compares addresses, i.e. [cur = curR],
      which the prefix-sum injectivity turns into [leftIdx+offset = rightIdx];
    - [Hloop]: from the current accumulators, the remaining
      [Z.to_nat (rightIdx - leftIdx) - offset] steps of
      [set_find_integration_loop] still compute [loopResult]. With [Hbound] /
      [Hdest] this makes the Go [for conflict ≠ nil] test (with the
      [== right] break) consume exactly the loop's fuel.
    [own_fresh_item_raw] and the [parent.len] field are loop-constant, framed
    outside. *)
Definition integrate_loop_inv
    (parent : loc) (dq : dfrac) (ls : list loc) (runs : list ItemRun) (arr : list (YjsItem A))
    (leftIdx rightIdx : Z) (curR : nat)
    (originLeftId originRightId : option YjsId) (newItemId : YjsId)
    (loopResult : option Z)
    (conflict_l left_l right_l idsBeforeOrigin_l conflictIds_l : loc)
    (offset cur curD : nat) (idsBeforeOrigin conflictIds : gset YjsId) (destIdx : Z) : iProp Σ :=
  "Htext" ∷ own_ytype parent dq ls (MkTypeModel runs) ∗
  "Hconflict" ∷ conflict_l ↦ loc_at ls (Z.of_nat cur) ∗
  "Hleft" ∷ left_l ↦ loc_at ls (Z.of_nat curD - 1) ∗
  "Hright" ∷ right_l ↦ loc_at ls (Z.of_nat curR) ∗
  "Hids_before" ∷ (∃ s : slice.t, "Hids_before_ref" ∷ idsBeforeOrigin_l ↦ s ∗
                     "Hids_before_set" ∷ own_id_set s (DfracOwn 1) idsBeforeOrigin) ∗
  "Hconflict_ids" ∷ (∃ s : slice.t, "Hconflict_ids_ref" ∷ conflictIds_l ↦ s ∗
                     "Hconflict_ids_set" ∷ own_id_set s (DfracOwn 1) conflictIds) ∗
  "%Hoff" ∷ ⌜(1 <= offset)%nat⌝ ∗
  "%Hcur" ∷ ⌜(Z.of_nat (length (runs_flatten (take cur runs))) = leftIdx + Z.of_nat offset)%Z⌝ ∗
  "%Hcurb" ∷ ⌜(cur <= length runs)%nat⌝ ∗
  "%HcurD" ∷ ⌜(Z.of_nat (length (runs_flatten (take curD runs))) = destIdx)%Z⌝ ∗
  "%HcurDb" ∷ ⌜(curD <= length runs)%nat⌝ ∗
  "%Hdest" ∷ ⌜(leftIdx + 1 <= destIdx <= leftIdx + Z.of_nat offset)%Z⌝ ∗
  "%Hbound" ∷ ⌜(leftIdx + Z.of_nat offset <= rightIdx)%Z⌝ ∗
  "%Hloop" ∷ ⌜set_find_integration_loop (Z.to_nat (rightIdx - leftIdx) - offset) offset leftIdx rightIdx
                 originLeftId originRightId newItemId arr idsBeforeOrigin conflictIds destIdx
               = loopResult⌝.

(* ----- the fresh / linked item predicates [Store.Integrate] is stated over --- *)

(** [own_fresh_item_raw item_l input itemVal oleft oright]: [item_l] is a heap [Item] whose
    id / content and origin-id cells carry the integration [input]. Its abstract
    model item is [newItem = toItem input arr]; that link is a side condition of
    the spec (a fresh item's resolved origins depend on the current document
    [arr]), so it is *not* restated here. The [left']/[right'] fields are *not*
    constrained: the scan / entry-guard never read them. This raw half
    appears in no spec statement: the specs state the item as
    [own_linked_item], the model form (spec-shape "Everything a spec says
    about a value goes through a model parameter"), and proofs open or
    build it when constructing an [own_linked_item] or threading the
    conflict-scan loop invariant. *)
Definition own_fresh_item_raw (item_l : loc) (input : IntegrateInput (A := A))
    (itemVal : yjs.item.t) (oleft oright : option yjs.id.t) : iProp Σ :=
  "Hitem" ∷ item_l ↦ itemVal ∗
  "Holeft" ∷ is_origin_id itemVal.(yjs.item.originLeftId') oleft ∗
  "Horight" ∷ is_origin_id itemVal.(yjs.item.originRightId') oright ∗
  "%Hin_l" ∷ ⌜(toYjsId <$> oleft) = in_originId input⌝ ∗   (* heap ids = input ids *)
  "%Hin_r" ∷ ⌜(toYjsId <$> oright) = in_rightOriginId input⌝ ∗
  "%Hid" ∷ ⌜toYjsId itemVal.(yjs.item.id') = in_id input⌝ ∗
  "#Hcontent" ∷ is_content itemVal.(yjs.item.content') (in_content input).

(** [own_linked_item item_l input parent leftNode rightNode]: the not-yet-integrated heap
    [Item] that [Store.Integrate] is about to splice in; everything about the
    caller's item is encapsulated here (its struct value and origin pointers
    are existentially hidden). On top of [own_fresh_item_raw] it records that
    the item is already linked to its resolved origin neighbours ([left'] =
    [leftNode], [right'] = [rightNode], set by [store.repair] on the update path or by
    the local-edit creator, issue #49), carries its parent, and is a countable
    insert of a nonempty run ([flags'] = ItemCountable; an [n]-char wire item
    denotes [n] chained per-char model ops, issue #28 U7). This is the
    item-side half of the Integrate spec. *)
Definition own_linked_item (item_l : loc) (input : IntegrateInput (A := A))
    (parent leftNode rightNode : loc) : iProp Σ :=
  ∃ (itemVal : yjs.item.t) (oleft oright : option yjs.id.t),
    own_fresh_item_raw item_l input itemVal oleft oright ∗
    ⌜itemVal.(yjs.item.left') = leftNode⌝ ∗
    ⌜itemVal.(yjs.item.right') = rightNode⌝ ∗
    ⌜itemVal.(yjs.item.parent') = parent⌝ ∗
    ⌜itemVal.(yjs.item.flags') = W8 2⌝ ∗
    ⌜(1 <= length (in_content input))%nat⌝.

(** [own_linked_item] IS [own_item_node] at [DfracOwn 1], live, with a
    nonempty content: the fold/unfold between the two. *)
Lemma own_linked_item_as_node (item_l : loc) (input : IntegrateInput (A := A))
    (parent leftNode rightNode : loc) :
  own_linked_item item_l input parent leftNode rightNode ⊣⊢
  own_item_node item_l (DfracOwn 1) input false parent leftNode rightNode ∗
  ⌜(1 <= length (in_content input))%nat⌝.
Proof.
  rewrite /own_linked_item /own_fresh_item_raw /own_item_node.
  iSplit.
  - iIntros "H".
    iDestruct "H" as (v olid orid) "(H & %Hfl & %Hfr & %Hfpar & %Hflags & %Hlen)".
    iNamed "H".
    iSplitL; last (iPureIntro; exact Hlen).
    iExists v, olid, orid.
    iFrame "Hitem Holeft Horight Hcontent".
    iPureIntro.
    split_and!; [exact Hin_l | exact Hin_r | exact Hid
                | exact Hfpar | exact Hfl | exact Hfr | exact Hflags].
  - iIntros "[H %Hlen]". iDestruct "H" as (v olid orid) "H". iNamed "H".
    iExists v, olid, orid.
    iFrame "Hval Holeft Horight Hcontent".
    iPureIntro.
    split_and!; [exact Hin_l | exact Hin_r | exact Hid
                | exact Hprev | exact Hnext | exact Hpar | exact Hflags
                | exact Hlen].
Qed.

(** A linked item's address is new to the whole address map of the pool
    (the item is owned separately). *)
Lemma own_linked_item_fresh (item_l parent leftNode rightNode : loc)
    (input : IntegrateInput (A := A)) (dq : dfrac)
    (locs : gmap loc (list loc)) (p : pool) :
  own_linked_item item_l input parent leftNode rightNode -∗
  own_type_pool dq locs p -∗
  ⌜item_l ∉ concat ((map_to_list locs).*2)⌝.
Proof.
  iIntros "Hlinked Htypes".
  iDestruct "Hlinked" as (itemVal oleft oright) "(Hraw & _)".
  iDestruct "Hraw" as "(Hitem & _)".
  iApply (own_type_pool_fresh_concat with "Hitem Htypes").
Qed.

Lemma is_type_binding_agree (γ : gname) (name : P) (p q : loc) :
  is_type_binding γ name p -∗ is_type_binding γ name q -∗ ⌜p = q⌝.
Proof.
  iIntros "H1 H2". iDestruct (ghost_map_elem_agree with "H1 H2") as %Heq.
  iPureIntro. exact Heq.
Qed.



(** The replica history's model tie, read off it without opening it: the doc model
    the replica history is stated over is the one the state's registry spells out
    ([pool_registry_models]: a bound name's type has the model's items at
    that name, and no unbound name has any).

    This comes from the replica history and from nowhere else. [own_store] carries
    the observers' told model as a FREE parameter, because a transaction
    moves the data ahead of what the observers have been told, so holding
    [own_store] at [(state, m0)] does not say that [m0] is [state]'s model.
    Only a holder of the replica history can say it, which is why the read lock
    hands this out beside the reader's share. *)
Lemma own_replica_history_registry_models (γs : store_names) (γh : history_names)
    (c : ClientId) (h : list Ev) (m : DocModel)
    (state : store_state) (ds : gset YjsId) :
  own_replica_history γs γh c h m state ds -∗
  ⌜pool_registry_models m (ss_bind state) (ss_pool state)⌝.
Proof.
  iIntros "Hreplica_history". iNamed "Hreplica_history". iPureIntro. exact Hregmodel.
Qed.

(** What a reader's history-prefix certificate pins at the one moment the
    replica history is visible, the read lock's linearization point (issues
    #125 and #239): the certificate names a client, the core's pin says that
    client is this store's, and the replica history holds that client's
    history authority, so the certificate is a prefix of the history [h] the
    model [m] is coherent with. The reader takes away [is_history_replay]:
    a certificate of [h] itself together with the coherence, the exact form
    of what a read certifies; [delivered_reflected] (every insert the reader knew delivered
    has its item in the model) is its corollary
    ([history_state_coh_delivered_reflected]). No type is privileged and no
    root is looked up here: a reader lands the conclusion on its own root with
    the registry tie above. *)
Lemma own_store_core_replica_history_certified (s_loc : loc) (γs : store_names)
    (γh : history_names) (qf : Qp) (state : store_state) (ds : gset YjsId)
    (c0 : ClientId) (h : list Ev) (m : DocModel) (c : ClientId) (h0 : list Ev) :
  own_store_core s_loc γs qf state ds -∗
  own_replica_history γs γh c0 h m state ds -∗
  is_store_client γs c -∗
  is_history_lb γh c h0 -∗
  own_store_core s_loc γs qf state ds ∗
  own_replica_history γs γh c0 h m state ds ∗
  is_history_replay γh c h m ∗
  ⌜c = c0 ∧ h0 `prefix_of` h⌝.
Proof.
  iIntros "Hcore Hreplica_history #Hpin #Hlb".
  iNamed "Hcore". iNamed "Hreplica_history".
  iDestruct (is_store_client_agree with "Hclientpin Hpin") as %Heqc.
  assert (c = c0) as -> by congruence.
  iDestruct (is_history_lb_prefix with "Hhist Hlb") as %Hpref.
  iDestruct (own_client_history_lb with "Hhist") as "[Hhist #Hlbh]".
  iSplitL "Hstate Hseq HtypesAuth Hdelete_set_auth Hstate_agree".
  { rewrite /own_store_core.
    iFrame "Hstate Hclientpin Hseq HtypesAuth Hbinds Hdelete_set_auth Hstate_agree".
    iPureIntro. exact Hds_matches. }
  iSplitL.
  { rewrite /own_replica_history. iExists acc.
    iFrame "Hhist Hbuffercert Hacc". iPureIntro.
    split_and!; [exact Hclient_is | exact Hhcoh | exact Hregmodel | exact Hctr
                | exact Hpendroot | exact Hpendbnd | exact Hacccoh | exact Hds_coh]. }
  iSplit; last (iPureIntro; split; [done | exact Hpref]).
  rewrite /is_history_replay. iFrame "Hlbh". iPureIntro. exact Hhcoh.
Qed.


(** No-loss SOUNDNESS: a receipt [is_accepted γs i] held together with the
    store proves [i] is delivered-or-buffered right now. A client re-acquires
    the lock and applies this: the accepted id it was handed cannot have been
    silently dropped. *)
Lemma own_store_accepted_sound (s_loc : loc) (γs : store_names) (γh : history_names)
    (c : ClientId) (h : list Ev) (m : DocModel)
    (pend : list (TId * IntegrateInput (A := A))) (deleted : gset YjsId) (i : YjsId) :
  own_store_data s_loc γs γh c h m pend deleted -∗ is_accepted γs i -∗
  own_store_data s_loc γs γh c h m pend deleted ∗ ⌜i ∈ delivered_ids h ∪ pending_id_set pend⌝.
Proof.
  iIntros "H #Hi". iNamed "H".
  iDestruct (auth_gset_frag_sub with "Hacc Hi") as %Hsub.
  have Hin : i ∈ acc.
  { apply Hsub. by apply elem_of_singleton. }
  iSplitR ""; last (iPureIntro; exact (elem_of_weaken _ _ _ Hin Hacccoh)).
  iExists client, k, pdel, locs, p, bind, acc.
  iFrame "∗#". iPureIntro. split_and!;
    [exact Hclientc | exact Hpendroot | exact Hpendbnd | exact Hregmodel | exact Hhcoh | exact Hctr
    | exact Hacccoh | exact Hdeleted].
Qed.

(** The client pin comes out of the store without consuming it (the clause is
    persistent): how a caller that reveals a store state learns the client it
    already holds a pin for is THIS store's. *)
Lemma own_store_data_client_pin (s_loc : loc) (γs : store_names) (γh : history_names)
    (c : ClientId) (h : list Ev) (m : DocModel)
    (pend : list (TId * IntegrateInput (A := A))) (deleted : gset YjsId) :
  own_store_data s_loc γs γh c h m pend deleted -∗
  own_store_data s_loc γs γh c h m pend deleted ∗ is_store_client γs c.
Proof.
  iIntros "H". iNamed "H".
  iSplitR ""; last by iFrame "Hclientpin".
  iExists client, k, pdel, locs, p, bind, acc.
  iFrame "∗#". iPureIntro. split_and!;
    [exact Hclientc | exact Hpendroot | exact Hpendbnd | exact Hregmodel | exact Hhcoh | exact Hctr
    | exact Hacccoh | exact Hdeleted].
Qed.

(** The client's history lower bound, read off the store: the data holds
    the client's ghost operation history, so the persistent certificate
    [is_history_lb] at the current history is a projection
    ([own_client_history_lb]). What lets a caller of a history-growing
    method mint its own receipt instead of the spec restating one. *)
Lemma own_store_data_history_lb (s_loc : loc) (γs : store_names) (γh : history_names)
    (c : ClientId) (h : list Ev) (m : DocModel)
    (pend : list (TId * IntegrateInput (A := A))) (deleted : gset YjsId) :
  own_store_data s_loc γs γh c h m pend deleted -∗
  own_store_data s_loc γs γh c h m pend deleted ∗ is_history_lb γh c h.
Proof.
  iIntros "H". iNamed "H".
  iDestruct (own_client_history_lb with "Hhist") as "[Hhist #Hlb]".
  iFrame "Hlb".
  iExists client, k, pdel, locs, p, bind, acc.
  iFrame "∗#". iPureIntro. split_and!;
    [exact Hclientc | exact Hpendroot | exact Hpendbnd | exact Hregmodel | exact Hhcoh | exact Hctr
    | exact Hacccoh | exact Hdeleted].
Qed.

(** No-loss MINT: given the store and a proof that each id in [L] is already
    delivered-or-buffered, grow the accepted set and hand back a receipt per
    element. This is what [applyUpdate] calls (with [L = inputs]) so a
    discarding implementation, which delivers/buffers nothing, could not
    produce the receipts its postcondition promises. *)
Lemma own_store_data_accept_batch (s_loc : loc) (γs : store_names) (γh : history_names)
    (c : ClientId) (h : list Ev) (m : DocModel)
    (pend : list (TId * IntegrateInput (A := A))) (deleted : gset YjsId)
    (L : list (TId * IntegrateInput (A := A))) :
  (∀ x, x ∈ L -> in_id x.2 ∈ delivered_ids h ∪ pending_id_set pend) ->
  own_store_data s_loc γs γh c h m pend deleted ==∗
  own_store_data s_loc γs γh c h m pend deleted ∗ [∗ list] x ∈ L, is_accepted γs (in_id x.2).
Proof.
  iIntros (HL) "H". iNamed "H".
  set (T := list_to_set ((λ x, in_id x.2) <$> L) : gset YjsId).
  have HTsub : T ⊆ delivered_ids h ∪ pending_id_set pend.
  { subst T. move=> i. rewrite elem_of_list_to_set list_elem_of_fmap.
    move=> [x [-> Hx]]. exact (HL x Hx). }
  iMod (auth_gset_grow γs.(sn_accepted) acc T with "Hacc") as "[Hacc Hfrag]".
  iDestruct "Hfrag" as "#Hfrag".
  iAssert ([∗ list] x ∈ L, is_accepted γs (in_id x.2))%I as "#Haccepts".
  { iApply big_sepL_intro. iIntros "!#" (idx x Hx). rewrite /is_accepted.
    iApply (auth_gset_frag_mono γs.(sn_accepted) (acc ∪ T) {[in_id x.2]}); [| iApply "Hfrag"].
    apply singleton_subseteq_l, elem_of_union_r. subst T.
    rewrite elem_of_list_to_set list_elem_of_fmap.
    exists x. split; [done | exact (list_elem_of_lookup_2 _ _ _ Hx)]. }
  iModIntro. iFrame "Haccepts".
  iExists client, k, pdel, locs, p, bind, (acc ∪ T).
  iFrame "∗#". iPureIntro. split_and!;
    [exact Hclientc | exact Hpendroot | exact Hpendbnd | exact Hregmodel | exact Hhcoh | exact Hctr
    | | exact Hdeleted].
  rewrite /accepted_coh. apply union_least; [exact Hacccoh | exact HTsub].
Qed.

(** The [wp_NewDoc] seam: a fresh store's heap fields and this client's
    (empty) history element assemble into the lock layer's tie payload at
    [RLocked 0], over caller-provided RWMutex names (the physical lock is set
    up by [init_RWMutex] at the call site), allocating the store's ghost
    names for real: the write-lock witness, the reader count at zero, the
    DISCARDED reader-bound authority ([is_store_ref]'s [Hmax]) and the types
    agreement all go into the payload rather than being dropped. The caller
    wraps the result in the tie invariant next to [own_RWMutex (RLocked 0)]
    and has [is_store_ref]. The reader-bound TOKENS come back too (issue #125):
    zipped with [init_RWMutex]'s RLock tokens they are the document's
    [own_read_cap] read capabilities, one per reader slot. *)
Lemma store_tie_init (s_loc : loc) (γh : history_names) (client : w64)
    (items_mref types_mref observers_mref : loc) (deletedSetVal : yjs.deletedSet.t)
    (γrw : RWMutex_names) (may_insert : go_string -> w16 -> Prop) :
  "Hclient" ∷ (s_loc .[(yjs.store.t), "client"]) ↦ client -∗
  "Hclock"  ∷ (s_loc .[(yjs.store.t), "clock"]) ↦ W64 0 -∗
  "Hitemsf" ∷ (s_loc .[(yjs.store.t), "items"]) ↦ items_mref -∗
  "Hmap"    ∷ own_map items_mref (DfracOwn 1) (∅ : gmap w64 slice.t) -∗
  "Htypesf" ∷ (s_loc .[(yjs.store.t), "types"]) ↦ types_mref -∗
  "Htypesmap" ∷ own_map types_mref (DfracOwn 1) (∅ : gmap P loc) -∗
  "HdeletedSet"   ∷ (s_loc .[(yjs.store.t), "deletedSet"]) ↦ deletedSetVal -∗
  "Hpendf"  ∷ (s_loc .[(yjs.store.t), "pending"]) ↦ slice.nil -∗
  "Hpddelf" ∷ (s_loc .[(yjs.store.t), "pendingDeletes"]) ↦ slice.nil -∗
  "Hobserversf" ∷ (s_loc .[(yjs.store.t), "observers"]) ↦ observers_mref -∗
  "Hobserversmap" ∷ own_map observers_mref (DfracOwn 1) (∅ : gmap loc slice.t) -∗
  "Hupdate_observersf" ∷ (s_loc .[(yjs.store.t), "updateObservers"]) ↦ slice.nil -∗
  "Hhist"   ∷ own_client_history γh (uint.nat client) ([] : list Ev) ==∗
  ∃ γs : store_names,
    "%Hrw"        ∷ ⌜γs.(sn_rw) = γrw⌝ ∗
    "%Hmay_insert" ∷ ⌜γs.(sn_may_insert) = may_insert⌝ ∗
    "#Hmax"       ∷ own_tok_auth_dfrac γs.(sn_rmax) DfracDiscarded
                      (Z.to_nat rwmutex.actualMaxReaders) ∗
    "Hrtoks"      ∷ own_toks γs.(sn_rmax) (Z.to_nat rwmutex.actualMaxReaders) ∗
    "Htie"        ∷ tie_body s_loc γs γh (RLocked 0) ∗
    "#Hclientpin" ∷ is_store_client γs (uint.nat client).
Proof.
  iIntros "Hclient Hclock Hitemsf Hmap Htypesf Htypesmap HdeletedSet Hpendf Hpddelf Hobserversf Hobserversmap Hupdate_observersf Hhist".
  set (p := ∅ : pool). set (locs := ∅ : gmap loc (list loc)).
  iMod (own_alloc (● ((λ tm, (list_to_set (tm_arr tm) : gset (YjsItem A))) <$> p) : seqUR))
    as (γseq) "Hseq".
  { apply auth_auth_valid. rewrite /p fmap_empty //. }
  iMod (ghost_map_alloc_empty (K := P) (V := loc)) as (γtypes) "HtypesAuth".
  (* the lock-layer ghosts, for real: the write-lock witness, the reader
     count at zero, the reader bound (discarded, so it can sit in [is_store_ref]
     persistently; its tokens are the read capabilities, handed back to the
     caller) and the pool agreement at the empty store *)
  iMod (ghost_var_alloc ()) as (γwl) "Hwl".
  iMod (own_tok_auth_alloc) as (γrrlocked) "Hrrlocked".
  iMod (own_tok_auth_alloc) as (γrmax) "Hrmax".
  iMod (own_tok_auth_add (Z.to_nat rwmutex.actualMaxReaders) with "Hrmax")
    as "[Hrmax Hrtoks]".
  iPersist "Hrmax".
  iMod (own_toks_0 γrmax) as "Hrtoks0".
  iMod (own_alloc (to_frac_agree 1
          (MkStoreState client (W64 0) ∅ ∅ ∅ [] [] : leibnizO store_state))) as (γta) "Hta".
  { done. }
  (* the grow-only accepted-id set starts empty *)
  iMod (own_alloc (● (∅ : gset YjsId) : accUR)) as (γacc) "Hacc0".
  { apply auth_auth_valid. done. }
  (* the monotone delete set starts empty (plan-delete-set D1) *)
  iMod (own_alloc (● (∅ : gset YjsId) : accUR)) as (γds) "Hdelete_set0".
  { apply auth_auth_valid. done. }
  (* the client pin (issue #107): one agree, fixed at birth *)
  iMod (own_alloc (to_agree ((uint.nat client) : leibnizO ClientId))) as (γcl) "#Hclpin".
  { done. }
  (* no observer yet (issue #198 Part II) *)
  iMod (own_alloc (● (∅ : gset (gname * P)) : observersUR)) as (γobs) "Hobsauth".
  { apply auth_auth_valid. done. }
  (* the observer registry's agreement, at the empty registry (issue #219 M4) *)
  iMod (own_alloc (to_frac_agree 1 (∅ : leibnizO registered_entries)))
    as (γoa) "Hregagree".
  { done. }
  set (γs := {| sn_seq := γseq; sn_types := γtypes; sn_wl := γwl;
                sn_rw := γrw; sn_rmax := γrmax; sn_rrlocked := γrrlocked;
                sn_state_agree := γta; sn_accepted := γacc; sn_client := γcl;
                sn_delete_set := γds; sn_observers := γobs;
                sn_observers_agree := γoa; sn_may_insert := may_insert |}).
  iModIntro. iExists γs.
  iSplitR; first done.
  iSplitR; first done.
  iFrame "Hrmax". iFrame "Hrtoks".
  iSplitL; last by iFrame "Hclpin".
  rewrite /tie_body.
  iFrame "Hrrlocked Hrtoks0 Hwl".
  iExists (∅ : DocModel), (∅ : gset YjsId).
  rewrite frac_of_0.
  iSplitR "Hobserversmap Hobsauth Hobserversf Hregagree Hupdate_observersf"; last first.
  { (* the observers: the field, the empty map, the empty authority, the
       agreement at the empty registry; and no update observer *)
    iExists observers_mref. iFrame "Hobserversf".
    iSplitR "Hupdate_observersf".
    { iExists ∅, ∅. iFrame "Hobserversmap".
      rewrite /registered_tokens map_to_list_empty /=. iFrame "Hobsauth".
      iFrame "Hregagree".
      iSplitR; [rewrite big_sepM_empty // | rewrite big_sepM2_empty //]. }
    iExists slice.nil, []. iFrame "Hupdate_observersf".
    iSplitL; first iApply own_slice_nil.
    iSplitL; first iApply own_slice_cap_nil.
    by rewrite big_sepL_nil. }
  rewrite /tie_store.
  iExists (uint.nat client), ([] : list Ev),
    (MkStoreState client (W64 0) ∅ ∅ ∅ [] []), (∅ : gset YjsId).
  iSplitR.
  { iPureIntro. rewrite /pool_tombstoned /all_runs map_to_list_empty //. }
  iSplitR "Hhist Hacc0"; last first.
  { (* the replica history over the fresh store: empty history, empty model *)
    rewrite /own_replica_history /=.
    iExists (∅ : gset YjsId).
    iFrame "Hhist Hacc0".
    iSplitR; first done.
    iSplitR; first (iPureIntro; exact history_state_coh_nil).
    iSplitR.
    { iPureIntro. split.
      - move=> name q tm Hlk. rewrite lookup_empty // in Hlk.
      - move=> t Hne. exfalso. apply Hne. rewrite /doc_model_get lookup_empty //. }
    iSplitR.
    { iPureIntro. split; [| by left; word].
      move=> parent' tm' x Hlk. rewrite lookup_empty // in Hlk. }
    iSplitR.
    { rewrite /is_update_certified. iSplitR; first by rewrite /is_pending_certified /=.
      rewrite /delete_batch_ids /=. iApply is_delete_set_certified_empty. }
    iPureIntro. split_and!.
    - move=> typedInput Hin. by apply elem_of_nil in Hin.
    - move=> typedInput Hin. by apply elem_of_nil in Hin.
    - rewrite /accepted_coh. apply empty_subseteq.
    - move=> i Hi. exfalso. set_solver. }
  (* the core at the whole fraction *)
  rewrite /own_store_core /=.
  rewrite frac_of_0.
  iFrame "Hclpin Hseq HtypesAuth Hdelete_set0".
  iSplitR "Hta"; last first.
  { iSplitR; first by rewrite big_sepM_empty.
    iSplitL "Hta"; first by iFrame "Hta".
    iPureIntro. rewrite /all_runs map_to_list_empty /=.
    split; [by move=> r /elem_of_nil | exact (empty_subseteq _)]. }
  (* the fields of the fresh store *)
  rewrite /own_store_state /own_store_fields /=.
  iFrame "Hclient Hclock".
  iSplitR ""; last first.
  { iPureIntro. rewrite /store_invs /=. split_and!.
    - rewrite /pool_invs /all_runs map_to_list_empty /=.
      split; first by move=> r /elem_of_nil.
      move=> i j r1 r2 Hi. rewrite lookup_nil // in Hi.
    - split_and!.
      + move=> name q Hlk. rewrite lookup_empty // in Hlk.
      + move=> n1 n2 q Hlk. rewrite lookup_empty // in Hlk.
      + move=> q [tm Hlk]. rewrite lookup_empty // in Hlk.
    - intros d (q & tm & x & Hq & _). rewrite lookup_empty // in Hq. }
  iSplitL "HdeletedSet"; first by iExists deletedSetVal; iFrame.
  iSplitL "Hitemsf Hmap".
  { iExists items_mref. iFrame "Hitemsf".
    iExists (∅ : gmap w64 slice.t). iFrame "Hmap".
    rewrite big_sepM_empty. iSplit; [done |].
    iPureIntro. rewrite /pool_entries map_to_list_empty /=. split.
    - move=> c Hc. exfalso. move: Hc. rewrite elem_of_nil //.
    - move=> a b Ha. exfalso. move: Ha. rewrite elem_of_nil //. }
  iSplitL "Htypesf Htypesmap"; first by iExists types_mref; iFrame.
  iSplitR.
  { rewrite /own_type_pool big_sepM_empty.
    iSplit; last done. iPureIntro. rewrite /locs_wf. split_and!.
    - rewrite !dom_empty_L //.
    - rewrite map_to_list_empty /=. constructor.
    - move=> parent ls tm Hls. rewrite lookup_empty // in Hls. }
  iSplitL "Hpendf".
  { iExists slice.nil. iFrame "Hpendf".
    iExists []. iSplitR; [iApply own_slice_nil |].
    iSplitR; [iApply own_slice_cap_nil |]. rewrite big_sepL2_nil //. }
  iExists slice.nil. iFrame "Hpddelf".
  iExists []. iSplitR; [iApply own_slice_nil |].
  iSplitR; [iApply own_slice_cap_nil | done].
Qed.

(** Peek [own_store_data]'s coherence fact while keeping the resource: the replayed
    doc model [m] is coherent with the store's current history [h]. Used to
    instantiate the receiver-side obligation of [wp_Doc__ApplySyncUpdate] at
    the history the lock reveals. *)
Lemma own_store_data_hist_coh (s_loc : loc) (γs : store_names) (γh : history_names)
    (c : ClientId) (h : list Ev) (m : DocModel)
    (pend : list (TId * IntegrateInput (A := A))) (deleted : gset YjsId) :
  own_store_data s_loc γs γh c h m pend deleted -∗
  own_store_data s_loc γs γh c h m pend deleted ∗ ⌜history_state_coh h m⌝.
Proof.
  iIntros "H". iNamed "H".
  iSplitL "Hstate Hseq HtypesAuth Hhist Hacc Hdelete_set Hstate_agree".
  - iExists client, k, pdel, locs, p, bind, acc.
    iFrame "∗#".
    iPureIntro. split_and!;
      [exact Hclientc | exact Hpendroot | exact Hpendbnd | exact Hregmodel | exact Hhcoh | exact Hctr
      | exact Hacccoh | exact Hdeleted].
  - iPureIntro. exact Hhcoh.
Qed.





(* ----- the observers' tokens -------------------------------------------- *)

Lemma own_observed_alloc (s : snapshot) :
  ⊢ |==> ∃ γo : gname, own_observed γo s ∗ own_observed γo s.
Proof.
  iMod (ghost_var_alloc s) as (γo) "[H1 H2]". iModIntro. iExists γo. iFrame.
Qed.

Lemma own_observed_agree (γo : gname) (s1 s2 : snapshot) :
  own_observed γo s1 -∗ own_observed γo s2 -∗ ⌜s1 = s2⌝.
Proof. iIntros "H1 H2". iDestruct (ghost_var_agree with "H1 H2") as %->. done. Qed.

(** Both halves move together: what a callback does with its token. *)
Lemma own_observed_update (γo : gname) (s1 s2 s' : snapshot) :
  own_observed γo s1 -∗ own_observed γo s2 ==∗ own_observed γo s' ∗ own_observed γo s'.
Proof. iIntros "H1 H2". iMod (ghost_var_update_halves s' with "H1 H2") as "[$ $]". done. Qed.

(** The registered names are bound, by the type registry, to the addresses
    they are registered under. *)
Lemma registered_bindings_lookup (γ : gname) (bind : gmap P loc) (registered : gmap loc (P * list gname)) :
  ghost_map_auth γ 1 bind -∗
  ([∗ map] parent ↦ entry ∈ registered, is_type_binding γ entry.1 parent) -∗
  ⌜∀ parent entry, registered !! parent = Some entry -> bind !! entry.1 = Some parent⌝.
Proof.
  iIntros "Hauth #Hbinds". iIntros (parent entry Hlk).
  iDestruct (big_sepM_lookup _ _ parent entry Hlk with "Hbinds") as "#Hb".
  iDestruct (ghost_map_lookup with "Hauth Hb") as %Hb. iPureIntro. exact Hb.
Qed.

(** The store mints the certificate of a bound root's current snapshot: its
    items and tombstoned ids from the item-set and delete-set authorities,
    the client and history from the store's own, the document's validity
    and the history's reflection from the store invariants. *)
Lemma own_store_data_text_snapshot (s_loc : loc) (γs : store_names) (γh : history_names)
    (c : ClientId) (h : list Ev) (m : DocModel) (pend : list (TId * IntegrateInput (A := A)))
    (deleted : gset YjsId) (name : P) (parent : loc) :
  is_type_binding γs.(sn_types) name parent -∗
  own_store_data s_loc γs γh c h m pend deleted ==∗
  own_store_data s_loc γs γh c h m pend deleted ∗
  is_text_snapshot γs γh name (type_snapshot m deleted name).
Proof.
  iIntros "#Hbind Hown". iDestruct "Hown" as (client k pdel locs p bind acc) "Hown". iNamed "Hown".
  iDestruct (ghost_map_lookup with "HtypesAuth Hbind") as %Hbindlk.
  iDestruct (own_store_state_registry_coh with "Hstate") as %Hreg.
  iDestruct (own_store_state_run_pool_invs with "Hstate") as %Hpoolinv.
  iDestruct (own_store_state_arr_inv with "Hstate") as %Harrinv.
  simpl in Hreg, Hpoolinv, Harrinv.
  destruct (proj1 Hreg name parent Hbindlk) as [tm Htmp].
  have Hdoc : doc_model_get m (RootId name) = tm_arr tm := proj1 Hregmodel name parent tm Hbindlk Htmp.
  (* the items *)
  set (M := (λ tm0 : type_model, (list_to_set (tm_arr tm0) : gset (YjsItem A))) <$> p).
  have HMsub : ∀ (q : loc) (S1 S2 : gset (YjsItem A)), M !! q = Some S1 -> M !! q = Some S2 -> S1 ⊆ S2.
  { move=> q S1 S2 H1 H2. rewrite H1 in H2. injection H2 as <-. done. }
  iMod (auth_gmap_gset_grow_snap γs.(sn_seq) M M (reflexivity _) HMsub with "Hseq") as "[Hseq #Hitems]".
  iDestruct (auth_gmap_gset_frag_lookup γs.(sn_seq) M parent (list_to_set (tm_arr tm)) with "Hitems") as "#Hitems_this".
  { rewrite /M lookup_fmap Htmp //. }
  (* the tombstoned ids *)
  iMod (own_delete_set_tombstoned_lb γs m _ _ (snapshot_deleted_ids (type_snapshot m deleted name)) with "Hdelete_set") as "[Hdelete_set #Hdellb]".
  { move=> i Hi. apply elem_of_snapshot_deleted_ids in Hi as (x & Hx & <-).
    apply elem_of_type_snapshot in Hx as [_ Hbit].
    rewrite -/(pool_tombstoned p) -Hdeleted. exact (bool_decide_eq_true_1 _ (eq_sym Hbit)). }
  (* the history *)
  iDestruct (own_client_history_lb with "Hhist") as "[Hhist #Hhlb]".
  iModIntro. iSplitL.
  { iExists client, k, pdel, locs, p, bind, acc. iFrame "∗#". iPureIntro.
    split_and!; [exact Hclientc | exact Hpendroot | exact Hpendbnd | exact Hregmodel | exact Hhcoh | exact Hctr | exact Hacccoh | exact Hdeleted]. }
  iExists parent, c, h. iFrame "Hbind Hclientpin Hhlb Hdellb".
  iSplit.
  { rewrite /is_type_lb type_snapshot_fst Hdoc. iFrame "Hitems_this". }
  iPureIntro. split.
  - rewrite type_snapshot_fst Hdoc. exact (Harrinv _ _ Htmp).
  - move=> input Hin.
    destruct (delivered_docm_mem h m (RootId name) input Hhcoh Hin) as (it & Hitid & Hitmem).
    exists it. split; [exact Hitid | rewrite type_snapshot_fst; exact Hitmem].
Qed.

(** The authority admits one more (token, name) pair and hands out its
    registration witness. *)
Lemma observers_register (γs : store_names) (S : gset (gname * P)) (γo : gname) (name : P) :
  own γs.(sn_observers) (● S : observersUR) ==∗
  own γs.(sn_observers) (● (S ∪ {[(γo, name)]}) : observersUR) ∗ is_text_observed γs name γo.
Proof.
  iIntros "Ha".
  iMod (own_update _ _ (● (S ∪ {[(γo, name)]}) ⋅ ◯ {[(γo, name)]}) with "Ha") as "H".
  { apply auth_update_alloc. apply local_update_unital_discrete.
    intros z _ Heq. rewrite left_id in Heq. split; first done.
    rewrite -Heq gset_op. set_solver. }
  iModIntro. iDestruct "H" as "[$ $]".
Qed.

Lemma elem_of_registered_tokens (registered : gmap loc (P * list gname)) (γo : gname) (name : P) :
  (γo, name) ∈ registered_tokens registered <->
  ∃ (parent : loc) (γos : list gname), registered !! parent = Some (name, γos) ∧ γo ∈ γos.
Proof.
  rewrite /registered_tokens elem_of_list_to_set list_elem_of_join. split.
  - move=> [l [Hl Hin]]. apply list_elem_of_fmap in Hin as [[parent [name' γos]] [-> He]].
    simpl in Hl. apply list_elem_of_fmap in Hl as [γo' [Heq Hγo]]. injection Heq as <- <-.
    exists parent, γos. split; [by apply elem_of_map_to_list | exact Hγo].
  - move=> [parent [γos [Hlk Hγo]]].
    exists ((λ γo0, (γo0, name)) <$> γos). split.
    + apply list_elem_of_fmap. by exists γo.
    + apply list_elem_of_fmap. exists (parent, (name, γos)). split; [done | by apply elem_of_map_to_list].
Qed.

(** Registering one more observer of a type: the token set grows by its
    (token, name) pair, whether the type had observers or not. *)
Lemma registered_tokens_register (registered : gmap loc (P * list gname)) (parent : loc)
    (name : P) (γos : list gname) (γo : gname) :
  (registered !! parent = Some (name, γos) ∨ (registered !! parent = None ∧ γos = [])) ->
  registered_tokens (<[parent := (name, γos ++ [γo])]> registered) =
  registered_tokens registered ∪ {[(γo, name)]}.
Proof.
  move=> Hcase. apply sets.set_eq. move=> [γo' name'].
  rewrite elem_of_union elem_of_singleton !elem_of_registered_tokens. split.
  - move=> [q [γos' [Hlk Hin]]]. destruct (decide (parent = q)) as [<- | Hne].
    + rewrite lookup_insert_eq in Hlk. injection Hlk as <- <-.
      apply elem_of_app in Hin as [Hin | Hin].
      * left. destruct Hcase as [Hc | [_ Hnil]]; first by exists parent, γos.
        rewrite Hnil in Hin. exfalso. by apply elem_of_nil in Hin.
      * right. apply list_elem_of_singleton in Hin. by subst.
    + rewrite lookup_insert_ne in Hlk; last exact Hne. left. by exists q, γos'.
  - move=> [[q [γos' [Hlk Hin]]] | Heq].
    + destruct (decide (parent = q)) as [<- | Hne].
      * destruct Hcase as [Hc | [Hc _]]; last (rewrite Hc in Hlk; discriminate).
        rewrite Hc in Hlk. injection Hlk as <- <-.
        exists parent, (γos ++ [γo]). rewrite lookup_insert_eq. split; [done | apply elem_of_app; by left].
      * exists q, γos'. rewrite lookup_insert_ne; last exact Hne. done.
    + injection Heq as -> ->. exists parent, (γos ++ [γo]). rewrite lookup_insert_eq.
      split; [done | apply elem_of_app; right; by apply list_elem_of_singleton].
Qed.

End store_heap.
