(** [wp_Doc__ApplySyncUpdate]: the Doc-level entry point of the sync protocol,
    applying a peer's update batch as one transaction (the structs, then the
    delete spans) and reporting the resulting growth of the ghost history. *)
From New.proof Require Import proof_prelude.
From New.code.github_com.iasakura.cert_yjs Require Import yjs.
From New.generatedproof.github_com.iasakura.cert_yjs Require Import yjs.
From New.proof Require Import core.
From New.proof Require Import prelude.
From New.proof Require Import history.
From New.proof.id Require Import id.
From New.proof.item Require Import item.
From New.proof.ytype Require Import ytype.
From New.proof.transaction Require Import transaction.
From New.proof.store Require Import store.
From New.proof.text Require Import text.
From New.proof.sync_proof Require Import mutex.
From iris.algebra Require Import auth gmap gset.
From iris.algebra.lib Require Import dfrac_agree.
From New.proof.doc Require Import model heap.

Section doc_ApplySyncUpdate.

Context `{hG: heapGS Σ, !ffi_semantics _ _}.

Context {sem : go.Semantics} {package_sem : yjs.Assumptions}.

(* [is_store_ref] (from store/store) is generalized over the store lock + item-set RA,
   so mirror its Context here to apply it. *)
Context {sync_pkg : sync.Assumptions}.

Set Default Proof Using "Type*".

Notation A := (list w16).

Notation P := go_string.

Local Notation TId := (TypeId P).

Local Notation Op := (TId * @YjsOperation A)%type.

Local Notation Ev := (@Event Op).

Local Notation DocModel := (gmap TId (list (YjsItem A))).

Context {seq_inG : inG Σ (authR (gmapUR loc (gsetUR (YjsItem A))))}.

Context {acc_inG : inG Σ (authR (gsetUR YjsId))}.

(* [is_store_ref]'s reader-count accounting ties the readers' share to the store's
   [types] map via a [dfrac_agree]; mirror the instance here to apply [is_store_ref]. *)
Context {ftypes_inG : inG Σ (dfrac_agreeR (leibnizO store_state))}.
(* the observers' tokens and registrations (issue #198 Part II), as [store/heap] *)
Context {observed_inG : ghost_varG Σ (list (YjsItem A * bool))}.
Context {observers_inG : inG Σ (authR (gsetUR (gname * go_string)))}.
Context {observers_agree_inG : inG Σ (dfrac_agreeR (leibnizO registered_entries))}.


(** [Doc.ApplySyncUpdate]: the receiving half of the Yjs sync protocol
    (Step2/Update) over the REAL document. It takes the write lock and applies
    the update, its structs and its delete set, to the actual store in one
    transaction ([Transaction.applyUpdate]). The caller owes the structs'
    well-formedness ([update_wf]) and the certificates of both parts
    ([is_update_certified]). There is NO causal-closure or freshness premise:
    the pending buffer plus the batch drain to the fixpoint of the structs'
    dependencies, so whatever history and model the replica is in (revealed
    only under the lock), the structs that are ready are integrated and the
    rest stay buffered.

    What it says of the structs:
    - The replica's history advances: the persistent lower bound
      [is_history_lb γh c (h ++ deliver_ev <$> expand_inputs applied)] says
      that the replica delivered exactly the per-char operations of the
      structs it integrated, [applied].
    - No struct is lost: every input gets the persistent receipt
      [is_accepted γs (in_id x.2)]. The store ties the grow-only set of
      accepted ids to the ids delivered or buffered, so an accepted id is
      FOREVER one or the other. An implementation that discards a struct
      could not mint its receipt. The receipt does not say which of the two
      it is, because the pending buffer moves under interference;
      [own_store_accepted_sound] recovers it under the lock.
    - The integrated structs are content (issue #125): [is_applied_certs]
      bounds each root's grow-only item set from below and names the item of
      every applied operation in it, so every later read
      ([wp_Text__Len] / [wp_Text__CodeUnits], via the history certificate)
      has these items. A buffered struct is covered only by its receipt: it
      reaches no root's content until its dependencies arrive.

    What it says of the delete set (issue #133): [is_applied_certs] holds
    [is_delete_set_lb γs deleted], a lower bound of the store's grow-only
    delete set. Handed to a text ([is_Text_learn_deleted]), it says that no
    read shows a character with an id in [deleted], from now on: a
    character that was here is tombstoned by this very transaction, and one
    that has not arrived is tombstoned by the transaction that integrates
    it. *)
Lemma wp_Doc__ApplySyncUpdate (dv s_loc : loc) (γs : store_names) (γh : history_names)
    (may_insert : go_string -> w16 -> Prop)
    (c : ClientId) (sl sldel : slice.t) (dq dqd : dfrac)
    (inputs : list (TId * IntegrateInput (A := A)))
    (deleted : gset YjsId) (origin : go_string) :
  update_wf inputs ->
  (∀ unit : w16, may_insert origin unit) ->
  {{{ is_pkg_init yjs ∗ is_Doc dv s_loc γs γh may_insert ∗ is_history (A := A) (P := P) γh ∗
      is_store_client γs c ∗
      own_update_structs sl dq inputs ∗
      own_delete_ids sldel dqd deleted ∗
      is_update_certified γh (expand_inputs inputs) deleted }}}
    dv @! (go.PointerType yjs.Doc) @! "ApplySyncUpdate" #sl #sldel #origin
  {{{ (h : list Ev) (applied : list (TId * IntegrateInput (A := A))) (m' : DocModel), RET #();
      own_update_structs sl dq inputs ∗
      own_delete_ids sldel dqd deleted ∗
      is_history_lb γh c (h ++ (deliver_ev <$> expand_inputs applied)) ∗
      ([∗ list] x ∈ inputs, is_accepted γs (in_id x.2)) ∗
      is_applied_certs γs applied deleted m' }}}.
Proof.
  move=> Hwf Hanything.
  wp_start as "(#His_doc & #Hishist & #Hpin & Hupd & Hdel & #Hcertified)".
  iNamed "His_doc". subst s_loc. wp_auto.
  (* the batch is one transaction: the structs, then the delete spans *)
  wp_apply (wp_transact dvv.(yjs.Doc.store') γs γh origin _
              (λ c0 h' m' pend' tombs',
                 ∃ (h : list Ev) (applied : list (TId * IntegrateInput (A := A))) (m'' : DocModel),
                   ⌜c0 = c⌝ ∗
                   own_update_structs sl dq inputs ∗ own_delete_ids sldel dqd deleted ∗
                   is_history_lb γh c (h ++ (deliver_ev <$> expand_inputs applied)) ∗
                   ([∗ list] x ∈ inputs, is_accepted γs (in_id x.2)) ∗
                   is_applied_certs γs applied deleted m'')%I
              with "[$His_store Hupd Hdel structs deletes]").
  { rewrite /closure_runs_transaction.
    iIntros (tr c0 h m pend tombs Ψ) "Htx HΨ".
    wp_auto.
    (* the client pin identifies the transaction's client with the caller's *)
    iDestruct (own_transaction_client_pin with "Htx") as "[Htx #Hpin0]".
    iDestruct (is_store_client_agree with "Hpin0 Hpin") as %->.
    wp_apply (wp_Transaction__applyUpdate tr _ sl sldel dq dqd γs γh origin c h m pend inputs tombs ∅ ∅ deleted ∅ Hwf
                with "[$Hishist $Htx $Hupd $Hdel $Hcertified]").
    iIntros (applied rest m' tombs' tombstoned' changed')
      "(Hupd & Hdel & Htx & %Hdrain & %Hnoloss & %Hpass & %Hcsub & #Happlied)".
    (* the delivery receipt: the transaction's history is now the grown one,
       so its lower bound certificate is a projection *)
    iDestruct (own_transaction_history_lb with "Htx") as "[Htx #Hlb]".
    (* mint the ENFORCEABLE no-loss receipts: every input's id is accepted, hence
       (by the store invariant) forever delivered-or-buffered; a discarding
       implementation could not produce these fragments *)
    iMod (own_transaction_accept_batch _ _ _ _ _ _ _ _ _ _ _ _ _ inputs
            ltac:(move=> x Hx; exact (input_accounted_id _ _ _ (Hnoloss x Hx)))
            with "Htx") as "[Htx #Haccepts]".
    wp_auto.
    iApply ("HΨ" $! (h ++ (deliver_ev <$> expand_inputs applied)) m' rest tombs'
              (∅ ∪ inputs_char_ids applied) tombstoned' changed').
    iFrame "Htx".
    iSplitR.
    { (* this origin may insert anything *)
      iPureIntro. move=> root item _. apply Forall_forall => unit _.
      rewrite Hmay_insert. exact (Hanything unit). }
    iExists h, applied, m'. iFrame "Hupd Hdel Hlb Haccepts Happlied". done. }
  iIntros "HQ". iDestruct "HQ" as (c0 h' m' pend' tombs') "HQ".
  iDestruct "HQ" as (h applied m'') "(-> & Hupd & Hdel & #Hlb & #Haccepts & #Happlied)".
  wp_auto.
  iApply ("HΦ" $! h applied m''). by iFrame "Hupd Hdel Hlb Haccepts Happlied".
Qed.

End doc_ApplySyncUpdate.
