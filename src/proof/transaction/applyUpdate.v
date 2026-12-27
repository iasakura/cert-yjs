(** [Transaction.applyUpdate]: one received update, its structs and its delete
    set, applied inside a transaction (issue #133). [integrateStructs]
    integrates the structs whose dependencies are here
    ([transaction/integrateStructs]), [applyDeleteSpans] then applies the
    deletions, the buffered ones first ([transaction/deleteRange]). Between
    the two, a character that was just integrated can be live though its
    deletion is known; [own_transaction_before_deletes] describes that state,
    and no caller of [applyUpdate] sees it. *)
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
From New.proof.store Require Import store.
From New.proof.transaction Require Import model heap wp_private deleteRange integrateStructs.
From iris.algebra Require Import auth gmap gset.
From iris.algebra.lib Require Import dfrac_agree.

Local Open Scope Z_scope.

Section transaction_applyUpdate.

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

(** The update is the structs [inputs] and the delete set
    [received_deletes], in any order and with no causal assumption: the
    caller owes the well-formedness of the structs ([update_wf]) and the
    certificates of both parts ([is_update_certified]). The structs that are ready are integrated
    ([applied]; [wire_drain] names them, what is left in the buffer and the
    document [m']) and no struct is lost ([input_accounted]). For the whole
    delete set the store promises that no read shows a character it names
    ([is_applied_certs]), and the tombstones move as [tombstone_pass] says. *)
Lemma wp_Transaction__applyUpdate (tr s_loc : loc) (sl sldel : slice.t) (dq dqd : dfrac)
    (γs : store_names) (γh : history_names) (origin : go_string)
    (c : ClientId) (h : list Ev) (m : DocModel)
    (pend inputs : list (TId * IntegrateInput (A := A)))
    (deleted inserted tombstoned received_deletes : gset YjsId) (changed : gset P) :
  update_wf inputs ->
  {{{ is_pkg_init yjs ∗ is_history (A := A) (P := P) γh ∗
      own_transaction tr s_loc γs γh origin c h m pend deleted inserted tombstoned changed ∗
      own_update_structs sl dq inputs ∗
      own_delete_ids sldel dqd received_deletes ∗
      is_update_certified γh (expand_inputs inputs) received_deletes }}}
    tr @! (go.PointerType yjs.Transaction) @! "applyUpdate" #sl #sldel
  {{{ (applied rest : list (TId * IntegrateInput (A := A))) (m' : DocModel)
      (deleted' tombstoned' : gset YjsId) (changed' : gset P),
      RET #();
      own_update_structs sl dq inputs ∗
      own_delete_ids sldel dqd received_deletes ∗
      own_transaction tr s_loc γs γh origin c (h ++ (deliver_ev <$> expand_inputs applied)) m' rest
        deleted' (inserted ∪ inputs_char_ids applied) tombstoned' changed' ∗
      ⌜wire_drain m (pend ++ inputs) = (applied, rest, m')⌝ ∗
      ⌜∀ x, x ∈ inputs ->
         input_accounted (h ++ (deliver_ev <$> expand_inputs applied)) rest x⌝ ∗
      ⌜tombstone_pass deleted tombstoned deleted' tombstoned'⌝ ∗
      ⌜changed ⊆ changed'⌝ ∗
      is_applied_certs γs applied received_deletes m' }}}.
Proof using Type*.
  move=> Hwf.
  iIntros (Φ) "(#Hpkg & #Hishist & Htx & Hupd & Hdel & #[Hcerts Hdelcert]) HΦ".
  wp_method_call. wp_call. wp_call. wp_auto.
  wp_apply (wp_Transaction__integrateStructs tr s_loc sl dq γs γh origin c h m pend inputs
              deleted inserted tombstoned changed Hwf
              with "[$Hpkg $Hishist $Htx $Hupd $Hcerts]").
  iIntros (applied rest m' changed') "(Hupd & Htx & %Hdrain & %Hvr & %Hacc & #Hroots & %Hcsub)".
  wp_auto.
  wp_apply (wp_Transaction__applyDeleteSpans with "[$Hpkg $Htx $Hdel $Hdelcert]").
  iIntros (deleted' tombstoned' changed'') "(Htx & Hdel & %Hpass & %Hcsub' & #Hlb)".
  wp_auto.
  iApply ("HΦ" $! applied rest m' deleted' tombstoned' changed'').
  iFrame "Hupd Hdel Htx".
  iSplitR; first done. iSplitR; first done. iSplitR; first done.
  iSplitR; first (iPureIntro; by etrans).
  iFrame "Hroots Hlb". iPureIntro.
  exact (ValidReplay_input_mem (expand_inputs applied) m m' Hvr).
Qed.

End transaction_applyUpdate.
