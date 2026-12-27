(** [wp_Doc__ApplyEncodedUpdate]: the byte-level entry point of the update
    path (issue #107, W3b). Decode one wire message with the deployment's
    codec value and apply the update through [wp_Doc__ApplySyncUpdate].

    Everything the apply needs comes off the wire protocol
    [is_certified_update_message]: the decode fact closes the codec's failure
    branch (dead under the protocol), [update_wf] discharges the no-wrap and
    rootedness premises, and [is_update_certified] is the certificate of the
    structs and of the delete set. The caller learns what
    [wp_Doc__ApplySyncUpdate] tells: every decoded struct is [is_accepted] by
    the store (forever delivered-or-buffered), the client's history visibly
    grew by the applied portion, and no read shows a character that the
    decoded delete set names, from now on ([is_applied_certs]). *)
From New.proof Require Import proof_prelude.
From New.code.github_com.iasakura.cert_yjs Require Import yjs.
From New.generatedproof.github_com.iasakura.cert_yjs Require Import yjs.
From New.proof Require Import core.
From New.proof Require Import prelude.
From New.proof Require Import history.
From New.proof Require Import certified_update_message.
From New.proof.id Require Import id.
From New.proof.item Require Import item.
From New.proof.ytype Require Import ytype.
From New.proof.store Require Import store.
From New.proof.text Require Import text.
From New.proof.sync_proof Require Import mutex.
From iris.algebra Require Import auth gmap gset.
From iris.algebra.lib Require Import dfrac_agree.
From New.proof.doc Require Import model heap ApplySyncUpdate.

Section doc_ApplyEncodedUpdate.

Context `{hG: heapGS Σ, !ffi_semantics _ _}.

Context {sem : go.Semantics} {package_sem : yjs.Assumptions}.

Context {sync_pkg : sync.Assumptions}.

Set Default Proof Using "Type*".

Notation A := (list w16).

Notation P := go_string.

Local Notation TId := (TypeId P).

Local Notation Input := (TId * IntegrateInput (A := A))%type.

Local Notation Ev := (@Event (TId * @YjsOperation A)).

Context {seq_inG : inG Σ (authR (gmapUR loc (gsetUR (YjsItem A))))}.

Context {acc_inG : inG Σ (authR (gsetUR YjsId))}.

Context {ftypes_inG : inG Σ (dfrac_agreeR (leibnizO store_state))}.
(* the observers' tokens and registrations (issue #198 Part II), as [store/heap] *)
Context {observed_inG : ghost_varG Σ (list (YjsItem A * bool))}.
Context {observers_inG : inG Σ (authR (gsetUR (gname * go_string)))}.
Context {observers_agree_inG : inG Σ (dfrac_agreeR (leibnizO registered_entries))}.

Context (decode : list u8 -> option (list Input * gset YjsId)).

Lemma wp_Doc__ApplyEncodedUpdate (dv s_loc : loc) (γs : store_names)
    (γh : history_names) (may_insert : go_string -> w16 -> Prop)
    (c : ClientId) (f : func.t) (s : slice.t) (dq : dfrac)
    (data : list u8) (origin : go_string) :
  (∀ unit : w16, may_insert origin unit) ->
  {{{ is_pkg_init yjs ∗ is_Doc dv s_loc γs γh may_insert ∗ is_history (A := A) (P := P) γh ∗
      is_store_client γs c ∗ codec_spec decode f ∗
      s ↦*{dq} data ∗ is_certified_update_message decode γh data }}}
    dv @! (go.PointerType yjs.Doc) @! "ApplyEncodedUpdate" #f #s #origin
  {{{ (h : list Ev) (inputs applied : list Input) (deleted : gset YjsId)
      (m' : gmap TId (list (YjsItem A))), RET #true;
      s ↦*{dq} data ∗
      ⌜decode data = Some (inputs, deleted)⌝ ∗
      is_history_lb γh c (h ++ (deliver_ev <$> expand_inputs applied)) ∗
      ([∗ list] x ∈ inputs, is_accepted γs (in_id x.2)) ∗
      is_applied_certs γs applied deleted m' }}}.
Proof.
  move=> Hanything.
  wp_start as "(#His_doc & #Hishist & #Hpin & #Hcodec & Hs & #Hprot)".
  iDestruct "Hprot" as (inputs deleted) "(%Hdecodes & %Hwf & #Hcertified)".
  destruct Hdecodes as (decoded & Hdec & Hsame).
  wp_auto.
  wp_apply ("Hcodec" with "[$Hs]").
  iIntros (ok sl sldel) "[Hs Hres]".
  destruct ok; last first.
  { (* dead under the protocol: the message decodes *)
    iDestruct "Hres" as %Hnone. rewrite Hdec in Hnone. discriminate. }
  iDestruct "Hres" as (decoded' deleted') "(%Hdec' & Hupd & Hdel)".
  rewrite Hdec in Hdec'. injection Hdec' as <- <-.
  (* the decoder's slice denotes the certified batch too: the two are the
     same encoded structs *)
  iDestruct (own_update_structs_same_encoded_struct _ _ _ _ Hsame with "Hupd") as "Hupd".
  wp_auto.
  wp_apply (wp_Doc__ApplySyncUpdate _ _ _ _ may_insert c _ _ _ _ inputs deleted origin Hwf Hanything
              with "[$His_doc $Hishist $Hpin $Hupd $Hdel $Hcertified]").
  iIntros (h applied m') "(Hupd & Hdel & #Hlb & #Haccepts & #Happlied)".
  wp_auto.
  iApply ("HΦ" $! h decoded applied deleted m').
  iFrame "Hs Hlb Happlied". iSplit; first done.
  (* acceptance is by id, and the same encoded struct has the same id *)
  iApply big_sepL_forall. iIntros (i x Hx).
  destruct (Forall2_lookup_l _ _ _ _ _ Hsame Hx) as (y & Hy & Heq & _).
  rewrite Heq. iApply (big_sepL_lookup _ _ i y Hy with "Haccepts").
Qed.

End doc_ApplyEncodedUpdate.
