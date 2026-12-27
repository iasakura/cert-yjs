(** The Yjs wire protocol (issue #107, W3b; issue #131): what every message
    on the wire satisfies, and the specifications the two halves of the codec
    are trusted against.

    API
    - [update_wf inputs] (from [store/model]): the pure honesty facts of a
      batch (the 2^64 no-wrap seam per struct, and [is_pending_rooted]: head
      structs target a named root); they ride the wire protocol rather than
      the server's hypotheses.
    - [decodes_to decode d inputs deleted]: the bytes [d] decode to the
      update with the structs [inputs] and the delete set [deleted] (the ids
      of the characters it says are deleted), up to what the wire does not
      carry: the structs [decode d] reports are, one by one, the same encoded
      struct ([same_encoded_struct], [store/model]) as [inputs]. The two
      differ only in the types of the structs that have an origin: the bytes
      of such a struct do not say which type it belongs to, so [decode]
      reports some type for it, and [inputs] has the type the sender
      integrated it into.
    - [is_certified_update_message decode γh d]: the deployment's
      [ws_message_protocol]. The bytes decode ([decodes_to]) to an honest
      update: well-formed structs, whose per-char expansion is certified
      against the global history [γh], and a delete set that names only
      characters some replica inserted ([is_update_certified]). A receiver
      applies that update ([own_update_structs_same_encoded_struct] turns the
      decoder's slice into its structs), so it can apply any message it is
      handed with no further hypotheses. Persistent.
    - [codec_spec decode f]: the Go decoder value [f] meets [decode]. The
      deployment's [yjs.WireCodec] is TRUSTED to meet it (the same boundary
      codec.go already is, now stated instead of implicit); a future
      goose-translated codec discharges it.
    - [encoder_spec encode g] (from [store/heap], where the update
      observers need it): the Go encoder value [g] meets the abstract
      [encode], the mirror image of [codec_spec] (issue #131). The
      deployment's [yjs.WireEncoder] is trusted to meet it.
    - [codec_pair_spec decode encode decoder encoder]: the three together,
      what a node that both receives and sends takes about the codec: the
      decoder value meets [decode], the encoder value meets [encode], and
      the two abstract halves agree ([codec_roundtrip]).
    - [unit_is_surrogate unit]: the code unit is a UTF-16 surrogate.
      [units_surrogate_free units] / [structs_surrogate_free structs]: no
      code unit (of the list, of the batch) is one. The
      batches the two halves are required to agree on: the wire carries
      UTF-8, which has no encoding of a lone surrogate, and the real encoder
      replaces one by U+FFFD (issue #233).
    - [codec_roundtrip decode encode]: the pure contract between the two
      halves: the encoding of a surrogate-free batch whose characters are
      well formed ([update_wf]: their clocks fit a machine word, which is
      where the real decoder counts them), with any delete set, decodes
      ([decodes_to]) to characters of the batch (structs of its per-char
      expansion) and to deleted ids of that set. Inclusions, not
      equations: the real encoder reorders the structs (clients descending,
      clocks ascending) and writes a struct whose ids it has already written
      only once, neither of which a receiver's safety depends on, and a
      trusted hypothesis assumes no more than the proofs use.

    Laws
    - [decodes_to_decoded]: what [decode] reports is what the bytes decode
      to.
    - [is_certified_update_message_encode]: the encoding of an update that
      is well formed and certified ([is_update_certified], [history]: what an
      update observer is told of the update it is handed) and whose structs
      hold no surrogate satisfies the protocol.

    No ws import here: the predicate is decode plus history certificates, so
    it sits between [store] and [doc]; the ws layer instantiates
    [ws_message_protocol := is_certified_update_message decode γh] at the
    deployment seam (ws_relay.v, ws_env_smoke.v, the adequacy statement). *)
From New.proof Require Import proof_prelude.
From New.code.github_com.iasakura.cert_yjs Require Import yjs.
From New.generatedproof.github_com.iasakura.cert_yjs Require Import yjs.
From New.proof Require Import core.
From New.proof Require Import prelude.
From New.proof Require Import history.
From New.proof.ytype Require Import ytype.
From New.proof.store Require Import store.

Section certified_update_message.

(* [allG] only (no [heapGS]): the protocol must be nameable inside an
   adequacy theorem's initial fancy update, before any node exists.
   [codec_spec], which contains a WP, lives in the second section below. *)
Context {Σ : gFunctors} `{!allG Σ}.

Set Default Proof Using "Type*".

Notation A := (list w16).

Notation P := go_string.

Local Notation TId := (TypeId P).

Local Notation Input := (TId * IntegrateInput (A := A))%type.

(** The abstract codec: which bytes stand for which update (its structs, and
    the ids of the characters it says are deleted) is the application's
    business. The deployment's Go-level codec value is related
    to it by [codec_spec]; the environment peers (ws_env_smoke.v) construct
    messages with a matching encode. Nothing in the server depends on the
    choice beyond being able to read one back. *)
Context (decode : list u8 -> option (list Input * gset YjsId)).

(* ===== definitions ======================================================== *)

(** [decodes_to d inputs deleted]: the bytes [d] decode to the update with
    the structs [inputs] and the delete set [deleted], up to the types of the
    structs that have an origin, which the bytes do not carry
    ([same_encoded_struct]). *)
Definition decodes_to (d : list u8) (inputs : list Input) (deleted : gset YjsId) : Prop :=
  ∃ decoded : list Input,
    decode d = Some (decoded, deleted) ∧ Forall2 same_encoded_struct decoded inputs.

(** The wire protocol: these bytes decode to an honest update. Its structs
    are well formed and every per-char operation of them is a point of the
    global history [γh] (per character, via [expand_inputs], because that is
    what the ghost history holds and what [wp_Transaction__applyUpdate]
    consumes); its delete set names only characters some replica inserted.
    The second is what lets a receiver keep a deletion whose character has
    not arrived: no replica will ever give that id to a character of its own.
    Persistent, as [ws_message_protocol] must be (one message is delivered to
    every member of a room). *)
Definition is_certified_update_message (γh : history_names) (d : list u8) :
    iProp Σ :=
  ∃ (inputs : list Input) (deleted : gset YjsId),
    ⌜decodes_to d inputs deleted⌝ ∗ ⌜update_wf inputs⌝ ∗
    is_update_certified γh (expand_inputs inputs) deleted.

(** [unit_is_surrogate unit]: the code unit lies in the UTF-16 surrogate
    range D800-DFFF. *)
Definition unit_is_surrogate (unit : w16) : Prop :=
  (0xD800 ≤ uint.Z unit ≤ 0xDFFF)%Z.

(** [units_surrogate_free units]: none of the code units is a surrogate. *)
Definition units_surrogate_free (units : list w16) : Prop :=
  ∀ unit, unit ∈ units -> ¬ unit_is_surrogate unit.

(** [structs_surrogate_free structs]: no code unit of the batch is a
    surrogate. *)
Definition structs_surrogate_free (structs : list Input) : Prop :=
  ∀ struct, struct ∈ structs -> units_surrogate_free (in_content struct.2).

(** The pure contract between the two halves of the codec, for the abstract
    [encode] the deployment's encoder is trusted against ([encoder_spec]):
    the encoding of a surrogate-free batch whose characters are well formed,
    with any delete set [deleted], decodes to characters of the batch and to
    ids of the delete set. Well-formedness is a premise because a struct
    whose clocks would pass 2^64 does not come back as its characters: the
    model counts clocks in [nat], the decoder in machine words. *)
Definition codec_roundtrip (encode : list Input -> gset YjsId -> list u8) : Prop :=
  ∀ structs deleted, structs_surrogate_free structs -> update_wf (expand_inputs structs) ->
    ∃ inputs deleted_decoded, decodes_to (encode structs deleted) inputs deleted_decoded ∧
      inputs ⊆ expand_inputs structs ∧ deleted_decoded ⊆ deleted.

(* ===== lemmas ============================================================= *)

#[global] Instance is_certified_update_message_persistent γh d :
  Persistent (is_certified_update_message γh d).
Proof. apply _. Qed.

(** What [decode] reports is what the bytes decode to. *)
Lemma decodes_to_decoded (d : list u8) (decoded : list Input) (deleted : gset YjsId) :
  decode d = Some (decoded, deleted) -> decodes_to d decoded deleted.
Proof. move=> Hdecode. exists decoded. split; [exact Hdecode | exact (same_encoded_struct_refl decoded)]. Qed.

End certified_update_message.

Section codec_spec.

Context `{hG: heapGS Σ, !ffi_semantics _ _}.

Context {sem : go.Semantics} {package_sem : yjs.Assumptions}.

Set Default Proof Using "Type*".

Notation A := (list w16).

Notation P := go_string.

Local Notation TId := (TypeId P).

Local Notation Input := (TId * IntegrateInput (A := A))%type.

Context (decode : list u8 -> option (list Input * gset YjsId)).

(* ===== definitions ======================================================== *)

(** The Go codec value [f] meets the abstract [decode]: on any byte slice it
    reports exactly whether [decode] succeeds, and on success returns a
    struct slice and a delete-span slice denoting the decoded update. *)
Definition codec_spec (f : func.t) : iProp Σ :=
  □ (∀ (s : slice.t) (dq : dfrac) (data : list u8),
      {{{ s ↦*{dq} data }}}
        #f #s
      {{{ (ok : bool) (sl sldel : slice.t), RET (#ok, #sl, #sldel);
          s ↦*{dq} data ∗
          if ok
          then ∃ (inputs : list Input) (deleted : gset YjsId),
               ⌜decode data = Some (inputs, deleted)⌝ ∗
               own_update_structs sl (DfracOwn 1) inputs ∗
               own_delete_ids sldel (DfracOwn 1) deleted
          else ⌜decode data = None⌝ }}}).

(** [codec_pair_spec encode decoder encoder]: the deployment's two codec
    values meet the abstract codec: the decoder value meets [decode]
    ([codec_spec]), the encoder value meets [encode] ([encoder_spec]), and
    the two abstract halves agree ([codec_roundtrip]). What a node that both
    receives and sends takes about the codec; a node that only receives
    takes [codec_spec]. *)
Definition codec_pair_spec (encode : list Input -> gset YjsId -> list u8)
    (decoder encoder : func.t) : iProp Σ :=
  "#Hcodec" ∷ codec_spec decoder ∗
  "#Hencoder" ∷ encoder_spec encode encoder ∗
  "%Hroundtrip" ∷ ⌜codec_roundtrip decode encode⌝.

(* ===== lemmas ============================================================= *)

#[global] Instance codec_spec_persistent f : Persistent (codec_spec f).
Proof. apply _. Qed.

#[global] Instance codec_pair_spec_persistent encode decoder encoder :
  Persistent (codec_pair_spec encode decoder encoder).
Proof. apply _. Qed.

(** What a sender needs to put an update on the wire: its characters are
    well formed, the update is certified ([is_update_certified]) and its
    structs hold no surrogate code unit. Then its encoding satisfies the
    protocol. *)
Lemma is_certified_update_message_encode (encode : list Input -> gset YjsId -> list u8)
    (γh : history_names) (structs : list Input) (deleted : gset YjsId) :
  codec_roundtrip decode encode ->
  structs_surrogate_free structs ->
  update_wf (expand_inputs structs) ->
  is_update_certified γh (expand_inputs structs) deleted -∗
  is_certified_update_message decode γh (encode structs deleted).
Proof.
  move=> Hroundtrip Hfree Hwf. iIntros "#[Hcerts Hdeleted]".
  destruct (Hroundtrip structs deleted Hfree Hwf)
    as (inputs & deleted_decoded & Hdecodes & Hinputs & Hdeleted_decoded).
  have Hone : ∀ y, y ∈ inputs -> length (in_content y.2) = 1%nat.
  { move=> y Hy. exact (expand_inputs_unit_content structs y (Hinputs y Hy)). }
  iExists inputs, deleted_decoded. iSplit; first done.
  iSplit.
  { iPureIntro. destruct Hwf as [Hfits Hrooted]. split.
    - move=> y Hy. exact (Hfits y (Hinputs y Hy)).
    - move=> y Hy. exact (Hrooted y (Hinputs y Hy)). }
  iSplit; last by iApply (is_delete_set_certified_subseteq with "Hdeleted").
  rewrite (expand_inputs_all_singleton inputs Hone) /is_pending_certified.
  iApply big_sepL_forall. iIntros (i y Hy).
  have Hin := Hinputs y (list_elem_of_lookup_2 _ _ _ Hy).
  apply list_elem_of_lookup in Hin as [j Hj].
  iApply (big_sepL_lookup _ _ j y Hj with "Hcerts").
Qed.


End codec_spec.
