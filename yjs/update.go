package yjs

// Decoded, in-memory update of the verified subset (y-octo: doc/codec/update.rs
// Update + codec/item.rs Item): the Update batch and its updateItem structs.
// The application loop itself lives in Transaction.integrateStructs
// (transaction.go), the *verified core* of apply_update, proved by
// wp_Transaction__integrateStructs in
// src/proof/transaction/integrateStructs.v. Since issue #40 that loop is
// TOTAL: the batch needs no ordering or causal closure, and structs whose
// dependencies (origins / own predecessor) have not arrived are buffered in
// store.pending and drained by later calls, mirroring y-octo's UpdateIterator
// + DocStore.pending.
//
// The byte-level v1 decode (Update::read), GC/Skip nodes and Parent::Id /
// parent_sub remain out of the verified subset. The unverified runtime path for
// those stays in codec.go (//go:build !goose), whose WireCodec decodes a wire
// update into this batch; Doc.ApplyEncodedUpdate (doc.go) takes that decoder
// as a value and hands the batch to the verified Doc.ApplySyncUpdate
// (sync.go).

// updateItem is one decoded insert struct in the verified subset: an item carrying
// its id, both sibling origins, its parent info and its string content, a run of
// one or more UTF-16 code units (y-octo: codec/item.rs Item, as stored in
// codec/update.rs Update.structs). integrateStructs integrates a run as one
// item; the byte decoder (codec.go splitStructs) still hands over one-unit
// structs. Parent::Id / parent_sub are dropped (root types only, #43).
type updateItem struct {
	id            id
	originLeftId  *id
	originRightId *id
	// parentName is the decoded parent (y-octo: Item.parent): non-nil is
	// Parent::String, the name of the root type the item targets; nil is
	// Parent::None, meaning store.repair borrows the parent from the item's
	// resolved left/right neighbour (the wire format only carries a parent for
	// structs with no sibling origins).
	parentName *string
	// content is the run's code units, decoded from the wire's UTF-8 string
	// by the codec. The item built from this struct keeps the slice, so it is
	// never written once the struct is made (content.go).
	content []uint16
}

// deleteSpan is one decoded delete range: the half-open clock interval
// [clock, clock+length) of client's per-client clock space (y-octo: the
// per-client OrderRange of codec/update.rs Update.delete_set, which drives
// DocStore::delete_range). A delete carries no id and consumes no clock, which
// is why the model treats the delete set as state, not as an operation
// (docs/plan-delete-set.md).
type deleteSpan struct {
	client Client
	clock  uint64
	length uint64
}

// Update is the decoded, in-memory update of the verified subset: a batch of
// insert structs in ARBITRARY order, with no causal-closure requirement, plus
// the delete spans that tombstone already-integrated chars (y-octo:
// codec/update.rs Update.structs + Update.delete_set). Each struct carries its
// own parent info, so one update may touch several root types (issue #49).
// Structs whose dependencies are missing are buffered by
// Transaction.integrateStructs in store.pending, and spans whose targets have
// not arrived are buffered in store.pendingDeletes by
// Transaction.applyDeleteSpans (issue #40 discipline,
// issue #133); y-octo's in-update pending_structs / missing_state staging
// fields are out of the verified subset.
type Update struct {
	structs []updateItem
	deletes []deleteSpan
}
