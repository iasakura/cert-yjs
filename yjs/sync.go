package yjs

// Sync-protocol apply path over the real document (issue #51).
//
// A decoded Step2/Update batch is integrated into the document's own store,
// as one transaction (Yjs applyUpdate runs inside transact with local =
// false, src/utils/encoding.js; yrs apply_update on a TransactionMut), with
// the proven conflict-resolving integrate loop (Transaction.integrateStructs)
// and the delete loop (Transaction.applyDeleteSpans), which
// Transaction.applyUpdate runs in this order. There is NO shadow item list:
// the structs go through the real CRDT integration against the real store, so
// the replica's history advances for real. The verified spec
// (wp_Doc__ApplySyncUpdate, src/proof/doc/ApplySyncUpdate.v) reports that
// change as growth of the ghost history certificate is_history_lb, and the
// deletions as the certificate is_delete_set_lb: from here on no read shows a
// character the batch deletes, whether it is already here or arrives later.
//
// This is the receiving half of the sync protocol (y-protocols/sync
// readSyncMessage's Step2/Update case). The byte decoding of the wire update
// into []updateItem is the unverified codec (codec.go, //go:build !goose); the
// sender-side diff (Step1) against the real store is separate follow-on work.
// origin is the transaction's origin (Yjs applyUpdate's third argument,
// transactionOrigin, src/utils/encoding.js:370).
func (d *Doc) ApplySyncUpdate(structs []updateItem, deletes []deleteSpan, origin Origin) {
	transact(d.store, origin, func(tr *Transaction) {
		tr.applyUpdate(structs, deletes)
	})
}
