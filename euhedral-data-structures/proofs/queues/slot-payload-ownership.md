# Slot payload ownership

An empty slot has one producer with permission to write it. Publication
release-stores the full tag or pointer and records the initialized owner.
The consumer's matching acquire brings the publication into its view.
The readable right is affine and tied to that slot, the latest full
publication, and the access view. A shared peek borrows the right
for the reference's lifetime. Taking or exclusively dropping the payload
consumes it. Reuse depends on the current empty state and the
queue's separately ordered head handoff.

[Tagged storage](../../src/queues/chunk/tagged_payload.rs) uses a pinned
permission cell for the payload and a separate atomic byte. Its
[exclusive destructor](../../src/queues/chunk/tagged_payload/drop.rs)
consumes the initialized permission and destroys the value in place
under panic containment and returns a `Dropped` receipt naming the
destroyed value. The tagged slot is Send for Send items and remains
!Sync.

[Compact storage](../../src/queues/chunk/compact_payload.rs) keeps the
actual pointer and its provenance in one atomic word. Its
[audited native operations](../../src/queues/chunk/compact_payload/native.rs)
rely on the lossless CompactPointer contract for pointer conversions and
the shared representation cast. Permitted changes to the separate
pointee remain visible on recovery. Exclusive cleanup clears the word
and consumes the lease under guarded destruction, returning the same
kind of `Dropped` receipt.

An acquired right retains thread-specific permissions. Compact encoding
binds the lease to its initialization view, and each native operation
requires an access view that covers it. The checked compact handoff
parks the existing `ViewAt` owner in an objective invariant before
the consumer activates it with an acquire. Its separate release
receipt ties restoration to the exact original publication.

The [slot storage trait](../../src/queues/chunk.rs) carries the verified
slot-level contracts directly on `SlotStorage<T>`, backed by the sealed
`SlotSpec<T>` and `SlotOps<T>` implementations for `TaggedSlot<T>` and
`PointerSlot<T>`. Destructor dispatch (`Drop` for `Chunk` and `ChunkPool`),
`ChunkPool` `Send`/`Sync` declarations, Loom switching, layout assertions,
and `no_unwind` slice-access helpers (`slice_get_unchecked`, `slice_iter_mut`,
`slice_iter_mut_next`) live in the minimal
[trusted drop boundary](../../src/queues/chunk/trusted_drop.rs).

Queue initialization, role handoff, chunk linking and cursor
advancement must supply physical authority and the access views in
the same Core invariant. See
[single-role handles](single-role-handles.md) and
[chunk reuse](chunk-reuse.md) for those layers.
