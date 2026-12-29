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

## Ordering a compact peek

A peek reads the pointer word in place. The
[front history](../../src/queues/verus/front_history.rs) records the last
vacancy and at most one later publication. The consumer has the vacancy
view before its acquire. If the acquire reads the publication, it adds
that release to the earlier messages. The history check is repeated for
a retained front. While the returned reference is live, Rust keeps the
loan of the word permission live. Clearing or overwriting that word
requires the permission back.

A relaxed clear records the consumer's complete view after the store.
The [bounded slots](../../src/queues/verus/bounded_physical.rs) keep
that view with the vacancy. A [growing chunk](../../src/queues/verus/growing_physical/life.rs)
includes it in the reader's view. A LINK crossing acquires the marker,
clears it and returns the histories of all vacant slots with the
predecessor. A later checkout retains those histories. Disposal ends
that chunk's use.

For an unchanged handle, the same consumer keeps the view across
calls. After a [single-role handoff](single-role-handles.md), a successful
Acquire on the role flag observes the former consumer's Release. With
[multiple consumers](concurrent-consumers.md), the next successful
lock holder acquires the release of its predecessor. A failed claim
permits no access to the front. During growth the consumer acquires
the link before changing chunks.

A [compact borrow](../../src/queues/chunk/compact_payload.rs) requires
the consumer to cover the writer of every earlier entry in the slot's
history. A release store publishes its writer's view. For a relaxed
clear, the consumer retains its own view after the store. Each handoff
must carry that view forward, including across chunk reuse. The
[atomic model](../../../euhedral-weak-memory/PROOFS.md) records each
writer's view independently of what its message publishes. The
consumer keeps the slot on loan through the last use of the reference,
including when a drain or transfer callback reads the front.

## Storage dispatch

The [slot storage trait](../../src/queues/chunk.rs) carries the verified
slot-level contracts directly on `SlotStorage<T>`, backed by the sealed
`SlotSpec<T>` and `SlotOps<T>` implementations for `TaggedSlot<T>` and
`PointerSlot<T>`. Destructor dispatch (`Drop` for `Chunk` and `ChunkPool`),
`ChunkPool` `Send`/`Sync` declarations, layout assertions, and `no_unwind`
slice-access helpers (`slice_get_unchecked`, `slice_iter_mut`,
`slice_iter_mut_next`) live in the minimal
[trusted drop boundary](../../src/queues/chunk/trusted_drop.rs).

Queue initialization, role handoff, chunk linking and cursor
advancement must supply physical authority and the access views in
the same Core invariant. See
[single-role handles](single-role-handles.md) and
[chunk reuse](chunk-reuse.md) for those layers.
