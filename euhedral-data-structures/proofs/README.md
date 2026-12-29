# Proofs for euhedral-data-structures

The [file manifest](../verus-files.toml) separates code checked by
[Verus](https://github.com/verus-lang/verus) from trusted files whose
contents require review. In a checked client the verifier checks the
calls and the conclusions the client draws from their contracts. The
[trust checks](../../docs/verus/trust-checks.md) check the file labels,
digests and selected native call paths. The native object-pool adapters,
standard lock operations and destructor dispatch are examples of
operational code at this boundary.

## Atomics

- [ClosableCount](atomics/closable-count.md)
- [Padded integer atomics and array geometry](atomics/padded-integer-atomics.md)
- [Floating-point atomics and striped counters](atomics/floating-point-and-striped-counters.md)

## Collections

- [IndexPool](collections/index-pool.md)
- [IndexedHeap](collections/indexed-heap.md)
- [Intrusive lists](collections/intrusive-lists.md)
- [Slab](collections/slab.md)
- [U32SlotMap](collections/u32-slot-map.md)

## Pools

- [Bounded pool stacks](pool/banked-lifo.md)
- [Cohort pop admission](pool/cohort-admission.md)
- [Cohort removal](pool/cohort-removal.md)
- [Free-index stack bitmap](pool/free-index-stack.md)
- [Object pools](pool/object-pools.md)
- [Size-class pool admission and slot ownership](pool/size-class-pool.md)

## Queues

- [Queue sizing and indexing](queues/sizing-and-indexing.md)
- [Chunk reuse](queues/chunk-reuse.md)
- [Slot payload ownership](queues/slot-payload-ownership.md)
- [Bounded slot lifetime and publication](queues/bounded-slot-lifetime.md)
- [Bounded poll, peek and slot reuse](queues/bounded-consumer.md)
- [Single-role queue handles](queues/single-role-handles.md)
- [Bounded producer ownership](queues/bounded-producer-ownership.md)
- [Single-producer queue credit](queues/single-producer-credit.md)
- [Multi-producer reservation and resize](queues/multi-producer-resize.md)
- [Counter limits for multi-producer queues](queues/counter-limits.md)
- [Vector prefix fill](queues/vector-prefix-fill.md)
- [Transfer destinations](queues/transfer-destinations.md)
- [PlainQueue](queues/plain-queue.md)
- [Concurrent consumers](queues/concurrent-consumers.md)
- [Partitioned queues](queues/partitioned-queues.md)
- [Automatic queue and pool cleanup](queues/automatic-cleanup.md)

## Synchronization

- [ClaimCell](sync/claim-cell.md)
- [CompletionHook](sync/completion-hook.md)
- [Mailbox](sync/mailbox.md)
- [Owned state](sync/owned.md)
- [Lifecycle locks](sync/lifecycle-locks.md)
- [TakeAllStack](sync/take-all.md)
- [Waiters](sync/waiters.md)

## Retained runtime and Miri coverage

The native checks exercise public interfaces, auto-trait compatibility,
allocation bounds and representative compiled operations. The
[Miri selections](../../scripts/ci/miri-shards.json) exercise specific
raw pointer, destruction and unwind paths. These include repeated peeks
across a chunk link, a nested wait unwinding, cleanup of a rejected pool
return and exclusive access after a poisoned lock. The allocation checks
under Miri cover the indexed heap and size-class pool. Tests excluded
by `cfg(not(miri))` run only in ordinary builds.

## Running the checks

[Run the release verification and audits](verification.md) to check the
proof counts, inspect the functions Verus checked, and run the probes.
