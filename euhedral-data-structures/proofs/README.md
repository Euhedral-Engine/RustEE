# Proofs for euhedral-data-structures

[Verus](https://github.com/verus-lang/verus) verifies the release build across
all five subsystems of `euhedral-data-structures`: atomics, collections, pools,
queues, and synchronization. Every operational source file is labeled
`// verus: proven`; the [file manifest](../verus-files.toml) lists every proven
source and proof-client test file and pins a SHA-256 digest for each minimal
trusted boundary that needs manual review. The only plain files in `src/` are
non-operational formatting, test-only helpers, erased non-Verus type aliases,
and module roots. The workspace
[trust checks](../../docs/verus/trust-checks.md) enforce those labels and check
which functions Verus verified.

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

Regular Rust and Bazel CI exercise compiled entry points across all five
subsystems, public API and auto-trait compatibility, allocation bounds, and
end-to-end smoke paths. The Verus proofs replace the crate's former Loom models
and duplicate concurrency, arithmetic, invariant, and state-machine tests.
Single-threaded Miri shards remain for the unproven trusted boundaries:
raw-pointer custody (`box_lease`, `PointerSlot`, `TakeAllStack`, `Mailbox`,
`ClaimCell`, `CompletionHook`, `Owned`), `Drop` and unwind safety across
collections, queues, pools, and synchronization wrappers, and allocation
boundaries. The `ClosableCount` runtime tests continue to exercise Rust
destructor dispatch.

## Running the checks

[Run the release verification and audits](verification.md) to check the
proof counts, inspect the functions Verus checked, and run the probes.
