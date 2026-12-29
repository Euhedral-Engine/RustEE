# Proofs for euhedral-data-structures

## Verification scope

[Verus](https://github.com/verus-lang/verus) checks the active release
implementations listed as proven in the [file manifest](../verus-files.toml)
against their specifications. It also checks how verified callers use
those contracts. For example, the bounded queue proofs cover reading the
published front and releasing its slot for reuse. The mailbox proofs
cover ownership of the value installed or removed by a swap. Each
operation's proof applies under its stated conditions, including the
[multi-producer counter limits](queues/counter-limits.md).

Some contracts rely on trusted Rust code. Raw pointer conversion must
preserve the allocation and ownership described by its contract. Standard
locks must supply the exclusivity their contracts promise. Cleanup depends
on native destructor dispatch and panic handling. The
[trust checks](../../docs/verus/trust-checks.md) audit the proof boundary,
including file labels, trusted file digests and selected native call
paths. The native behavior behind these contracts requires review.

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

## Runtime coverage

Ordinary tests exercise compiled public interfaces, thread-safety bounds
and allocation behavior. The two data-structures
[Miri shards](../../scripts/ci/miri-shards.json) exercise selected trusted
boundaries involving raw pointers, synchronization, destruction and
unwinding.

## Running the checks

[Run the release verification and audits](verification.md) to check the
proof counts, inspect the functions Verus checked, and run the probes.
