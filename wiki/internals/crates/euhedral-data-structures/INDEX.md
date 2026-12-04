# `euhedral-data-structures` (Layer 1)

[`euhedral-data-structures`](../../../../euhedral-data-structures/src/lib.rs) sits at Layer 1, depending only on `euhedral-hashing` (for `mix32` in `U32SlotMap`) and optionally `loom` under `--cfg loom`. It provides the foundational memory-padded atomics, safe role-typed lock-free chunked queues, single-owner zero-allocation collections, and synchronization cells (`ClaimCell`, `Owned`, `TakeAllStack`, `LifecycleMutex`, `LifecycleRwLock`, `HotScope`) used by every higher crate in the workspace.

## Sub-pages

| Page | Coverage |
|---|---|
| [Padded Atomics & Lock-Free Queues](atomics-and-queues.md) | `CachePadded<T>` 128-byte alignment, Java memory-mode mappings, `AtomicDouble` bit-level CAS, striped adders, `Core` 6-block padded layout, `TaggedSlot` vs. `PointerSlot` / `CompactPointer`, role handles (`Single` / `Multi`), `ChunkPool`, `PartitionedQueue`, and `PlainQueue`. |
| [Plain Hot-Path Collections](collections.md) | Single-owner (`&mut self`) zero-steady-state-allocation structures: `IndexedHeap<K>`, `Slab<T>`, intrusive `ListHead` / `ListLink` / `SlotStore`, `IndexPool`, and `U32SlotMap`. |
| Synchronization Cells (`sync`) | Covered in detail in [Lock Policy & HotScope](../../concurrency/lock-policy-and-hot-scope.md) (`LifecycleMutex`, `LifecycleRwLock`, `HotScope`) and [Synchronization Primitives](../../concurrency/synchronization-primitives.md) (`ClaimCell`, `ClaimGuard`, `Owned`, `TakeAllStack`). |
