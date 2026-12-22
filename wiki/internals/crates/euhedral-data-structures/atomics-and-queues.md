# Padded Atomics & Lock-Free Queues

[`euhedral-data-structures::atomics`](../../../../euhedral-data-structures/src/atomics/mod.rs) and [`euhedral-data-structures::queues`](../../../../euhedral-data-structures/src/queues/mod.rs) port the upstream Java concurrent counters and `BaseConcurrentQueue` family while replacing prose thread-role rules with compile-time Rust role handles and packing pointer-sized elements into single-word atomic slots.

## 128-Byte Cache Padding & Padded Atomics (`src/atomics/`)

[`CachePadded<T>`](../../../../euhedral-data-structures/src/atomics/padding.rs) wraps `T` in `#[repr(align(128))]` -- two 64-byte x86/ARM cache lines -- preventing both direct false sharing and Intel/AMD spatial-prefetcher adjacent-line interference (matching upstream Java's 128-byte runs of dead `long` padding fields).

| Type | File | Semantics & Invariants |
|---|---|---|
| `AtomicDouble` / `PaddedAtomicDouble` | [`atomic_double.rs`](../../../../euhedral-data-structures/src/atomics/atomic_double.rs), [`padded_atomic_double.rs`](../../../../euhedral-data-structures/src/atomics/padded_atomic_double.rs) | Stores `f64` inside `AtomicU64` via `to_bits`/`from_bits`. **Bitwise CAS semantics:** `compare_and_set` compares raw IEEE-754 bits, so identical `NaN` bit patterns match each other while `+0.0` does **not** match `-0.0`. |
| `PaddedAtomicLong` | [`padded_atomic_long.rs`](../../../../euhedral-data-structures/src/atomics/padded_atomic_long.rs) | `CachePadded<AtomicI64>` with wrapping integer arithmetic matching Java `long`. |
| `PaddedAtomicLongArray` / `PaddedAtomicDoubleArray` | [`padded_atomic_long_array.rs`](../../../../euhedral-data-structures/src/atomics/padded_atomic_long_array.rs), [`padded_atomic_double_array.rs`](../../../../euhedral-data-structures/src/atomics/padded_atomic_double_array.rs) | Backed by [`PaddedSlots`](../../../../euhedral-data-structures/src/atomics/padded_slots.rs) (`Box<[Atomic*]>`), placing logical element `i` at physical slot `((i + 1) << stride_shift) - 1`. Defaults to **64-byte** slot spacing (`SHIFT_64 = 3`, `pad128 = false` in `new`/`with_length`); **128-byte** spacing (`SHIFT_128 = 4`) is opt-in via `with_options(length, bounds_check, /*pad128=*/ true)` (stepping `stride_shift` down if the padded length exceeds `i32::MAX`). |
| `PaddedLongAdder` / `PaddedDoubleAdder` | [`padded_long_adder.rs`](../../../../euhedral-data-structures/src/atomics/padded_long_adder.rs), [`padded_double_adder.rs`](../../../../euhedral-data-structures/src/atomics/padded_double_adder.rs) | Striped high-contention accumulators (`PaddedSlots` + [`thread_random::next_u64()`](../../../../euhedral-data-structures/src/atomics/thread_random.rs)). `add`/`increment`/`decrement` pick a uniformly random slot on each update (`64`-byte default stride, `128`-byte opt-in via `with_options`), while `*_at(idx)` updates an explicit slot; `sum()` aggregates across logical slots without locking (**not** an atomic linearizable snapshot). |

**Java access-mode mapping across `atomics`:**
- `get` / `set` -> `Ordering::SeqCst` (Java `volatile`)
- `get_acquire` / `set_release` -> `Ordering::Acquire` / `Ordering::Release`
- `get_opaque` / `set_opaque` and `get_plain` / `set_plain` -> `Ordering::Relaxed` (Rust forbids non-atomic data races on shared `&self` references, so `plain` maps to `Relaxed`).

---

## Chunked Lock-Free Queues (`src/queues/`)

### Safe Role Handles (`Single` vs. `Multi`)

[`Queue<T, P, C, S>`](../../../../euhedral-data-structures/src/queues/queue.rs) (`SpscQueue`, `MpscQueue`, `SpmcQueue`, `MpmcQueue`, plus `Pointer*` aliases) separates the shared storage from its producer (`Producer<T, P, S>`) and consumer (`Consumer<T, C, S>`) handles:

- **`Single` role:** At most one live handle may exist at a time. `try_producer` and `try_consumer` return `None` while the role is held. Dropping the handle makes the role available again. A `Single` handle uses `&mut self` to produce or consume items and `&self` to observe queue state.
- **`Multi` role:** `producer` and `consumer` issue cloneable handles. Their methods take `&self`. A contended consumer returns `None` from `poll`, stops early from `drain`, or returns `false` from `clear`.

The constructors ending in `_with_handles` or `_and_handles` issue the initial producer and consumer with the queue.

### Multi-producer proof scope

The multi-producer proof requires less than one full counter cycle between each tail or epoch write actually
observed and a dependent compare-and-exchange. Signed counters use two counter units per item position, leaving
the tail's low bit available for resize. Starting from zero, the sign changes after `2^62` item positions and the same bits
recur after `2^63`. The proof condition applies to each observation independently of elapsed time, throughput,
or total queue lifetime. The queue-level proof still needs to establish coherence across tail, epoch, and head
observations, logical ticket progress, and custody of chunks and slots. Native tests exercise ordinary signed
wrap. The runtime can accept a stale sample after a full cycle, and safe-API behavior in that case remains unresolved.
[Multi-producer proof scope](../../../../euhedral-data-structures/proofs/queues/multi-producer-resize.md#counter-cycle-scope)

### Queue size observations

`size_long` is an estimate during offers and removals. At rest, it is exact
for bounded queues and for unbounded backlogs with `2 * backlog < 2^64 - W`,
where `W` is the chunk's window in counter units. A consumer still checks
the front slot for an item. [Idle queue size](../../../../euhedral-data-structures/proofs/queues/sizing-and-indexing.md#idle-queue-size)

### Six-Block 128-Byte Padded `Core` Layout

[`queues/core.rs`](../../../../euhedral-data-structures/src/queues/core.rs) lays out `#[repr(C)] struct Core<T, S>` in six dedicated `CachePadded` (128-byte) blocks matching upstream `BaseConcurrentQueue`'s inheritance padding:

| Block | Field | Read/Write Traffic |
|---:|---|---|
| 1 | `tail: CachePadded<AtomicU64>` | Written by producers (`SHIFT`-scaled counter + `RESIZING` flag bit); read by `size_long()`. |
| 2 | `consumer: CachePadded<ConsumerState<T, S>>` | `head: AtomicU64` + `head_chunk: UnsafeCell<*mut Chunk<T, S>>`; mutated only by the active consumer, read by producers only when `tail` catches `epoch`. |
| 3 | `producer: CachePadded<ProducerState<T, S>>` | `epoch: AtomicU64` + `tail_chunk: AtomicPtr<Chunk<T, S>>`; mutated on window refresh or chunk growth. |
| 4 | `config: CachePadded<Config>` | Read-only after construction (`chunk_len`, `chunk_mask`, `window`, `bounded`, `capacity`, `max_consume_batch`) -- never invalidated by traffic. |
| 5 | `shared: CachePadded<Shared<T, S>>` | Cold/boundary state: `ChunkPool`, `chunks_allocated`, `producer_taken`, `consumer_taken`. |
| 6 | `mc_lock: CachePadded<AtomicU64>` | Touched only by `SpmcQueue` / `MpmcQueue` consumers. |

### Ring Chunks, `RESIZING`, and `ChunkPool`

- **Bounded vs. unbounded:**
  - `Queue::bounded(capacity)` (`0 < capacity < MAX_SIZE`) allocates one ring of `round_chunk_size(capacity + 1)` slots (leaving one spare slot to distinguish full from empty) and never allocates again; `offer` returns `Err(item)` untouched when full.
  - `Queue::new(chunk_size)` / `Queue::with_pool(chunk_size, max_pooled_chunks)` links a new power-of-two `Chunk` when the current ring fills: the producer claims the `RESIZING` bit on `tail` (concurrent multi-producers spin briefly in a CAS loop until the linking producer clears `RESIZING`), stores `Chunk::next`, and marks the transition slot `LINK` (`Release`). When the consumer reaches `LINK`, it follows `Chunk::next`, clears the link, and returns the spent chunk to `ChunkPool`.
- **`ChunkPool` ([`queues/chunk.rs`](../../../../euhedral-data-structures/src/queues/chunk.rs)):** A lock-free ring of retired `*mut Chunk` pointers guarded by try-claims (`pop` and `push` never wait; if a push races or the pool is at `max_pooled_chunks`, the retired chunk is simply freed). Loom-modeled under `queues::chunk::loom`.
- **Drain semantics:** In `euhedral-data-structures`, `drain(limit, sink)`, `drain_while(stop, limit, sink)` (leaves the first matching element queued), `drain_all`, and `drain_to` mean *removing items from a queue* -- distinct from `euhedral-core`'s lattice *drain* (stop accepting new work and finish in-flight frames).

### Slot Representations: `TaggedSlot<T>` vs. `PointerSlot<T>` (`CompactPointer`)

[`queues/chunk.rs`](../../../../euhedral-data-structures/src/queues/chunk.rs) provides two `SlotStorage<T>` implementations:

1. **`TaggedSlot<T>` (default for arbitrary `T`):** Pairs `state: AtomicU8` (`EMPTY = 0`, `FULL = 1`, `LINK = 2`) with `UnsafeCell<MaybeUninit<T>>`. Publishing writes `T` then `state.store(FULL, Release)`; consuming `Acquire`-loads `state`, reads `T`, and `Relaxed`-stores `EMPTY` (safe because producers reuse the slot only after `Acquire`-loading `consumer.head`, which the consumer updates with `Release` after clearing the slot).
2. **`PointerSlot<T: CompactPointer>` (single-word 8-byte slot):** Used by `PointerMpscQueue` / `PointerMpmcQueue` / `PartitionedPointerMpscQueue` for `FrameBox` and `TypedFrame<F>`. Packs state and pointer into one `AtomicPtr<u8>`:
   - `null_mut()` -> `EMPTY`
   - `ptr::without_provenance_mut(1)` (`LINK_PTR`) -> `LINK`
   - Any non-null, `>= 2`-byte aligned pointer (`addr & 1 == 0`) -> `FULL`

   A compact slot lends a shared reference directly from the stored pointer word. Shared access
   preserves the word without writing to it and retains the original pointer and ownership for
   recovery. Each conversion preserves the logical item. A shared view already exposes that item
   before recovery, and recovery preserves any changes made through valid shared access to the
   separate pointee. The [`CompactPointer` safety contract](../../../../euhedral-data-structures/src/queues/chunk.rs)
   covers representation, shared access, and conversions. Eight `PointerSlot`s fit into a single
   64-byte cache line on 64-bit targets, and publishing is a single `Release` store.

   The [compact slot proof](../../../../euhedral-data-structures/src/queues/chunk/compact_payload.rs)
   binds the publication to an affine lease for the actual pointer, including its provenance.
   Repeated peeks borrow that lease. Taking or exclusively disposing of a full slot consumes
   it, and the consuming side needs the view that covers publication. The queue's role and
   cursor handoff supplies the slot authority and that view.

### `PartitionedQueue` and `PlainQueue`

- **[`PartitionedQueue`](../../../../euhedral-data-structures/src/queues/partitioned.rs):** Bundles `N` independent `Queue`s, each on its own allocation and `CachePadded` lines. `offer_to(idx)` targets an explicit partition, `offer_seeded(seed)` deterministically hashes `seed` to the same partition (preserving FIFO order per seed), and `offer` picks a thread-random partition. Consumers scan partitions in index order; there is no cross-partition ordering.
- **[`PlainQueue<T>`](../../../../euhedral-data-structures/src/queues/plain_queue.rs):** Single-threaded (`&mut self`) FIFO exposing the same batch/drain shape with zero atomics (used for `euhedral-gpu` submitter `Kept` lists and single-owner source queues).
