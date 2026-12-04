# Zero-Allocation Steady State

Every heap allocation or deallocation on a per-frame, per-packet, or per-launch path risks allocator lock contention, TLB shootdowns, or kernel page faults. RustEE provides preallocated pools, zero-copy buffer chains, and single-owner collections so steady-state execution performs **zero** heap or driver allocations after warm-up.

## Frame, Graph, and Sequencer Pooling

| Path | Allocating Anti-Pattern | Zero-Allocation Pattern | Source |
|---|---|---|---|
| Lattice frames | `FrameBox::new(...)` per event | Checkout from single-owner [`FrameManager`](../../euhedral-core/src/impls/frame_manager.rs) (default cap `8192`) + [`FrameFactory`](../../euhedral-core/src/impls/frame_factory.rs); default `do_finally` calls `recycle`. (`FrameFactory::replace` is sticky-unordered -- if one `FrameManager` serves mixed ordered and unordered streams, check out via `FrameManager::get()` and overwrite `*frame.header_mut() = FrameHeader::new(...)`, randomizing only unordered frames.) | [`frame_manager.rs`](../../euhedral-core/src/impls/frame_manager.rs) |
| `StageGraph` quanta | Returning boxed host `Ready` tokens or `Vec<ExternalEdge>` per quantum | Keep stage edges on `Marker` / `RetireSlot` (pooled with each run; retry wake-ups are pooled too) and pass `[ExternalEdge; N]` or `Option<ExternalEdge>` to `StageGraph::start`. | [`stage_graph.rs`](../../euhedral-graph/src/stage_graph.rs) |
| `Sequencer` | `Sequencer::ordered` + `register()` (allocates a `Ticket` per item) | Implement [`Entry`](../../euhedral-graph/src/sequencer.rs) with an embedded `Progress` field on your own pooled struct and call `Sequencer::new` + `offer`. | [`sequencer.rs`](../../euhedral-graph/src/sequencer.rs) |
| Unbounded `Queue` growth | `MpscQueue::new(chunk)` dropping retired chunks on bursts | Configure `Queue::with_pool(chunk, max_pooled)` or [`CacheConfig::with_max_pooled_chunks`](../../euhedral-core/src/config/cache_config.rs) (default `0`; raise for bursty cache backlogs) so retired ring chunks recycle wait-free. | [`queue.rs`](../../euhedral-data-structures/src/queues/queue.rs) |
| GPU retirements | Letting `> UNPOLLED_RETIREMENTS` (`252`) statuses accumulate unpolled | Poll/reap streams regularly so retirement MPSC queues stay within their seeded chunk pool (`0` allocations verified across 5,600 retirements in `cuda_alloc.rs`). | [`retire.rs`](../../euhedral-gpu/src/retire.rs) |

## Zero-Allocation and Zero-Copy I/O & HTTP

1. **Monomorphized `IoFrame` completions over boxed closures:** Closure-based `AsyncIo::*_with` methods allocate a `Box<dyn FnOnce>` on submission and typically a `FrameBox` inside the closure. Switch hot socket and UDP loops to [`IoFrame<Outcome>`](../../euhedral-io/src/lib.rs) (`recv_frame_with`, `send_vectored_frame_with`, `recv_udp_frame_with`, `send_udp_frame_with`, `recv_tls_frame_with`) paired with `FrameManager`: `AsyncIo::reap` delivers outcomes via a static function pointer with zero heap allocations.
2. **Scatter-gather `PieceChain` -> `VectoredBuf`:** Build outbound HTTP bodies as [`PieceChain`](../../euhedral-net/src/piece.rs) (2 inline `Piece` slots) and drain via `drain_into_vectored` into [`VectoredBuf`](../../euhedral-io/src/vectored.rs) (`INLINE_IO_SLICES = 8` inline slices). Protocol headers, HTTP/1.1 chunk-size framing, HTTP/2 9-byte frame headers, and payload slices submit in a single `sendmsg` / `WSASend` without copying payload bytes into a contiguous buffer.
3. **Slab-backed `BufferPool` and warm `HeaderList`s:** Carve inbound socket reads from [`BufferPool`](../../euhedral-net/src/piece.rs) (`try_reclaim` reuses `BytesMut` capacity whenever refcounts drop back to `1`) and clear rather than drop `HeaderList` inside recycled `HttpFrame`s so `Vec<HeaderField>` capacity stays warm across requests.
4. **Zero-copy file/arena to socket (`IoMemory` -> `Piece`):** Read storage directly into pinned or preallocated [`HostSlotLease`](../../euhedral-memory/src/io.rs) / [`HostAllocation`](../../euhedral-memory/src/io.rs) via `AsyncIo::read_into`, then wrap the lease in `Piece::from_owned_memory(lease)` (`OwnedSlice::from_io_memory`) to transmit over HTTP without touching userspace `memcpy`.

## Preallocated Single-Owner Hot-Path Collections

Inside a `SourceCell` or frame state, standard `HashMap`, `BinaryHeap`, and `VecDeque` either allocate tombstones/nodes or lack O(1) arbitrary removal. Use [`euhedral-data-structures::collections`](../../euhedral-data-structures/src/collections/mod.rs):

| Collection | Complexity & Memory Guarantee | Ideal Use Case |
|---|---|---|
| [`Slab<T>`](../../euhedral-data-structures/src/collections/slab.rs) + [`ListHead`](../../euhedral-data-structures/src/collections/intrusive_list.rs) / `ListLink` | O(1) insert, remove, pop, and LRU move-to-front/back; vacant slots form an intrusive free list inside the slab allocation. Multiple lists can thread through one `Slab`. | Connection tables, stream multiplexing queues, LRU caches (`GraphCache`, `DnsCache`, `ConnectionPool`). |
| [`IndexedHeap<K>`](../../euhedral-data-structures/src/collections/indexed_heap.rs) | O(1) `peek`/`contains`/`get`; O(log n) `push`/`pop`/`remove`/`update` by dense slot index; tombstone-free. Wrap in `Reverse<K>` for max-heap. | Multiplexed QUIC/HTTP timer wheels, least-loaded connection heaps, positional I/O deadlines. |
| [`IndexPool`](../../euhedral-data-structures/src/collections/index_pool.rs) | Preallocated `0..capacity` stack with 1-bit-per-slot occupancy guard refusing double-free in O(1). | Fixed hardware resource rings (GPU `Span` timing slots, fixed tag tables). |
| [`U32SlotMap`](../../euhedral-data-structures/src/collections/u32_slot_map.rs) | Fixed power-of-two table (`(2 * max_entries).next_power_of_two()`, `<= 50%` load factor) using `mix32` and backward-shift deletion (zero tombstones, zero probe degradation, zero rehashing). | Mapping wire stream IDs (`u32`) to `Slab` indices (`H2Conn`). |
| [`PlainQueue<T>`](../../euhedral-data-structures/src/queues/plain_queue.rs) | Single-threaded chunked FIFO matching concurrent `Queue` batch APIs with zero atomic instructions. | Stream-owned kept-value queues and per-worker scratch queues. |

## Planned Memory Arenas and Capacity Caches

- **`SlotArena` and `ScratchArena` ([`arena.rs`](../../euhedral-memory/src/arena.rs)):** Admit working sets up front via `Planner::admit` and sub-allocate fixed slots (`SlotArena`) or power-of-two blocks (`ScratchArena`) via lock-free free lists. Assert `planner.calls().allocs() == expected_startup_allocs` (`BackendCalls`) in integration tests to prevent accidental steady-state backend regressions.
- **`PinnedHost` capacity cache ([`cuda/backends.rs`](../../euhedral-memory/src/cuda/backends.rs)):** `cuMemHostAlloc` takes ~14.5 ms for 64 MiB and ~180 ms for 1 GiB. `PinnedHost` rounds allocations to power-of-two size classes (`>= 64 KiB`) and caches freed blocks up to its configured byte cap, turning steady-state pinned buffer churn into lock-free queue pops unless explicitly flushed via `PinnedHost::trim`.
