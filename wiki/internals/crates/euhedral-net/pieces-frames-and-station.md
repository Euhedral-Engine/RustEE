# Pieces, `HttpFrame<C>` & `Station`

## Zero-Copy Bodies & Recycled Message Heads (`src/piece.rs`, `src/message.rs`)

- **`Piece` & `PieceChain` ([`src/piece.rs`](../../../../euhedral-net/src/piece.rs)):**
  - `Piece` wraps `bytes::Bytes` (`O(1)` `Clone`, `slice`, `split_to` over pooled slabs or `&'static [u8]`). `Piece::from_owned_memory<M: IoMemory>(mem)` delegates to `euhedral_io::OwnedSlice::from_io_memory(mem).into_bytes()`, bridging `euhedral-memory` pinned host arenas with zero byte copies and zero `unsafe` in `euhedral-net`.
  - `PieceChain` holds `2` inline `Piece` slots plus a capacity-preserving overflow `Vec<Piece>`. Pushing a 0-byte `Piece` is a no-op so empty pieces never serialize spurious `0\r\n` HTTP/1.1 EOF chunks. `drain_into_vectored(&mut VectoredBuf, max_bytes)` transfers slices directly into `AsyncIo::send_vectored_frame_with`.
- **`BufferPool`:** Single-owner slab pool carving frozen `Piece` slices from reusable `BytesMut` chunks (`try_reclaim` recovers full capacity once in-flight `Piece` refcounts drop to `1`).
- **`KnownHeader`, `HeaderValue`, and `HeaderList` ([`src/message.rs`](../../../../euhedral-net/src/message.rs)):**
  - `KnownHeader` (`#[repr(u8)]`) matches standard lowercase HTTP/1.1, HPACK, and QPACK headers in `O(1)`; `CustomHeaderName` encapsulates validated lowercase RFC `tchar` tokens sliced zero-copy from receive `Piece`s.
  - `HeaderValue` validates allowed octets (`0x09` or `0x20..=0x7e`) and carries `is_sensitive()`: sensitive fields (`Authorization`, `Proxy-Authorization`, `Cookie`, `Set-Cookie`, or caller-marked) always encode as Never-Indexed literals in HPACK/QPACK and are stripped on cross-origin redirects.
  - `HeaderList` (`Headers`) lives inside pooled `HttpFrame`s and retains its `Vec` allocation across `clear()` (`recycle_headers`).

## First-64B Cache-Line Layout & Reuse of `HttpFrame<C>` (`src/frame.rs`)

[`HttpFrame<C>`](../../../../euhedral-net/src/frame.rs) uses `#[repr(C)]` with a compile-time layout assertion (`const { assert!(offset_of!(HttpFrame<Arc<()>>, inbound) <= 24) }`) so hot dispatch fields share the first 64-byte L1 cache line with `euhedral_core::frames::FrameHead` (`40` bytes):

```text
Byte 0..40   euhedral_core::frames::FrameHead (FrameHeader 32B + &'static FrameVTable 8B)
Byte 40..56  HttpFrameHot (16B):
               method:         CommunicationMethod (1B: SingleResponse=0, ClientStream=1, ServerStream=2, Bidi=3)
               inbound_tag:    u8 (1B)
               flags:          u16 (2B: ordered, end_of_stream, response_committed)
               consumed_bytes: u32 (4B: payload bytes credited to stream window on recycle)
               stream_token:   StreamToken (8B: packed (conn_slot: u32) << 32 | (stream_gen_id: u32))
Byte 56..64  context: C (8B when C = Arc<Service> or thin handler pointer)
Byte 64+     Cold/payload fields: ServerInbound, ServerResponder, Recycler<Self>
```

### Mandatory `FrameManager::get()` Checkout Rule (`checkout_http_frame`)

Each per-connection `TcpConnSource<H>` or `QuicEndpointSource<H>` `FrameManager` serves both `ordered: true` and `ordered: false` routes across streams. Never use `FrameFactory::replace` here (which preserves `was_parallel = !is_ordered()` across reuses and would permanently randomize subsequent ordered streams!). Instead, `checkout_http_frame` calls `FrameManager::get()` directly and overwrites the entire `FrameHeader` on every checkout:
- Sets `*frame.header_mut() = FrameHeader::with_kill_switch(stream_id_hash, Some(kill_switch))` (reusing the previous `Arc<AtomicBool>` whenever `load(Relaxed) == false` so sequential streams allocate zero `Arc`s), and
- Calls `randomize_hash` **only** when `!ordered`.

### Four `CommunicationMethod` Shapes & Finalizer Guarantees

- `CommunicationMethod::{SingleResponse, ClientStream, ServerStream, Bidi}` governs auto-completion: `ServerResponder::respond(head, pieces)` automatically completes `SingleResponse` and `ClientStream`, whereas `ServerResponder::open_stream(head) -> ServerStreamSender` streams incremental `PieceChain`s and trailers on `ServerStream` and `Bidi`.
- If a terminal `SingleResponse` or `ClientStream` frame finishes `do_finally` without answering (and was not canceled), `ServerResponder` automatically queues a caller-formatted `500` error reply; `do_finally_with_error` emits a `500` reply if uncommitted or `RST_STREAM(INTERNAL_ERROR)` / `H3_INTERNAL_ERROR` / chunked abort if headers were already committed.

## `ClaimCell` Notification Slots, `StreamTxBudget`, and `StreamSourceHandle` (`src/frame.rs`)

`euhedral-net/src/` contains zero `MpmcQueue` and zero `QueueIngestSink` instances:

- **`FrameNotifySlot` (`CancelHandle`, `DrainHandle`, `PeerEofHandle`):** Embeds an inline `ClaimCell<Option<FrameBox>>` paired with an `Arc<AtomicBool>` (`kill_switch`, `draining`, or `peer_eof`) via `SeqCst` Dekker handoff and an optional `WeakReadySink` (`Weak<ReadyQueue>`), eliminating upfront per-handle queue allocations and preventing reference cycles on immediate completion.
- **`StreamTxBudget`:** Tracks unsent response body bytes lock-free (`unsent_bytes: AtomicUsize`, `closed: AtomicBool`, cap `HttpServerConfig::max_stream_tx_bytes`) and stores `(min_free_bytes, FrameBox)` atomically together in a single `ClaimCell<Option<(usize, FrameBox)>>` paired with `has_waiter: AtomicBool` and a `WeakReadySink`.
- **`StreamSourceHandle`:** Implements `LatticeSource` for opt-in per-stream subgraphs (`AttachSubgraph`) and `ClientResponseSource`, pushing via `DownstreamSlot::fast_receiver()` and supporting `pull()` with `peeked` retention.

## Dual Connection Queues (`OutboundCmd` vs. `ControlInbox`) and `StreamCredit`

Every connection/endpoint source separates caller data queues from internal control/credit queues to prevent flow-control deadlocks:

1. **Unbounded `OutboundCmd` (`MpscQueue::with_pool`):** Carries caller `respond`, `send_pieces`, `send_trailers`, and `reset` commands. The queue has no count limit; bytes are bounded by the per-stream byte budget (`StreamTxBudget` on the server, `PendingByteBudget` on the client), so `send_pieces` returns `Err(Refused { reason: QueueFull, .. })` with the caller's `PieceChain` untouched only when that budget is full, and a closed stream refuses with its own reason.
2. **Unbounded non-refusable `ControlInbox` (`MpscQueue::with_pool`):** Carries only bounded-cardinality internal events (`StreamCreditReplenished`, `ReloadTls`, `ReloadDns`, stop/drain escalation, and I/O completions).
3. **Cross-worker `StreamCredit` wakeup:** When `HttpFrame::do_finally` finishes on any worker, it adds `consumed_bytes` to the stream's `recycled_bytes: AtomicU32`. Once accumulated bytes cross `window_update_threshold` and CAS `credit_queued: AtomicBool` (`false -> true`), the worker posts `ControlEvent::StreamCreditReplenished` to `ControlInbox` and wakes the source's `KeySlot` -- guaranteeing HTTP/2 `WINDOW_UPDATE` and HTTP/3 `RecvStream` reads progress even when `OutboundCmd` is completely full.

## `ReadyQueue`, `WeakReadySink`, `Station<T>`, and `Post<T>` (`src/station.rs`)

[`src/station.rs`](../../../../euhedral-net/src/station.rs) provides the shared pullable ready-frame queue and actor-style `Station<T: Drive>` used across the crate:

- **`ReadyQueue` & `WeakReadySink`:** Shared by `Station<T>`, `TcpConnSource<H>`, `QuicEndpointSource<H>`, `StopBarrier`, `ClientCoordinator<P>`, `ClientConnSource<P>`, `ClientQuicSource<P>`, and `ClientStopSource`. Wraps a `PointerMpscQueue<FrameBox>` plus a single-frame `peeked: Option<FrameBox>` inside `SourceCell<ReadyFrames>` and a `ClosableCount` drain-before-complete guard.
  - `pull(consumer, stop, demand)` drains ready frames directly without pushing, banking demand, taking `KeySlot`, or executing protocol work; when `stop(&frame)` returns `true`, that frame stays in `peeked` for the next `pull` or `request`.
  - `drain_to_receiver` (called by `request(demand)`) drains both ordered and unordered ready frames (starting with `peeked`) via `DownstreamSlot::fast_receiver()`.
  - `WeakReadySink` (`Weak<ReadyQueue>`) implements `FrameSink` for external stream handles (`CancelHandle`, `DrainHandle`, `PeerEofHandle`, `StreamTxBudget`) and `ClientStopSource`'s `cancel_waiters`, ensuring undrained frames cannot pin the `ReadyQueue` in a reference cycle on immediate `complete()`.
- **`Station<T: Drive>`:** Backs `TcpListenerSource<H>`, `ClientCoordinator<P>`, and `DnsActor` (`AsyncDnsResolver`). Pairs an `MpscQueue<T::Event>` + `Timeouts<T::Event>` (`SourceCell<Inbox>`), a `ReadyQueue`, a single `KeySlot<Key<T>>`, a `DownstreamSlot`, and an address-derived non-zero routing seed (`mix_with_zero_check(owner_addr)` so distinct stations spread key frames across cores without constant-XOR correlation).
  - `request(demand)` drains ready frames via `fast_receiver()` first, then pushes `Key<T>` only when remaining demand > 0, the station is not finishing, `Key` is home, and either the inbox is non-empty or a timeout is due.
  - `finish()` stops new `emit` offers and `Key` pushes while draining already-emitted ready frames before completing downstream; `Key<T>::execute` checks `is_finishing()` before popping each queued event so a finishing station never discards an unrun event.
  - `Key<T>::drop` calls `KeySlot::home_replacement` (disarming `key.owner = Weak::new()` on refusal) so a lattice `clear()` dropping an unexecuted key frame never strands the station.
- **`Post<T>`:** Wraps I/O/timer events returned as unordered `FrameBox`es: if a `Post<T>` frame is dropped without `execute` having run, `Post::drop` posts `self.event.take()` into `station.post(event)` so completion notifications are never lost.
