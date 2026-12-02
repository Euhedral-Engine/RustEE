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

A shard's `FrameManager` serves both `ordered: true` and `ordered: false` routes across streams. Never use `FrameFactory::replace` here (which preserves `was_parallel = !is_ordered()` across reuses and would permanently randomize subsequent ordered streams!). Instead, `checkout_http_frame` calls `FrameManager::get()` directly and overwrites the entire `FrameHeader` on every checkout:
- Sets `*frame.header_mut() = FrameHeader::with_kill_switch(stream_id_hash, Some(kill_switch))` (reusing the previous `Arc<AtomicBool>` whenever `load(Relaxed) == false` so sequential streams allocate zero `Arc`s), and
- Calls `randomize_hash` **only** when `!ordered`.

### Four `CommunicationMethod` Shapes & Finalizer Guarantees

- `CommunicationMethod::{SingleResponse, ClientStream, ServerStream, Bidi}` governs auto-completion: `ServerResponder::respond(head, pieces)` automatically completes `SingleResponse` and `ClientStream`, whereas `ServerResponder::open_stream(head) -> ServerStreamSender` streams incremental `PieceChain`s and trailers on `ServerStream` and `Bidi`.
- If a terminal `SingleResponse` or `ClientStream` frame finishes `do_finally` without answering (and was not canceled), `ServerResponder` automatically queues a caller-formatted `500` error reply; `do_finally_with_error` emits a `500` reply if uncommitted or `RST_STREAM(INTERNAL_ERROR)` / `H3_INTERNAL_ERROR` / chunked abort if headers were already committed.

## Dual Shard Queues (`OutboundCmd` vs. `ControlInbox`) and `StreamCredit`

Every connection/endpoint shard separates caller data queues from internal control/credit queues to prevent flow-control deadlocks:

1. **Bounded refusable `OutboundCmd` (`MpscQueue::bounded(max_outbound_cmds)`):** Carries caller `respond`, `send_pieces`, `send_trailers`, and `reset` commands. When full or closed, `ServerResponder` / `ServerStreamSender` / `ClientStreamHandle` immediately returns `Err(Refused { ... })` with the caller's `PieceChain` / `HeaderList` untouched.
2. **Unbounded non-refusable `ControlInbox` (`MpscQueue::with_pool`):** Carries only bounded-cardinality internal events (`StreamCreditReplenished`, `ReloadTls`, `ReloadDns`, `DrainOrStop`).
3. **Cross-worker `StreamCredit` wakeup:** When `HttpFrame::do_finally` finishes on any worker, it adds `consumed_bytes` to the stream's `recycled_bytes: AtomicU32`. Once accumulated bytes cross `window_update_threshold` and CAS `credit_queued: AtomicBool` (`false -> true`), the worker posts `ControlEvent::StreamCreditReplenished` to `ControlInbox` and wakes the shard's `KeySlot` -- guaranteeing HTTP/2 `WINDOW_UPDATE` and HTTP/3 `RecvStream` reads progress even when `OutboundCmd` is completely full.

## `Station<T>` and Drop-Safe `Post<T>` (`src/station.rs`)

[`Station<T: Drive>`](../../../../euhedral-net/src/station.rs) is the reusable actor-style `LatticeSource` backing listeners, connection groups, QUIC endpoints, `AsyncDnsResolver`, and `EuhedralHttpClient`:
- Pairs an `MpscQueue<T::Event>` (`SourceCell` consumer), a single `KeySlot<Key<T>>`, a `DownstreamSlot`, and an address-derived non-zero routing seed (`mix_with_zero_check(owner_addr)` so distinct stations spread key frames across cores without constant-XOR correlation).
- `Key<T>::drop` calls `KeySlot::home_replacement` (disarming `key.owner = Weak::new()` on refusal) so a lattice `clear()` dropping an unexecuted key frame never strands the station.
- `Post<T>` wraps I/O/timer events returned as `FrameBox`es: if a `Post<T>` frame is dropped without `execute` having run, `Post::drop` posts `self.event.take()` into `station.post(event)` so completion notifications are never lost!
