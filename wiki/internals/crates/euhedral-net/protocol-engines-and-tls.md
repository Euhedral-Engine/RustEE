# Protocol Engines & TLS / kTLS

Every wire codec under [`euhedral-net/src/proto/`](../../../../euhedral-net/src/proto/mod.rs), [`src/parse.rs`](../../../../euhedral-net/src/parse.rs), and [`src/write.rs`](../../../../euhedral-net/src/write.rs) is a deterministic, split-invariant sans-IO state machine living inside a single-owner `SourceCell`.

## 1. Strict HTTP/1.1 Engine (`parse.rs`, `write.rs`, `proto/h1.rs`)

- **Request-smuggling defenses:**
  - Exact `\r\n` required everywhere; bare `\n`, interior `\r`, obsolete header folding (`SP`/`HTAB` line start), whitespace before `:`, non-ASCII `obs-text` (`0x80..=0xff`), duplicate `Host` headers, missing HTTP/1.1 `Host`, invalid ports, and conflicting duplicate `Content-Length` values fail immediately with `400` (identical duplicate `Content-Length` values coalesce per RFC 9110 section 8.6; routing always uses `RequestHead::authority()`).
  - **Any co-occurrence of `Transfer-Encoding` and `Content-Length`** fails with `ParseError::TransferEncodingWithContentLength` (`400`) and forces connection close.
  - `Transfer-Encoding` on HTTP/1.0, repeated `chunked`, or non-`chunked` final transfer coding fails (`400`); `Limits::allow_chunked_requests = false` rejects chunked requests without `Content-Length` with `411 Length Required`. Unsolicited `101` is rejected, and `1xx` interim heads are capped by `max_interim_responses` (`4` default).
- **Bidirectional `ChunkedDecoder`:**
  - Counts **all** hex digits including leading zeros against `Limits::max_chunk_hex_digits` (`1..=16`, default `16`), rejecting signs/BWS/overflows with `BadChunkSize` and checking `decoded_bytes.checked_add(chunk_size) <= max_body_bytes` **before** reading chunk data (`413`).
  - Rejects `;` chunk extensions by default (`max_chunk_ext_bytes = 0`).
  - Enforces `TrailerPolicy::{Refuse, Ignore, Accept}` and unconditionally rejects 17 forbidden RFC 9110 framing/routing/auth headers in trailers (`Transfer-Encoding`, `Content-Length`, `Host`, `Connection`, `Keep-Alive`, `TE`, `Trailer`, `Upgrade`, `Authorization`, `Proxy-Authorization`, `Cookie`, `Set-Cookie`, `Expect`, `Range`, `Content-Range`, `Cache-Control`, `Max-Forwards`).
- **Zero-copy vectored encoding:** Serializes heads and `<hex_len>\r\n` chunk prefixes into reusable per-connection scratch slabs and interleaves caller `Piece`s directly into `VectoredBuf` without copying payload bytes.

---

## 2. HTTP/2 + HPACK Engine (`proto/h2/`, `proto/huffman.rs`, feature `http2`)

- **Framing & modal `CONTINUATION` lock:** Verifies exact 24-byte `PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n` preface + initial `SETTINGS` (`h2` ALPN and `h2c` prior knowledge), sets `SETTINGS_ENABLE_PUSH = 0`, refuses `PUSH_PROMISE` with `GOAWAY(PROTOCOL_ERROR)`, and locks `H2Conn` into a modal `CONTINUATION` state on incomplete header blocks (any interleaved frame -- even `PING` or `SETTINGS` -- wrong `stream_id`, or exceeding `max_continuation_frames` triggers `GOAWAY(PROTOCOL_ERROR)`).
- **HPACK & Huffman (`hpack.rs`, `huffman.rs`):** 61-entry static table (`O(1)` reverse index via `KnownHeader`), bounded `VecDeque` dynamic table (`32 B` RFC overhead per entry, dynamic size updates valid only at block start), canonical Huffman codec (rejecting `> 7`-bit padding, non-`1` pad bits, and in-data EOS with `COMPRESSION_ERROR`), and mandatory `0x10` Never-Indexed encoding for sensitive headers.
- **Multiplexing, signed `i32` send windows, and decoupled receive windows:**
  - Active streams live in `Slab<H2Stream>` indexed by [`U32SlotMap`](../euhedral-data-structures/collections.md) (`mix32` + backward-shift deletion) and scheduled for TX via an intrusive `ListHead` round-robin ring (`fair_quantum_bytes = 16,384` default) with **zero steady-state allocations**.
  - `send_window` is signed `i32` per RFC 9113 section 6.9.2: a peer reducing `SETTINGS_INITIAL_WINDOW_SIZE` can push an open stream's `send_window` negative (unlinking it from the writable ring until `WINDOW_UPDATE` brings it `> 0`; `> i32::MAX` triggers `FLOW_CONTROL_ERROR`).
  - Connection receive window (`stream_id == 0`) replenishes on parse (`PADDED` `1 + pad_len` bytes credited immediately to both connection and stream accumulators), while per-stream windows replenish only when `HttpFrame::do_finally` credits `StreamCredit`, ensuring one paused stream (`request(0)`) never stalls sibling streams on the same connection.
  - `H2FloodConfig` sliding-credit budgets reject rapid-reset, `PING`, `SETTINGS`, empty `DATA`, and `PRIORITY` floods with `GOAWAY(ENHANCE_YOUR_CALM)`.

---

## 3. HTTP/3 + QPACK Engine over `quinn-proto` (`proto/h3/`, `server/quic/mod.rs`, `client/h3.rs`, feature `http3`)

- **Exact `ConnectionHandle` indexing & endpoint event pump:** `H3EndpointCore` (`QuicEndpointSource` / `ClientQuicSource`) stores connections in `Vec<Option<QuicConn>>` indexed directly by `quinn_proto::ConnectionHandle(usize).0` (never a separate `Slab`, whose indices would drift from `Endpoint`'s internal slab!) and **always** pumps `conn.poll_endpoint_events()` -> `endpoint.handle_event(handle, ep_ev)` so connection IDs rotate and drained slots reclaim in lockstep.
- **Zero-allocation multiplexed deadline heap:** Rather than arming a timeout per connection per packet, `H3EndpointCore` maintains an endpoint-local `IndexedHeap<Instant>` (`O(log N)` in-place `update`) driving at most **one** endpoint timeout in the source's own heap, re-armed only when `peek_min` moves earlier.
- **Critical streams, GREASE, QPACK & `GOAWAY`:**
  - Opens Control (`0x00`, `SETTINGS` first) and QPACK Encoder/Decoder (`0x02`/`0x03`) uni streams; peer closure/reset of any critical stream closes the connection with `H3_CLOSED_CRITICAL_STREAM` (`0x0104`); duplicate critical streams fail with `H3_STREAM_CREATION_ERROR` (`0x0103`); HTTP/2 frame types (`0x02, 0x06, 0x08, 0x09`) or forbidden H2 setting IDs (`0x00, 0x02..=0x05`) fail with `H3_FRAME_UNEXPECTED` / `H3_SETTINGS_ERROR`, while GREASE streams/frames/settings skip cleanly.
  - QPACK defaults to static-only (`max_table_capacity = 0`, zero cross-stream HOL blocking) with optional bounded dynamic table mode.
  - HTTP/3 `GOAWAY(id)` uses RFC 9114 section 5.2's **inclusive `>=`** boundary: all client bidi streams with `stream_id >= id` reject with `H3_REQUEST_REJECTED` (`0x010b`, `guaranteed_unprocessed = true`).

---

## 4. TLS 1.2/1.3 & Five-State Linux `SOL_TLS` Cutover (`src/tls.rs`, feature `tls`)

`TlsClientConfig` trusts **zero** implicit root CAs (requiring explicit `ClientTrust::RootStore` or `CustomVerifier`), isolates `aws-lc-rs` initialization inside `tls::provider()`, and drives TCP TLS connections through five states:

```text
Handshaking(Box<rustls::Connection>)
  |-- (UserspaceOnly or unsupported cipher) --> Userspace(Box<rustls::Connection>)
  +-- (Auto / RequireKtls + ktls_probe match) -> DrainingForKtls(Box<rustls::Connection>)
                                                   +-> CuttingOver -> KernelOffload(KtlsSock)
```

1. **Quiescent `DrainingForKtls -> CuttingOver` guard:** Feeds complete coalesced post-handshake TLS records (e.g. H2 preface or `NewSessionTicket`) into `rustls`, reads at most one partial straddling record to exact completion while holding new plain `recv`s, flushes all `tls.wants_write()` bytes until `in_flight_tx.is_none()`, and enters `CuttingOver` **iff** `raw_cipher_buf.is_empty() && !tls_has_unread_plaintext && !tls.wants_write() && in_flight_tx.is_none() && in_flight_rx.is_none()`.
2. **Lossless ULP fallback:** Calls `io.attach_ktls_ulp(&sock)` *before* `tls.dangerous_extract_secrets()` consumes `tls`, so `ENOENT`/`EPERM` falls back losslessly to `TlsState::Userspace(tls)` in `Auto` mode (`NetError::KtlsUnavailable` in `RequireKtls`).
3. **Post-handshake control records & `KeyUpdate` / sequence retirement:** Caps `NewSessionTicket` at `max_post_handshake_tickets` (`8`). Because neither `rustls` secret extraction nor Linux `SOL_TLS` (`-EBUSY`) supports in-place kernel rekeying, receiving a peer TLS 1.3 `KeyUpdate` (`24`) immediately stops RX reads, initiates graceful TX drain (`GOAWAY(NO_ERROR)` or `Connection: close`) on the still-valid TX key, sends outbound `[1, 0]` `close_notify` via `send_tls_control_frame_with`, and retires the socket (proactively triggered on TX at `ktls_tx_rekey_retire_records`, default `1 << 23` `< 2^24.5`; callers needing uninterrupted in-place rekeying choose `TlsOffloadMode::UserspaceOnly`).
