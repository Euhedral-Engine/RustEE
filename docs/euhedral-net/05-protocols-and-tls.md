# Protocols and TLS

This page explains how the sans-IO HTTP/1.1, HTTP/2, HTTP/3, and TLS/kTLS state machines transform wire bytes into protocol events and outbound `PieceChain` frames. Arrows in the first diagram show byte and event flow. Arrows in the second diagram show `TlsDriver` state transitions.

## Sans-IO wire path

Every wire codec lives inside a single-writer `SourceCell`. No codec touches sockets, clocks, or locks directly. Any byte-chunk split produces the same protocol events or error variant.

```mermaid
flowchart LR
    Rx["AsyncIo recv / recv_tls / recv_udp (Piece)"] --> TlsIn["TlsDriver (optional TLS 1.2/1.3 or kTLS)"]
    TlsIn --> Codec["Sans-IO codec (H1ServerConn / H1ClientConn / H2Conn / H3EndpointCore)"]
    Codec --> Events["Protocol events -> HttpFrame / ResponseDelivery"]
    Cmd["OutboundCmd (head + PieceChain)"] --> Codec
    Codec --> TlsOut["TlsDriver encrypt or kTLS passthrough"]
    TlsOut --> Tx["VectoredBuf -> AsyncIo send_vectored / send_udp"]
```

## HTTP/1.1 engine (`parse.rs`, `write.rs`, `proto/h1.rs`)

- **Strict smuggling refusal:** Requires exact `\r\n` line endings. Rejects bare `\n`, interior `\r`, obsolete header folding, whitespace before `:`, non-ASCII `obs-text`, duplicate `Host`, missing HTTP/1.1 `Host`, conflicting `Content-Length`, and any co-occurrence of `Transfer-Encoding` and `Content-Length`.
- **Bidirectional chunked codec (`ChunkedDecoder`):** Counts every hex digit including leading zeros against `max_chunk_hex_digits` (1..=16, default 16). Checks `decoded_bytes + chunk_size <= max_body_bytes` before reading chunk payload. Rejects `;` chunk extensions by default (`max_chunk_ext_bytes = 0`). Enforces `TrailerPolicy` (`Refuse`, `Ignore`, `Accept`) and rejects 17 forbidden RFC 9110 framing, routing, and authentication headers in trailers.
- **Vectored encoding:** Serializes heads and `<hex_len>\r\n` prefixes into reusable scratch slabs and interleaves caller `Piece` slices directly into `VectoredBuf` without copying payload bytes.

## HTTP/2 engine (`proto/h2/`, `proto/huffman.rs`, feature `http2`)

- **Framing and modal `CONTINUATION`:** Verifies the 24-byte HTTP/2 connection preface and initial `SETTINGS` (`h2` ALPN and `h2c` prior knowledge). Advertises `SETTINGS_ENABLE_PUSH = 0` and rejects `PUSH_PROMISE`. Locks into modal `CONTINUATION` reading on split header blocks; any interleaved frame or count above `max_continuation_frames` emits `GOAWAY(PROTOCOL_ERROR)`.
- **HPACK and Huffman:** Uses a 61-entry static table, a bounded `VecDeque` dynamic table, and canonical Huffman coding (rejecting invalid pad bits or in-data EOS with `COMPRESSION_ERROR`). Encodes sensitive headers as never-indexed literals.
- **Multiplexing and flow control:** Stores active streams in `Slab<H2Stream>` indexed by `U32SlotMap` and schedules writes across an intrusive `ListHead` round-robin ring (`fair_quantum_bytes`). Uses signed `i32` send windows so `SETTINGS_INITIAL_WINDOW_SIZE` reductions can make open windows negative without underflow. Connection receive windows replenish at parse time (crediting `PADDED` padding immediately), while per-stream windows replenish only on `HttpFrame::do_finally` via `StreamCredit`, preventing one paused stream from stalling siblings. `H2FloodConfig` rejects rapid-reset, `PING`, `SETTINGS`, empty `DATA`, and `PRIORITY` floods with `GOAWAY(ENHANCE_YOUR_CALM)`.

## HTTP/3 and QUIC engine (`proto/h3/`, `server/quic/mod.rs`, `client/h3.rs`, feature `http3`)

- **Handle synchronization and endpoint pump:** `H3EndpointCore` stores connections in `Vec<Option<QuicConn>>` indexed directly by `quinn_proto::ConnectionHandle.0` and always drains `conn.poll_endpoint_events()` into `endpoint.handle_event(...)` so connection IDs rotate and closed slots reclaim in lockstep.
- **UDP GRO/GSO and multiplexed timers:** Splits GRO receive trains by stride and sends GSO batches with automatic single-datagram fallback on `UdpGsoRejected`. Multiplexes all per-connection QUIC deadlines in one `IndexedHeap<Instant>` driving at most one armed timer in the endpoint source.
- **RFC 9114 and QPACK rules:** Opens Control (`0x00`, `SETTINGS` first) and QPACK Encoder/Decoder (`0x02`/`0x03`) unidirectional streams. Peer closure or reset of a critical stream closes the connection with `H3_CLOSED_CRITICAL_STREAM`. Forbidden HTTP/2 frame types or setting IDs fail immediately while GREASE streams, frames, and settings skip cleanly. QPACK defaults to static-only (`qpack_max_table_capacity = 0`) with an optional bounded dynamic table. `GOAWAY(id)` enforces the inclusive `stream_id >= id` rejection boundary (`H3_REQUEST_REJECTED`).

## Five-state TLS 1.2/1.3 and Linux kTLS driver (`tls.rs`, feature `tls`)

`TlsClientConfig` trusts zero implicit root certificates; callers supply explicit roots or a custom verifier. `tls::provider()` isolates crypto provider setup.

```mermaid
stateDiagram-v2
    [*] --> Handshaking: TCP connected
    Handshaking --> Userspace: UserspaceOnly or unsupported cipher
    Handshaking --> DrainingForKtls: Auto / RequireKtls and ktls_probe ok
    DrainingForKtls --> CuttingOver: Quiescent buffers and zero in-flight I/O
    CuttingOver --> KernelOffload: attach_ktls_ulp + configure_ktls succeed
    CuttingOver --> Userspace: Auto mode and attach_ktls_ulp fails
    CuttingOver --> [*]: RequireKtls and attach_ktls_ulp fails
    KernelOffload --> [*]: close_notify / KeyUpdate retire / socket close
    Userspace --> [*]: close_notify / socket close
```

- **Quiescent cutover guard:** `DrainingForKtls` feeds coalesced post-handshake TLS records into `rustls`, reads at most one straddling record to completion, and waits until all handshake writes finish. It enters `CuttingOver` only when `raw_cipher_buf` is empty, `rustls` has no unread plaintext or pending writes, and both `in_flight_rx` and `in_flight_tx` are `None`.
- **Lossless ULP fallback:** The driver calls `io.attach_ktls_ulp` before `rustls::Connection::dangerous_extract_secrets` consumes the session. In `TlsOffloadMode::Auto`, `ENOENT` or `EPERM` returns cleanly to `TlsPhase::Userspace` with the live `rustls` session intact.
- **Post-handshake records and `KeyUpdate` retirement:** `NewSessionTicket` records are bounded by `max_post_handshake_tickets`. Because Linux `SOL_TLS` does not support in-place kernel rekeying, receiving a peer TLS 1.3 `KeyUpdate` (or reaching `ktls_tx_rekey_retire_records` on TX) stops RX reads, drains active responses with `GOAWAY` or `Connection: close`, emits `close_notify` via `send_tls_control_frame_with`, and retires the socket. Callers needing in-place rekeying select `TlsOffloadMode::UserspaceOnly`.
- **Live certificate reload:** On the server, `HttpServerHandle::reload_tls` sends `ListenerEvent::ReloadTls` to `TcpListenerSource<H>` (which forwards `ConnControl::ReloadTls` to active connections), and `reload_quic_tls` sends `QuicControl::ReloadTls` to `QuicEndpointSource<H>`.

## Implementation anchors

- [parse](../../euhedral-net/src/parse.rs), [write](../../euhedral-net/src/write.rs), and [proto h1](../../euhedral-net/src/proto/h1.rs): strict HTTP/1.1 parser, chunked codec, writer, and connection state machines.
- [proto h2](../../euhedral-net/src/proto/h2/mod.rs), [h2 frame](../../euhedral-net/src/proto/h2/frame.rs), [hpack](../../euhedral-net/src/proto/h2/hpack.rs), and [huffman](../../euhedral-net/src/proto/huffman.rs): HTTP/2 multiplexer, framing, HPACK, and Huffman codec.
- [proto h3](../../euhedral-net/src/proto/h3/mod.rs), [h3 frame](../../euhedral-net/src/proto/h3/frame.rs), and [qpack](../../euhedral-net/src/proto/h3/qpack.rs): HTTP/3 endpoint core, framing, and QPACK codec.
- [tls](../../euhedral-net/src/tls.rs): `TlsServerConfig`, `TlsClientConfig`, `TlsOffloadMode`, `TlsPhase`, and `TlsDriver`.

This page omits lattice source scheduling, server request routing, and client connection pooling. See [server architecture](03-server-architecture.md), [client architecture](04-client-architecture.md), and [concurrency and ownership](06-concurrency-and-ownership.md).
