# euhedral-net glossary

Implementation-level terms of [`euhedral-net`](README.md). User-facing summaries sit in the
[top-level glossary](../GLOSSARY.md). Paths are relative to this crate.

## Zero-copy pieces, messages, and frames

**`Piece`, `PieceChain`, `BufferPool`** ([`piece.rs`](src/piece.rs)): immutable refcounted byte
slices (`Piece`, zero-copy `slice`/`split_to` over `bytes::Bytes` or `&'static [u8]`), an
inline-first ordered chain (`PieceChain` with 2 inline `Piece` slots and a capacity-preserving
overflow `Vec`, draining directly into `euhedral_io::VectoredBuf`), and a single-owner slab pool
(`BufferPool`) that carves frozen `Piece` slices from reusable `BytesMut` chunks via `try_reclaim`.

**`KnownHeader`, `CustomHeaderName`, `HeaderList`** ([`message.rs`](src/message.rs)): 64
standard lowercase RFC header variants (`KnownHeader`) matched in O(1), encapsulated lowercase
token validation (`CustomHeaderName`), `HeaderValue` with `is_sensitive()` (forcing never-indexed
HPACK/QPACK encoding and cross-origin redirect stripping), and capacity-preserving `HeaderList`
recycled across requests and frames to avoid steady-state `Vec` reallocations.

**`RequestHead`, `ResponseHead`, `Authority`, `TargetForm`** ([`message.rs`](src/message.rs)):
protocol-neutral HTTP/1.1, HTTP/2, and HTTP/3 message heads, validated host/port authorities
(`Authority`), RFC 9112 section 3.2 target forms (`Origin`, `Absolute`, `Authority`, `Asterisk`),
`RetryAfter`, `RangeSpec`, and `ContentRange`.

**`ProtocolError`, `ErrorReplyFormatter`** ([`error.rs`](src/error.rs)): unified protocol error
enum mapped losslessly between HTTP/2 (RFC 9113) and HTTP/3 (RFC 9114 / RFC 9204) wire codes, and
a caller-supplied panic-isolated response formatter for server protocol and handler errors.

**`HttpFrame`, `CommunicationMethod`, `StreamToken`** ([`frame.rs`](src/frame.rs)): recycled
per-stream execution frames (`HttpFrame<C>`) backed by `FrameManager`, carrying `ServerInbound`,
`Responder`, `CancelHandle`, `DrainHandle`, and optional `StreamCredit` across all four streaming
shapes (`SingleResponse`, `ClientStream`, `ServerStream`, `BidiStream`). `StreamToken` pairs a
connection identifier with a stream identifier for deterministic per-stream ordered routing.

**`Responder`, `ServerStreamSender`, `ClientStreamHandle`, `StreamSourceHandle`**
([`frame.rs`](src/frame.rs)): bounded non-blocking outbound handles backed by lock-free MPSC
command queues (`OutboundCmd`) and non-refusable `ControlInbox` error channels (`ControlEvent`).
Every refused call returns caller inputs untouched in `Refused<T>`. `StreamSourceHandle` (and
`ClientResponseSource`) implements `LatticeSource` with banked demand and non-stranding enqueue.

**`StreamCredit`** ([`frame.rs`](src/frame.rs)): cross-worker atomic byte counter credited inside
`HttpFrame::do_finally` and coalesced into `ControlEvent::StreamCreditReplenished` to replenish
HTTP/2 `WINDOW_UPDATE` and HTTP/3 demand-driven `RecvStream` credit without locks.

**`Station`** ([`station.rs`](src/station.rs)): shared lock-free `LatticeSource` harness used by
listeners, connection groups, QUIC endpoints, `AsyncDnsResolver`, and `EuhedralHttpClient`
(MPSC inbox + single reusable `KeySlot` frame + `DownstreamSlot`), keeping all shard/actor state
plain single-owner data.

## Sans-IO protocol engines and TLS

**strict HTTP/1.1 parser & writer** ([`proto/h1.rs`](src/proto/h1.rs),
[`parse.rs`](src/parse.rs), [`write.rs`](src/write.rs)): split-invariant RFC 9112/9110 incremental
request, response, chunked body, and trailer parsers (`H1RequestParser`, `H1ResponseParser`,
`ChunkedDecoder`), zero-copy vectored encoders (`encode_request_fixed`, `encode_response_fixed`,
`encode_chunk`, `encode_final_chunk_and_trailers`), and `H1ServerConn` / `H1ClientConn` state
machines. Refuses request-smuggling constructs (bare LF, obsolete line folding, whitespace before
colon, conflicting `Content-Length`, `Transfer-Encoding` with `Content-Length`, unsigned or
non-`close_notify` TLS truncation). Reusable scratch slabs and `recycle_headers` give zero
steady-state heap allocations.

**`TlsDriver`, `TlsServerConn`, `TlsClientConn`, `KtlsCutover`** ([`tls.rs`](src/tls.rs), feature
`tls`): sans-IO TLS 1.2/1.3 wrapper over `rustls` and `aws-lc-rs` (`euhedral_net::tls::provider()`)
with ALPN (`h2`, `http/1.1`), SNI callback, dynamic certificate reload, mTLS client verification,
OCSP stapling, session ticket rotation, 0-RTT early-data gating, and race-free Linux kTLS key
extraction (`try_extract_ktls_keys`) handing sockets off into `euhedral_io::KtlsSock`.

**`H2Conn`, `FrameParser`, `FrameEncoder`, HPACK** ([`proto/h2/mod.rs`](src/proto/h2/mod.rs),
[`proto/h2/frame.rs`](src/proto/h2/frame.rs), [`proto/h2/hpack.rs`](src/proto/h2/hpack.rs),
[`proto/huffman.rs`](src/proto/huffman.rs), feature `http2`): sans-IO RFC 9113 HTTP/2 multiplexer
and RFC 7541 HPACK codec. Stores active streams in `Slab<H2Stream>` indexed by `U32SlotMap` and
schedules writable streams via an intrusive `ListHead` with `fair_quantum_bytes` round-robin
fairness. Enforces modal `CONTINUATION` lock, signed `i32` send windows, decoupled connection and
stream receive windows, never-indexed sensitive headers, `H2FloodConfig` sliding-credit budgets,
and two-phase graceful `GOAWAY`. Reusable scratch buffers, inline single-header queueing, and
`recycle_headers` give zero steady-state allocations.

**`H3Conn`, `H3EndpointCore`, QPACK, `Alt-Svc`** ([`proto/h3/mod.rs`](src/proto/h3/mod.rs),
[`proto/h3/frame.rs`](src/proto/h3/frame.rs), [`proto/h3/qpack.rs`](src/proto/h3/qpack.rs),
feature `http3`): sans-IO RFC 9114 HTTP/3 and RFC 9204 QPACK engine layered over `quinn-proto`.
Defaults to zero-HOL static-only QPACK (`max_table_capacity = 0`) with optional bounded dynamic
table mode, enforces critical unidirectional streams (`H3_CLOSED_CRITICAL_STREAM`), demand-driven
`RecvStream` credit, inclusive (`>=`) two-phase `GOAWAY`, 0-RTT gating, and `Alt-Svc` parsing.
`H3EndpointCore` stores QUIC connections in `Vec<Option<...>>` indexed by `ConnectionHandle` and
multiplexes all connection deadlines in a zero-allocation `IndexedHeap<Instant>`.

## Server, DNS, and client runtime

**`EuhedralHttpServer`, `ConnectionSharding`, `StopPolicy`**
([`server/mod.rs`](src/server/mod.rs), [`server/listener.rs`](src/server/listener.rs),
[`server/conn.rs`](src/server/conn.rs), [`server/quic.rs`](src/server/quic.rs)): lock-free
multi-protocol server over `AsyncIo` and `Completions`. `TcpListenerSource` accepts sockets and
assigns them to `ConnGroupSource<H>` shards according to `ConnectionSharding` (`PerWorker`,
`Fixed`, `PerConnection`); `QuicEndpointSource<H>` drives `H3EndpointCore` over non-blocking UDP
with GRO splitting and GSO fallback. `HttpServerHandle` supports live `reload_tls` /
`reload_quic_tls` via `ControlInbox` and idempotent `stop` / `stop_with` / `stop_now` following
`StopPolicy` (graceful drain + `GOAWAY`, deterministic timeout escalation via `kill_switch` and
`on_cancel`, and `stopped` notification only after all server `AsyncIo` ops drain).

**`AsyncDnsResolver`, `DnsCache`, `DnsConfigSnapshot`** ([`dns.rs`](src/dns.rs)): non-blocking
RFC 1035 / EDNS0 DNS resolver over `AsyncIo` UDP + length-prefixed TCP fallback on `TC=1`, with
monotonic compression-pointer loop defense, `meta.peer` spoofing rejection, bounded LRU TTL cache,
dual-stack `A`/`AAAA` queries without caching degraded single-family results, `/etc/hosts` and
validated `static_hosts` support, immediate cancelability, and live `reload_config`.

**`EuhedralHttpClient`, `ClientConfig`, `CallOptions`** ([`client/mod.rs`](src/client/mod.rs),
[`client/call.rs`](src/client/call.rs)): lock-free multi-protocol HTTP/1.1, HTTP/2, and HTTP/3
client parameterized over a caller-supplied `RetryPolicy` (`NoRetryPolicy` default). Exposes all
four shapes (`unary`, `client_stream`, `server_stream`, `bidi_stream`) plus `LatticeSource`
`server_stream_source` / `bidi_stream_source` (`ClientResponseSource`), streaming response pieces
incrementally as they arrive and returning caller inputs untouched on refusal.

**`ConnectionPool`, `CleanH1Conn`, `DirtyH1Close`** ([`client/pool.rs`](src/client/pool.rs)):
origin-isolated `(scheme, host, port, tls_profile, alpn_pref)` connection pool. Enforces at
compile time that only a proven clean-idle HTTP/1.1 connection (`CleanH1Conn`) returns to the idle
pool while tainted, canceled, or read-to-close connections terminate through `DirtyH1Close`.
Multiplexes HTTP/2 and HTTP/3 connections by least active stream load in an `IndexedHeap` and
retires `GOAWAY`-draining connections cleanly.

**`RedirectSanitizer`, `RetryPolicy`, range validation**
([`client/redirect.rs`](src/client/redirect.rs), [`client/retry.rs`](src/client/retry.rs),
[`client/range.rs`](src/client/range.rs)): RFC 3986 redirect target resolution and method
rewriting (`301`/`302`/`303`/`307`/`308`) with default `https` -> `http` downgrade refusal and
cross-origin credential scrubbing (`Authorization`, `Proxy-Authorization`, `Cookie`, sensitive
headers); monomorphized caller retry evaluation with `Retry-After` parsing, replayability and
deadline guards, and cancellable `Completions` backoff timers; and strict `Range` / `Content-Range`
validation (`206` matching, `200` fallback policy, `416` unsatisfiable, and corrupt-range
rejection).
