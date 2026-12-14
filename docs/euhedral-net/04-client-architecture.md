# Client architecture

This page shows how `EuhedralHttpClient<P>` coordinates connection pooling, non-blocking DNS, parallel per-connection TCP and QUIC sources, unified response delivery, and graceful shutdown. Arrows in the topology diagram show ownership, control events, and frame flow. Arrows in the sequence diagram show call progression across components.

## Client and DNS topology

`EuhedralHttpClient::start` validates `ClientConfig<P>`, attaches `ClientCoordinator<P>` and `ClientStopSource` to `ControlPlaneLattice`, and optionally starts an owned `AsyncDnsResolver`.

```mermaid
flowchart TB
    Caller["Caller (unary / client_stream / server_stream / bidi_stream)"] -->|"NewCallRequest (under ClosableCount guard)"| Coord["ClientCoordinator (Station + ConnectionPool)"]
    Caller -->|"stop(FrameBox)"| Stop["ClientStopSource (cancel_waiters + stop_waiters)"]
    Caller -.->|"CancelHandle::cancel()"| Stop

    Coord -.->|"hostname lookup"| Dns["AsyncDnsResolver / DnsActor (Station)"]
    Coord -->|"spawn & attach / dispatch"| Conn["ClientConnSource x M (1 per TCP/TLS conn)"]
    Coord -->|"lease / dispatch"| Quic["ClientQuicSource (1 per UDP family)"]

    Conn -->|"DirectReadyDelivery (SourceEventFrame)"| Lattice["ControlPlaneLattice workers"]
    Quic -->|"DirectReadyDelivery (SourceEventFrame)"| Lattice
    Coord -->|"ReadyQueue pull / request"| Lattice
    Stop -->|"cancel + stop ReadyQueues"| Lattice
    Dns -->|"DNS result + stop ReadyQueue"| Lattice

    Conn -.->|"BufferedSourceDelivery"| CResp["ClientResponseSource (StreamSourceHandle)"]
    Quic -.->|"BufferedSourceDelivery"| CResp
    CResp <-->|"pull / request"| Lattice
```

Each live TCP/TLS HTTP/1.1 or HTTP/2 connection runs in its own `ClientConnSource<P>` directly on `ControlPlaneLattice`. Each IPv4 or IPv6 QUIC/HTTP/3 socket runs in its own `ClientQuicSource<P>`. Independent connections progress in parallel across workers without sharing a single actor bottleneck.

`ClientStopSource` owns two `ReadyQueue`s: `cancel_waiters` (exposed to every `CancelHandle` through a `WeakReadySink`) and `stop_waiters` (holding `EuhedralHttpClient::stop` frames). A `ClosableCount` intake guard tracks active call submitters so `stop` waits for in-flight submissions before finishing.

## Call lifecycle, pooling, and pre-wire bounce-back

`ClientCoordinator<P>` owns `ConnectionPool`, DNS dispatch, call deadlines, retry/backoff timers, redirect transitions, and active call routing.

```mermaid
sequenceDiagram
    participant Caller as Caller
    participant Coord as ClientCoordinator
    participant Dns as AsyncDnsResolver
    participant Conn as ClientConnSource
    participant W as Worker

    Caller->>Coord: unary / stream call
    opt No explicit SocketAddr
        Coord->>Dns: resolve(host, port, cancel, deadline)
        Dns-->>Coord: SocketAddr list via Station ReadyQueue
    end
    Coord->>Coord: ConnectionPool acquire_h1 or acquire_mux_stream
    alt Idle or mux connection leased
        Coord->>Conn: ConnEvent::DispatchH1 / DispatchH2
    else New connection permitted
        Coord->>Conn: Spawn & attach ClientConnSource + connect_frame_with
    end
    alt Pre-wire race (stale idle H1 or draining H2)
        Conn-->>Coord: Bounce call back (zero wire bytes committed)
        Coord->>Coord: Evict stale entry and re-acquire fresh connection
    else Request sent and response arrives
        Conn->>W: DirectReadyDelivery -> SourceEventFrame via ReadyQueue
        Conn-->>Coord: Release CleanH1Conn or H2 stream lease
    end
```

### Origin-isolated pooling and `CleanH1Conn`

`ConnectionPool` keys connections by `PoolKey` (`Scheme`, `Host`, port, `TlsProfileId`, `AlpnPreference`). Distinct hostnames never share a pooled connection. Per-origin and global caps bound both active and idle sockets.

HTTP/2 and HTTP/3 connections are ordered per origin in an `IndexedHeap<u32>` by active stream count for least-loaded selection.

HTTP/1.1 reuse is enforced at compile time. `ConnectionPool::release_h1` accepts only a move-only `CleanH1Conn` token. Only `H1ActiveConn::into_clean_idle` produces `CleanH1Conn`, and only when request framing finished, response framing reached exact byte 0, keep-alive holds, and `ReadBuf` has zero trailing bytes. Early close, cancellation, truncation, or read-to-close responses close the socket instead of returning it to the pool.

### Pre-wire bounce-back

An idle HTTP/1.1 socket may close from the peer before a newly dispatched request writes bytes, or an HTTP/2 or HTTP/3 connection may receive `GOAWAY` or hit `max_concurrent_streams` before opening the stream. In every pre-wire case, `ClientConnSource<P>` or `ClientQuicSource<P>` bounces the call back to `ClientCoordinator<P>` with zero bytes committed. `ClientCoordinator<P>` acquires a fresh connection transparently without charging the caller's `RetryPolicy`, including for non-idempotent methods.

### Unified response delivery

`client/delivery.rs` provides two delivery adapters implementing `ResponseDelivery`:

- `DirectReadyDelivery<R>`: backs `unary`, `client_stream`, `server_stream`, and `bidi_stream`. It emits ordered `SourceEventFrame<R>` frames straight into the owning source's `ReadyQueue` with no per-call `MpscQueue` and no drain-frame indirection.
- `BufferedSourceDelivery<E: ResponseFrameEncoder>`: a single generic adapter backing both `server_stream_source` (`HandlerEventEncoder<R>`) and `bidi_stream_source` (`RawEventEncoder`). It pushes frames into `ClientResponseSource` (`StreamSourceHandle`) under downstream demand and buffers overflow during backpressure.

### Redirects, retries, and byte ranges

- `RedirectSanitizer::next_request` (`client/redirect.rs`) is the sole constructor of redirected `RequestHead`s (`301`, `302`, `303`, `307`, `308`). It blocks `https` -> `http` downgrades by default, enforces RFC 9110 method and body rules (preserving `HEAD` on `303`), replays retained `PieceChain` bodies on `307`/`308`, and strips credentials according to `CredentialStripRule`.
- `RetryPolicy` (`client/retry.rs`, default `NoRetryPolicy`) receives factual `RetryContext` (attempt count, remaining deadline, idempotency, `body_replayable`, `bytes_committed_to_wire`, parsed `RetryAfter`, and `guaranteed_unprocessed`). `evaluate_retry` structurally refuses retries when `!body_replayable` or when the requested delay meets or exceeds the remaining deadline.
- `validate_range_response` and `BodyAccounting` (`client/range.rs`) validate `206 Partial Content` `Content-Range` bounds, enforce `RangeFallbackPolicy` on `200 OK`, and detect truncated or overlong bodies.

## Non-blocking DNS (`AsyncDnsResolver`)

`AsyncDnsResolver::start(lattice, io, clock, config)` attaches `DnsActor` (`Station<DnsActor>`) directly to `ControlPlaneLattice` with zero `QueueIngestSink`.

- IPv4 and IPv6 literals resolve synchronously with zero network I/O.
- Static hosts and `DnsResolverConfig` live in an `Arc<DnsConfigSnapshot>` swapped on `reload_config` through `Station`.
- `DnsCache` caches positive and negative answers clamped to `[min_ttl, max_ttl]` without caching degraded dual-stack partial failures as complete.
- Queries run over ephemeral `AsyncIo` UDP sockets that verify `meta.peer == expected_server`, fall back to 2-byte length-prefixed TCP on `TC == 1`, enforce strictly monotonic compression-pointer bounds (`12 <= ptr_offset < min_visited_offset`, `<= 16` jumps), and cancel active `OpId`s and timers immediately on `DnsCancelHandle::cancel()`.
- Completion continuations and `stop` waiters emit straight through `Station`'s `ReadyQueue`.

## Implementation anchors

- [client mod](../../euhedral-net/src/client/mod.rs): `ClientConfig`, `CallOptions`, `NetError`, `ClientResponseHandler`, and `ClientResponseSource`.
- [coordinator](../../euhedral-net/src/client/coordinator.rs): `EuhedralHttpClient<P>`, `ClientCoordinator<P>`, and `ClientStopSource`.
- [client conn](../../euhedral-net/src/client/conn.rs) and [client tls io](../../euhedral-net/src/client/tls_io.rs): `ClientConnSource<P>`, `ConnState<P>`, and zero-closure TCP/TLS `IoFrame` adapters.
- [client h3](../../euhedral-net/src/client/h3.rs): per-family `ClientQuicSource<P>` and UDP `IoFrame` adapters.
- [delivery](../../euhedral-net/src/client/delivery.rs): `DirectReadyDelivery<R>`, `BufferedSourceDelivery<E>`, and `CallState`.
- [pool](../../euhedral-net/src/client/pool.rs), [redirect](../../euhedral-net/src/client/redirect.rs), [retry](../../euhedral-net/src/client/retry.rs), and [range](../../euhedral-net/src/client/range.rs): sans-IO client state machines.
- [dns](../../euhedral-net/src/dns.rs) and [async resolver](../../euhedral-net/src/dns/async_resolver.rs): RFC 1035/EDNS0 codec, `DnsCache`, and `AsyncDnsResolver`.

This page omits server request dispatch, wire codec internals, and detailed ownership contracts. See [server architecture](03-server-architecture.md), [protocols and TLS](05-protocols-and-tls.md), and [concurrency and ownership](06-concurrency-and-ownership.md).
