# Server architecture

This page shows how `EuhedralHttpServer<H>` accepts TCP and QUIC traffic, dispatches `HttpService` frames, orders pipelined HTTP/1.1 responses, and executes four-phase graceful shutdown. Arrows in the topology diagram show ownership, control messages, and frame flow. Arrows in the sequence diagram show runtime events over time.

## Server source topology

`EuhedralHttpServer::serve` (or `serve_with_listener`) validates `HttpServerConfig`, binds configured TCP and UDP sockets, and attaches `TcpListenerSource<H>`, `QuicEndpointSource<H>`, and `StopBarrier` directly to `ControlPlaneLattice`.

```mermaid
flowchart TB
    Handle["HttpServerHandle (Clone + Send + Sync)"] -->|"ListenerEvent::ReloadTls / Stop"| Listener["TcpListenerSource (Station)"]
    Handle -->|"QuicControl::ReloadTls / Stop"| Quic["QuicEndpointSource (1 per UDP socket)"]
    Handle -->|"register intake_closed / stopped FrameBox"| Barrier["StopBarrier (ReadyQueue)"]

    Listener -->|"accept_frame_with -> spawn & attach"| Conn["TcpConnSource x N (1 per TCP conn)"]
    Listener -.->|"ConnControl::ReloadTls / Stop"| Conn

    Conn -->|"ReadyQueue pull / request"| Lattice["ControlPlaneLattice workers"]
    Quic -->|"ReadyQueue pull / request"| Lattice
    Barrier -->|"intake_closed then stopped FrameBox"| Lattice

    Conn -.->|"AttachSubgraph"| Sub["StreamSourceHandle (opt-in stream)"]
    Quic -.->|"AttachSubgraph"| Sub
    Sub <-->|"pull / request"| Lattice

    Lattice -->|"OutboundCmd (unbounded MpscQueue)"| Conn
    Lattice -->|"OutboundCmd (unbounded MpscQueue)"| Quic
    Lattice -->|"ControlEvent::StreamCreditReplenished"| Conn
    Lattice -->|"ControlEvent::StreamCreditReplenished"| Quic
```

There is no manual TCP connection sharding. Each accepted TCP socket runs in its own `TcpConnSource<H>`. Workers shuffle handles and claim sources with `try_acquire()`, distributing connections across cores automatically.

`HttpServerHandle::reload_tls` posts `ListenerEvent::ReloadTls` to `TcpListenerSource<H>`, which updates the config for future sockets and forwards `ConnControl::ReloadTls` to active connections. `reload_quic_tls` posts `QuicControl::ReloadTls` to `QuicEndpointSource<H>`.

## Request dispatch and HTTP/1.1 pipelining

When a request head arrives, the connection calls `HttpService::classify(&head)`:

- `RouteDecision::EarlyResponse`: encodes and sends an immediate reply without dispatching a frame.
- `RouteDecision::Handle { method, ordered, max_body_bytes }`: checks out a recycled `HttpFrame<H>` and enqueues it into `ReadyQueue`.
- `RouteDecision::AttachSubgraph`: binds the stream to a caller-wired `StreamSourceHandle`.

Handlers answer inside `HttpService::execute_frame` through `ServerResponder`, move ownership to another frame with `ServerResponder::take() -> DetachedResponder`, or stream body pieces through `ServerStreamSender` bounded by `HttpServerConfig::max_stream_tx_bytes`.

For HTTP/1.1, eligible pipelined unary requests (`CommunicationMethod::SingleResponse` without `Transfer-Encoding: chunked`, `Expect: 100-continue`, or `Upgrade`) dispatch as unordered pullable `HttpFrame<H>`s up to `HttpServerConfig::max_h1_pipelined_requests` (default `16`). `H1Pipeline` uses `euhedral_graph::Sequencer` so concurrent worker replies serialize to the wire strictly in request arrival order.

```mermaid
sequenceDiagram
    participant Peer as TCP Peer
    participant Conn as TcpConnSource (KeyFrame)
    participant Seq as H1Pipeline (Sequencer)
    participant W1 as Worker A
    participant W2 as Worker B

    Peer->>Conn: Pipelined Req 1 + Req 2 bytes
    Conn->>Seq: register() -> Slot 1, Slot 2
    Conn->>W1: pull() unordered HttpFrame(Req 1)
    Conn->>W2: pull() unordered HttpFrame(Req 2)
    W2->>Conn: OutboundCmd::Respond(Req 2) finishes first
    Conn->>Seq: conclude Slot 2 (held behind Slot 1)
    W1->>Conn: OutboundCmd::Respond(Req 1) finishes second
    Conn->>Seq: conclude Slot 1 -> emits Resp 1, then Resp 2
    Conn->>Peer: send_vectored_frame_with(Resp 1, Resp 2)
```

`DeferredH1Barrier` enforces RFC 9112 pipelining boundaries. When parsing hits `Connection: close`, `Upgrade`, `Expect: 100-continue`, chunked or streaming framing, `AttachSubgraph`, or a parse error, parsing pauses until all earlier pipelined responses drain out of `H1Pipeline`.

Server-generated 4xx and 5xx replies call `ErrorReplyFormatter` inside `catch_unwind`. If the formatter panics or returns invalid status or forbidden headers, the server falls back to a minimal status-only reply and increments `error_format_fallbacks`.

## Four-phase graceful stop (`StopPolicy` and `StopBarrier`)

`HttpServerHandle::stop`, `stop_with`, and `stop_now` drive an idempotent four-phase cascade:

1. **Stop intake:** Cancel the listener `accept_frame_with` op, close the listener on reap, refuse new QUIC handshakes, and close idle HTTP/1.1 sockets.
2. **Protocol drain and stream signal:** Mark active HTTP/1.1 responses `Connection: close`. Send initial max-ID `GOAWAY` on HTTP/2 and HTTP/3, followed after `PING ACK` or `goaway_rtt_grace` by final accepted-boundary `GOAWAY`. Once the listener has dropped and every open HTTP/1.1, HTTP/2, and HTTP/3 connection refuses new requests and streams, `StopBarrier` sets `is_intake_closed()` and delivers all `on_intake_closed` waiters before `stopped`. If `signal_active_streams` is true, trigger `DrainHandle` so `on_drain` frames enter each connection's `ReadyQueue`.
3. **Bounded escalation:** Arm `drain_limit` in each active source's `Clock`-driven `Timeouts`. On expiry (or `stop_now`), trigger `CancelHandle`, emit `RST_STREAM(CANCEL)` or close sockets within `stop_linger_limit`.
4. **Completion barrier:** `StopBarrier` emits every registered `stopped: FrameBox` through its own `ReadyQueue` (always after draining `on_intake_closed` waiters) only after every `AsyncIo` op has reaped, every listener, TCP, and QUIC source has completed, and all server references to `H`, `AsyncIo`, and `ControlPlaneLattice` have dropped.

## Implementation anchors

- [Server startup](../../euhedral-net/src/server/startup.rs) binds and attaches server sources. [Server configuration](../../euhedral-net/src/server/config.rs), [stop policy](../../euhedral-net/src/server/stop_policy.rs), and the [server handle](../../euhedral-net/src/server/handle.rs) expose the lifecycle controls.
- The [stop barrier](../../euhedral-net/src/server/barrier.rs) collects intake and shutdown acknowledgments.
- The [TCP listener](../../euhedral-net/src/server/listener/mod.rs) uses an [accept frame](../../euhedral-net/src/server/listener/accept_frame.rs) to receive socket acquisition results.
- [tcp conn](../../euhedral-net/src/server/conn.rs): `TcpConnSource<H>`, `TcpConnState<H>`, `ConnControl`, and `ConnKeyFrame`.
- [h1 server](../../euhedral-net/src/server/h1.rs): `H1Pipeline` (`Sequencer`), `H1SequencedOut`, and `DeferredH1Barrier`.
- [h2 server](../../euhedral-net/src/server/h2.rs): HTTP/2 stream dispatch, flow-control credit replenishment, and outbound framing.
- [server tls io](../../euhedral-net/src/server/tls_io.rs): `ConnRecvIoFrame`, `ConnSendVecIoFrame`, `ConnRecvTlsIoFrame`, `ConnSendControlIoFrame`, and `TcpTransport`.
- [quic server](../../euhedral-net/src/server/quic/mod.rs): `QuicEndpointSource<H>`, `QuicControl`, and `QuicKeyFrame`.

This page omits client connection pooling, sans-IO codec internals, and detailed ownership contracts. See [client architecture](04-client-architecture.md), [protocols and TLS](05-protocols-and-tls.md), and [concurrency and ownership](06-concurrency-and-ownership.md).
