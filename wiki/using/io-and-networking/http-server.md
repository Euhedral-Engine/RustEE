# Multi-Protocol HTTP Server and Codecs (`euhedral-net`)

[`EuhedralHttpServer`](../../../euhedral-net/src/server/mod.rs) serves HTTP/1.1 (cleartext, TLS, and Linux kTLS), HTTP/2 (`h2` ALPN and `h2c` prior knowledge), and HTTP/3 (QUIC over UDP) on a `ControlPlaneLattice` or on the caller's thread.

## Zero-Copy Message Bodies and Headers

Both server and client share protocol-neutral message types in [`piece.rs`](../../../euhedral-net/src/piece.rs) and [`message.rs`](../../../euhedral-net/src/message.rs):

- **`Piece` and `PieceChain`:** `Piece` wraps `bytes::Bytes`, a static slice or your own `IoMemory` (`Piece::from_owned_memory`); cloning and slicing copy no bytes. `PieceChain` is an ordered list of pieces that ignores empty ones and goes straight to `euhedral_io::VectoredBuf`.
- **`RequestHead`, `ResponseHead`, and `HeaderList`:** Standard headers use `KnownHeader`; custom headers must be lowercase ASCII tokens (`CustomHeaderName`). A `HeaderValue` marked `sensitive` is never indexed on the wire and is stripped on cross-origin redirects.

## Implementing `HttpService`

Applications implement [`HttpService`](../../../euhedral-net/src/frame.rs) (`Clone + Send + Sync + 'static`) in two steps:

1. **`classify(&self, head: &RequestHead) -> RouteDecision`:** Looks at the request head before the body is read and returns a [`RouteDecision`](../../../euhedral-net/src/frame.rs):
   - `RouteDecision::Handle { method, ordered, max_body_bytes }`: runs the request on the lattice in one of four [`CommunicationMethod`](../../../euhedral-net/src/frame.rs) shapes (`ordered: true` runs one stream's frames in order).
   - `RouteDecision::EarlyResponse { head, body }`: replies at once without calling `execute_frame` (for health checks or fast rejections).
   - `RouteDecision::AttachSubgraph`: gives you the stream as a [`StreamSourceHandle`](../../../euhedral-net/src/frame.rs) (`LatticeSource`) to wire into your own subgraph.
2. **`execute_frame(&self, header, method, inbound, responder) -> Result<(), FrameError>`:** Processes `ServerInbound` events (`Request`, `Piece`, `End`, `Aborted`) and sends responses via [`ServerResponder`](../../../euhedral-net/src/frame.rs).

### The Four `CommunicationMethod` Shapes

| Shape | Inbound Delivery (`ServerInbound`) | Outbound Responder Contract |
|---|---|---|
| `SingleResponse` | One `Request { head, body, trailers }` once the full request body (up to `max_body_bytes`) arrives. | Call `responder.respond(head, body)` (or `send_error`). |
| `ClientStream` | `Request` (head), zero or more `Piece` frames, then `End { trailers }`. | Call `responder.respond(head, body)` once ready (may respond early before `End`). |
| `ServerStream` | One complete `Request { head, body, trailers }`. | Call `responder.open_stream(head) -> Result<ServerStreamSender, Refused<ResponseHead>>`, stream chunks via `sender.send_pieces(chain)`, and finish with `sender.complete(trailers)`. |
| `Bidi` | Incremental `Request`, `Piece`, and `End` frames. | Open `ServerStreamSender` at any point and stream response pieces concurrently with inbound pieces. |

### Flow Control, Refusals, and Error Formatting

- **Per-stream state and connection info:** Return `Some(StreamState::new(value))` from `HttpService::open_stream_state` and reach it in every frame of that stream with `responder.with_state::<T, _>(|v| ..)`; it is dropped once when the stream ends, is reset or canceled, or loses its connection. `responder.conn_info()` gives a `ConnInfoHandle` whose `request()` / `latest()` read the connection's round-trip times and unsent and unacknowledged bytes (Linux and Android, TCP only). Set `H2Config::max_body_bytes` to `u64::MAX` and return `max_body_bytes: None` for a stream with no body cap.
- **Outbound refusal contract:** Outbound sends never block. When the stream's byte budget (`max_stream_tx_bytes`) is full or the stream is closed, `respond`, `open_stream`, and `ServerStreamSender::send_pieces` return `Err(Refused { reason, value })` with the caller's `ResponseHead` or `PieceChain` intact.
- **Inbound backpressure (`StreamCredit`):** Bytes you consume in `execute_frame` are credited back to the peer's HTTP/2 and HTTP/3 flow-control window ([`StreamCredit`](../../../euhedral-net/src/frame.rs)) when the frame finishes.
- **Cancellation and drain awareness:** Handlers check [`CancelHandle`](../../../euhedral-net/src/frame.rs) (the peer reset the stream, disconnected, or the server was forced to stop) and [`DrainHandle`](../../../euhedral-net/src/frame.rs) (graceful shutdown began). An `Err(FrameError::Failed)` or a panic in `execute_frame` becomes a 500 reply or a stream reset.
- **Custom 4xx/5xx formatting:** Supply an [`ErrorReplyFormatter`](../../../euhedral-net/src/error.rs) on `HttpServerConfig` (`DefaultErrorReplyFormatter` by default) to set the headers and body of server-generated error replies (`400`, `408`, `411`, `413`, `414`, `421`, `431`, `500`, `501`, `503`, `505`). A panic in the formatter is contained.

## Server Startup, Live TLS Reload, and `StopPolicy`

Start the server with `EuhedralHttpServer::serve(config, &lattice, &io, Clock::wall(), service) -> io::Result<HttpServerHandle>`. `HttpServerHandle` is `Clone` and safe to share across threads:
- **TLS and kTLS:** Configure `TlsServerConfig` with `TlsOffloadMode::Auto` (default: use Linux `SOL_TLS` when possible, else userspace TLS), `RequireKtls`, or `UserspaceOnly`. Linux `SOL_TLS` cannot rekey, so an offloaded connection drains and closes after `TlsServerOptions::ktls_tx_rekey_retire_records` records are sent (default `2^23`, max `2^24 - 1`) or when the peer sends a TLS 1.3 `KeyUpdate`. Choose `UserspaceOnly` if peers send `KeyUpdate`s mid-stream. Rotate certificates and keys live without dropping active streams via `handle.reload_tls(new_tls)` and `handle.reload_quic_tls(new_quic_tls)`.
- **Four-phase graceful shutdown (`StopPolicy`):** Calling `handle.stop(stopped_frame)` (or `stop_with(policy, stopped_frame)`, or immediate `stop_now(stopped_frame)`) runs these phases:
  1. Closes the TCP listeners and rejects new QUIC handshakes.
  2. Tells peers to stop (HTTP/1.1 `Connection: close`, HTTP/2 and HTTP/3 `GOAWAY`) and signals `DrainHandle` on active streams (`StopPolicy::signal_active_streams`).
  3. After `goaway_rtt_grace` (default `250 ms`), sends the final `GOAWAY` and waits up to `drain_limit` (default `Some(30 s)`) for streams to finish. Once listeners are closed and every open HTTP/1.1, HTTP/2, and HTTP/3 connection refuses new requests and streams, `handle.is_intake_closed()` becomes `true` and any frames registered with `handle.on_intake_closed(frame)` are delivered (before `stopped_frame`, while in-flight streams continue draining). Both `on_intake_closed` and `is_intake_closed` are thread safe and may be called before or after `stop`.
  4. When `drain_limit` expires (or on `stop_now`), resets the remaining streams and closes sockets (bounded by `stop_linger_limit`). Then it offers `stopped_frame`.

## Caller-Driven Serving and Socket Handoff

Start with `serve_manual` and advance the server on the caller's thread with
`drive`. To wait for the first client before starting the server, block on a
pre-bound listener, start with `serve_manual_with_listener`, and pass the
accepted stream to `adopt_tcp`. The driver has one owner and its handle is safe
to share across threads. Attach the driver to a running lattice to move live
connections and their work to lattice workers. Dropping an active manual driver
can block while canceling and reaping pending I/O. Request stop or detach and
continue driving until completion for normal shutdown.

### Move a live server between exchanges

Choose `driver.attach_live(&lattice)` to move a running server back to the
caller later. This requires dedicated I/O. Custom lattice executors receive
a pooled wrapper that runs the original frame with `DefaultExecutor`.
With standard worker timing enabled, service-time metrics record both the
frame body and the wrapper, which includes the frame's finalization.
Ordinary `attach` dispatches frames directly and does not allow live detach.

1. Finish the current application exchange, including work held by detached
   responders and independent stream subgraphs. A bidirectional stream can
   stay open between messages.
2. Call `handle.detach_live()`. One handle clone can pause dispatch at a time.
   Keep the old lattice running through finalization of all frames the server
   dispatched. Poll `completion.try_take()` and `completion.is_failed()`.
3. On success, drive the returned `ManualHttpServer` or call `attach_live`
   again. Connections, protocol state, queued frames and pending I/O move
   with it. Timeouts keep running during the handoff.

After a successful handoff the old workers may exit. A successful
`attach_live` enables socket recovery for the life of the dedicated I/O
engine, including manual driving, reattachment and socket reuse with
the same engine.

Shutdown can preempt the handoff. Losing a dispatched frame can also cause
failure. Dropping the completion before taking the server resumes the old
attachment if still paused. If shutdown starts after transfer, keep driving
or reattach to complete it.

### Reuse bound sockets after shutdown

Use `handle.try_detach(policy)` for idle-only handoff. While any connection
is open or being admitted, it returns `WouldBlock` and the server keeps
serving. Retry once clients leave. A quiet bidirectional stream keeps its
connection open. For QUIC, either `Connected` or an early request starts
admission. A partial handshake alone does not prevent handoff.

Use `handle.detach(policy)` to stop intake while retaining the bound sockets.
Keep driving the server or running its lattice until the detach completion
returns the sockets through `try_take()`. Pass the sockets to
`serve_manual_with_sockets` to serve again at the same addresses. If startup
refuses the detached sockets or a pre-bound listener, it returns them with the
error. If `is_failed()` becomes true, detach has failed and no sockets can be
taken. On Windows, start with a dedicated server I/O engine to use detach.

During `detach`, a TCP connection admitted without its first request can
start one before the original drain deadline. Activity does not reset the
deadline. Immediate detach allows no wait, and `drain_limit: None` leaves
the wait unbounded. Live bidirectional sessions stay on the old server.
This first-request window applies only to detach.

After HTTP/1.1 intake closes, the server still accepts the last admitted
request body. It discards later input, including pipelined requests beyond
that body, while the final response drains.

The listener has one accept in flight. If detach wins admission, a successful
accept transfers its client with the listener, including under an immediate
policy. Restart admits this client automatically unless the caller has taken
it with `take_accepted_tcp()`. On Unix, take the client before calling
`into_std()` to keep it.

Detach retires the server's lattice sources while earlier handles remain safe
to use. Close the lattice after the stop or detach completes. After orderly
retirement, late stop and intake-closed callbacks run synchronously on the
registering thread.

[Caller-driven startup example](../../../euhedral-net/README.md#caller-driven-serving-and-socket-handoff)

## Standalone Sans-IO Codecs

With `--no-default-features` (or alongside the runtime), `euhedral-net` exposes protocol state machines with no OS dependency:
- **HTTP/1.1 (`parse`, `write`, `proto::h1`):** `RequestParser`, `ResponseParser`, `H1ServerConn` and `H1ClientConn`, which reject request-smuggling constructs (bare LF, obsolete line folding, whitespace before `:`, conflicting `Content-Length`, `Transfer-Encoding` with `Content-Length`).
- **HTTP/2 (`proto::h2`, feature `http2`):** `H2Conn`, the frame codec, HPACK and `H2FloodConfig` flood limits.
- **HTTP/3 (`proto::h3`, feature `http3`):** `H3Conn`, `H3EndpointCore`, QPACK and an `Alt-Svc` parser (`AltSvcRecord`).
