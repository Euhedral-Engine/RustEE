# Multi-Protocol HTTP Server and Codecs (`euhedral-net`)

[`EuhedralHttpServer`](../../../euhedral-net/src/server/mod.rs) serves HTTP/1.1 (cleartext, TLS, and Linux kTLS), HTTP/2 (`h2` ALPN and `h2c` prior knowledge), and HTTP/3 (QUIC over UDP) on a `ControlPlaneLattice` with zero steady-state locks and `#![forbid(unsafe_code)]`.

## Zero-Copy Message Bodies and Headers

Both server and client share protocol-neutral message types in [`piece.rs`](../../../euhedral-net/src/piece.rs) and [`message.rs`](../../../euhedral-net/src/message.rs):

- **`Piece` and `PieceChain`:** `Piece` wraps refcounted `bytes::Bytes` (or static slices, or caller `IoMemory` regions via `Piece::from_owned_memory`) with O(1) cloning and slicing. `PieceChain` stores up to two `Piece`s inline before spilling, ignores 0-byte pieces on `push`, and drains directly into `euhedral_io::VectoredBuf` without flattening payloads into a contiguous `Vec<u8>`.
- **`RequestHead`, `ResponseHead`, and `HeaderList`:** Standard headers use `KnownHeader` (`O(1)` integer indexing); custom headers validate lowercase ASCII tokens (`CustomHeaderName`). Marking a `HeaderValue` as `sensitive` forces HPACK/QPACK never-indexed encoding on the wire and strips it across cross-origin redirects.

## Implementing `HttpService`

Applications implement [`HttpService`](../../../euhedral-net/src/frame.rs) (`Clone + Send + Sync + 'static`), which runs in two phases:

1. **`classify(&self, head: &RequestHead) -> RouteDecision`:** Evaluates the parsed request head before body bytes are buffered and returns a [`RouteDecision`](../../../euhedral-net/src/frame.rs):
   - `RouteDecision::Handle { method, ordered, max_body_bytes }`: routes recycled `HttpFrame`s onto the lattice using one of the four [`CommunicationMethod`](../../../euhedral-net/src/frame.rs) shapes (`ordered: true` pins all frames of one stream to one CPU in order via `StreamToken`).
   - `RouteDecision::EarlyResponse { head, body }`: replies immediately from the connection shard without dispatching a worker frame (ideal for health checks or fast rejections).
   - `RouteDecision::AttachSubgraph`: exposes the stream as a demand-driven [`StreamSourceHandle`](../../../euhedral-net/src/frame.rs) (`LatticeSource`) wired into a custom downstream `LatticeReceiver` subgraph.
2. **`execute_frame(&self, header, method, inbound, responder) -> Result<(), FrameError>`:** Processes `ServerInbound` events (`Request`, `Piece`, `End`, `Aborted`) and sends responses via [`ServerResponder`](../../../euhedral-net/src/frame.rs).

### The Four `CommunicationMethod` Shapes

| Shape | Inbound Delivery (`ServerInbound`) | Outbound Responder Contract |
|---|---|---|
| `SingleResponse` | One `Request { head, body, trailers }` once the full request body (up to `max_body_bytes`) arrives. | Call `responder.respond(head, body)` (or `send_error`). |
| `ClientStream` | `Request` (head), zero or more `Piece` frames, then `End { trailers }`. | Call `responder.respond(head, body)` once ready (may respond early before `End`). |
| `ServerStream` | One complete `Request { head, body, trailers }`. | Call `responder.open_stream(head) -> Result<ServerStreamSender, Refused<ResponseHead>>`, stream chunks via `sender.send_pieces(chain)`, and finish with `sender.complete(trailers)`. |
| `Bidi` | Incremental `Request`, `Piece`, and `End` frames. | Open `ServerStreamSender` at any point and stream response pieces concurrently with inbound pieces. |

### Flow Control, Refusals, and Error Formatting

- **Outbound refusal contract:** Bounded outbound queues (`HttpServerConfig::max_outbound_cmds`, default `1024`) never block workers. If full or closed, `respond`, `open_stream`, and `ServerStreamSender::send_pieces` return `Err(Refused { reason, value })` with the caller's `ResponseHead` or `PieceChain` intact.
- **Inbound backpressure (`StreamCredit`):** Recycled `HttpFrame`s carry [`StreamCredit`](../../../euhedral-net/src/frame.rs). When `HttpFrame::do_finally` runs after `execute_frame`, consumed byte credit automatically replenishes HTTP/2 `WINDOW_UPDATE` and HTTP/3 `RecvStream` flow-control windows without locks.
- **Cancellation and drain awareness:** Handlers inspect [`CancelHandle`](../../../euhedral-net/src/frame.rs) (set on peer `RST_STREAM` / `STOP_SENDING` / disconnect or forced stop) and [`DrainHandle`](../../../euhedral-net/src/frame.rs) (set when graceful server shutdown begins). Unhandled `Err(FrameError::Failed)` or panics inside `execute_frame` are caught and translated into a 500 error reply or stream reset via `do_finally_with_error`.
- **Custom 4xx/5xx formatting:** Supply an [`ErrorReplyFormatter`](../../../euhedral-net/src/error.rs) on `HttpServerConfig` (`DefaultErrorReplyFormatter` by default) to customize headers and `PieceChain` bodies for server-generated protocol and handler errors (`400`, `408`, `411`, `413`, `414`, `421`, `431`, `500`, `501`, `503`, `505`). Panics inside a custom formatter are isolated with `catch_unwind`.

## Server Startup, Live TLS Reload, and `StopPolicy`

Start the server with `EuhedralHttpServer::serve(config, &lattice, &io, &completions, service) -> io::Result<HttpServerHandle>`:
- **Sharding:** `ConnectionSharding::PerWorker` (default) pre-attaches one connection-shard `LatticeSource` per lattice worker at `serve()` time, eliminating runtime source-attachment locks when accepting TCP connections.
- **TLS and kTLS:** Configure `TlsServerConfig` with `TlsOffloadMode::Auto` (default: opportunistic Linux `SOL_TLS` cutover with per-socket userspace fallback), `RequireKtls`, or `UserspaceOnly`. Because Linux `SOL_TLS` cannot rekey an installed cipher in place, offloaded connections proactively initiate graceful HTTP/1.1 or HTTP/2 drain once `TlsServerOptions::ktls_tx_rekey_retire_records` TX records are sent (default `2^23`, max `2^24 - 1`), and receiving a peer TLS 1.3 `KeyUpdate` stops kTLS RX reads (`KtlsRecordAction::RetireOnKeyUpdate`), drains active responses, sends `close_notify`, and closes -- choose `UserspaceOnly` when peers send mid-stream `KeyUpdate`s. Rotate certificates and keys live without dropping active streams via `handle.reload_tls(new_tls)` and `handle.reload_quic_tls(new_quic_tls)`.
- **Four-phase graceful shutdown (`StopPolicy`):** Calling `handle.stop(stopped_frame)` (or `stop_with(policy, stopped_frame)`, or immediate `stop_now(stopped_frame)`) executes a deterministic cascade:
  1. Closes TCP listeners and rejects new QUIC handshakes.
  2. Sends HTTP/1.1 `Connection: close`, initial max-stream-ID HTTP/2 and HTTP/3 `GOAWAY`, and signals `DrainHandle` on active streams (`StopPolicy::signal_active_streams`).
  3. After `goaway_rtt_grace` (default `250 ms`), sends final boundary `GOAWAY` frames and waits up to `drain_limit` (default `Some(30 s)`) for in-flight streams to complete.
  4. On `drain_limit` expiry (or `stop_now`), sets stream `kill_switch`es, emits `RST_STREAM` / `STOP_SENDING`, closes sockets (bounded by `stop_linger_limit`), waits for all server `AsyncIo` operations to reap and all server `LatticeSource`s to complete, and only then offers `stopped_frame` onto the lattice.

## Standalone Sans-IO Codecs

With `--no-default-features` (or alongside the runtime), `euhedral-net` exposes pure state machines with zero OS dependencies:
- **HTTP/1.1 (`parse`, `write`, `proto::h1`):** Incremental split-invariant `RequestParser`, `ResponseParser`, `H1ServerConn`, and `H1ClientConn` that strictly reject request-smuggling constructs (bare LF, obsolete line folding, whitespace before `:`, duplicate/conflicting `Content-Length`, and `Transfer-Encoding` combined with `Content-Length`).
- **HTTP/2 (`proto::h2`, feature `http2`):** `H2Conn` stream multiplexer, 9-byte frame codec, HPACK encoder/decoder, and `H2FloodConfig` control-frame credit guards.
- **HTTP/3 (`proto::h3`, feature `http3`):** `H3Conn`, `H3EndpointCore`, QPACK codec, and RFC 7838 `Alt-Svc` parser (exposing parsed `AltSvcRecord`s without silent protocol upgrades).
