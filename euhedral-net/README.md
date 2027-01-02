# euhedral-net

Unified HTTP/1.1, HTTP/2, and HTTP/3 transport crate for programs built on RustEE. The crate runs
over [`euhedral-io`](../euhedral-io/README.md)'s `AsyncIo` and `euhedral-core`'s
`ControlPlaneLattice`. Timeouts read a `euhedral-graph` `Clock`: `Clock::wall()` in production, a
stepped clock in tests. It has no unsafe code and no implicit policy.

**This part.** Non-contiguous message bodies (`Piece`, `PieceChain`), strict sans-IO
wire protocol engines (HTTP/1.1 with bidirectional chunked transfer coding, HTTP/2 + HPACK, and
HTTP/3 + QPACK over `quinn-proto`), TLS 1.2/1.3 with Linux kTLS (`SOL_TLS`),
cancellable non-blocking DNS (`AsyncDnsResolver`), a multi-protocol lattice server
(`EuhedralHttpServer`), and a streaming, pooling, redirecting, policy-hooked client
(`EuhedralHttpClient<P>`). See [`../wiki/using/io-and-networking/INDEX.md`](../wiki/using/io-and-networking/INDEX.md) for application usage and contracts, and [`../wiki/internals/crates/euhedral-net/INDEX.md`](../wiki/internals/crates/euhedral-net/INDEX.md) for this crate's implementation internals.

| Item | What it is |
|---|---|
| [`Piece`, `PieceChain`, `BufferPool`](src/piece.rs) | Refcounted byte slices and non-contiguous chains that `euhedral-io` can send as they are. |
| [`RequestHead`, `ResponseHead`, `HeaderList`, `KnownHeader`, `ByteRange`, `ContentRange`, `RetryAfter`](src/message.rs) | Message heads, integer-indexed standard headers, authority/range/retry-after types, plus legacy `Request`/`Response`/`Headers` for pure HTTP/1.1 `parse`/`write`. |
| [`HttpFrame`, `HttpService`, `CommunicationMethod`, `ServerResponder`, `DetachedResponder`, `ServerStreamSender`, `ClientStreamHandle`, `CancelHandle`, `DrainHandle`, `PeerEofHandle`, `frame::StreamTxBudget`, `frame::ReserveOutcome`, `StreamSourceHandle`](src/frame.rs) | Lattice frames for requests, the four streaming shapes (`SingleResponse`, `ClientStream`, `ServerStream`, `Bidi`), synchronous and detached responder handles, stream handles with cancellation, drain, peer-EOF, and TX backpressure budgets (`try_reserve`, `release`, `close`, `on_writable`), and a per-stream `LatticeSource`. |
| [`Timeouts`, `Timer`](src/timeouts.rs) | Single-owner (`&mut self`, not thread safe) deadline min-heap with FIFO equal-deadline ordering and generation-checked O(log n) cancellation. |
| [`Station`, `Drive`, `Post`, `ReadyQueue`, `WeakReadySink`](src/station.rs) | Event-driven `LatticeSource` actor engine: thread-safe (`Send + Sync`) event posting, ready-frame emission, and lifecycle completion, with single-owner `Drive::run` visits and per-station timeouts (`arm` / `cancel` from `Drive::run` only). |
| [`ProtocolError`, `Refused`, `ErrorReplyFormatter`, `DefaultErrorReplyFormatter`](src/error.rs) | Unified HTTP/1.1/2/3 error codes, refusal-contract wrappers returning caller input untouched, and caller error reply formatting for server-generated 4xx/5xx responses. |
| [`RequestParser`, `ResponseParser`, `Limits`](src/parse.rs) and [`write_response`, `write_request`, `write_chunked_head`](src/write.rs) | Pure sans-IO strict HTTP/1.1 parser and writer primitives. |
| [`proto::h1`, `proto::h2`, `proto::h3`](src/proto/mod.rs) | Pure sans-IO HTTP/1.1 (bidirectional chunked, trailers, read-to-close), HTTP/2 + HPACK (RFC 9113/7541), and HTTP/3 + QPACK + `H3EndpointCore` (RFC 9114/9204 over `quinn-proto`). |
| [`TlsServerConfig`, `TlsClientConfig`, `TlsOffloadMode`, `TlsDriver`, `tls::tls12_gcm_tx_explicit_iv`](src/tls.rs) | Explicit-trust TLS 1.2/1.3, ALPN negotiation, and Linux kTLS (`SOL_TLS`) (`feature = "tls"`, enabled by default). |
| [`DnsResolver`, `AsyncDnsResolver`, `DnsResolverConfig`, `ResolvConf`](src/dns.rs) | Cancellable non-blocking DNS resolver over UDP and TCP with system `resolv.conf`/`hosts` loading and `search`/`ndots` expansion. |
| [`EuhedralHttpServer`, `HttpServerConfig`, `HttpServerHandle`, `StopPolicy`](src/server/mod.rs) | Multi-protocol HTTP/1.1, HTTP/2 (`h2`/`h2c`), and HTTP/3 lattice server with a four-phase graceful stop (Linux, Android, Windows). |
| [`EuhedralHttpClient`, `ClientConfig`, `CallOptions`, `ClientResponseHandler`, `ClientResponseSource`](src/client/mod.rs) | Streaming HTTP/1.1, HTTP/2, and HTTP/3 client with `ConnectionPool`/`CleanH1Conn`, `RedirectSanitizer`, caller `RetryPolicy`, and range validation. |

## Features

- `default = ["tls", "http2", "http3"]`
- `tls`: enables `rustls`, `rustls-pki-types`, `rustls-webpki`, and `aws-lc-rs` for TLS 1.2/1.3
  and Linux kTLS offload (`euhedral_net::tls`).
- `http2`: enables the first-party sans-IO HTTP/2 + HPACK engine (`euhedral_net::proto::h2`).
- `http3`: implies `tls` and enables `quinn-proto` plus the first-party sans-IO HTTP/3 + QPACK
  engine (`euhedral_net::proto::h3`).

All pure sans-IO codecs (`piece`, `message`, `parse`, `write`, `proto`, `timeouts`, `station`, `dns::{codec, resolv_conf}`, and
`client::{pool, redirect, retry, range}`) build with `--no-default-features` on every platform.

## Standalone TCP TLS

A protocol that upgrades an existing socket can pass an empty list to `TlsClientOptions::new_tcp`
to omit ALPN. For direct TLS, a nonempty list requires the peer to negotiate one of the supplied
byte strings. The server uses the same policy through `TlsServerOptions::new_tcp` and
`TlsServerConfig::new_tcp`. These configurations are separate from the HTTP and QUIC helpers.

```rust
# #[cfg(feature = "tls")]
# fn postgres(trust: euhedral_net::ClientTrust) -> Result<(), euhedral_net::tls::TlsConfigError> {
use bytes::Bytes;
use euhedral_net::{TlsClientConfig, TlsClientOptions};

let options = TlsClientOptions::new_tcp(trust, vec![Bytes::from_static(b"postgresql")]);
let config = TlsClientConfig::new_tcp(options)?;
# Ok(())
# }
```

`TlsStep::negotiated_alpn_bytes` holds the exact negotiated identifier. The HTTP helper
`negotiated_alpn` only identifies known HTTP protocols. The driver retains the negotiated
bytes across kTLS cutover.

## Zero-copy pieces and strict HTTP/1.1 parsing

`Piece` wraps refcounted `bytes::Bytes` slices; slicing and cloning copy no bytes. `PieceChain` chains pieces and sends them through `euhedral-io`'s `VectoredBuf`
without joining them into one buffer.

```rust
use euhedral_net::{Piece, PieceChain};

let mut chain = PieceChain::empty();
chain.push(Piece::from_static(b"hello "));
chain.push(Piece::from_static(b"world"));
assert_eq!(chain.len_bytes(), 11);
assert_eq!(chain.segment_count(), 2);
let flat: Vec<u8> = chain.iter().flat_map(|p| p.as_slice().iter().copied()).collect();
assert_eq!(flat, b"hello world");
```

The pure HTTP/1.1 parser and writer reject ambiguous framing (bare LF, obsolete line folding,
whitespace before `:`, conflicting `Content-Length`, and `Transfer-Encoding` paired with
`Content-Length`).

```rust
use euhedral_net::{ConnectionMode, Limits, Method, Progress, RequestParser, Response, write_response};

let mut parser = RequestParser::new(Limits::default());
let wire = b"POST /echo HTTP/1.1\r\nHost: example\r\nContent-Length: 5\r\n\r\nhello";
let (used, progress) = parser.feed(wire).expect("valid head");
assert!(matches!(progress, Progress::HeadComplete { content_length: 5, .. }));
let (_, done) = parser.feed(&wire[used..]).expect("valid body");
match done {
    Progress::Complete(req) => {
        assert_eq!(req.method, Method::Post);
        assert_eq!(req.body, b"hello");
    }
    _ => panic!("expected complete request"),
}

let mut out = Vec::new();
let resp = Response::with_status(200)
    .header("Content-Type", "text/plain")
    .with_body("ok");
write_response(&resp, ConnectionMode::KeepAlive, &mut out).expect("valid response");
assert_eq!(
    out,
    b"HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: 2\r\nConnection: keep-alive\r\n\r\nok"
);
```

## Client pooling and redirect sanitization

`ConnectionPool` keeps connections apart by origin (`PoolKey`). Only a connection proven clean by `H1ActiveConn::into_clean_idle` (a `CleanH1Conn`) can return to the
idle pool, so pooling a tainted socket does not compile.
Activation, abort, release, and dirty close return unrecognized permits or handles untouched.
Releasing a multiplexed stream also returns an unrecognized lease untouched.

```rust
use std::time::Instant;
use euhedral_net::client::pool::{
    AlpnPreference, ConnectionPool, H1AcquireOutcome, PoolConfig, PoolKey, TlsProfileId,
};
use euhedral_net::message::Scheme;

let mut pool: ConnectionPool<u32> = ConnectionPool::new(PoolConfig::default()).expect("valid config");
let key = PoolKey::new(
    Scheme::Http,
    "example.com",
    None,
    TlsProfileId::new(0),
    AlpnPreference::Http1Only,
)
.expect("valid key");
let now = Instant::now();
let permit = match pool.acquire_h1(&key, now, |_| false, |_| {}) {
    H1AcquireOutcome::ConnectNew(permit) => permit,
    _ => unreachable!(),
};
let active = pool.activate_h1(permit, 1u32, now).unwrap();
let clean = active.into_clean_idle(true, true, true, true).expect("clean keep-alive");
assert_eq!(pool.release_h1(clean, now).unwrap(), None);
assert_eq!(pool.origin_idle_h1(&key), 1);
```

`RedirectSanitizer::next_request` is the sole constructor of redirected `RequestHead`s, enforcing
`https` -> `http` downgrade blocks, RFC 9110 method/body transitions, and cross-origin stripping of
`Authorization`, `Cookie`, `Proxy-Authorization`, `sensitive: true`, and caller-listed headers.

```rust
use euhedral_net::client::redirect::{
    CredentialStripRule, RedirectConfig, RedirectOutcome, RedirectSanitizer,
};
use euhedral_net::message::{Authority, HeaderValue, KnownHeader, Method, RequestHead, Scheme};
use euhedral_net::Piece;

let mut req = RequestHead::new(Method::Get, Piece::from_static(b"/private"))
    .with_scheme(Scheme::Https)
    .with_authority(Authority::parse_static("a.example").expect("authority"));
req.headers.push(
    KnownHeader::Authorization,
    HeaderValue::from_static("Bearer secret").expect("header"),
);

let cfg = RedirectConfig {
    credential_rule: CredentialStripRule::CrossOriginOrSchemeDowngrade,
    ..RedirectConfig::default()
};
let outcome = RedirectSanitizer::next_request(
    &cfg,
    &req,
    true,
    302,
    Some(b"https://b.example/public"),
    0,
)
.expect("valid redirect");
match outcome {
    RedirectOutcome::Follow {
        request,
        credentials_stripped,
        ..
    } => {
        assert!(credentials_stripped);
        assert!(request.headers.get_known(KnownHeader::Authorization).is_none());
    }
    RedirectOutcome::NotRedirect => panic!("expected redirect"),
}
```

## The server (`EuhedralHttpServer`)

`EuhedralHttpServer::serve` binds configured TCP (HTTP/1.1 + HTTP/2, plain or TLS/kTLS) and UDP
(HTTP/3 over QUIC) endpoints, formats server-generated 4xx/5xx errors via a
caller-supplied `ErrorReplyFormatter`, and shuts down via a four-phase `StopPolicy` cascade.
`EuhedralHttpServer::serve_with_listener` adopts a caller-owned pre-bound `std::net::TcpListener`
(for socket activation, custom socket options, or pre-reserved ports); `config.tcp_bind` must be
`None` (otherwise startup refuses with `ErrorKind::InvalidInput`), and on Windows the socket must
be overlapped (`std::net::TcpListener::bind` creates overlapped sockets by default).
`HttpServerHandle` is `Clone` and thread safe (`Send + Sync`). Call `stop` / `stop_with` /
`stop_now` to shut down gracefully or immediately, and register `on_intake_closed` (or poll
`is_intake_closed`) to observe the point when the listener socket has closed and every open
HTTP/1.1, HTTP/2, and HTTP/3 connection refuses new requests and streams while in-flight streams
continue draining. After the server retires, stop and intake-closed callbacks
registered on a retained handle run synchronously on the registering thread.

Key `HttpServerConfig` defaults (all validated at startup, returning `HttpServerConfigError` on
zero or invalid bounds):

- `max_connections`: `1024`
- `read_chunk`: `16 KiB` (`DEFAULT_READ_CHUNK`)
- `outbound_drain_batch`: `32` (`DEFAULT_OUTBOUND_DRAIN_BATCH`)
- `max_stream_tx_bytes`: `Some(1 MiB)` (`Some(DEFAULT_MAX_STREAM_TX_BYTES)`); `None` disables the
  cap; `Some(0)` is refused at startup (`ZeroMaxStreamTxBytes`)
- `max_h1_pipelined_requests`: `16` (`DEFAULT_MAX_H1_PIPELINED_REQUESTS`); `0` is refused at
  startup (`ZeroMaxH1PipelinedRequests`). Pipelined HTTP/1.1 unary requests may execute
  concurrently while their wire responses are written strictly in request arrival order; set to
  `1` to serialize pipelined requests one at a time.
- `tcp_nodelay`: `true`
- `stop_policy`: `StopPolicy::default()` (`drain_limit = Some(30 s)`,
  `goaway_rtt_grace = 250 ms`, `stop_linger_limit = 1 s`, `signal_active_streams = true`)

Handlers reply inside `HttpService::execute_frame` with `ServerResponder`, or call
`ServerResponder::take` to move a single-owner `DetachedResponder` (`Send + Sync`, `!Clone`) to a
downstream frame. `ServerResponder`, `DetachedResponder`, and `ServerStreamSender` are thread safe
(`Send + Sync`) and expose:

- `CancelHandle` (`is_canceled`, `on_cancel`, `Send + Sync`, `Clone`): observes peer resets,
  disconnects, or forced server stop escalation.
- `DrainHandle` (`is_draining`, `on_drain`, `Send + Sync`, `Clone`): observes graceful server
  shutdown distinct from peer cancellation.
- `PeerEofHandle` (`is_peer_eof`, `on_peer_eof`, `Send + Sync`, `Clone`):
  observes peer write-side EOF (such as HTTP/1.1 post-request TCP `FIN` or TLS `close_notify`)
  distinct from `CancelHandle`, allowing half-closed HTTP/1.1 streaming responses to finish unless
  the service chooses to stop.
- Per-stream TX backpressure (`frame::StreamTxBudget`, `Send + Sync`): `ServerStreamSender::send_pieces`
  returns `Err(Refused { reason, .. })` with the caller's `PieceChain` untouched:
  `RefuseReason::TooLarge` when the chain is larger than `max_stream_tx_bytes` (it can never fit),
  and `RefuseReason::QueueFull` when unsent bytes would exceed the cap right now. Inspect `unsent_bytes()` /
  `max_tx_bytes()` and register a re-armable wakeup frame with `on_writable(min_free_bytes, frame)`.
  Bytes are the only outbound bound: the command queue behind the senders has no count limit, so a
  burst of small sends is refused only when the byte budget is full.
- Per-stream state (`stream_state::StreamState`): `HttpService::open_stream_state(&head)` returns a
  value for each inbound stream, and `ServerResponder::with_state::<T, _>(|state| ..)` reaches it
  from every frame of that stream (never another stream's). The client side passes one to
  `EuhedralHttpClient::bidi_stream_source_with_state`, and `ClientResponseFrame::with_state` reaches
  it. The value is dropped once, after the stream's last frame, when the stream ends, is reset or
  canceled (`CancelHandle::cancel`), or loses its connection. Access never waits: it returns
  `StateAccessError::Busy` if another frame of an unordered stream holds the value.
- Connection readout (`conn_info::ConnInfoHandle`, `Send + Sync`, `Clone`): from
  `ServerResponder::conn_info()` or `ClientStreamHandle::conn_info()`. `request()` asks the
  connection to take a sample of the kernel's smoothed `rtt_us`, `min_rtt_us`, `unsent_bytes`
  (written and not yet sent) and `queued_bytes` (written and not yet acknowledged, so unsent plus
  in flight); `latest()` returns the newest sample, whose fields can come from two neighboring
  samples. Linux and Android only, also on connections with kernel TLS offload. HTTP/3 streams have
  no handle. A retried or redirected client call keeps its handle and reads the connection it
  runs on now.
- No body cap: `u64::MAX` in `H1Limits::max_body_bytes`, `H2Config::max_body_bytes` and
  `H3Config::max_body_bytes`, with `max_body_bytes: None` on the route, lets one long-lived stream
  carry any number of bytes. The counters saturate and never wrap. Only the time limits
  (`CallOptions::deadline` and the server timeouts) still end such a stream.

```no_run
use std::net::SocketAddr;
use std::sync::Arc;
use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::frames::{Frame, FrameBox, FrameError, FrameHeader};
use euhedral_graph::clock::Clock;
use euhedral_io::AsyncIo;
use euhedral_net::{
    CommunicationMethod, EuhedralHttpServer, HttpServerConfig, HttpService, Piece, PieceChain,
    RequestHead, ResponseHead, RouteDecision, ServerInbound, ServerResponder,
};

#[derive(Clone)]
struct EchoService;

impl HttpService for EchoService {
    fn classify(&self, _head: &RequestHead) -> RouteDecision {
        RouteDecision::Handle {
            method: CommunicationMethod::SingleResponse,
            ordered: true,
            max_body_bytes: None,
        }
    }

    fn execute_frame(
        &self,
        _header: &mut FrameHeader,
        _method: CommunicationMethod,
        inbound: &mut ServerInbound,
        responder: &mut ServerResponder,
    ) -> Result<(), FrameError> {
        if let ServerInbound::Request { body, .. } = inbound {
            let reply = if body.is_empty() {
                PieceChain::single(Piece::from_static(b"ok"))
            } else {
                std::mem::take(body)
            };
            let _ = responder.respond(ResponseHead::new(200), reply);
        }
        Ok(())
    }
}

struct Stopped;
impl Frame for Stopped {}

fn start_server(
    lattice: &Arc<ControlPlaneLattice>,
    io: &Arc<AsyncIo>,
    clock: Clock,
    bind: SocketAddr,
) -> std::io::Result<()> {
    let config = HttpServerConfig {
        tcp_bind: Some(bind),
        ..HttpServerConfig::default()
    };
    let handle = EuhedralHttpServer::serve(config, lattice, io, clock, EchoService)?;
    handle.stop(FrameBox::new(FrameHeader::new(1), Stopped));
    Ok(())
}
```

### Caller-driven serving and socket handoff

Use `serve_manual` to run HTTP on the caller's thread with a dedicated I/O engine.
Call `drive(budget)` repeatedly to advance I/O and run up to that many frames.
A return of zero can mean the server is waiting for I/O. The driver has one owner.
Its cloned `HttpServerHandle` can be shared across threads. Dropping an active
manual driver can block while canceling and reaping its pending I/O. For normal
shutdown, request stop or detach and keep calling `drive` until completion.

With a pre-bound listener, the caller can block in `accept` while idle, then start
the server and give it the first client. Pass the stream directly from `accept` so
the server receives the client's first bytes, including any TLS handshake.

```no_run
use std::io;
use std::net::TcpListener;
use std::num::NonZeroU64;

use euhedral_graph::clock::Clock;
use euhedral_io::AsyncIoOptions;
use euhedral_net::{EuhedralHttpServer, HttpServerConfig, HttpService, ManualHttpServer};

fn start_on_first_client(
    listener: TcpListener,
    service: impl HttpService,
) -> io::Result<ManualHttpServer> {
    let (client, _) = listener.accept()?;
    let mut server = EuhedralHttpServer::serve_manual_with_listener(
        HttpServerConfig::default(),
        listener,
        AsyncIoOptions::default(),
        Clock::wall(),
        service,
    )
    .map_err(|(error, _listener)| error)?;
    server.adopt_tcp(client).map_err(|(error, _client)| error)?;
    server.drive(NonZeroU64::MIN);
    Ok(server)
}
```

A refused `adopt_tcp` returns the client stream. Call `driver.attach(&lattice)`
to move serving to lattice workers, including open connections and pending work.

#### Moving a running server

Use `driver.attach_live(&lattice)` if you want to take the same server back
later, including open bidirectional streams. Custom lattice executors see a
pooled wrapper that runs the original frame with `DefaultExecutor`. With
standard worker timing enabled, service-time metrics record both the frame
body and the wrapper, which includes the frame's finalization. Ordinary
`attach` dispatches the original frames directly. Both methods return the
driver on refusal.

A successful `attach_live` keeps pending and future socket transfers and
accepts alive when the submitting threads exit. This stays enabled on the
dedicated I/O engine across manual driving, reattachment and reuse of that
engine through `serve_manual_with_sockets`. A refused attachment, ordinary
`attach` and serving with shared I/O do not enable it.

Between exchanges, settle application work such as detached responders and
independent stream subgraphs. Call `handle.detach_live()` and keep the old
lattice running until `completion.try_take()` returns a `ManualHttpServer`
or `completion.is_failed()` reports failure. The handoff waits for the
server's dispatched frames to finish finalization. Pending I/O, queued work,
and protocol state stay with the server. Its timeouts continue to run.
Call `drive` or reattach it to resume processing.

Only one handle clone can start a live handoff at a time. Shutdown can
preempt it, and a discarded dispatch can cause it to fail. Dropping the
completion before taking the driver resumes the old attachment if it is
still paused. After transfer, drive or reattach to process a pending stop.

#### Reusing bound sockets

Use `handle.try_detach(policy)` to detach only when idle. It returns
`WouldBlock` immediately while any TCP or QUIC connection is open or being
admitted. The server keeps serving and you can retry. A quiet bidirectional
stream still holds its connection. QUIC admission starts at `Connected` or
the first early request, whichever comes first. A partial handshake alone
does not block idle detach.

Call `handle.detach(policy)` to stop intake and drain or cancel connections under
`StopPolicy` while keeping the bound TCP and UDP sockets. Continue driving a
manual server or keep the source lattice running until `completion.try_take()`
returns the sockets. Pass them to `serve_manual_with_sockets` to start a new
caller-driven server at the same addresses. Leave those bind addresses unset in
the new configuration. On Linux and Android, `into_std` returns the standard-library
sockets. If startup refuses a pre-bound listener or detached sockets, it returns
them with the error.

During `detach`, an admitted TCP client still waiting for its first request can
start one before the original drain deadline. Activity never extends that
deadline. An immediate policy gives it no time, and `drain_limit: None` sets
no deadline. Live streams stay on the original server and cannot transfer
through the socket handoff. Ordinary `stop_with` closes intake as before.

When HTTP/1.1 intake closes, the server continues to read the final admitted
request body and discards any input beyond it, even while the response is
pending.

A successful TCP accept can race with detach. If the listener has yet to admit
the client when detach claims intake, the handoff keeps that one unread stream,
even under an immediate stop policy. Restart admits it before accepting new
clients. A refused restart returns it with the listener. To serve it separately,
call `sockets.take_accepted_tcp()`. Call this before `into_std()` to keep the
client, since `into_std()` only returns the bound sockets.

If `completion.is_failed()` becomes true, detach has failed and no sockets can be
taken. On Windows, a server started with dedicated I/O supports detach. A server
started with a caller-supplied lattice-bound `AsyncIo` rejects detach and keeps
serving.

### Closing the connection of a stream

`close_connection()` and `abort_connection()` on `ServerResponder`, `DetachedResponder` and
`ServerStreamSender` (all `Send + Sync`) end the connection the stream belongs to, where `reset`
ends only the stream. The service decides when; the server runs no timer for it. Both work after
the stream has responded or ended, and return `Ok` once the command is accepted: whether it
changes anything is in the table. `Err(RefuseReason::QueueFull)` only when a caller-supplied
bounded command queue is full.

Use `ResponseHead::new(200).with_connection_close()` with `EarlyResponse` or a responder to
close the connection after the response. For a streaming response, complete the body or send
trailers to start the close.

HTTP/1 sends `Connection: close` even on a keep-alive request. The server stops accepting
new requests and writes earlier replies in order through the closing response. Later pipeline
responses are discarded. A separate `close_connection()` command can still mark a queued
response for close, but it cannot change a head the server already encoded.

HTTP/2 and HTTP/3 use `GOAWAY` to stop new streams. HTTP/2 continues to process window updates
until queued responses flush. HTTP/3 waits for QUIC to acknowledge completed responses before
closing with `H3_NO_ERROR`. The transport then releases its `max_connections` slot.
`abort_connection()` drops unsent data and closes at once on all protocols.

The server cancels remaining streams. Each stream's `CancelHandle` fires, its sends are refused
with `Canceled`, and a client-streaming request still open receives
`ServerInbound::StreamAborted { reason: StreamAbortReason::LocalCancel }`.

| State when asked | `close_connection()` | `abort_connection()` |
|---|---|---|
| Open, several streams | Earlier HTTP/1 replies and queued writes flush before close. | Everything dropped, closed now. |
| Open, only this stream | Queued bytes written, then closed. | Closed now. |
| Stream already responded or ended | Same as open. | Same as open. |
| Close already asked | An earlier HTTP/1 slot can still request close. | Closes now, unless already aborting. |
| Peer closed or reset first | Ignored; streams ended with `PeerClosed`. | Ignored. |
| Server draining (`stop`) | Closes; the drain no longer waits for it. | Closes now. |
| Server escalated (`stop_now`) | Ignored; already torn down. | Ignored. |
| Racing a read timeout | The first to run wins. | The first to run wins. |

A handle never reaches another connection: connection ids are not reused.

## The client (`EuhedralHttpClient<P>`)

`EuhedralHttpClient<P>` is parameterized over `P: RetryPolicy` (defaulting to `NoRetryPolicy`;
there is no built-in retry schedule or implicit trust root) and exposes all four streaming shapes
(`unary`, `client_stream`, `server_stream`, `bidi_stream`) plus demand-driven `LatticeSource`
variants (`server_stream_source`, `bidi_stream_source`) across HTTP/1.1, HTTP/2, and HTTP/3.
`EuhedralHttpClient<P>` (`Clone`), `CancelHandle` (`Clone`), `ClientStreamHandle`, and
`ClientResponseSource` are thread safe (`Send + Sync`).

Key `ClientConfig` defaults (validated at startup, returning `ClientConfigError` on invalid
bounds):

- `read_chunk`: `16 KiB` (`DEFAULT_CLIENT_READ_CHUNK`)
- `outbound_drain_batch`: `32` (`DEFAULT_CLIENT_OUTBOUND_DRAIN_BATCH`)
- `max_pending_send_bytes`: `1 MiB` (`DEFAULT_CLIENT_MAX_PENDING_SEND_BYTES`)
- `max_interim_responses`: `4` (`DEFAULT_CLIENT_MAX_INTERIM_RESPONSES`)
- `source_queue_capacity`: `64` (`DEFAULT_CLIENT_SOURCE_QUEUE_CAPACITY`, per `ClientResponseSource`)
- `max_call_timers`: `None` (unbounded)
- `tcp_nodelay`: `true`
- `retry_policy`: `NoRetryPolicy`

The client reserves the call's deadline and any possible delayed retry before starting transport.
`NetError::TimerCapacity` reports an unavailable reservation. The connection pool's
`PoolConfig::max_origins` can also bound the number of tracked origins and defaults to `None`.
For HTTP/3, `H3Config::max_outbound_connections` and `max_tracked_streams` default to `None`.

```no_run
use std::net::SocketAddr;
use std::sync::Arc;
use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::frames::{Frame, FrameBox, FrameError, FrameHeader};
use euhedral_graph::clock::Clock;
use euhedral_io::AsyncIo;
use euhedral_net::{
    CallOptions, ClientConfig, ClientResponseHandler, EuhedralHttpClient, HeaderList, Method,
    NetError, Piece, PieceChain, RequestHead, ResponseHead,
};

#[derive(Debug)]
struct PrintHandler;

impl ClientResponseHandler for PrintHandler {
    fn on_head(&mut self, head: ResponseHead, _header: &mut FrameHeader) -> Result<(), FrameError> {
        println!("status {}", head.status);
        Ok(())
    }

    fn on_pieces(&mut self, pieces: PieceChain, _header: &mut FrameHeader) -> Result<(), FrameError> {
        println!("chunk {} bytes", pieces.len_bytes());
        Ok(())
    }

    fn on_complete(
        &mut self,
        _trailers: Option<HeaderList>,
        _header: &mut FrameHeader,
    ) -> Result<(), FrameError> {
        Ok(())
    }

    fn on_error(&mut self, error: NetError) {
        eprintln!("request failed: {error}");
    }
}

struct Stopped;
impl Frame for Stopped {}

fn fetch(
    lattice: &Arc<ControlPlaneLattice>,
    io: &Arc<AsyncIo>,
    clock: Clock,
    addr: SocketAddr,
) -> std::io::Result<()> {
    let client = EuhedralHttpClient::start(ClientConfig::default(), lattice, io, clock)?;
    let req = RequestHead::new(Method::Get, Piece::from_static(b"/health"));
    let _cancel = client
        .unary(
            req,
            PieceChain::empty(),
            CallOptions::default().with_explicit_addr(addr),
            PrintHandler,
        )
        .expect("client running");
    client.stop(FrameBox::new(FrameHeader::new(2), Stopped));
    Ok(())
}
```

## Non-blocking DNS (`AsyncDnsResolver`)

`AsyncDnsResolver` implements `DnsResolver` over `AsyncIo` UDP and TCP without blocking worker
threads or requiring a separate ingest sink. `AsyncDnsResolver` (`Clone`) and `DnsCancelHandle`
(`Clone`) are thread safe (`Send + Sync`).

Key `DnsResolverConfig` defaults (validated by `AsyncDnsResolver::start`):

- `servers`: empty (`DnsResolverConfig::from_system()` loads host settings at cold startup)
- `search_domains`: empty (validated and normalized to lowercase ASCII without leading/trailing dots)
- `ndots`: `1` (range `0..=15`)
- `query_timeout`: `2 s`
- `max_attempt_timers`: `None` (unbounded)
- `max_attempts_per_server`: `2`
- `edns_udp_payload_size`: `1232` (range `512..=4096`)
- `max_cname_hops`: `8`
- `cache_capacity`: `1024` (`0` disables caching)
- `min_ttl`: `1 s`, `max_ttl`: `3600 s`
- `clear_cache_on_reload`: `true`

Use `DnsResolverConfig::from_system()` at startup to load `/etc/resolv.conf` (bounded to 64 KiB)
and `/etc/hosts` (bounded to 1 MiB) on Unix without panicking; on non-Unix targets it returns
`DnsResolverConfig::default()`. `DnsResolverConfig::from_system_texts`, `dns::parse_resolv_conf`,
`dns::expand_search_candidates`, and `dns::DnsConfigSnapshot::resolve_candidates` are pure and
thread safe. Static hosts take precedence over search expansion (`files dns`), trailing-dot FQDNs
bypass `search_domains`, and `AsyncDnsResolver` advances to the next candidate only on `NxDomain`
or `NoRecords` under the caller's shared deadline and cancellation handle.

The resolver reserves an attempt timer for each requested address family before starting a
network query. `DnsError::Io` reports unavailable capacity. A reload applies the new limit to
subsequent queries and preserves in-flight reservations.

```no_run
use std::net::{IpAddr, Ipv4Addr, SocketAddr};
use std::sync::Arc;
use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::frames::{Frame, FrameBox, FrameHeader};
use euhedral_graph::clock::Clock;
use euhedral_io::AsyncIo;
use euhedral_net::{AsyncDnsResolver, DnsConfigError, DnsResolverConfig};

struct Stopped;
impl Frame for Stopped {}

fn start_dns(
    lattice: &Arc<ControlPlaneLattice>,
    io: &Arc<AsyncIo>,
    clock: Clock,
) -> Result<(), DnsConfigError> {
    let config = DnsResolverConfig {
        servers: vec![SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), 53)],
        ..DnsResolverConfig::default()
    };
    let resolver = AsyncDnsResolver::start(lattice, io, clock, config)?;
    resolver.stop(FrameBox::new(FrameHeader::new(3), Stopped));
    Ok(())
}
```
