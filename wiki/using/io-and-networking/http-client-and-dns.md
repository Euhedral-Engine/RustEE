# Streaming HTTP Client and Async DNS (`euhedral-net`)

[`EuhedralHttpClient<P>`](../../../euhedral-net/src/client/mod.rs) and [`AsyncDnsResolver`](../../../euhedral-net/src/dns.rs) execute HTTP/1.1, HTTP/2, and HTTP/3 client requests over `ControlPlaneLattice`, `AsyncIo`, and `Completions` with zero implicit policy.

## Explicit Trust and Retry Contracts

Unlike general-purpose HTTP clients, `EuhedralHttpClient` ships **zero implicit defaults for security or retry behavior**:

- **Explicit TLS trust (`ClientTrust`):** `TlsClientConfig` trusts zero ambient CA certificates by default. Callers explicitly supply root trust anchors or a custom certificate verifier in [`TlsClientOptions`](../../../euhedral-net/src/tls.rs), and assign distinct `TlsProfileId`s when pooling multiple TLS configurations.
- **Caller-owned `RetryPolicy`:** `EuhedralHttpClient::start` defaults to [`NoRetryPolicy`](../../../euhedral-net/src/client/retry.rs) (zero retries). Supply a custom policy via `ClientConfig::with_retry_policy(policy)` where `P: RetryPolicy` inspects [`RetryContext`](../../../euhedral-net/src/client/retry.rs) (attempt count, `CallStage`, `RetryTrigger`, parsed `Retry-After` header, idempotency, remaining deadline) and returns `RetryDecision` (abort, retry after caller-chosen backoff duration, or rewrite request headers such as refreshed auth tokens). Non-replayable streaming request bodies automatically refuse retry attempts with `NetError::RetryNotReplayable`.

## Request Shapes and Response Consumption

`EuhedralHttpClient` supports callback-driven (`ClientResponseHandler`) and pull/demand-driven (`ClientResponseSource`, implementing `LatticeSource`) consumption:

| Method | Request Body | Response Delivery | Returned Handle |
|---|---|---|---|
| `unary(head, body, opts, handler)` | Complete `PieceChain` | `ClientResponseHandler` frames | `Result<CancelHandle, Refused<...>>` |
| `server_stream(head, body, opts, handler)` | Complete `PieceChain` | Incremental `on_head` -> `on_pieces` -> `on_complete` | `Result<CancelHandle, Refused<...>>` |
| `client_stream(head, opts, handler)` | Incremental via `ClientStreamHandle` | Single response via `ClientResponseHandler` | `Result<ClientStreamHandle, Refused<...>>` |
| `bidi_stream(head, opts, handler)` | Incremental via `ClientStreamHandle` | Incremental via `ClientResponseHandler` | `Result<ClientStreamHandle, Refused<...>>` |
| `server_stream_source(head, body, opts, handler)` | Complete `PieceChain` | Demand-driven [`ClientResponseSource`](../../../euhedral-net/src/client/mod.rs) (`LatticeSource`) whose pulled frames invoke `handler` | `Result<(CancelHandle, Arc<ClientResponseSource>), Refused<...>>` |
| `bidi_stream_source(head, opts)` | Incremental via `ClientStreamHandle` | Demand-driven `ClientResponseSource` yielding `ClientResponseFrame` events directly without a `handler` | `Result<(ClientStreamHandle, Arc<ClientResponseSource>), Refused<...>>` |

- **Outbound streaming and cancellation:** `ClientStreamHandle` exposes non-blocking `send_pieces`, `send_trailers`, `complete`, and `cancel` (returning caller inputs in `Err(Refused<T>)` when bounded `max_outbound_cmds` or `max_pending_send_bytes` limits are full). Calling `CancelHandle::cancel()` immediately aborts in-flight DNS queries, connect attempts, backoff timers, or HTTP/1.1/2/3 streams (`RST_STREAM` / `STOP_SENDING` / dirty socket close).
- **TLS truncation defense:** Read-to-close HTTP/1.1 responses over TLS require a cryptographic TLS `close_notify` alert before TCP EOF; bare TCP FINs fail with `NetError::TlsTruncated`.
- **Graceful stop:** `client.stop(stopped_frame)` refuses new calls, drains or cancels active calls, waits for all client `AsyncIo` operations to reap, and offers `stopped_frame` onto the lattice.

## Connection Pooling, Redirects, and Range Validation

- **Compile-time clean HTTP/1.1 pooling (`ConnectionPool` & `CleanH1Conn`):** [`ConnectionPool`](../../../euhedral-net/src/client/pool.rs) isolates origins strictly by [`PoolKey`](../../../euhedral-net/src/client/pool.rs) `(Scheme, lowercase host, effective port, TlsProfileId, AlpnPreference)`. Idle HTTP/1.1 connections accept **only** the move-only [`CleanH1Conn`](../../../euhedral-net/src/client/pool.rs) token produced by `H1ActiveConn::into_clean_idle` (requiring complete request transmission, complete response framing, keep-alive negotiation, and zero unread trailing bytes); any canceled, read-to-close, or tainted socket transitions to `DirtyH1Close` so poisoned sockets can never re-enter the pool. HTTP/2 and HTTP/3 connections multiplex streams onto the least-loaded healthy connection via an `IndexedHeap` and retire cleanly on `GOAWAY`.
- **Redirect sanitization (`RedirectSanitizer`):** [`RedirectSanitizer::next_request`](../../../euhedral-net/src/client/redirect.rs) enforces RFC 9110 method/body rewrites (`301`/`302`/`303`/`307`/`308`), blocks `https` -> `http` scheme downgrades by default, and strips `Authorization`, `Proxy-Authorization`, `Cookie`, `HeaderValue::is_sensitive()`, and caller-configured headers across origin boundaries (`CredentialStripRule`).
- **Byte-range integrity (`RangeFallbackPolicy`):** When `CallOptions` specifies a `ByteRange`, `validate_range_response` verifies `206 Partial Content` `Content-Range` bounds against the requested range, enforces exact body byte accounting (detecting truncated or overrun pooled responses), and applies caller-chosen `RangeFallbackPolicy` (`AcceptFullBody` or `AbortOnFullBody`) if an origin ignores `Range` and replies `200 OK`.

## Non-Blocking DNS (`AsyncDnsResolver`)

[`AsyncDnsResolver`](../../../euhedral-net/src/dns.rs) implements the pluggable [`DnsResolver`](../../../euhedral-net/src/dns.rs) trait over `AsyncIo` and `Completions` with zero helper threads:

- Sends RFC 1035 / RFC 6891 EDNS0 UDP queries (`A` and `AAAA`), validates `meta.peer` against the queried nameserver to reject off-path spoofing, defends name decompression with strictly monotonic pointer bounds, and falls back automatically to length-prefixed TCP when `TC=1` (truncated) arrives.
- Honors `/etc/hosts` and validated `DnsResolverConfig::static_hosts`, caches positive/negative responses within caller-configured min/max TTL bounds in a bounded LRU `Slab` + `ListHead`, avoids caching degraded single-family results when one family times out during dual-stack lookup, supports immediate `DnsCancelHandle::cancel()`, and reloads nameserver configs live via `reload_config`.
