# Streaming HTTP Client and Async DNS (`euhedral-net`)

[`EuhedralHttpClient<P>`](../../../euhedral-net/src/client/mod.rs) and [`AsyncDnsResolver`](../../../euhedral-net/src/dns.rs) run HTTP/1.1, HTTP/2 and HTTP/3 client requests on the lattice. Both are safe to use from any thread.

## Explicit Trust and Retry Contracts

Unlike general-purpose HTTP clients, `EuhedralHttpClient` sets no security or retry policy for you:

- **Explicit TLS trust (`ClientTrust`):** `TlsClientConfig` trusts no CA certificates by default. Supply root trust anchors or a certificate verifier in [`TlsClientOptions`](../../../euhedral-net/src/tls.rs), and give each TLS configuration its own `TlsProfileId`.
- **Caller-owned `RetryPolicy`:** `EuhedralHttpClient::start` defaults to [`NoRetryPolicy`](../../../euhedral-net/src/client/retry.rs) (no retries). Set one with `ClientConfig::with_retry_policy(policy)`. A `P: RetryPolicy` reads the [`RetryContext`](../../../euhedral-net/src/client/retry.rs) and returns a `RetryDecision`: abort, retry after a backoff you choose, or retry with rewritten headers. A request body that cannot be replayed is never retried (`NetError::RetryNotReplayable`).

## Request Shapes and Response Consumption

`EuhedralHttpClient` supports callback-driven (`ClientResponseHandler`) and pull/demand-driven (`ClientResponseSource`, implementing `LatticeSource`) consumption:

| Method | Request Body | Response Delivery | Returned Handle |
|---|---|---|---|
| `unary(head, body, opts, handler)` | Complete `PieceChain` | `ClientResponseHandler` frames | `Result<CancelHandle, Refused<...>>` |
| `server_stream(head, body, opts, handler)` | Complete `PieceChain` | Incremental `on_head` -> `on_pieces` -> `on_complete` | `Result<CancelHandle, Refused<...>>` |
| `client_stream(head, opts, handler)` | Incremental via `ClientStreamHandle` | Single response via `ClientResponseHandler` | `Result<ClientStreamHandle, Refused<...>>` |
| `bidi_stream(head, opts, handler)` | Incremental via `ClientStreamHandle` | Incremental via `ClientResponseHandler` | `Result<ClientStreamHandle, Refused<...>>` |
| `server_stream_source(head, body, opts, handler)` | Complete `PieceChain` | [`ClientResponseSource`](../../../euhedral-net/src/client/mod.rs) (`LatticeSource`) whose frames invoke `handler` | `Result<(CancelHandle, Arc<ClientResponseSource>), Refused<...>>` |
| `bidi_stream_source(head, opts)` | Incremental via `ClientStreamHandle` | `ClientResponseSource` yielding `ClientResponseFrame` events, no `handler` | `Result<(ClientStreamHandle, Arc<ClientResponseSource>), Refused<...>>` |

- **Per-stream state and connection info:** `bidi_stream_source_with_state` puts a `StreamState` on a stream; `ClientResponseFrame::with_state` reaches it from each response frame, and it is dropped once after the call. `ClientStreamHandle::conn_info()` reads the connection's round-trip times, unsent bytes and unacknowledged-plus-unsent bytes once a connection has taken the call (a retried call reads the connection it runs on now; a call that can only run on HTTP/3 has none).
- **Outbound streaming and cancellation:** `ClientStreamHandle` has non-blocking `send_pieces`, `send_trailers`, `complete` and `cancel`. When the `max_pending_send_bytes` budget is full, they return your input in `Err(Refused<T>)`. `CancelHandle::cancel()` aborts the call wherever it is (DNS, connect, backoff or an open stream).
- **TLS truncation:** A read-to-close HTTP/1.1 response over TLS must end with `close_notify`; a bare TCP close fails with `NetError::TlsTruncated`.
- **Graceful stop:** `client.stop(stopped_frame)` refuses new calls, drains or cancels active calls, and offers `stopped_frame` when the client is idle.

## Connection Pooling, Redirects, and Range Validation

- **Connection pool:** [`ConnectionPool`](../../../euhedral-net/src/client/pool.rs) keeps origins apart by [`PoolKey`](../../../euhedral-net/src/client/pool.rs) (scheme, host, port, `TlsProfileId`, `AlpnPreference`). An HTTP/1.1 connection is reused only after a complete request and response with keep-alive; a canceled, read-to-close or unclean connection is closed. HTTP/2 and HTTP/3 share one connection across streams.
- **Redirects (`RedirectSanitizer`):** [`RedirectSanitizer::next_request`](../../../euhedral-net/src/client/redirect.rs) applies the RFC 9110 method and body rules for `301`, `302`, `303`, `307` and `308`, blocks `https` -> `http` downgrades by default, and strips `Authorization`, `Proxy-Authorization`, `Cookie`, sensitive headers and your own headers (`CredentialStripRule`) when the origin changes.
- **Byte ranges (`RangeFallbackPolicy`):** For a `ByteRange` in `CallOptions`, `validate_range_response` checks the `206` `Content-Range` against the request and detects truncated or overlong bodies. If the origin ignores `Range` and replies `200 OK`, your `RangeFallbackPolicy` (`AcceptFullBody` or `AbortOnFullBody`) decides.

## Non-Blocking DNS (`AsyncDnsResolver`)

[`AsyncDnsResolver`](../../../euhedral-net/src/dns.rs) implements the [`DnsResolver`](../../../euhedral-net/src/dns.rs) trait over `AsyncIo`, with timeouts read from a `Clock`:

- It sends `A` and `AAAA` queries over UDP, rejects answers from the wrong peer, and retries over TCP when a reply is truncated.
- It honors `/etc/hosts` and `DnsResolverConfig::static_hosts`, caches positive and negative answers within your min and max TTL, supports `DnsCancelHandle::cancel()`, and reloads nameserver configuration with `reload_config`.
