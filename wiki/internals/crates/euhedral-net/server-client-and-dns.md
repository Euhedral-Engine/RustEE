# Server, Client & Async DNS

## `EuhedralHttpServer<H>` and Four-Phase `StopPolicy` (`src/server/`)

[`EuhedralHttpServer::serve`](../../../../euhedral-net/src/server/mod.rs) (`HttpServerConfig` / `ServerConfig` -> `HttpServerHandle` / `ServerHandle`) monomorphizes `H: HttpService`:

- **`ConnectionSharding`:** Defaults to `PerWorker`, pre-attaching one `ConnGroupSource<H>` per lattice worker at `serve()` startup (`Fixed(NonZeroUsize)` pre-attaches `N` shards; `PerConnection` attaches per accepted socket). Under `PerWorker` and `Fixed`, steady-state TCP `accept` hands sockets to pre-attached shards over lock-free inboxes with **zero** `add_upstream` (`LifecycleMutex`) calls.
- **Panic-contained `ErrorReplyFormatter` (`src/error.rs`):** Formats server-generated 4xx/5xx replies across HTTP/1.1, HTTP/2, and HTTP/3 inside `catch_unwind` (`#[cold] #[inline(never)]`). If the caller's formatter panics, returns a status outside `400..=599`, or emits forbidden framing/connection/pseudo headers or CR/LF bytes, the server falls back to a minimal status-only reply of `ctx.status`, increments `error_format_fallbacks`, suppresses body bytes while keeping `Content-Length` on `HEAD` requests, and forces `Connection: close` + bounded linger on HTTP/1.1 parse/timeout errors.
- **Idempotent 4-phase `StopPolicy` cascade:**
  1. **Stop intake:** Cancels listener `accept_with` `OpId` and closes listener fd on reap; QUIC endpoint refuses new `Incoming` handshakes; idle H1 sockets close (sending TLS `close_notify` where applicable).
  2. **Two-phase protocol drain & stream signal:** Marks active H1 responses `Connection: close`; sends initial max-ID `GOAWAY` (`0x7fff_ffff` + `PING` on H2; `max_permitted_bidi_stream_id` on H3) followed after `PING ACK` / `goaway_rtt_grace` by final accepted-boundary `GOAWAY` (rejecting higher streams with `REFUSED_STREAM` / `H3_REQUEST_REJECTED`); if `signal_active_streams` is true, sets `draining = true` and offers registered `on_drain` frames.
  3. **Bounded escalation (`drain_limit`):** Arms one `Completions` `TimerHandle` (canceled early if streams finish first); on expiry (or `stop_now`), sets `kill_switch = true`, fires `on_cancel`, sends `RST_STREAM(CANCEL)` / QUIC close / TCP close, and caps socket linger to `stop_linger_limit`.
  4. **Zero-pending completion barrier:** Offers the caller's `stopped: FrameBox` **only after** every server `AsyncIo` `OpId` has reaped, every shard/endpoint source has completed, every responder has settled, and all server references to `H`, `AsyncIo`, `Completions`, and `ControlPlaneLattice` have dropped.

---

## `EuhedralHttpClient<P>`, Typestate Pooling, Redirects & Retries (`src/client/`)

[`EuhedralHttpClient<P: RetryPolicy = NoRetryPolicy>`](../../../../euhedral-net/src/client/mod.rs) exposes `unary`, `client_stream`, `server_stream`, `bidi_stream`, `server_stream_source`, and `bidi_stream_source`, delivering response `Piece`s incrementally as they arrive without whole-body buffering.

### Origin-Isolated `ConnectionPool` and `CleanH1Conn` Typestate (`client/pool.rs`)

- **Strict origin key (`PoolKey`):** `(Scheme, Host, u16 port, TlsProfileId, AlpnPreference)` -- never coalescing distinct hostnames onto a shared H2/H3 TLS session. Enforces both per-origin (`max_connections_per_origin`, `max_idle_per_origin`) and global (`max_total_connections`, `max_total_idle`) caps.
- **Least-loaded H2/H3 multiplexing:** Orders active H2/H3 connections per origin in `IndexedHeap<u32>` by active stream count (`O(log K)` selection) and retires `GOAWAY` connections cleanly.
- **Compile-time H1 cleanliness (`CleanH1Conn` vs. `DirtyH1Close`):** `ConnectionPool::release_h1` accepts **only** the move-only `CleanH1Conn` token, constructible solely via `H1ActiveConn::into_clean_idle(self) -> Result<CleanH1Conn, DirtyH1Close>` when request body completed, response framing ended at exact byte `0` (`Content-Length` or `0\r\n\r\n`), `keep_alive` holds, and `ReadBuf` has **zero** trailing overrun bytes. Early drops, cancellations, short/long bodies, or read-to-close responses (which over TLS also require authenticated `close_notify` unless `allow_unauthenticated_eof` is set) consume `H1ActiveConn` without producing `CleanH1Conn`, making socket-tainting pool bugs a compile error. Stale idle sockets failing their idle watch `recv` reconnect transparently before committing bytes without burning a retry attempt.

### `RedirectSanitizer`, `RetryPolicy`, and `ByteRange` Validation

- **`RedirectSanitizer::next_request` (`client/redirect.rs`):** Sole constructor of redirected `RequestHead`s (`301, 302, 303, 307, 308`). Blocks `https -> http` downgrades unless `allow_https_to_http: true`; preserves `HEAD` on `303` while rewriting other `303` methods and `301`/`302` `POST`s to `GET` (stripping body and representation headers); replays retained `PieceChain` in `O(1)` on `307`/`308` (or fails non-replayable active `ClientStream`/`Bidi` calls with `RedirectRequiresReplay`); and dispatches `CredentialStripRule::{CrossOriginOrSchemeDowngrade, AlwaysStrip, SameHostPreservePortChange}` to strip `Authorization`, `Proxy-Authorization`, `Cookie`, `sensitive: true` fields, and `extra_sensitive_headers`.
- **Zero-policy `RetryPolicy` (`client/retry.rs`):** Supplies factual `RetryContext` (attempt, elapsed/remaining deadline, idempotency, `body_replayable`, `bytes_committed_to_wire`, parsed delta-seconds or IMF-fixdate `RetryAfter`, and `guaranteed_unprocessed` on DNS/connect/`REFUSED_STREAM`/H2 `>` or H3 `>=` `GOAWAY`). Structurally refuses `RetryDecision::Retry` if `!body_replayable` (`RetryNotReplayable`), fails immediately without arming a doomed timer if `delay >= remaining_deadline`, deduplicates replaced header names on `header_updates`, and drains unread H1 error bodies only up to `max_retry_drain_bytes` (`65,536` default).
- **Range validation (`client/range.rs`):** Validates `206 Partial Content` `Content-Range` bounds and `Content-Length == end - start + 1` match (`InvalidContentRange`), enforces `RangeFallbackPolicy::{AcceptFullBody, AbortOnFullBody}` on `200 OK`, and surfaces `416` `Unsatisfiable`.

---

## `AsyncDnsResolver` (`src/dns.rs`)

[`AsyncDnsResolver`](../../../../euhedral-net/src/dns.rs) resolves hostnames over `AsyncIo` UDP + TCP without helper threads:

1. **O(1) IP literals, static hosts & lock-free `reload_config`:** Parses IPv4/IPv6 literals synchronously; holds `/etc/hosts` (or Windows `drivers\etc\hosts`), validated `static_hosts`, and `DnsResolverConfig` in an `Arc<DnsConfigSnapshot>` swapped inside its `Station`'s `SourceCell` via `ControlInbox` (`reload_config`), paired with an LRU TTL-clamped `DnsCache` (dual-stack `A`/`AAAA` lookups never cache degraded partial-failure single-family answers as complete).
2. **Monotonic compression-pointer loop defense (`decode_name`):** Checking `ptr_offset < current_cursor` is **not** enough to stop cycles because reading a label advances the cursor forward (`19 -> 14 -> label(5) -> 19`). `decode_name` tracks `min_visited_offset` (initialized to the name's start offset) and enforces on every `0xC0` pointer jump: `12 <= ptr_offset < min_visited_offset` (updating `min_visited_offset = ptr_offset`, strictly decreasing toward byte `12`), `jumps <= 16`, label `<= 63` B, and expanded wire name `<= 255` B.
3. **Peer spoofing rejection, `TC=1` TCP fallback & instant cancel:** Ephemeral per-query UDP sockets (`edns_udp_payload_size = 1232` default) verify `meta.peer == expected_server_addr` (discarding off-path packets and re-arming `recv_udp_frame_with`), seamlessly fall back to 2-byte length-prefixed `AsyncIo` TCP on truncated (`TC == 1`) responses, and cancel active `OpId`s + `TimerHandle`s immediately on `DnsCancelHandle::cancel()`.
