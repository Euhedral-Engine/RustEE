# Asynchronous I/O and HTTP Networking

[`euhedral-io`](../../../euhedral-io/src/lib.rs) (layer 4) and [`euhedral-net`](../../../euhedral-net/src/lib.rs) (layer 5) provide non-blocking storage, socket, TLS/kTLS, DNS, and HTTP/1.1-HTTP/3 transport directly on the lattice without helper threads or external async runtimes.

## Architectural Boundary

| Crate | Responsibility & Safety Boundary | Platform Support |
|---|---|---|
| [`euhedral-io`](../../../euhedral-io/src/lib.rs) | Encapsulates all OS `unsafe` calls (`io_uring`, Linux `epoll` positional fallback, Windows `IoRing` and IOCP, `sendmsg`/`recvmsg` ancillary buffers, and `SOL_TLS` kernel socket setup) behind [`AsyncIo`](../../../euhedral-io/src/lib.rs). | Linux, Android, Windows (`feature = "async-io"`, default). Empty on macOS. |
| [`euhedral-net`](../../../euhedral-net/src/lib.rs) | `#![forbid(unsafe_code)]` protocol and transport layer: zero-copy [`Piece`](../../../euhedral-net/src/piece.rs) / [`PieceChain`](../../../euhedral-net/src/piece.rs), sans-IO HTTP/1.1, HTTP/2 (HPACK), and HTTP/3 (QPACK over `quinn-proto`) wire engines, `rustls` TLS 1.2/1.3 + kTLS cutover, [`AsyncDnsResolver`](../../../euhedral-net/src/dns.rs), [`EuhedralHttpServer`](../../../euhedral-net/src/server/mod.rs), and [`EuhedralHttpClient`](../../../euhedral-net/src/client/mod.rs). | Sans-IO codecs (`--no-default-features`) build everywhere; runtime server, client, and async DNS build on Linux, Android, and Windows. |

Neither crate re-exports `euhedral-core`; import `Frame`, `FrameHeader`, and `ControlPlaneLattice` from `euhedral_core`.

## Guides

| Guide | Scope |
|---|---|
| [`async-io.md`](async-io.md) | `AsyncIo` submission and `Refused` contracts, `IoFrame` vs. `Continuation`, `IoMemory` safety rules, file/directory durability, TCP/UDP/GSO/GRO, Linux `SOL_TLS` (`KtlsSock`), cancellation, Windows handle lifecycle, and drop semantics. |
| [`http-server.md`](http-server.md) | `Piece` / `PieceChain`, `HttpService` routing (`RouteDecision`), the four `CommunicationMethod` streaming shapes, `ServerResponder` / `StreamCredit`, `ErrorReplyFormatter`, TLS/kTLS live reload, `StopPolicy` graceful drain, and standalone sans-IO codecs. |
| [`http-client-and-dns.md`](http-client-and-dns.md) | `EuhedralHttpClient<P>` explicit trust and retry contracts, streaming and `LatticeSource` call shapes, `ConnectionPool` (`CleanH1Conn`), `RedirectSanitizer`, `Range` validation, and `AsyncDnsResolver`. |
