# Asynchronous I/O and HTTP Networking

[`euhedral-io`](../../../euhedral-io/src/lib.rs) (layer 4) and [`euhedral-net`](../../../euhedral-net/src/lib.rs) (layer 5) provide non-blocking storage, socket, TLS/kTLS, DNS and HTTP/1.1 to HTTP/3 on the lattice, with no helper threads or external async runtime.

## Architectural Boundary

| Crate | Responsibility | Platform Support |
|---|---|---|
| [`euhedral-io`](../../../euhedral-io/src/lib.rs) | Files, sockets, UDP and Linux kTLS behind [`AsyncIo`](../../../euhedral-io/src/lib.rs). | Linux, Android, Windows (`feature = "async-io"`, default). Empty on macOS. |
| [`euhedral-net`](../../../euhedral-net/src/lib.rs) | HTTP/1.1, HTTP/2 and HTTP/3 with `rustls` TLS 1.2/1.3 and kTLS: [`Piece`](../../../euhedral-net/src/piece.rs) / [`PieceChain`](../../../euhedral-net/src/piece.rs), [`AsyncDnsResolver`](../../../euhedral-net/src/dns.rs), [`EuhedralHttpServer`](../../../euhedral-net/src/server/mod.rs), and [`EuhedralHttpClient`](../../../euhedral-net/src/client/mod.rs). | Sans-IO codecs (`--no-default-features`) build everywhere; runtime server, client, and async DNS build on Linux, Android, and Windows. |

Neither crate re-exports `euhedral-core`; import `Frame`, `FrameHeader`, and `ControlPlaneLattice` from `euhedral_core`.

## Guides

| Guide | Scope |
|---|---|
| [`async-io.md`](async-io.md) | `AsyncIo` submission and `Refused`, `IoFrame` vs. `Continuation`, `IoMemory`, file and directory operations, sockets, UDP, kTLS (`KtlsSock`), cancellation, Windows handles and drop. |
| [`http-server.md`](http-server.md) | `Piece` / `PieceChain`, `HttpService` routing (`RouteDecision`), the four `CommunicationMethod` streaming shapes, `ServerResponder`, `ErrorReplyFormatter`, TLS reload, `StopPolicy` graceful drain, and the standalone codecs. |
| [`http-client-and-dns.md`](http-client-and-dns.md) | `EuhedralHttpClient<P>` explicit trust and retry, streaming and `LatticeSource` call shapes, `ConnectionPool`, `RedirectSanitizer`, `Range` validation, and `AsyncDnsResolver`. |
