# `euhedral-net` architecture

Start with the system architecture overview, then open the page for the subsystem you are changing. These pages describe the contracts, ownership domains, and frame flows of `euhedral-net` across HTTP/1.1, HTTP/2, HTTP/3, TLS, and non-blocking DNS.

| Order | Document | Main question |
|---|---|---|
| 1 | [System architecture](01-system-architecture.md) | How do crate layers, `AsyncIo`, `ControlPlaneLattice`, server sources, client sources, and DNS fit together? |
| 2 | [Data model and frames](02-data-model-and-frames.md) | How do zero-copy `PieceChain` payloads, `HttpFrame`, `ReadyQueue`, `Station`, and `ClaimCell` waiters carry data and signals? |
| 3 | [Server architecture](03-server-architecture.md) | How do `EuhedralHttpServer`, per-connection TCP sources, QUIC endpoints, HTTP/1.1 pipelining, and `StopBarrier` handle requests and shutdown? |
| 4 | [Client architecture](04-client-architecture.md) | How do `EuhedralHttpClient`, `ClientCoordinator`, `ConnectionPool`, per-connection sources, unified response delivery, and `AsyncDnsResolver` execute calls? |
| 5 | [Protocols and TLS](05-protocols-and-tls.md) | How do the sans-IO HTTP/1.1, HTTP/2, HTTP/3 codecs and the five-state TLS/kTLS driver process wire bytes? |
| 6 | [Concurrency and ownership](06-concurrency-and-ownership.md) | Which single-writer domain owns mutable state, how do `pull` and `request` interact, and when is I/O or teardown complete? |

Every page defines its own boundary and links to its implementation anchors in `euhedral-net/src/`. Mermaid source stays inline in Markdown so compatible viewers render each diagram directly.

For application usage and public configuration defaults, see [`euhedral-net/README.md`](../../euhedral-net/README.md).

## Maintaining the diagrams

Update the matching page in the same change whenever you modify module boundaries, source topology, request or response flow, protocol state transitions, or ownership rules.

Trace each changed arrow through its implementation anchor. State on every page whether arrows represent ownership, frame movement, control messages, or state transitions. Keep optional and conditional paths visibly labeled.

Do not add measured speeds, hardware figures, file line counts, or delivery schedules to these pages. Use the source code for exact numeric defaults and branch conditions.
