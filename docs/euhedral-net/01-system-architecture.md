# System architecture

This page shows how `euhedral-net` sits in the workspace layer hierarchy and how its runtime sources attach to `ControlPlaneLattice` and `AsyncIo`. Arrows in the first diagram show allowed crate dependencies. Arrows in the second diagram show runtime control, I/O completion delivery, and frame flow.

## Crate layering

`tests/layering.rs` enforces a strict directed acyclic graph across workspace manifests. A crate depends only on crates in lower layers.

```mermaid
flowchart TB
    Net["Layer 7: euhedral-net (forbid unsafe_code)"] --> Io["Layer 6: euhedral-io (AsyncIo, VectoredBuf, UDP, kTLS)"]
    Net --> Graph["Layer 4: euhedral-graph (Clock, Sequencer)"]
    Net --> Core["Layer 3: euhedral-core (ControlPlaneLattice, Frame, LatticeSource)"]
    Io --> Mem["Layer 5: euhedral-memory (IoMemory)"]
    Io --> Graph
    Mem --> Graph
    Graph --> Core
    Core --> Hw["Layer 2: euhedral-hardware-utils"]
    Hw --> Ds["Layer 1: euhedral-data-structures"]
    Ds --> Hash["Layer 0: euhedral-hashing"]
```

`euhedral-net` keeps `#![forbid(unsafe_code)]`. All OS socket calls, vectored buffers, UDP offloads, and Linux `SOL_TLS` system calls stay in `euhedral-io`. Callers that hold `IoMemory` regions wrap them through `euhedral_io::OwnedSlice::from_io_memory` into `Piece::from_owned_memory` without unsafe code in `euhedral-net`.

All sans-IO protocol engines (`piece`, `message`, `parse`, `write`, `proto`, `dns` codec, and `client::{pool, range, redirect, retry}`) compile with `--no-default-features` on all targets. Runtime I/O modules compile on Linux, Android, and Windows.

## Runtime source topology

Every network actor in `euhedral-net` attaches directly to `ControlPlaneLattice` as a `LatticeSource`. Workers schedule connections directly through handle shuffling and per-handle acquisition.

```mermaid
flowchart TB
    Io["AsyncIo (unordered IoFrames)"] -->|"I/O completion frames"| Lattice["ControlPlaneLattice workers"]

    subgraph Server["HTTP server (server/)"]
        Listener["TcpListenerSource (Station)"] -->|"spawns and attaches"| SConn["TcpConnSource x N (1 per TCP conn)"]
        SQuic["QuicEndpointSource (1 per UDP socket)"]
        SStop["StopBarrier (ReadyQueue)"]
        SStream["StreamSourceHandle (opt-in stream)"]
    end

    subgraph Client["HTTP client (client/)"]
        Coord["ClientCoordinator (Station + ConnectionPool)"] -->|"spawns or leases"| CConn["ClientConnSource x M (1 per TCP conn)"]
        Coord -->|"leases"| CQuic["ClientQuicSource (per UDP family)"]
        CStop["ClientStopSource (cancel + stop queues)"]
        CResp["ClientResponseSource (StreamSourceHandle)"]
    end

    subgraph Dns["Async DNS (dns/)"]
        DnsActor["DnsActor (Station)"]
    end

    Coord -.->|"hostname lookup"| DnsActor
    Listener <-->|"pull / request"| Lattice
    SConn <-->|"pull / request"| Lattice
    SQuic <-->|"pull / request"| Lattice
    SStop <-->|"pull / request"| Lattice
    SConn -.->|"AttachSubgraph"| SStream
    SQuic -.->|"AttachSubgraph"| SStream
    SStream <-->|"pull / request"| Lattice

    Coord <-->|"pull / request"| Lattice
    CConn <-->|"pull / request"| Lattice
    CQuic <-->|"pull / request"| Lattice
    CStop <-->|"pull / request"| Lattice
    CConn -.->|"source delivery"| CResp
    CQuic -.->|"source delivery"| CResp
    CResp <-->|"pull / request"| Lattice
    DnsActor <-->|"pull / request"| Lattice
```

Solid double-headed arrows mark `LatticeSource::pull` and `LatticeSource::request` interaction with workers. Dashed arrows mark conditional paths (DNS lookup when no explicit address is supplied, opt-in server subgraph streams, and demand-driven client response sources).

`euhedral-net/src/` uses zero `QueueIngestSink` instances and zero `MpmcQueue` instances. Every source emits its own ready work frames, woken waiter frames, and shutdown waiter frames through its own `ReadyQueue`.

## Module boundaries

| Area | Modules | Responsibility |
|---|---|---|
| Core data and frames | `piece.rs`, `message.rs`, `frame.rs`, `error.rs` | Zero-copy pieces, headers, `HttpFrame`, responders, waiters, and refusal types. |
| Scheduling primitives | `station.rs`, `timeouts.rs` | Shared `ReadyQueue`, `WeakReadySink`, `Station<T>`, `Post<T>`, and per-source `Timeouts`. |
| Sans-IO codecs and TLS | `parse.rs`, `write.rs`, `proto/`, `tls.rs` | Pure HTTP/1.1, HTTP/2 + HPACK, HTTP/3 + QPACK, and TLS/kTLS state machines. |
| Server runtime | `server/{mod,listener,conn,h1,h2,tls_io,quic}.rs` | Listener, per-connection TCP sources, H1 pipelining, QUIC endpoint, and `StopBarrier`. |
| Client runtime | `client/{mod,pool,range,redirect,retry,delivery,tls_io,conn,h3,coordinator}.rs` | Coordinator, pool, per-connection TCP/QUIC sources, delivery adapters, and stop source. |
| DNS | `dns.rs`, `dns/async_resolver.rs` | RFC 1035/EDNS0 wire codec, cache, config snapshot, and `Station`-backed `AsyncDnsResolver`. |

## Implementation anchors

- [crate root](../../euhedral-net/src/lib.rs): public re-exports, `#![forbid(unsafe_code)]`, and README doctest harness.
- [station](../../euhedral-net/src/station.rs): `ReadyQueue`, `WeakReadySink`, `Station<T>`, `Drive`, and `Post<T>`.
- The [server root](../../euhedral-net/src/server/mod.rs) exposes startup and lifecycle controls. The [stop barrier](../../euhedral-net/src/server/barrier.rs) collects shutdown acknowledgments.
- [client coordinator](../../euhedral-net/src/client/coordinator.rs): `EuhedralHttpClient`, `ClientCoordinator`, and `ClientStopSource`.
- [async resolver](../../euhedral-net/src/dns/async_resolver.rs): `AsyncDnsResolver` and `DnsActor`.

This page omits internal frame layouts, server and client request sequences, protocol codec details, and single-writer concurrency contracts. See [data model and frames](02-data-model-and-frames.md), [server architecture](03-server-architecture.md), [client architecture](04-client-architecture.md), [protocols and TLS](05-protocols-and-tls.md), and [concurrency and ownership](06-concurrency-and-ownership.md).
