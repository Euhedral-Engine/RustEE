# `euhedral-io` (Layer 6)

[`euhedral-io`](../../../../euhedral-io/src/lib.rs) sits at Layer 6 alongside `euhedral-gpu`, building on `euhedral-core`, `euhedral-data-structures`, `euhedral-graph`, `euhedral-memory`, and `bytes`, plus `libc` and `io-uring` (`=0.7.15`) on Linux/Android or `windows-sys` on Windows (feature `async-io`, on by default; empty on macOS where no engine exists yet). It owns **all** OS file, directory, socket, vectored I/O, UDP offload, and Linux `SOL_TLS` kernel-TLS `unsafe` code so higher-layer crates such as `euhedral-net` remain `#![forbid(unsafe_code)]`.

## Sub-pages

| Page | Coverage |
|---|---|
| [Portable Front, Memory & Protocol Offloads](front-and-contracts.md) | `AsyncIo` reap key-frame vs. demand hand-out architecture, `Refused` intact-recovery, `IoMemory` safety & broken-ring leak contract, monomorphized zero-alloc `IoFrame` delivery, piece sizing, `VectoredBuf` & `AsTxSock`, UDP `PKTINFO`/ECN/GSO/GRO, Linux `SOL_TLS` `KtlsSock`, and `OpId` deadlines/cancellation. |
| [Platform Engines (`uring`, `positional`, `win`)](platform-engines.md) | Linux `io_uring` (`ClaimCell` SQ + `Backlog` + CQ cancel reserve + generation-tagged `OpSlab`), Linux `positional` (`epoll` + budgeted fallback state machines), and Windows (`IoRing` + IOCP + never-freed `Rec` `OVERLAPPED` slab + OS thread pool + cross-platform `SimSys`). |
