# `euhedral-io` (Layer 6)

[`euhedral-io`](../../../../euhedral-io/src/lib.rs) sits at Layer 6 alongside `euhedral-gpu`, building on `euhedral-core`, `euhedral-data-structures`, `euhedral-graph`, `euhedral-memory`, and `bytes`, plus `libc` and `io-uring` (`=0.7.15`) on Linux/Android or `windows-sys` on Windows (feature `async-io`, on by default; empty on macOS where no backend exists yet). It owns **all** OS file, directory, socket, vectored I/O, UDP offload, and Linux `SOL_TLS` kernel-TLS `unsafe` code so higher layers can remain `#![forbid(unsafe_code)]`.

All three platform backends (`UringTransport`, `EpollTransport`, and `WinTransport`) share one three-layer architecture:
1. **Transport seam ([`src/transport.rs`](../../../../euhedral-io/src/transport.rs)):** Thin OS/kernel primitive submission, completion polling, `IoTimeline`, `CancelTable`/`CancelBinder`, and `StepResultCell`.
2. **Portable stage engine ([`src/stages.rs`](../../../../euhedral-io/src/stages.rs)):** Zero-`unsafe` `IoStageEngine<T: Transport>` built on `euhedral-graph`'s `StageGraph` and `WorkSource::readiness`, handling one-hop direct completions, `Busy`/`PendingJoin` promotion, multi-piece transfers, `rename_durable`, `create_dir_all`, `list`, blocking-fs worker steps, host-side `DeadlineTimer` watchers, and graceful vs. immediate shutdown.
3. **Public front ([`src/lib.rs`](../../../../euhedral-io/src/lib.rs)):** `AsyncIo` (`attached`, `unattached`, `source`, `complete_gracefully`, `complete`), `AsyncIoOptions`, `Refused`, `IoFrame`, `VectoredBuf`, UDP offloads, Linux kTLS, and `IoMemory` re-export.

## Sub-pages

| Page | Coverage |
|---|---|
| [Portable Front, Stage Engine & Protocol Offloads](front-and-contracts.md) | Three-layer `AsyncIo` + `IoStageEngine<T>` + `StageGraph` / `WorkSource::readiness` lifecycle, direct one-hop vs. staged promotion, Windows OS thread-pool `HostCompletion`/`HostFire` delivery, `Refused` intact-recovery, `IoMemory`, zero-alloc `IoFrame`, `VectoredBuf`, UDP offloads, Linux `SOL_TLS` `KtlsSock`, and `OpId` deadlines/cancellation. |
| [Platform Transports (`uring`, `positional`, `win`)](platform-engines.md) | Linux `UringTransport` (`ClaimCell` SQ + CQ cancel reserve + generation-tagged `OpSlab`), Linux `EpollTransport` (thin `epoll` readiness + worker-executed filesystem steps), and Windows `WinTransport` (`SourceCell<Poller>`, `IoRing` `broken` state, IOCP, never-freed `Rec` slab, `HostFire` thread pool, and cross-platform `SimSys`). |
