# Concurrency and ownership

This page defines which single-writer domain owns mutable state, how `pull` and `request` interact on every source, how per-source `Clock` timers and two-phase connection detach work, and what lock and queue rules hold across `euhedral-net`. Arrows in the diagram show execution control and state handoff.

## Single-writer sources and `pull` vs. `request`

An owner in `euhedral-net` is a `SourceCell` domain entered by one key frame at a time, never a dedicated OS thread. Workers run frames across any CPU while single-writer state stays plain and lock-free.

```mermaid
flowchart TB
    subgraph External["Any thread or lattice worker"]
        Caller["Caller handle (Responder / StreamSender / Client / DnsResolver)"]
        IoDone["Unordered IoFrame / Post completion"]
    end

    subgraph Source["One LatticeSource (TcpConnSource / ClientConnSource / Station)"]
        OutQ["OutboundCmd (unbounded MpscQueue, bytes bounded by budget)"]
        CtrlQ["ControlInbox / Station MpscQueue (unbounded)"]
        KeySlot["KeySlot (at most 1 Key frame in flight)"]
        Cell["SourceCell (plain codec, TLS, Timeouts, BufferPool, FrameManager)"]
        Ready["ReadyQueue (PointerMpscQueue + peeked in SourceCell + ClosableCount)"]
    end

    subgraph Lattice["ControlPlaneLattice worker"]
        Pull["pull(consumer, stop, demand): synchronous fast path"]
        Req["request(demand): asynchronous drain + key push via fast_receiver()"]
    end

    Caller -->|"offer (byte budget refuses first)"| OutQ
    IoDone -->|"post event"| CtrlQ
    Req -->|"take Key if work or timer due"| KeySlot
    KeySlot -->|"Key::execute enters Cell"| Cell
    OutQ -->|"batch drain"| Cell
    CtrlQ -->|"drain QueuedBatch + due Timeouts"| Cell
    Cell -->|"emit ready HttpFrame / waiter"| Ready
    Ready -->|"unordered frames until stop(&frame)"| Pull
    Ready -->|"ordered + unordered frames"| Req
```

- **`pull(consumer, stop, demand)` (synchronous fast path):** Takes only frames already sitting in `ReadyQueue`. Stops before the first frame where `stop(&frame)` returns `true` and stores that frame in `peeked` for the next `pull` or `request`. Never pushes downstream, never banks demand, never takes `KeySlot`, and never runs protocol work.
- **`request(demand)` (asynchronous path):** Drains both ordered and unordered ready frames (starting with `peeked`) through `DownstreamSlot::fast_receiver()`. Only if remaining demand is positive, the source is not finishing, `KeySlot` is home, and either an inbox has work or a timeout is due does it push the single `Key` frame.
- **No direct downstream push from `Key::execute`:** Protocol and actor key frames only enqueue ready work into `ReadyQueue`. `pull` and `request` are the sole paths that hand frames to workers.

## Per-source `Clock`-driven `Timeouts`

Every source owns its own `Timeouts<E>` min-heap and reads time from its injected `euhedral_graph::clock::Clock` (`Clock::wall()` in production, `Clock::stepped(...)` in tests). `Station::arm` and per-connection timers require no separate timer thread and no external timer pool.

At the start of a visit, `Station::begin_visit` reads `clock.now()` and snapshots `QueuedBatch::of(&inbox.events)`. The visit runs events that were already queued before checking due timeouts, so an event posted before a deadline runs first and a continuous stream of posts cannot starve a due timeout. `Key::execute` checks `is_finishing()` before popping each event so entering graceful finish never pops and discards an unrun event.

## Two-phase connection detach and I/O reaping (`ES-6`)

Closing a connection never drops an in-flight `AsyncIo` operation or strands a concurrent dispatch:

1. **In-flight `AsyncIo` reaping:** Every server and client source cancels active `OpId`s on close and waits until every `IoFrame` completion returns before dropping sockets or completing its `LatticeSource`.
2. **Client two-phase detach handshake:** When a `ClientConnSource<P>` finishes all I/O and closes its socket, it stays live and posts `CoordEvent::TcpConnExited { conn_id }` to `ClientCoordinator<P>`. `ClientCoordinator<P>` removes `conn_id` from `live_tcp_conns` (and evicts any idle H1 entry from `ConnectionPool`) and replies with `ConnEvent::Finish`. Any call dispatched during that race bounces back to `ClientCoordinator<P>` without committing bytes. When `ConnEvent::Finish` executes, `ClientConnSource<P>` posts `CoordEvent::SourceFinishAck` and finishes its `ReadyQueue`, draining remaining frames before detaching.
3. **Server `StopBarrier` and `ClientStopSource`:** Both hold caller `stopped` frames until all child sources have reaped every `AsyncIo` op, drained all emitted frames, and completed, then emit the `stopped` frames through their own `ReadyQueue`.

## Ownership contracts

| Resource or state | Owner and concurrency rule |
|---|---|
| Protocol codecs, TLS driver, `BufferPool`, `FrameManager`, `Timeouts`, `H1Pipeline` | Plain state inside the owning source's `SourceCell`. Accessed only while that source's single `KeySlot` frame executes. |
| `ReadyQueue` (`peeked` + `Consumer`) | `SourceCell<ReadyFrames>` entered during `pull`, `request`, or `try_complete_if_drained`. Multi-producer `offer` uses `PointerMpscQueue` + `ClosableCount`. |
| `ConnectionPool`, DNS routing, retry/redirect state, `live_tcp_conns` | Plain state inside `ClientCoordinator<P>`'s `SourceCell`. |
| `OutboundCmd` queues | Unbounded `MpscQueue::with_pool`; bytes are bounded by the per-stream byte budget, which returns `Err(Refused)` with caller input untouched. |
| Per-stream application state (`StreamState`) | One `ClaimCell` in an `Arc` shared by the stream's frames and its table entry. Access is a non-waiting claim (`Busy` if held); the value is dropped when the last holder lets go after the stream is removed. |
| Connection readout (`ConnInfoCell`) | The connection's own turn reads the socket when asked and publishes plain atomics; handles only set a request flag, wake the source and load the atomics. A server connection has one cell for all its streams; a client call owns its cell and whichever connection runs the call fills it in, so a retried call keeps its readout. |
| `ControlInbox` / `Station` inbox | Unbounded `MpscQueue::with_pool` carrying only bounded-cardinality control, I/O completion, and credit events. |
| Waiter handles (`CancelHandle`, `DrainHandle`, `PeerEofHandle`, `StreamTxBudget`) | Atomic flags + inline `ClaimCell` slots + `WeakReadySink`. Zero `MpmcQueue` and zero `QueueIngestSink` anywhere in `euhedral-net/src/`. |
| Frame lifecycle (`execute`, `do_finally`, `recycle`) | Invoked only by `euhedral-core` workers. Non-core `Drop` paths drop frames plainly without running finalizers. |
| Locks | Zero locks on any request, stream, frame, or packet path. `ControlPlaneLattice::add_upstream` runs only on cold startup or connection attach. Enforced by `clippy.toml` and `lock_scanner`. |

## Implementation anchors

- [station](../../euhedral-net/src/station.rs): `ReadyQueue`, `WeakReadySink`, `Station<T>`, `Key<T>::execute`, and `Post<T>`.
- [timeouts](../../euhedral-net/src/timeouts.rs): `Timeouts<E>` and `Timer`.
- [frame](../../euhedral-net/src/frame.rs): `FrameNotifySlot`, `StreamTxBudget`, `StreamCredit`, and `StreamSourceHandle`.
- [server conn](../../euhedral-net/src/server/conn.rs) and [stop barrier](../../euhedral-net/src/server/barrier.rs): `TcpConnSource<H>` single-writer loop and `StopBarrier`.
- [client conn](../../euhedral-net/src/client/conn.rs) and [client coordinator](../../euhedral-net/src/client/coordinator.rs): two-phase `TcpConnExited` / `ConnEvent::Finish` / `SourceFinishAck` detach handshake and `ClientStopSource`.

This page omits public API defaults and protocol-specific wire validation rules. See [system architecture](01-system-architecture.md), [data model and frames](02-data-model-and-frames.md), and [protocols and TLS](05-protocols-and-tls.md).
