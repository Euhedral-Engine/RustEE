# `euhedral-graph` Graph Lifecycle: How a Graph Ends

See the crate's [architecture](architecture.md) for the parts named here.

There are three calls. Each is thread safe and idempotent.

**`complete_gracefully()`**: no new quanta, and the ones already started finish.

```mermaid
sequenceDiagram
  participant U as Caller
  participant G as StageGraph and<br/>TrackedWorkPool
  participant S as WorkPool and<br/>WorkSources
  participant W as Lattice worker

  U->>G: complete_gracefully()
  G->>G: refuse new quanta:<br/>start() now answers Closed
  Note over G,W: quanta already started run on as usual
  W->>G: the last live quantum retires
  G->>S: complete():<br/>the sources complete
```

**`kill_all_and_complete()`**: no new quanta, and the ones already started are killed.

```mermaid
sequenceDiagram
  participant U as Caller
  participant G as StageGraph and<br/>TrackedWorkPool
  participant S as WorkPool and<br/>WorkSources
  participant W as Lattice worker

  U->>G: kill_all_and_complete()
  G->>G: set the kill flag,<br/>refuse new quanta
  S->>W: killed frames go out<br/>at the next visit,<br/>also from the heaps
  W->>W: the lattice skips<br/>execute and runs<br/>the cleanup only
  W->>G: each quantum that had not failed or finished<br/>retires as Killed once its timeline<br/>and host work is over
  G->>S: complete(), at the<br/>last retirement
```

**`complete()`**: the graph ends at once.

```mermaid
sequenceDiagram
  participant U as Caller
  participant G as StageGraph and<br/>TrackedWorkPool
  participant S as WorkPool and<br/>WorkSources
  participant DL as Dead-letter queue

  U->>G: complete()
  G->>S: complete(): the sources<br/>complete, every offer is<br/>refused from now on
  Note over S: frames held in the queues and heaps<br/>are dropped plainly, nothing runs,<br/>unless their quantum's timeline<br/>or host work is not over:<br/>those are let go, not freed
  Note over G: any frame handed<br/>to the pool from<br/>now on is refused
  alt a handle is set, the frame is alive, the queue is open
    G->>DL: try_send(frame): its handler runs on a worker
  else in every other case
    G->>G: the frame is let go,<br/>nothing runs<br/>on that thread
  end
```

| Call | New quanta | Quanta already started | Frames handed to the pool afterwards |
|---|---|---|---|
| none (normal run) | accepted | retire once each | accepted |
| `complete_gracefully()` | refused | run to retirement; the pool completes at the last one, at once if none is live | accepted |
| `kill_all_and_complete()` | refused | no further stage starts (including quanta started with `start_with_kill_switch`, without mutating their caller-owned switches); each retires as `Killed` (one that had failed or finished keeps its outcome) after its timeline and host work is over; works after `complete_gracefully()` | accepted: a kill completes the pool gracefully |
| `complete()` | refused | stranded: they may never retire | refused: to the dead-letter queue if a handle is set and open, else let go |

- **Kill switches.** The graph has one graph-wide kill flag set by `kill_all_and_complete()`, and
  `start_with_kill_switch()` attaches an optional caller-owned `Arc<AtomicBool>` to a single
  quantum so it can be canceled without affecting sibling quanta or closing the graph. The frames
  that run a stage, arrive at a stage over a completion edge, or wait for an edge from an earlier
  quantum carry the per-run switch when one was given (else the graph flag) as their kill switch,
  and the lattice checks it before running a frame. `kill_all_and_complete()` kills every quantum
  -- including those started with `start_with_kill_switch()`, without mutating their caller-owned
  switches. A killed frame in a heap goes out when it reaches the top of its heap. The frames that
  hold a killed quantum open until its timeline or host work has ended carry no kill switch, on
  purpose, and neither do the frames of the quantum's boundary, retirement, and final `retire`:
  they must keep waiting, so that nothing the quantum owns is freed under work that may still use
  it. A kill does not end a wait on a live timeline.
- **Forced complete drops, it does not run.** Frames the sources hold are dropped without
  running, and a quantum with timeline or host work not yet over keeps what it holds (the frame
  is let go, not freed) so nothing is freed under that work.
- **The dead-letter handle** is optional and set once with `set_dead_letters`. Its handler runs
  on a lattice worker. With no handle set, a refused frame is let go: it is stranded. A frame that is not alive is let go too. If the
  user closed the handle's queue before the work it covers had ended, the refused frame leaks.
- **One rule after `complete()`.** Every frame the pool refuses follows it, whoever hands the
  frame over: a stage that hands its frame on, a frame the graph queues itself (in a `start`
  that raced the call, at a gate release, at the drop of a `QuantumRef`), late host work. The frame goes to the dead-letter queue, or it is let go. Nothing of it runs on
  the thread that handed it over, and no quantum retires there.

