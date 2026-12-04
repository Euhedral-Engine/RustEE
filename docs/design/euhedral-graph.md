# `euhedral-graph` Architecture

Date: 2026-12-04. Status: describes the crate as built.

## Purpose and Scope

This document shows how `euhedral-graph` is put together: its components, what each one holds,
how frames move between them, and how they end. It describes the code as it is. It holds no
build steps.

Words used below:

- **Frame**: one unit of work that a lattice worker runs. It carries its own context.
- **Quantum**: one item the user starts on a stage graph. It passes through every stage once and
  is retired once.
- **Partition**: one queue-and-heaps pair of a `WorkPool`. It lives on the host side.
- **Lane**: one device stream (for example one CUDA stream). Work on a lane runs in order on the
  device. A lane is never a partition.
- **Marker**: a number a lane hands out after some submitted work. The lane later reports the
  highest number it has completed.
- **Retirement**: the driver's signal that everything submitted to a lane so far is over.

## 1. The whole crate in one picture

Callers are at the top, `euhedral-core` is at the bottom. Each box says what it holds. Each arrow
says the call or the mechanism.

```mermaid
flowchart TB
  subgraph callers["Callers (any thread)"]
    user["Graph user"]
    host["Host work thread<br/>(holds a HostFire)"]
    driver["Device driver thread"]
    laneuser["LaneSource user"]
    sequser["Sequencer user"]
  end

  subgraph graphcrate["euhedral-graph"]
    sg["StageGraph<br/>(spec, stages, one kill flag, pool of Runs)"]
    gwp["GraphWorkPool<br/>(count of live quanta, refusing flag,<br/>optional dead-letter handle)"]
    subgraph wp["WorkPool (N partitions, one frame pool)"]
      router["router: offer_by_hash<br/>(holds nothing: the routing hash picks the partition)"]
      fpool["Frame pool<br/>(frames kept for reuse)"]
      subgraph part0["Partition 0"]
        q0["MPSC queue<br/>(frames just offered)"]
        d0["Deferred<br/>(one heap per lane, by marker;<br/>one heap by deadline)"]
      end
      partn["Partitions 1 to N-1<br/>(the same pair each)"]
    end
    ws0["WorkSource 0<br/>(plain logic; the one consumer of partition 0)"]
    wsn["WorkSources 1 to N-1"]
    hc["HostCell<br/>(one parked frame)"]
    rs["RetireSlot<br/>(one parked frame, one status)"]
    lp["LanePool<br/>(up to 64 lanes, placement)"]
    li["LaneIntakes<br/>(one MPSC per lane, one MPMC per lane group)"]
    ls["LaneSource, one per lane<br/>(waiting items, ready frames)<br/>slated to be replaced"]
    seq["Sequencer<br/>(MPSC of entries, in offer order)"]
  end

  subgraph gpu["euhedral-gpu"]
    shared["Shared lane<br/>(one device stream)"]
    owned["Owned stream<br/>(one device stream, MPSC of statuses)"]
  end

  subgraph core["euhedral-core"]
    lattice["ControlPlaneLattice"] --> workers["Workers"] --> exec["Frame::execute"]
    dlq["Dead-letter queue<br/>(its handler runs on a worker)"]
  end

  user -->|"start(quantum, edges)"| sg
  user -->|"complete(), complete_gracefully(),<br/>kill_all_and_complete(), set_dead_letters()"| sg
  sg -->|"admit(), retire(), take_frame(),<br/>FrameSink offer()"| gwp
  sg -->|"a stage, from its frame, submits device work:<br/>direct call"| shared
  gwp -->|"take_frame()"| fpool
  gwp -->|"FrameSink offer()"| router
  router -->|"MPSC"| q0
  router -->|"MPSC"| partn
  q0 -->|"a frame that waits: heap"| d0
  q0 -->|"a frame that is ready or killed"| ws0
  d0 -->|"heap top that is ready or killed"| ws0
  partn --> wsn
  ws0 -->|"LatticeSource request() or pull()"| lattice
  wsn -->|"LatticeSource"| lattice
  d0 -.->|"asks: is the marker reached"| lp
  lp -.->|"completed()"| shared

  exec -->|"next stage, or a wait for a marker<br/>or a deadline: FrameSink offer()"| gwp
  exec -->|"frame is done: back to the pool"| fpool
  exec -->|"waits for host work: parked"| hc
  exec -->|"waits for a retirement: parked"| rs
  host -->|"HostFire fire(): inline callback"| hc
  hc -->|"FrameSink offer()"| gwp
  driver -->|"driver callback: arrive(status)"| rs
  rs -->|"hand_back(): FrameSink offer()"| gwp
  gwp -->|"a refused frame: try_send()"| dlq

  laneuser -->|"deliver(item)"| li
  li -->|"MPSC, MPMC"| ls
  ls -->|"LatticeSource request() or pull()"| lattice
  ls -->|"submit, poll_retired()"| owned
  driver -->|"driver callback: status into MPSC"| owned

  sequser -->|"offer(entry), drain()"| seq
  seq -->|"inline callback, in offer order"| sequser
```

Three paths share the crate:

- **StageGraph on a WorkPool** (the main path). Every graph frame enters through the router,
  whoever sends it: `start`, a frame that moves on, a host thread, or the driver callback.
  Nothing is polled.
- **LaneSource** (the older path, slated to be replaced). One source per lane runs items in order
  and polls the lane for retirements.
- **Sequencer**. It concludes entries in the order they were offered. It does not plug into the
  lattice: its callback runs on whichever thread drains.

### Where `euhedral-gpu` hooks in

```mermaid
flowchart TB
  subgraph gpu["euhedral-gpu"]
    osl["open_shared_lanes()"]
    ols["open_lane_sources()"]
    ri["retire_into()"]
    lane["Shared lane<br/>(one device stream; any worker submits)"]
    stream["Owned stream<br/>(one device stream, one owner,<br/>MPSC of statuses)"]
    cb["Driver callback"]
  end

  subgraph graphcrate["euhedral-graph"]
    lp["LanePool"]
    sg["StageGraph"]
    stage["A stage, running in a frame"]
    rs["RetireSlot"]
    gwp["GraphWorkPool"]
    li["LaneIntakes"]
    ls["LaneSource"]
  end

  sink["Caller's sink<br/>(euhedral-core)"]

  osl -->|"builds a pool of shared lanes"| lp
  lp -->|"completed(): which markers are reached"| lane
  stage -->|"lane_handle(): submits work, gets a marker"| lane
  sg -->|"when a quantum is over: await_marker(),<br/>notify_retired(slot), later confirm_retired(status)"| lane
  lane -->|"arms"| cb
  cb -->|"driver callback: arrive(status)"| rs
  rs -->|"hand_back(): FrameSink offer()"| gwp

  ols -->|"builds"| li
  ols -->|"builds one per stream"| ls
  ls -->|"submit, await_marker(), poll_retired()"| stream
  stream -->|"arms"| cb
  cb -->|"driver callback: status into MPSC"| stream

  ri -->|"arms a retirement on an owned stream,<br/>parks a carrier frame"| rs
  rs -->|"hand_back(): offer()"| sink
```

1. **Shared lanes for a stage graph.** `open_shared_lanes` builds the `LanePool` a `StageGraph`
   is given. A stage submits to its lane directly from the worker that runs it. The graph reads
   markers through the pool, and at the end of a quantum it arms one retirement whose driver
   callback hands the waiting frame back to the graph's pool.
2. **Owned streams for LaneSource.** `open_lane_sources` builds a `LanePool`, the `LaneIntakes`
   and one `LaneSource` per stream. The source is the stream's one owner. The driver callback only
   queues a status; the source polls for it.
3. **`retire_into`.** For a caller that owns a stream and no graph: it parks a carrier frame in a
   `RetireSlot`, and the driver callback offers that frame to the caller's own sink.

## 2. The layers

An arrow means "uses". A layer also uses the layers further down (the domain parks frames in a
`RetireSlot` directly, for example). On the main path no module uses one above it. There are two
exceptions elsewhere: on the older path `LaneSource` uses the queue types of `LaneIntakes`, which
sits above it, and with the `testing` feature on, `clock` and `lane_source` use the stepped clock
of `testing`.

```mermaid
flowchart TB
  subgraph l4["Domain: knows graphs, stages and quanta"]
    sgm["stage_graph<br/>(StageGraph, Run, GraphFrame, Stage,<br/>gates, external edges)"]
  end

  subgraph l3["Owners: hold the work"]
    gwpm["graph_work_pool<br/>(GraphWorkPool)"]
    wpm["work_pool/pool<br/>(WorkPool: partitions,<br/>frame pool, router)"]
    lpm["lanes<br/>(LanePool, Placement)"]
    lim["lane_source/intake<br/>(LaneIntakes)"]
  end

  subgraph l2["Sources: plain logic the lattice visits"]
    wsm["work_pool/source, work_pool/waiting<br/>(WorkSource, Deferred, Deferrable, Wait)"]
    lsm["lane_source<br/>(LaneSource, slated to be replaced)"]
  end

  subgraph l1["Pieces: plain and generic"]
    cells["retire_slot, host_completion<br/>(RetireSlot, HostCell)"]
    small["take_all, sync, clock<br/>(TakeAllStack, Owned, Clock)"]
    vocab["lanes<br/>(LaneId, Marker,<br/>DeviceQueue, LaneControl)"]
    seqm["sequencer<br/>(Sequencer)"]
  end

  subgraph l0["Below the crate"]
    ds["euhedral-data-structures<br/>(MpscQueue, MpmcQueue,<br/>PointerSpscQueue, SharedPool, Slab)"]
    corem["euhedral-core<br/>(ControlPlaneLattice, Workers, LatticeSource,<br/>FrameSink, StepFrame, FrameManager, DeadLetterHandle)"]
  end

  l4 -->|"uses"| l3
  l3 -->|"uses"| l2
  l2 -->|"uses"| l1
  l1 -->|"uses"| l0
```

- `lanes` is one module that sits in two layers: its ids and lane contracts are pieces, and its
  `LanePool` is an owner.
- `sequencer` is used by nothing else in the crate. It is a piece offered to users.
- The crate root also holds `ThreadUsage` (reads the calling thread's CPU time) and, behind the
  `testing` feature, a fake device, a stepped clock and test stages.

## 3. One frame's life

### From `start` to the quantum's retirement

```mermaid
sequenceDiagram
  participant U as Caller
  participant G as StageGraph
  participant R as WorkPool (router, frame pool)
  participant P as Partition (MPSC and heaps)
  participant S as WorkSource
  participant W as Lattice worker
  participant C as HostCell or RetireSlot
  participant D as Host thread or driver

  U->>G: start(quantum, edges)
  G->>G: count the quantum, take a pooled Run, take one frame per first stage
  G->>R: FrameSink offer(frame)
  R->>P: MPSC of the partition the routing hash picks
  W->>S: LatticeSource request() or pull()
  S->>P: release ready heap tops, then pop the MPSC
  P-->>S: frame
  S-->>W: frame
  W->>W: execute: the stage runs and may submit device work to its lane

  alt nothing to wait for
    W->>R: the same frame becomes the next stage: FrameSink offer()
  else waits for a marker or a deadline
    W->>R: FrameSink offer()
    R->>P: MPSC
    S->>P: pop, not ready: into the lane's heap or the deadline heap
    Note over P: held until the marker is reached or the time has come
    S->>P: a later visit finds the heap top ready
    P-->>S: frame
    S-->>W: frame
  else waits for host work
    W->>C: frame parked in the HostCell
    D->>C: HostFire fire()
    C->>R: FrameSink offer()
  else waits for the retirement
    W->>C: frame parked in the RetireSlot
    D->>C: driver callback: arrive(status)
    C->>R: hand_back(): FrameSink offer()
  end

  W->>G: last frame of the quantum: retired hooks, then the user's retire(quantum, outcome)
  G->>G: one live quantum less, Run back to its pool
  W->>R: frame back to the frame pool
```

- **Who waits for what.** A frame waits for a **marker** when it follows a stage's device work,
  for a **deadline** when a stage asked to be retried (it is also released when any lane makes
  progress), for **host work** when a stage returned a host completion, and for the
  **retirement** at the end of the quantum.
- **The visit order** of a WorkSource is fixed: heap tops first, then the MPSC queue.
- **The end of a quantum.** When its last stage frame is done, the graph joins the lanes the
  quantum used and arms one retirement. On lanes that cannot arm one, a frame per lane waits for
  the lane's last marker instead. A quantum that used no lane retires without waiting.
- **The normal end of a frame.** A frame with nothing left to do goes back to the frame pool and
  is reused for other work.

### How a graph ends

```mermaid
sequenceDiagram
  participant U as Caller
  participant G as StageGraph
  participant GP as GraphWorkPool
  participant WP as WorkPool and WorkSources
  participant W as Lattice worker
  participant DL as Dead-letter queue

  Note over U,DL: complete_gracefully()
  U->>G: complete_gracefully()
  G->>GP: refuse new quanta: start() now answers Closed
  Note over GP,W: quanta already started run on as usual
  W->>GP: the last live quantum retires
  GP->>WP: complete(): the sources complete

  Note over U,DL: kill_all_and_complete()
  U->>G: kill_all_and_complete()
  G->>G: set the kill flag
  G->>GP: refuse new quanta, as above
  WP->>W: killed frames go out at the next visit, also from the heaps
  W->>W: the lattice skips execute and runs the cleanup only
  W->>GP: each quantum retires as Killed once its device and host work is over
  GP->>WP: complete(), at the last retirement

  Note over U,DL: complete()
  U->>G: complete()
  G->>WP: complete(): the sources complete and every offer is refused
  Note over WP: frames in the queues and heaps stay until the graph is dropped
  Note over GP: a frame that comes back late is refused (host work, retirement, marker wait)
  alt a dead-letter handle is set and the frame is alive
    GP->>DL: try_send(frame): its handler runs on a worker
  else no handle, a killed frame, or a closed dead-letter queue
    GP->>GP: the frame is let go: nothing runs on that thread
  end
```

| Call | New quanta | Quanta already started | Frames that come back late |
|---|---|---|---|
| none (normal run) | accepted | retire once each | accepted |
| `complete_gracefully()` | refused | run to retirement; the pool completes at the last one, at once if none is live | accepted |
| `kill_all_and_complete()` | refused | no further stage starts; each retires as `Killed` after its device and host work is over | accepted: the frames that wait for device or host work carry no kill switch |
| `complete()` | refused | stranded: they may never retire | refused: to the dead-letter handle if one is set, else let go |

- **The kill flag** is one flag for the whole graph. The frames that run a stage or follow one
  carry it as their kill switch, and the lattice checks it before it runs a frame.
- **The dead-letter handle** is optional and set once with `set_dead_letters`.
- **One more case after `complete()`.** A frame the graph itself makes at that point (the next
  stage of a frame that was running, or the first frames of a `start` that raced the call) is not
  stranded. It is dropped, its quantum fails, and the quantum may retire on that thread.

## 4. The components

"One worker at a time" means the lattice lets a single worker into the source, so its state is
plain and needs no lock.

### The main path

| Component | What it does | Who calls it | Thread safe | In Java terms |
|---|---|---|---|---|
| `StageGraph` | Runs each quantum through a fixed graph of stages and calls the user's `retire` once per quantum. Owns its `GraphWorkPool`. Made on a lattice with N partitions, or unattached with one partition whose source the caller places. | The user: `start`, `complete`, `complete_gracefully`, `kill_all_and_complete`, `set_dead_letters`. | Yes. | A small workflow engine: one request passes through a fixed graph of tasks. |
| `Stage` | The user's code for one stage: `run` computes or submits device work and says what to wait for. | A worker, through a graph frame. | Must be: quanta run in parallel. | The task body. |
| `Run` | The state of one quantum: its stages' results, the lanes it used, its live count. Pooled. | Graph frames. | Yes. | A pooled per-request context object. |
| `GraphFrame` | The one frame type of a graph. It runs a stage, or waits for a stage's device or host work, an edge from another quantum, or the quantum's retirement, then becomes the next piece of work or goes back to the pool. | The lattice. | One worker at a time. | A `Runnable` that carries its own context and is reused. |
| `GraphWorkPool` | The graph's `WorkPool` plus what the graph needs around it: the count of live quanta, graceful and forced completion, and the rule for a refused frame (dead-letter handle or let go). Private to the crate. | `StageGraph`, `HostCell`, `RetireSlot`. | Yes. | An executor's `shutdown()` and `shutdownNow()` state, with a `RejectedExecutionHandler`. |
| `WorkPool` | Holds the work: N partitions and one pool of reusable frames. Its router puts a frame on the partition its routing hash picks. `complete()` refuses further offers and completes the sources; it drains nothing. Generic: it knows nothing of graphs. | Any thread offers. | Yes. | N single-consumer inboxes, striped by hash. |
| Partition | One MPSC queue of frames just offered, and one `Deferred`. | Filled by the router, emptied by its `WorkSource`. | Queue: many producers, one consumer. | A `ConcurrentLinkedQueue` with one consumer. |
| `Deferred` | Frames that wait: one heap per lane ordered by marker, one heap ordered by deadline. | Only its `WorkSource`. | Plain state. | A `PriorityQueue` that only one thread touches. |
| `WorkSource` | The plain logic of one partition, attached to the lattice for the pool's life. Each visit: release heap tops that are ready or killed, call the optional readiness callback, then pop the queue (a frame that waits goes into a heap, any other goes out). | Lattice workers: `request`, `pull`. | One worker at a time. | A task supplier that pinned worker threads visit. |
| `Deferrable`, `Wait` | What a frame answers so the pool can hold it: what it waits for, and whether it is ready now. | `WorkSource`. | Plain. | An interface the task implements, like `Delayed`. |
| `HostCell`, `HostCompletion`, `HostFire` | A wait for host work. The stage returns a `HostCompletion` and keeps the `HostFire`; firing it sends the parked frame back through the router. A `HostFire` dropped unfired fails the quantum. | A stage makes it; any thread fires it, once. | Yes. | `CompletableFuture.complete()` whose continuation resubmits the task. |
| `RetireSlot`, `RetireTarget` | A wait for a retirement. Holds one parked frame and the status the driver reports; `arrive(status)` hands the frame to its target. | A worker parks; the driver callback arrives. | Yes: one parker and one arrival per arming. | A one-shot `CompletionHandler`. |
| `LanePool` | The lanes of one device (up to 64), which markers they have reached, and the placement of stages on lanes. Typed over the lane, so a stage reaches its lane through it. | `StageGraph`, `LaneIntakes`, the device crate. | Yes. | An array of single-thread executors that live on the device. |
| `DeviceQueue`, `LaneControl`, `Marker` | What the crate asks of a lane: report completed markers; order work behind another lane's marker; arm and settle a retirement. | `LanePool`, `StageGraph`. Implemented by the device crate. | The lane's own. | An interface the driver module implements. |

### The older path, slated to be replaced

| Component | What it does | Who calls it | Thread safe | In Java terms |
|---|---|---|---|---|
| `LaneIntakes`, `LaneInputs` | Delivery into the lanes: one queue per lane, one shared queue per lane group. | Any thread delivers. | Yes. | One inbox per executor plus a shared inbox per group. |
| `LaneSource` | One lane as a source: it owns the lane's submitter, runs the items delivered to it in order, holds items that wait for a marker or a time, and polls the lane for retirements. | Lattice workers. | One worker at a time. | A single-thread executor that owns one device queue. |
| `LaneSubmit`, `LaneState`, `LaneWork`, `LaneCx`, `Outcome`, `LaneMetrics` | The contracts of that path: the submitter, the lane's state, one item of work, what an item can reach, what it answers, and the lane's timings. | `LaneSource`. | Plain: one owner. | The interfaces of that executor. |

### Standing apart

| Component | What it does | Who calls it | Thread safe | In Java terms |
|---|---|---|---|---|
| `Sequencer`, `Ticket`, `Slot`, `Progress` | Entries are offered in the order they must conclude and finish in any order. Whichever thread finds the head finished concludes the finished prefix, in offer order, through a callback. It is not a lattice source. | Any thread offers and drains. | Yes: one thread concludes at a time. | A completion service that hands results out in submission order. |
| `Clock` | Where the pool and the sources read the time; a stepped clock replaces it in tests. | `WorkSource`, `LaneSource`, `StageGraph`. | Yes. | `java.time.Clock`. |
| `TakeAllStack` | A stack many threads push to and one call empties. Private to the crate. | `RetireSlot`, `HostCell`, `Run`. | Yes. | A Treiber stack emptied with `getAndSet(null)`. |
| `Owned` | A cell with one owner at a time. Private to the crate. | `RetireSlot`, `Run`. | By its one-owner rule. | A field guarded by ownership, not by a lock. |
| `ThreadUsage` | Reads the CPU time of the calling thread. | Any thread, for itself. | Yes. | `ThreadMXBean.getCurrentThreadCpuTime()`. |
