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
- **Partition**: one share of a `WorkPool`'s work. A frame's routing hash picks it. Each partition
  is one MPSC queue and the one `WorkSource` that reads it. It lives on the host side.
- **Lane**: one device stream. Work on a lane runs in order on the device. A lane is never a
  partition.
- **Marker**: a number a lane hands out after some submitted work. The lane later reports the
  highest number it has completed.
- **Retirement**: the device's signal that everything submitted to a lane so far is over.

## 1. The crate in pictures

Three paths share the crate, and each has its own picture below:

- **StageGraph on a WorkPool** (the main path). Every graph frame enters through the router,
  whoever sends it: `start`, a frame that moves on, a host thread, or the device's callback.
  Nothing is polled.
- **LaneSource** (the older path, slated to be replaced). One source per lane runs items in order
  and polls the lane for retirements.
- **Sequencer**. It concludes entries in the order they were offered. It does not plug into the
  lattice.

In every picture a box says what it holds, in parentheses, and an arrow says the call or the
mechanism.

### The main path

```mermaid
flowchart TB
  user["Graph user<br/>(any thread)"]
  sg["StageGraph<br/>(stages, one kill<br/>flag, pool of Runs)"]
  gwp["GraphWorkPool<br/>(live quanta count,<br/>refusing flag,<br/>optional handle<br/>for dead letters)"]
  wp["WorkPool: router<br/>and frame pool<br/>(MPSC producers,<br/>one per partition,<br/>frames for reuse)"]
  ws0["WorkSource 0<br/>(MPSC consumer,<br/>Deferred heaps:<br/>one per lane,<br/>one by deadline)"]
  wsn["WorkSources<br/>1 to N-1<br/>(the same each)"]
  subgraph core["euhedral-core"]
    lattice["ControlPlaneLattice"]
    workers["Workers"]
    exec["Frame::execute"]
  end

  user -->|"start(quantum, edges)"| sg
  sg -->|"admit(), take_frame(),<br/>FrameSink offer()"| gwp
  gwp -->|"offer_by_hash()"| wp
  wp -->|"MPSC"| ws0
  wp -->|"MPSC"| wsn
  ws0 -->|"LatticeSource:<br/>request() or pull()"| lattice
  wsn -->|"LatticeSource"| lattice
  lattice -->|"hands frames to"| workers
  workers -->|"run"| exec
  exec -->|"the next stage:<br/>FrameSink offer()"| gwp
```

- The router holds no frames. It puts a frame on the MPSC queue its routing hash picks.
- A `WorkSource` owns everything that waits in its partition: the consumer end of the queue and
  the heaps. Only the worker inside the source touches them, so they are plain state.
- A frame with nothing left to do goes back to the frame pool.

### The waits

A frame that has to wait leaves its worker in one of three ways, and always comes back to a
worker through a `WorkSource`.

```mermaid
flowchart TB
  frame["A running frame<br/>(on a worker)"]
  host["Host work thread<br/>(holds a HostFire)"]
  device["The device's<br/>callback thread"]
  hc["HostCell<br/>(one parked frame)"]
  rs["RetireSlot<br/>(one parked frame,<br/>one status)"]
  gwp["GraphWorkPool"]
  wp["WorkPool router<br/>(MPSC producers,<br/>one per partition)"]
  ws["WorkSource<br/>(MPSC consumer,<br/>Deferred heaps)"]
  lp["LanePool<br/>(the lanes and<br/>their markers)"]
  lattice["euhedral-core<br/>lattice"]

  frame -->|"waits for host work:<br/>parked"| hc
  frame -->|"waits for the retirement:<br/>parked"| rs
  frame -->|"waits for a marker<br/>or a deadline:<br/>FrameSink offer()"| gwp
  host -->|"HostFire fire():<br/>inline callback"| hc
  device -->|"device callback:<br/>arrive(status)"| rs
  hc -->|"FrameSink offer()"| gwp
  rs -->|"hand_back():<br/>FrameSink offer()"| gwp
  gwp -->|"offer_by_hash()"| wp
  wp -->|"MPSC"| ws
  ws -.->|"a held frame asks:<br/>is my marker reached"| lp
  ws -->|"ready or killed:<br/>LatticeSource"| lattice
```

- **Host work and the retirement.** The frame is parked in a cell outside the pool. The thread
  that finishes the work sends it back through the router, and it leaves the source at the next
  visit.
- **A marker or a deadline.** The frame goes through the router at once. The source pops it, sees
  it is not ready, and holds it in a heap: the lane's heap for a marker, the deadline heap for a
  time. When the heap top is ready, the source hands it to the worker that is visiting. It does
  not pass the router a second time.

### How a device backend uses the graph

A device backend is whatever owns the device streams. The graph does not know which one it is.
It asks two contracts of a lane and gives the backend two pieces.

- **The contracts.** `DeviceQueue`: the lane reports the highest marker it has completed.
  `LaneControl` (optional): the lane can order its work behind another lane's marker and arm a
  retirement.
- **`LanePool`.** The backend puts its lanes into a `LanePool` and gives it to the `StageGraph`. A
  stage reaches its lane through the pool and submits to it from the worker that runs it.
- **`RetireSlot`.** At the end of a quantum the graph parks a frame in a `RetireSlot` and asks the
  lane to arm a retirement into it. The backend calls `arrive(status)` on the slot from the
  device's callback thread, and the slot sends the frame back through the router.

```mermaid
flowchart TB
  backend["A device backend<br/>(owns the<br/>device streams)"]
  lp["LanePool<br/>(the lanes,<br/>placement)"]
  stage["A stage<br/>(running<br/>in a frame)"]
  sg["StageGraph"]
  lane["A lane of<br/>the backend<br/>(a device stream)"]
  cb["The device's<br/>callback thread"]
  rs["RetireSlot<br/>(the parked frame,<br/>one status)"]
  gwp["GraphWorkPool"]

  backend -->|"builds, from its lanes"| lp
  lp -->|"completed(): which<br/>markers are reached"| lane
  stage -->|"lane_handle(): submits<br/>work, gets a marker"| lane
  sg -->|"at a quantum's end:<br/>notify_retired(slot)"| lane
  lane -->|"arms"| cb
  cb -->|"device callback:<br/>arrive(status)"| rs
  rs -->|"hand_back():<br/>FrameSink offer()"| gwp
```

A `RetireSlot` also works without a graph: it hands the parked frame to whatever target its user
gives it.

### The older path: LaneIntakes and LaneSource

Slated to be replaced. A `LaneSource` is the one owner of a lane: it holds the submitter the
backend gives it and runs the items delivered to that lane in order. On this path nothing calls
the source back: it polls the lane for retirements.

```mermaid
flowchart TB
  user["LaneSource user<br/>(any thread)"]
  li["LaneIntakes<br/>(producer ends:<br/>an MPSC per lane,<br/>an MPMC per<br/>lane group)"]
  ls["LaneSource,<br/>one per lane<br/>(consumer ends,<br/>lane's submitter,<br/>waiting items,<br/>ready frames)"]
  lane["The lane<br/>(a device stream)"]
  lattice["euhedral-core<br/>lattice"]

  user -->|"deliver(item)"| li
  li -->|"MPSC, MPMC"| ls
  ls -->|"submits items in order,<br/>arm_retirement(),<br/>poll_retired()"| lane
  ls -->|"LatticeSource:<br/>request() or pull()"| lattice
```

### The Sequencer

It stands apart: nothing else in the crate uses it, and its callback runs on whichever thread
drains.

```mermaid
flowchart LR
  user["Sequencer user<br/>(any thread)"]
  seq["Sequencer<br/>(MPSC of entries,<br/>in offer order)"]
  cb["User's callback<br/>(on the thread<br/>that drains)"]

  user -->|"offer(entry),<br/>drain()"| seq
  seq -->|"inline callback,<br/>in offer order"| cb
```

## 2. The layers

An arrow means "uses". A layer also uses the layers further down (the domain parks frames in a
`RetireSlot` directly, for example). On the main path no module uses one above it. There are two
exceptions elsewhere: on the older path `LaneSource` uses the queue types of `LaneIntakes`, which
sits above it, and with the `testing` feature on, `clock` and `lane_source` use the stepped clock
of `testing`.

```mermaid
flowchart TB
  subgraph l4["Domain: knows graphs, stages and quanta"]
    sgm["stage_graph<br/>(StageGraph, Run,<br/>GraphFrame, Stage,<br/>gates,<br/>external edges)"]
  end

  subgraph l3["Owners: hold the work"]
    gwpm["graph_work_pool<br/>(GraphWorkPool)"]
    wpm["work_pool/pool<br/>(WorkPool: router,<br/>MPSC producers,<br/>frame pool)"]
    lpm["lanes<br/>(LanePool,<br/>Placement)"]
    lim["lane_source/intake<br/>(LaneIntakes)"]
  end

  subgraph l2["Sources: plain logic the lattice visits"]
    wsm["work_pool/source,<br/>work_pool/waiting<br/>(WorkSource:<br/>MPSC consumer,<br/>Deferred heaps)"]
    lsm["lane_source<br/>(LaneSource,<br/>slated to<br/>be replaced)"]
  end

  subgraph l1["Pieces: plain and generic"]
    cells["retire_slot,<br/>host_completion<br/>(RetireSlot,<br/>HostCell)"]
    small["take_all, sync,<br/>clock<br/>(TakeAllStack,<br/>Owned, Clock)"]
    vocab["lanes<br/>(LaneId, Marker,<br/>DeviceQueue,<br/>LaneControl)"]
    seqm["sequencer<br/>(Sequencer)"]
  end

  subgraph l0["Below the crate"]
    ds["euhedral-<br/>data-structures<br/>(MpscQueue,<br/>MpmcQueue,<br/>PointerSpscQueue,<br/>SharedPool, Slab)"]
    corem["euhedral-core<br/>(ControlPlaneLattice,<br/>Workers,<br/>LatticeSource,<br/>FrameSink,<br/>StepFrame,<br/>FrameManager,<br/>DeadLetterHandle)"]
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
  participant R as WorkPool<br/>(router, frame pool)
  participant S as WorkSource
  participant W as Lattice worker

  U->>G: start(quantum, edges)
  G->>G: count the quantum,<br/>take a pooled Run, take<br/>one frame per first stage
  G->>R: FrameSink offer(frame)
  R->>S: MPSC of the partition<br/>the routing hash picks
  W->>S: LatticeSource:<br/>request() or pull()
  S->>S: release ready heap tops,<br/>then pop the MPSC
  S-->>W: frame
  W->>W: execute: the stage<br/>runs and may submit<br/>work to its lane
  W->>R: the same frame becomes the next stage:<br/>FrameSink offer()
  Note over R,W: the same round for every stage,<br/>with a wait in between where one is needed
  W->>G: last frame of the quantum: retired hooks,<br/>then the user's retire(quantum, outcome)
  G->>G: one live quantum less,<br/>Run back to its pool
  W->>R: frame back to the frame pool
```

- **The visit order** of a WorkSource is fixed: heap tops first, then the MPSC queue.
- **The end of a quantum.** When its last stage frame is done, the graph joins the lanes the
  quantum used and arms one retirement. On lanes that cannot arm one, a frame per lane waits for
  the lane's last marker instead. A quantum that used no lane retires without waiting.
- **The normal end of a frame.** A frame with nothing left to do goes back to the frame pool and
  is reused for other work.

### The waits in between

```mermaid
sequenceDiagram
  participant R as WorkPool router
  participant S as WorkSource
  participant W as Lattice worker
  participant C as HostCell or<br/>RetireSlot
  participant D as Host thread or<br/>device callback

  alt waits for a marker or a deadline
    W->>R: FrameSink offer()
    R->>S: MPSC
    S->>S: pop, not ready:<br/>into the lane's heap<br/>or the deadline heap
    Note over S: held until the marker is reached<br/>or the time has come
    S-->>W: a later visit finds<br/>the heap top ready
  else waits for host work
    W->>C: frame parked<br/>in the HostCell
    D->>C: HostFire fire()
    C->>R: FrameSink offer()
    R->>S: MPSC
    S-->>W: frame, at the next visit
  else waits for the retirement
    W->>C: frame parked<br/>in the RetireSlot
    D->>C: device callback:<br/>arrive(status)
    C->>R: hand_back(): FrameSink offer()
    R->>S: MPSC
    S-->>W: frame, at the next visit
  end
```

A frame waits for a **marker** when it follows a stage's device work, for a **deadline** when a
stage asked to be retried (it is also released when any lane makes progress), for **host work**
when a stage returned a host completion, and for the **retirement** at the end of the quantum.

### How a graph ends

There are three calls. Each is thread safe.

**`complete_gracefully()`**: no new quanta, and the ones already started finish.

```mermaid
sequenceDiagram
  participant U as Caller
  participant G as StageGraph and<br/>GraphWorkPool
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
  participant G as StageGraph and<br/>GraphWorkPool
  participant S as WorkPool and<br/>WorkSources
  participant W as Lattice worker

  U->>G: kill_all_and_complete()
  G->>G: set the kill flag,<br/>refuse new quanta
  S->>W: killed frames go out<br/>at the next visit,<br/>also from the heaps
  W->>W: the lattice skips<br/>execute and runs<br/>the cleanup only
  W->>G: each quantum retires as Killed once<br/>its device and host work is over
  G->>S: complete(), at the<br/>last retirement
```

**`complete()`**: the graph ends at once.

```mermaid
sequenceDiagram
  participant U as Caller
  participant G as StageGraph and<br/>GraphWorkPool
  participant S as WorkPool and<br/>WorkSources
  participant DL as Dead-letter queue

  U->>G: complete()
  G->>S: complete(): the sources<br/>complete, every offer is<br/>refused from now on
  Note over S: frames in the queues<br/>and heaps stay until<br/>the graph is dropped
  Note over G: any frame handed<br/>to the pool from<br/>now on is refused
  alt a handle is set, the frame is alive, the queue is open
    G->>DL: try_send(frame): its handler runs on a worker
  else in every other case
    G->>G: the frame is stranded:<br/>let go, nothing runs<br/>on that thread
  end
```

| Call | New quanta | Quanta already started | Frames handed to the pool afterwards |
|---|---|---|---|
| none (normal run) | accepted | retire once each | accepted |
| `complete_gracefully()` | refused | run to retirement; the pool completes at the last one, at once if none is live | accepted |
| `kill_all_and_complete()` | refused | no further stage starts; each retires as `Killed` after its device and host work is over | accepted: the frames that wait for device or host work carry no kill switch |
| `complete()` | refused | stranded: they may never retire | refused: to the dead-letter queue if a handle is set, else stranded |

- **The kill flag** is one flag for the whole graph. The frames that run a stage or follow one
  carry it as their kill switch, and the lattice checks it before it runs a frame.
- **The dead-letter handle** is optional and set once with `set_dead_letters`.
- **One rule after `complete()`.** Every frame the pool refuses follows it, whoever hands the
  frame over: a stage that hands its frame on to the next stage, a frame the graph queues itself
  (in a `start` that raced the call, at a gate release, at the drop of a `QuantumRef`), late host
  work, a late retirement. The frame goes to the dead-letter queue, or it is stranded. Nothing of
  it runs on the thread that handed it over, and no quantum retires there.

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
| `GraphWorkPool` | The graph's `WorkPool` plus what the graph needs around it: the count of live quanta, graceful and forced completion, and the one rule for a frame the completed pool refuses (dead-letter queue if a handle is set, else stranded). Private to the crate. | `StageGraph`, `HostCell`, `RetireSlot`. | Yes. | An executor's `shutdown()` and `shutdownNow()` state, with a `RejectedExecutionHandler`. |
| `WorkPool` | Holds the producer end of each partition's MPSC queue, the `WorkSource`s, and one pool of reusable frames. Its router puts a frame on the queue its routing hash picks. `complete()` refuses further offers and completes the sources; it drains nothing. Generic: it knows nothing of graphs. | Any thread offers. | Yes. | The sending side of N single-consumer inboxes, striped by hash. |
| `WorkSource` | One partition, attached to the lattice for the pool's life. It owns the consumer end of the partition's MPSC queue and its `Deferred` as plain state. Each visit: release heap tops that are ready or killed, call the optional readiness callback, then pop the queue (a frame that waits goes into a heap, any other goes out). | Lattice workers: `request`, `pull`. | One worker at a time. | A task supplier that pinned worker threads visit, with its own inbox (a `ConcurrentLinkedQueue` with one consumer). |
| `Deferred` | The frames that wait inside one `WorkSource`: one heap per lane ordered by marker, one heap ordered by deadline. | Only its `WorkSource`. | Plain state. | A `PriorityQueue` that only one thread touches. |
| `Deferrable`, `Wait` | What a frame answers so the pool can hold it: what it waits for, and whether it is ready now. | `WorkSource`. | Plain. | An interface the task implements, like `Delayed`. |
| `HostCell`, `HostCompletion`, `HostFire` | A wait for host work. The stage returns a `HostCompletion` and keeps the `HostFire`; firing it sends the parked frame back through the router. A `HostFire` dropped unfired fails the quantum. | A stage makes it; any thread fires it, once. | Yes. | `CompletableFuture.complete()` whose continuation resubmits the task. |
| `RetireSlot`, `RetireTarget` | A wait for a retirement. Holds one parked frame and the status the device reports; `arrive(status)` hands the frame to its target. | A worker parks; the device's callback arrives. | Yes: one parker and one arrival per arming. | A one-shot `CompletionHandler`. |
| `LanePool` | The lanes of one device (up to 64), which markers they have reached, and the placement of stages on lanes. Typed over the lane, so a stage reaches its lane through it. | `StageGraph`, `LaneIntakes`, the device backend. | Yes. | An array of single-thread executors that live on the device. |
| `DeviceQueue`, `LaneControl`, `Marker` | What the crate asks of a lane: report completed markers; order work behind another lane's marker; arm and settle a retirement. | `LanePool`, `StageGraph`. Implemented by the device backend. | The lane's own. | An interface the backend implements. |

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
