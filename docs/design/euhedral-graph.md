# `euhedral-graph` Architecture

Date: 2026-12-05. Status: describes the crate as it is on main.

## Purpose and Scope

This document shows how `euhedral-graph` is put together: its components, what each one holds,
how frames move between them, and how they end. It describes the code as it is. It holds no
build steps.

Words used below:

- **Frame**: one unit of work that a lattice worker runs. It carries its own context.
- **Quantum**: one item the user starts on a stage graph. It passes through every stage once and
  is retired once.
- **Partition**: one share of a `WorkPool`'s work. A frame's routing hash picks it. Each partition
  is one MPSC queue and the one `WorkSource` that reads it.
- **Lane**: one numbered timeline of a `LanePool`. Work submitted to a lane runs in order. A lane
  is never a partition.
- **Marker**: a point on a lane's timeline, handed out when work is submitted. The lane reports
  the highest value it has completed.
- **Retirement**: a lane's signal that all the work submitted to it so far has ended.
- **Failure domain**: one shared flag that the user sets when a timeline is broken and will never
  answer.

## 1. The crate in pictures

Two paths share the crate, and each has its own picture below:

- **StageGraph on a WorkPool** (the main path). Every graph frame enters through the router,
  whoever sends it: `start`, a frame that carries on or waits, or a host thread that fires. The
  timeline's callback sends no frame.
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
  wp["WorkPool: router<br/>and frame pool<br/>(frames for reuse,<br/>the sources)"]
  ws0["WorkSource 0<br/>(MPSC queue,<br/>Deferred heaps:<br/>one per lane,<br/>one by deadline)"]
  wsn["WorkSources<br/>1 to N-1<br/>(the same each)"]
  subgraph core["euhedral-core"]
    lattice["ControlPlaneLattice"]
    workers["Workers"]
    exec["Frame execute"]
  end

  user -->|"start(quantum, edges, hash)"| sg
  sg -->|"admit(), take_frame(),<br/>offer_by_hash()"| gwp
  gwp -->|"offer_by_hash()"| wp
  wp -->|"offer()"| ws0
  wp -->|"offer()"| wsn
  ws0 -->|"LatticeSource:<br/>request() or pull()"| lattice
  wsn -->|"LatticeSource"| lattice
  lattice -->|"hands frames to"| workers
  workers -->|"run"| exec
  exec -->|"a frame that carries on:<br/>FrameSink offer(),<br/>a frame that waits: offer_by_hash()"| gwp
```

- The router holds no frames. It puts a frame on the queue its routing hash picks.
- A `WorkSource` owns everything that waits in its partition: the queue and the heaps. Only the
  worker inside the source touches them, so they are plain state.
- A frame that finishes its work and has nothing to do goes back to the frame pool.
- A frame that has more to do carries on in place: the same frame is reused as the next piece of
  work. It is still offered through the router, like every other frame.
- A graph made without a lattice has one partition. Its caller drives the source, which
  the `source` method of `StageGraph` returns.

### The waits

A frame that has to wait leaves its worker in one of two ways, and always comes back to a worker
through a `WorkSource`.

```mermaid
flowchart TB
  frame["A running frame<br/>(on a worker)"]
  host["Host work thread<br/>(holds a HostFire)"]
  tl["The timeline's<br/>callback thread"]
  hc["HostCell<br/>(the parked frame)"]
  held["A frame held<br/>in a heap"]
  rs["RetireSlot<br/>(one status word)"]
  gwp["GraphWorkPool"]
  wp["WorkPool router"]
  ws["WorkSource<br/>(MPSC queue,<br/>Deferred heaps)"]
  lp["LanePool<br/>(the lanes, their<br/>markers, the<br/>failure domain)"]
  lattice["euhedral-core<br/>lattice"]

  frame -->|"waits for host work:<br/>parks in the cell"| hc
  host -->|"HostFire fire():<br/>inline callback"| hc
  hc -->|"offer_by_hash()"| gwp
  frame -->|"waits for a marker,<br/>a retirement or a time:<br/>offer_by_hash()"| gwp
  tl -->|"callback:<br/>arrive(status)"| rs
  gwp -->|"offer_by_hash()"| wp
  wp -->|"offer()"| ws
  ws -.->|"each visit asks the<br/>heap top: is_ready()"| held
  held -.->|"marker reached?<br/>domain dead?"| lp
  held -.->|"slot arrived?"| rs
  ws -->|"ready or killed:<br/>LatticeSource"| lattice
```

- **Host work.** The frame is parked in a cell outside the pool. The thread that finishes the
  work sends it back through the router, and it leaves the source at its next visit.
- **A marker, a retirement or a deadline.** The frame goes through the router at once. The source
  pops it, sees it is not ready, and holds it in a heap: the lane's heap for a marker or a
  retirement, the deadline heap for a time (a retried stage). Each visit, the source releases
  the heap tops that are ready, and hands them to the worker that is visiting. A released frame
  does not pass the router a second time. Nothing wakes a source: the next visit finds it.
- **The retirement callback** only stores a status in the `RetireSlot`. It sends no frame; the
  waiting frame in the heap finds the slot filled.
- **The health check.** A graph may be given a check that each partition calls once per
  `request` (not per `pull`). It is where the user finds a broken timeline and calls
  `declare_dead` on the `LanePool`. That marks every failure domain of the pool: every wait on
  any lane of it (and of any other pool over the same domain) is then ready, and each quantum
  waiting ends `TimelineFailed`.

### How a timeline backend uses the graph

A backend is whatever owns the timelines. The graph does not know which one it is. It asks two
contracts of a lane and gives the backend three pieces.

- **The contracts.** `Timeline`: the lane's identity, the highest marker it has completed, the
  highest it has issued, and its failure domain. `LaneControl` (optional, reached through
  the `control` method of `Timeline`): the lane can order its work behind another lane's marker, arm a
  retirement and settle it. A lane without it is only queried.
- **`LanePool`.** The backend puts its lanes into a `LanePool` (1 to 64 lanes, built directly or
  with `LanePoolBuilder`) and gives it to the `StageGraph` in `GraphRuntime`. A stage reaches its
  lane through the pool and submits to it from the worker that runs it.
- **`RetireSlot`.** At the end of a quantum the graph asks the lane to arm a retirement into a
  slot. The backend calls `arrive(status)` on the slot from the timeline's callback thread.
- **`FailureDomain`.** One flag shared by every pool over the queues of one domain. Nothing
  detects a failure for the graph: the user calls `declare_dead`, and it cannot be undone.

```mermaid
flowchart TB
  backend["A timeline backend<br/>(owns the lanes)"]
  lp["LanePool<br/>(the lanes,<br/>failure domains)"]
  stage["A stage<br/>(running<br/>in a frame)"]
  sg["StageGraph"]
  lane["A lane of<br/>the backend"]
  cb["The timeline's<br/>callback thread"]
  rs["RetireSlot<br/>(one status word)"]
  src["A frame held in<br/>a WorkSource heap"]

  backend -->|"builds, from its lanes"| lp
  lp -->|"completed(): which<br/>markers are reached"| lane
  stage -->|"lane_handle(): submits<br/>work, gets a marker"| lane
  sg -->|"at a quantum's end:<br/>notify_retired(slot)"| lane
  lane -->|"arms"| cb
  cb -->|"arrive(status)"| rs
  src -->|"is_ready(): has the<br/>slot arrived?"| rs
```

A `RetireSlot` is not tied to a graph: it is one word that a callback fills once per arming, and
anyone may read it. Thread safe.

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
`HostCell` directly, for example). No module uses one above it. One exception: with the `testing`
feature on, `clock` reads the stepped clock of `testing`.

```mermaid
flowchart TB
  subgraph l4["Domain: knows graphs, stages and quanta"]
    sgm["stage_graph<br/>(StageGraph, Run,<br/>GraphFrame, Stage,<br/>gates, placement,<br/>external edges)"]
  end

  subgraph l3["Owners: hold the work"]
    gwpm["graph_work_pool<br/>(GraphWorkPool)"]
    wpm["work_pool/pool<br/>(WorkPool: router,<br/>frame pool)"]
    lpm["lanes<br/>(LanePool,<br/>LanePoolBuilder)"]
  end

  subgraph l2["Sources: plain logic the lattice visits"]
    wsm["work_pool/source,<br/>work_pool/waiting<br/>(WorkSource:<br/>MPSC queue,<br/>Deferred heaps)"]
  end

  subgraph l1["Pieces: plain and generic"]
    cells["retire_slot,<br/>host_completion<br/>(RetireSlot,<br/>HostCell)"]
    clockm["clock<br/>(Clock)"]
    vocab["lanes<br/>(LaneId, Marker,<br/>Timeline, LaneControl,<br/>FailureDomain)"]
    seqm["sequencer<br/>(Sequencer)"]
  end

  subgraph l0["Below the crate"]
    ds["euhedral-<br/>data-structures<br/>(MpscQueue,<br/>SharedPool,<br/>TakeAllStack, Owned)"]
    hw["euhedral-<br/>hardware-utils<br/>(ThreadUsage,<br/>affinity)"]
    corem["euhedral-core<br/>(ControlPlaneLattice,<br/>Workers,<br/>LatticeSource,<br/>FrameSink,<br/>StepFrame,<br/>FrameManager,<br/>DeadLetterHandle)"]
  end

  l4 -->|"uses"| l3
  l3 -->|"uses"| l2
  l2 -->|"uses"| l1
  l1 -->|"uses"| l0
```

- `lanes` is one module that sits in two layers: its ids and contracts are pieces, and its
  `LanePool` is an owner. `LanePool` knows lanes and markers only: which lane a stage uses is
  chosen in `stage_graph`.
- `work_pool` knows nothing of graphs or lanes: it waits on a numbered timeline and a marker
  value, or on a time.
- `sequencer` is used by nothing else in the crate. It is a piece offered to users.
- The crate root re-exports `ThreadUsage` (reads the calling thread's CPU time) from
  `euhedral-hardware-utils`, and, behind the `testing` feature, holds a fake timeline, a stepped
  clock and a harness that runs a stage's hooks without a graph.

## 3. One frame's life

### From `start` to the quantum's retirement

```mermaid
sequenceDiagram
  participant U as Caller
  participant G as StageGraph
  participant R as WorkPool<br/>(router, frame pool)
  participant S as WorkSource
  participant W as Lattice worker

  U->>G: start(quantum, edges, hash)
  G->>G: count the quantum,<br/>take a pooled Run, take<br/>one frame per first stage
  G->>R: offer_by_hash(frame)
  R->>S: the queue of the partition<br/>the routing hash picks
  W->>S: LatticeSource:<br/>request() or pull()
  S->>S: release ready heap tops,<br/>then pop the queue
  S-->>W: frame
  W->>W: execute: the stage<br/>runs and may submit<br/>work to its lane
  W->>R: the same frame carries on as the<br/>next stage: FrameSink offer()
  Note over R,W: the same round for every stage,<br/>with a wait in between where one is needed
  W->>G: last frame of the quantum: retired hooks,<br/>then the user's retire(quantum, outcome)
  G->>G: one live quantum less,<br/>Run back to its pool
  W->>R: frame back to the frame pool
```

- **The visit order** of a WorkSource is fixed: heap tops first, then the readiness check (on a
  `request` only), then the queue.
- **The hash given to `start`** picks the lane of the quantum's first stages (none given: one
  random hash for the whole quantum); later stages follow their predecessor's lane or the
  graph's placement.
- **Every `QuantumRef` must be dropped**, or its quantum never retires.
- **Quanta are not ordered against each other.** Stages of one quantum run in the order of its
  edges. A quantum that needs another is linked to it with an `ExternalEdge`, and a
  `QuantumRef` keeps the earlier quantum from retiring while a later one may still link to it.
  Where the user needs results in start order, a `Sequencer` restores it.
- **The end of a quantum.** When its last stage frame is done, the graph joins the other lanes
  the quantum used to one of them, arms one retirement there, and a frame waits for it. On lanes
  that cannot be controlled, a frame per lane waits for the lane's last marker instead. A
  quantum that used no lane retires without waiting: in its own last frame, or in one pooled
  frame when its last hold goes elsewhere (a dropped `QuantumRef`, say), so `retire` never runs
  inside the call that dropped it.
- **The normal end of a frame.** A frame with nothing left to do goes back to the frame pool
  and is reused for other work.

### The waits in between

```mermaid
sequenceDiagram
  participant R as WorkPool router
  participant S as WorkSource
  participant W as Lattice worker
  participant C as HostCell
  participant D as Host thread or<br/>timeline callback

  alt waits for a marker, a retirement or a deadline
    W->>R: offer_by_hash()
    R->>S: the queue
    S->>S: pop, not ready:<br/>into the lane's heap<br/>or the deadline heap
    Note over S: held until the marker is reached,<br/>the slot has arrived (the callback<br/>stores its status),<br/>or the time has come
    S-->>W: a later visit finds<br/>the heap top ready
  else waits for host work
    W->>C: frame parked<br/>in the HostCell
    D->>C: HostFire fire()
    C->>R: the resume closure:<br/>offer_by_hash()
    R->>S: the queue
    S-->>W: frame, at the next visit
  end
```

A frame waits for a **marker** when it follows a stage's timeline work, for a **retirement**
when a completion edge or the end of the quantum armed one (it waits in the lane's heap at the
stage's marker for a completion edge, or at the lane's last issued marker for the quantum's end,
and is ready once the callback has filled the slot), for a **deadline** when a stage asked to be
retried (it is also released when any lane makes progress), and for **host work** when a stage
returned a host completion. A host handle dropped without firing fails the quantum.

### How a graph ends

There are three calls. Each is thread safe and idempotent.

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
  W->>G: each quantum that had not failed or finished<br/>retires as Killed once its timeline<br/>and host work is over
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
| `kill_all_and_complete()` | refused | no further stage starts; each retires as `Killed` (one that had failed or finished keeps its outcome) after its timeline and host work is over; works after `complete_gracefully()` | accepted: a kill completes the pool gracefully |
| `complete()` | refused | stranded: they may never retire | refused: to the dead-letter queue if a handle is set and open, else let go |

- **The kill flag** is one flag for the whole graph, shared by all its quanta; the user cannot
  give a quantum its own (work that must be killed apart goes in its own graph). The frames that
  run a stage, arrive at a stage over a completion edge or wait for an edge from an earlier quantum
  carry it as their kill switch, and the lattice checks it before it runs a frame. A killed
  frame in a heap goes out when it reaches the top of its heap. The frames that hold a killed
  quantum open until its timeline or host work has ended carry no kill flag, on purpose, and
  neither do the frames of the quantum's boundary, retirement and final `retire`: they must
  keep waiting, so that nothing the quantum owns is freed under work that may still use it.
  A kill does not end a wait on a live timeline.
- **Forced complete drops, it does not run.** Frames the sources hold are dropped without
  running, and a quantum with timeline or host work not yet over keeps what it holds (the frame
  is let go, not freed) so nothing is freed under that work.
- **The dead-letter handle** is optional and set once with `set_dead_letters`. Its handler runs
  on a lattice worker. With no handle set, a refused frame is let go: it is stranded. A frame that is not alive is let go too. If the
  user closed the handle's queue before the work it covers had ended, the refused frame leaks.
  That is the user's own doing.
- **One rule after `complete()`.** Every frame the pool refuses follows it, whoever hands the
  frame over: a stage that hands its frame on, a frame the graph queues itself (in a `start`
  that raced the call, at a gate release, at the drop of a `QuantumRef`), late host work. The frame goes to the dead-letter queue, or it is let go. Nothing of it runs on
  the thread that handed it over, and no quantum retires there.

## 4. The components

"One worker at a time" means the lattice lets a single worker into the source, so its state is
plain and needs no lock.

### The main path

| Component | What it does | Who calls it | Thread safe | In Java terms |
|---|---|---|---|---|
| `StageGraph` | Runs each quantum through a fixed graph of stages and calls the user's `retire` once per quantum. Owns its `GraphWorkPool`. Made on a lattice with N partitions, or unattached with one partition whose source the caller drives. Sizes (reused runs and frames, queue chunk) and the health check are settings with documented defaults. | The user: `start`, `complete`, `complete_gracefully`, `kill_all_and_complete`, `set_dead_letters`. | Yes. | A small workflow engine: one request passes through a fixed graph of tasks. |
| `Stage` | The user's code for one stage: `run` computes or submits timeline work and says what to wait for. Optional hooks: `pass_gate`, `abandoned`, `retired`. | A worker, through a graph frame. | Must be: quanta run in parallel. | The task body. |
| `Run` | The state of one quantum: its stages' results, the lanes it used, its live count. Pooled. | Graph frames. | Yes. | A pooled per-request context object. |
| `GraphFrame` | The one frame type of a graph. It runs a stage, or waits for a stage's timeline or host work, an edge from another quantum, or the quantum's retirement, then carries on in place as the next piece of work (offered through the router), waits, or goes back to the pool. | The lattice. | One worker at a time. | A `Runnable` that carries its own context and is reused. |
| `ExternalEdge`, `QuantumRef` | Links a stage of a later quantum to a stage of an earlier one. The reference keeps the earlier quantum from retiring while a later one may link to it. | The user, at `start`. | Yes. | A dependency on another request's task. |
| `Gate` | A stage holds itself until something outside releases or fails the gate; the stage then runs once. | Any thread releases. | Yes. | A latch that releases a task. |
| `GraphWorkPool` | The graph's `WorkPool` plus what the graph needs around it: the count of live quanta, graceful and forced completion, and the one rule for a frame the completed pool refuses (dead-letter queue if a handle is set, else let go). Private to the crate. | `StageGraph`, the graph's frames, and the resume of a host fire. | Yes. | An executor's `shutdown()` and `shutdownNow()` state, with a `RejectedExecutionHandler`. |
| `WorkPool` | Builds the `WorkSource`s and one pool of reusable frames, and routes a frame to the source its routing hash picks. `complete()` refuses further offers, completes the sources and drops what they hold, plainly. Generic: it knows nothing of graphs. Can also hand out each partition's frames in offer order (the graph does not use this). | Any thread offers. | Yes. | N single-consumer inboxes, striped by hash. |
| `WorkSource` | One partition, attached to the lattice for the pool's life. It owns the partition's MPSC queue (both ends) and its `Deferred` as plain state. Each visit: release heap tops that are ready or killed, call the optional readiness check (on a `request`), then pop the queue (a frame that waits goes into a heap, any other goes out). | Lattice workers: `request`, `pull`. Any thread offers. | Yes: one worker at a time inside; offers from any thread. | A task supplier that pinned worker threads visit, with its own inbox. |
| `Deferred` | The frames that wait inside one `WorkSource`: one heap per lane ordered by marker, one heap ordered by deadline. | Only its `WorkSource`. | Plain state. | A `PriorityQueue` that only one thread touches. |
| `Deferrable`, `Wait` | What a frame answers so the pool can hold it: what it waits for (a marker on a numbered timeline, or an instant), and whether it is ready now. Also told when the pool lets it go unrun. | `WorkSource`. | Plain. | An interface the task implements, like `Delayed`. |
| `HostCompletion`, `HostFire` (and the private `HostCell`) | A wait for host work. The stage returns a `HostCompletion` and keeps the `HostFire`; firing it sends the parked frame back through the router. A `HostFire` dropped unfired fails the quantum. | A stage makes it; any thread fires it, once. | Yes. | `CompletableFuture.complete()` whose continuation resubmits the task. |
| `RetireSlot` | One status word a lane's retirement callback fills once per arming. It parks nothing. | The lane's callback stores; whoever waits reads. | Yes: the callback takes no lock and allocates nothing. | A one-shot `CompletionHandler`. |
| `LanePool`, `LanePoolBuilder` | The lanes of one process (1 to 64), which markers they have reached, whether they are idle, the failure domains, and `declare_dead`. Typed over the lane, so a stage reaches its lane through it. | `StageGraph`, the backend. | Yes. The builder is single-threaded; the pool it builds is immutable. | An array of single-thread executors. |
| `Timeline`, `LaneControl`, `Marker`, `QueueId` | What the crate asks of a lane: report completed and issued markers, name its failure domain; order work behind another lane's marker; arm and settle a retirement. Implemented by the backend. | `LanePool`, `StageGraph`. | The lane's own. | An interface the backend implements. |
| `FailureDomain` | One dead flag shared by every pool over the queues of one domain. The user declares it; nothing undoes it. | Any thread. | Yes. | A shared "broken" flag. |

### Standing apart

| Component | What it does | Who calls it | Thread safe | In Java terms |
|---|---|---|---|---|
| `Sequencer`, `Ticket`, `Slot`, `Progress` | Entries are offered in the order they must conclude and finish in any order. Whichever thread finds the head finished concludes the finished prefix, in offer order, through a callback. It is not a lattice source. | Any thread offers and drains. | Yes: one thread concludes at a time. | A completion service that hands results out in submission order. |
| `Clock` | Where the pool, the sources and the graph read the time. Opaque: made with `wall()`, or in tests with a stepped clock. Clones share the time. | `WorkSource`, `StageGraph`. | Yes. | `java.time.Clock`. |
| `ThreadUsage` | Reads the CPU time of the calling thread. Lives in `euhedral-hardware-utils`; the crate re-exports it. | Any thread, for itself. | Yes. | `ThreadMXBean.getCurrentThreadCpuTime()`. |

Used from `euhedral-data-structures` (not part of this crate): `TakeAllStack` (the parked frames
of a `HostCell`, and the stacks external edges wait on) and `Owned` (a cell with one owner at a
time, for the plain fields of a `Run`).
