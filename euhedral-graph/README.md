# euhedral-graph

Dataflow on the RustEE lattice: in-order release, device lanes, work pools and per-item stage graphs. Nothing in
it waits or owns a thread. It builds on `euhedral-core`, which it does
not re-export (import `Frame`, `LatticeSource` and the rest from there). Usage and contracts:
[`../wiki/using/dataflow/INDEX.md`](../wiki/using/dataflow/INDEX.md). Asynchronous I/O is in
[`euhedral-io`](../euhedral-io/README.md).

## Types

| Module | Types | Thread safe |
|---|---|---|
| [`sequencer`](src/sequencer.rs) | `Sequencer`, `Entry`, `Progress`, `Ticket`, `Slot`: run in any order, conclude in offer order | Yes: any thread offers or completes |
| [`work_pool`](src/work_pool/README.md) | `WorkPool`, `WorkPoolSpec`, `WorkSource`, `Deferrable`, `Wait`: partitions of work for a lattice; a frame that waits is held until it is ready; optionally ordered per partition | Yes: any thread offers |
| [`lanes`](src/lanes.rs) | `LanePool`, `Marker`, `DeviceQueue`, `FailureDomain` (a failure domain's one dead flag): device timelines that are queried, never waited on | Yes |
| [`lane_source`](src/lane_source/mod.rs) | `LaneSource` and its intakes: one source per device lane | Intakes accept from any thread |
| [`stage_graph`](src/stage_graph.rs) | `StageGraph`, `Stage`, `StageGraphSpec`: a DAG of stages run once per quantum | Yes: start quanta from any thread |
| [`testing`](src/testing.rs) | `FakeDevice`, `FakeLanes`, `StageHarness` (feature `testing`) | As the types they fake |

## Device lanes

A `DeviceQueue` is a device timeline that runs submissions in order; `completed()` is a non-blocking query. A `Marker` names a
value on a lane, and `LanePool::reached(marker)` says whether it was reached. A `LaneSource` runs the work delivered to one
lane (`LaneIntakes::deliver`) and passes on the frames the work made.

## Stage graphs

A `StageGraph<Q>` is a DAG of stages run once per quantum `Q`. Build one with `StageGraph::new(spec, stages, runtime,
lattice, partitions, retire)` (the runtime carries the `Clock` the graph reads), or `new_unattached` for a graph that the caller drives through `source()`. A
`StageGraphSpec` adds stages and edges (`StageGraphSpec::edge`; unknown ids are refused with an error):

- a submission edge: the successor may run once the predecessor submitted;
- a completion edge: it may run once the predecessor's work completed;
- an external edge (`ExternalEdge`): a stage of a new quantum depends on a stage of an earlier one.

`start(quantum, edges, hash)` runs a quantum: quanta started with one `hash` put their first stages on one stream, and `None` picks one random hash for the whole quantum, used for all of its first stages (not a new pick per stage). A stage's `run` submits or computes and returns a `Submitted`; it never
waits (host work returns a `HostCompletion` and fires its `HostFire` when done). A stage can take a routing policy (`StageGraphSpec::set_routing_policy`), hold
itself at a `Gate`, or answer `StageError::Retry` to run again when a lane progressed. A quantum retires through the
function given to `new` with a `QuantumOutcome` (`Completed`, `Failed`, `DeviceFailed` or `Killed`); `live()` counts the
quanta not retired. After `complete_gracefully()`, `start` returns the quantum in a `StartError` with
`GraphError::Closed`, quanta already started run to their retirement, and the graph completes with the last one.
A quantum's own steps run in order. Quanta are not ordered against each other: restore an order with a `Sequencer`.
`complete()` ends the graph at once: `start` refuses, and a quantum still running may never retire.
`kill_all_and_complete()` kills every frame of every quantum: no stage runs again, every quantum still running retires
`Killed`, `start` refuses, and the graph completes with the last retirement. All three are idempotent and thread safe.

If the device fails and never answers, a quantum waiting for it never retires. Give the graph a health check with
`StageGraphSpec::set_health_check`: a worker calls it with the partition index each time it asks the graph for work, so
keep it short and never block in it. When it finds the device failed, it calls `LanePool::declare_dead()` on the
graph's pool. Each quantum waiting for the device then ends `QuantumOutcome::DeviceFailed`, `live()` falls to zero, and
`complete_gracefully()` and `kill_all_and_complete()` finish. The declaration is permanent and thread safe. Quanta
started after it still start, and each one that waits for the device ends `DeviceFailed`. `complete()` does not end
these waits: a quantum waiting for the device may never retire. A kill alone does not end a wait on a live device: the
quantum keeps what the device may still use until the device answers.

## Work pool

A `WorkPool` is where work waits for the lattice, in N partitions. Any thread offers a frame; it runs on a worker once it is ready. See [`src/work_pool/README.md`](src/work_pool/README.md).

## Sequencer

A `Sequencer<E: Entry>` concludes entries in the order they were offered, whatever order they finish in. `offer(entry)`
appends from any thread and is never refused. The thread that finishes an entry calls `drain()`, which concludes the ready prefix through the function given to `Sequencer::new`. That function must not wait. For callers without an
entry type, `Sequencer::ordered(emit)` hands out `Slot`s with `register()`: complete one with a value or drop it to
abandon it.

Fan-in needs no type of its own: branches share a `pending` count, each ends with `fetch_sub(1, AcqRel)`, and the branch
that reads 1 runs the next step.

## Build and test

```sh
mise exec -- cargo test -p euhedral-graph
```

`tests/credit_graph.rs` uses the CPUs in `EUHEDRAL_TEST_CPUS` (default `0,1,2,3`); it checks nothing when the process may not run on all of them, and needs Linux.
