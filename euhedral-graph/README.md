# euhedral-graph

Dataflow on the RustEE lattice: in-order release, lanes, work pools and per-item stage graphs. Nothing in
it waits or owns a thread. It builds on `euhedral-core`, which it does
not re-export (import `Frame`, `LatticeSource` and the rest from there). Usage and contracts:
[`../wiki/using/dataflow/INDEX.md`](../wiki/using/dataflow/INDEX.md).

## Types

| Module | Types | Thread safe |
|---|---|---|
| [`sequencer`](src/sequencer.rs) | `Sequencer`, `Entry`, `Progress`, `Ticket`, `Slot`: run in any order, conclude in offer order | Yes: any thread offers or completes |
| [`work_pool`](src/work_pool/README.md) | `WorkPool`, `WorkPoolSpec`, `WorkSource`, `WorkSourceSpec`, `Deferred`, `Readiness`, `Deferrable`, `Wait`, `DEFAULT_CHUNK`: partitions of work for a lattice; standalone or pooled; optional dead-letter drain on close/drop | Yes for `WorkPool`/`WorkSource`; no for `Deferred` (single owner) |
| [`graph_work_pool`](src/graph_work_pool.rs) | `TrackedWorkPool`: `WorkPool` wrapper with live-unit tracking (`admit`, `admit_follow_up`, `retire`, `live`, `is_closing`, `pool`), graceful drain, and dead-letter stranding | Yes: any thread offers |
| [`host_completion`](src/host_completion.rs) | `HostCompletion` (`new`, `park`, `is_done`, `is_failed`), `HostFire`: one-shot completion handle for host work | Yes: fire or park from any thread |
| [`lanes`](src/lanes.rs) | `LanePool` (`contains_marker`, `reached`, `declare_dead`), `Marker`, `merge_marker`, `Timeline`, `FailureDomain` (`declare_dead`, `is_dead`): timelines that are queried, never waited on | Yes |
| [`retire_slot`](src/retire_slot.rs) | `RetireSlot` (`arrive`, `arrived`, `status`, `rearm`): one-shot retirement status slot | Yes |
| [`stage_graph`](src/stage_graph.rs) | `StageGraph` (`start`, `start_with_kill_switch`, `is_complete`), `Stage`, `StageGraphSpec`, `StageCx::new`, `Gate::from_target`, `GateRef::new`, `GateSource`, `GateTarget`, `DEFAULT_POOLED_RUNS`, `DEFAULT_POOLED_FRAMES`: a DAG of stages run once per quantum and custom runner extension points | Yes: start quanta from any thread |
| [`testing`](src/testing.rs) | `FakeTimeline`, `StepClock`, [`testing::stage::StageHarness`](src/testing/stage.rs) (feature `testing`) | As the types they fake |

## Lanes

A `Timeline` runs submissions in order; `completed()` is a non-blocking query. A `Marker` names a
value on a lane, and `LanePool::reached(marker)` says whether it was reached.

## Stage graphs

A `StageGraph<Q>` is a DAG of stages run once per quantum `Q`. Build one with `StageGraph::new(spec, stages, runtime,
lattice, partitions, retire)` (the runtime carries the `Clock` the graph reads), or `new_unattached` for a graph that the caller drives through `source()`. A
`StageGraphSpec` adds stages and edges (`StageGraphSpec::edge`; unknown ids are refused with an error):

- a submission edge: the successor may run once the predecessor submitted;
- a completion edge: it may run once the predecessor's work completed;
- an external edge (`ExternalEdge`): a stage of a new quantum depends on a stage of an earlier one.

`start(quantum, edges, hash)` runs a quantum: quanta started with one `hash` put their first stages on one lane, and `None` picks one random hash for the whole quantum, used for all of its first stages (not a new pick per stage). `start_with_kill_switch(quantum, edges, hash, kill_switch)` does the same with a caller-owned `Arc<AtomicBool>`: storing `true` cancels only that quantum (skipping further stages, finishing already-submitted work, running `Stage::abandoned`, and retiring `Killed`) without affecting sibling quanta or closing the graph. A stage's `run` submits or computes and returns a `Submitted`; it never
waits (host work returns a `HostCompletion` and fires its `HostFire` when done). A stage can take a routing policy (`StageGraphSpec::set_routing_policy`), hold
itself at a `Gate`, answer `StageError::Retry` to run again when a lane progressed, answer `StageError::Yield` to re-run on a fresh dispatch with zero wait, or answer `StageError::RetryAt(instant)` to re-run once the graph's clock reaches `instant`. A quantum retires through the
function given to `new` with a `QuantumOutcome` (`Completed`, `Failed`, `TimelineFailed` or `Killed`); `live()` counts the
quanta not retired. After `complete_gracefully()`, `start` and `start_with_kill_switch` return the quantum in a `StartError` with
`GraphError::Closed`, quanta already started run to their retirement, and the graph completes with the last one.
A quantum's own steps run in order. Quanta are not ordered against each other: restore an order with a `Sequencer`.
`complete()` ends the graph at once: `start` and `start_with_kill_switch` refuse, and a quantum still running may never retire.
`kill_all_and_complete()` kills every frame of every quantum (including quanta started with `start_with_kill_switch`, without mutating their caller-owned switches): no stage runs again, every quantum still running retires
`Killed`, `start` and `start_with_kill_switch` refuse, and the graph completes with the last retirement. All three are idempotent and thread safe.

If a timeline fails and never answers, a quantum waiting on it never retires. Give the graph a health check with
`StageGraphSpec::set_health_check`: a worker calls it with the partition index each time it asks the graph for work, so
keep it short and never block in it. When it finds the timeline failed, it calls `LanePool::declare_dead()` on the
graph's pool. Each quantum waiting for the timeline then ends `QuantumOutcome::TimelineFailed`, `live()` falls to zero, and
`complete_gracefully()` and `kill_all_and_complete()` finish. The declaration is permanent and thread safe. Quanta
started after it still start, and each one that waits for the timeline ends `TimelineFailed`. `complete()` does not end
these waits: a quantum waiting for the timeline may never retire. A kill alone does not end a wait on a live timeline: the
quantum keeps what the timeline may still use until the timeline answers.

`StageGraphSpec::set_readiness` attaches a partition-level `Readiness` callback (`(partition, limit, emit)`) called on
`request()` while remaining demand `limit > 0` (never on `pull()`) to emit ready `FrameBox` values directly; when both
`set_health_check` and `set_readiness` are set, the health check runs before the readiness callback. Both callbacks
must be `Send + Sync` and never block.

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
