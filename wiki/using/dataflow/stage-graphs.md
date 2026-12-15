# Per-Quantum Stage Graphs (`StageGraph`)

A quantum is one input's single trip through a stage graph: `StageGraph::start` begins it and `QuantumOutcome` reports how it ended. It is not a scheduler time slice.

[`StageGraph<Q, L>`](../../../euhedral-graph/src/stage_graph.rs) runs a static DAG of [`Stage<Q, L>`](../../../euhedral-graph/src/stage_graph.rs) nodes once per **quantum** `Q`. It takes no per-stage lock.

## Defining a Graph (`StageGraphSpec`)

Construct a [`StageGraphSpec<Q, L>`](../../../euhedral-graph/src/stage_graph.rs), add stages with `StageSpec`, connect edges, build with [`GraphRuntime<L>`](../../../euhedral-graph/src/stage_graph.rs) (the sink, `LanePool<L>` and `retry_backstop`), and supply a terminal `retire: Fn(Q, QuantumOutcome)` callback.

### Edges, Lane Placement, and Stage Routing

| Feature | API | Contract |
|---|---|---|
| **Submission edge** | `EdgeKind::Submission` | The successor starts as soon as the predecessor submits. Cross-lane order is kept on the timeline via `cx.waits()`. |
| **Completion edge** | `EdgeKind::Completion` | The successor waits until the predecessor's timeline work retires and any returned host completion completes. |
| **External edge** | [`ExternalEdge`](../../../euhedral-graph/src/stage_graph.rs) at `start(...)` | Makes a stage of the new quantum depend on a stage of an earlier quantum held by a [`QuantumRef`](../../../euhedral-graph/src/stage_graph.rs). Accepts any `IntoIterator<Item = ExternalEdge>`. |
| **Order** | (none) | A quantum's own steps run in order. Quanta are not ordered against each other, whatever their routing hash: restore an order with a [`Sequencer`](sequencing.md). |
| **Locality policy** | `StageGraphSpec::set_routing_policy` | Sets `SocketLocal` or `CacheLocal` on stages so dependent stages stay on one core or socket. |
| **Lane selection** | `StageGraphSpec::set_placement`, [`Placement`](../../../euhedral-graph/src/stage_graph.rs) | Chooses the lane of a stage that continues no lane: `Placement::Random` (the default) or `Placement::Fixed(f)`. A root stage uses the lane the `hash` given to `start` picks among the lanes that are not reserved. Any other stage continues its predecessor's lane. `StageGraphSpec::set_reserved_lanes` keeps dedicated lanes out of the choice. |

Unknown `StageId` values passed to `edge`, `validate`, or `start` return a typed `GraphError` or `StartError` rather than panicking.

## Stage Lifecycle Hooks and Non-Blocking Waits

Inside `Stage::run(&self, quantum: &Q, cx: &StageCx<'_, L>) -> Result<Submitted, StageError>`, compute on the host or submit to `cx.lane_handle()` (after `cx.waits`) and return `Submitted` with the resulting `Marker` (and an optional `HostCompletion`: make it with `HostCompletion::new()`, which also gives the `HostFire` to move into the host work and call `fire()` on from any thread when it is done; a `HostFire` dropped unfired fails the quantum). Never block inside `run`.

| Scenario | Mechanism | Semantics |
|---|---|---|
| **Pre-start host gate** | `Stage::pass_gate` + `GateRef::hold()` | Called when a stage's incoming edges arrive. Returning `false` after taking the `Gate` holds the stage until `gate.release()` (from any thread). |
| **Mid-run host gate** | `cx.hold()` + `Err(StageError::Held)` | For state that is not ready yet. Releasing the `Gate` re-runs the stage once. `gate.fail(...)`, or dropping an unreleased `Gate`, fails the quantum. |
| **Transient saturation** | `Err(StageError::Retry)` | Runs the stage again when a lane advances, or after `GraphRuntime::retry_backstop` (`DEFAULT_RETRY_BACKSTOP = 20 ms`; set it longer than your longest single kernel pass). Enqueue no timeline work before returning `Retry`. |
| **Skipped stage cleanup** | `Stage::abandoned(quantum, home: Option<&L>)` | Runs once for every stage that never submitted, after all incoming `ExternalEdge`s have arrived and all started work has finished. A stage that names a lane and whose `abandoned_may_enqueue()` is `true` (the default) gets `Some(home)`; a host-only stage always gets `None`. |
| **Post-timeline release** | `Stage::retired(quantum, committed: bool)` | Runs once per stage after the quantum's timeline work settles, before `retire(quantum, outcome)`. Release host buffers the timeline read here (`committed` is `true` iff the whole quantum succeeded and this stage submitted). |

## Quantum Pinning, Cancellation, and Retirement

1. **Drop `QuantumRef` promptly.** `StageGraph::start` returns a [`QuantumRef`](../../../euhedral-graph/src/stage_graph.rs) that keeps the quantum open so later quanta can attach `ExternalEdge`s. Drop it as soon as no later quantum needs it, including on cancellation, or the quantum never retires.
2. **Cancellation.** `start_with_kill_switch(quantum, edges, hash, kill_switch)` attaches a caller-owned `Arc<AtomicBool>` to a single quantum: storing `true` cancels only that quantum without affecting sibling quanta or closing the graph. `kill_all_and_complete()` cancels every running quantum (including those started with `start_with_kill_switch`, without mutating their caller-owned switches) and closes the graph. In both cases, unrun stages are skipped, submitted timeline and host work finishes first, unsubmitted stages run `Stage::abandoned`, and the quantum retires with `QuantumOutcome::Killed`.
3. **Retirement.** `retire(quantum, outcome)` runs once, after every `Stage::retired` hook. A timeline fault yields `QuantumOutcome::TimelineFailed`. A timeline that fails without answering ends no wait by itself: see "Timeline failure" below. `retire` never runs inside the `Drop` of a `QuantumRef`.
4. **Ending a graph.** After `complete_gracefully()`, `start` and `start_with_kill_switch` return the quantum untouched with `GraphError::Closed` and the quanta already started run to their retirement. `complete()` ends the graph at once: `start` and `start_with_kill_switch` refuse with `GraphError::Closed`, frames still queued are dropped without running, which frees the graph (the graph stays held while any timeline work of a quantum is not reached), and a quantum still running may never retire. `kill_all_and_complete()` kills every frame of every quantum, retires each running quantum as `Killed` and completes the graph. All three are thread safe.
5. **A frame the ended graph refuses.** After `complete()`, the graph refuses any frame it is handed. Call `StageGraph::set_dead_letters(handle)` once with a `DeadLetterHandle` to receive each such frame in the handle's handler, which runs on a lattice worker; dropping the frame there ends its quantum as failed once its timeline work is done (`Failed` for a stage's frame); a frame whose timeline or host work is not done is let go when dropped, and its quantum stays held. Without a dead-letter handle, every frame refused after a forced complete is let go and its quantum never retires; nothing runs on the thread that handed it over. `set_dead_letters` is thread safe.

## Timeline failure

A timeline that fails and never answers leaves a quantum waiting for it waiting forever: it never retires and `live()` stays above `0`.

- **What to call.** Before building the graph, call `StageGraphSpec::set_health_check(|partition| ...)`. Your check tests whether the timeline failed and, when it did, calls `LanePool::declare_dead()` on the graph's pool.
- **When it runs.** A worker calls it with the partition index each time it asks the graph for work, also while the only quanta left wait for the timeline. Keep it short and never block in it.
- **What it does.** Each quantum waiting for the timeline ends `QuantumOutcome::TimelineFailed` and retires, `live()` falls to `0`, and `complete_gracefully()` and `kill_all_and_complete()` finish. The declaration is permanent. Quanta started after it still start, and each one that waits for the timeline ends `TimelineFailed`.
- **Thread safety.** `declare_dead()` and `is_dead()` are thread safe and idempotent. The check must be `Send + Sync`.
- **Kill on a live timeline.** A kill does not skip the wait: a quantum that holds work the timeline may still use stays held until the timeline answers or the pool is declared dead.
- **Forced `complete()`.** It does not end these waits: a quantum waiting for the timeline when the graph is completed at once may never retire, and `live()` stays above `0`. Declare the timeline dead and drain before `complete()`.

## Shutdown

- **Drain before closing.** Stop starting quanta and wait for `graph.live() == 0` before `graph.complete()` or closing the lattice. Closing earlier makes the graph's pool refuse its retirement and host waits, and `live()` stays above `0`.
- **Drop order.** Stage owners can rely on stage fields dropping after the graph has released its `LanePool`.
