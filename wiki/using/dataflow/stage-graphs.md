# Per-Quantum Stage Graphs (`StageGraph`)

[`StageGraph<Q, L>`](../../../euhedral-graph/src/stage_graph.rs) runs a static DAG of [`Stage<Q, L>`](../../../euhedral-graph/src/stage_graph.rs) nodes once per **quantum** `Q`. It takes no per-stage lock.

## Defining a Graph (`StageGraphSpec`)

Construct a [`StageGraphSpec<Q, L>`](../../../euhedral-graph/src/stage_graph.rs), add stages with `StageSpec`, connect edges, build with [`GraphRuntime<L>`](../../../euhedral-graph/src/stage_graph.rs) (the sink, `Completions`, `LanePool<L>`, `Placement` and `retry_backstop`), and supply a terminal `retire: Fn(Q, QuantumOutcome)` callback.

### Edges, Lane Placement, and Stage Routing

| Feature | API | Contract |
|---|---|---|
| **Submission edge** | `EdgeKind::Submission` | The successor starts as soon as the predecessor submits. Cross-lane order is kept on the device via `cx.waits()`. |
| **Completion edge** | `EdgeKind::Completion` | The successor waits until the predecessor's device work retires and any returned host `Ready` token completes. |
| **External edge** | [`ExternalEdge`](../../../euhedral-graph/src/stage_graph.rs) at `start(...)` | Makes a stage of the new quantum depend on a stage of an earlier quantum held by a [`QuantumRef`](../../../euhedral-graph/src/stage_graph.rs). Accepts any `IntoIterator<Item = ExternalEdge>`. |
| **Ordered stage** | `StageSpec::ordered` | This stage runs one quantum at a time, in publish order. |
| **Locality policy** | `StageGraphSpec::set_routing_policy` | Sets `SocketLocal` or `CacheLocal` on **unordered** stages so dependent stages stay on one core or socket. Combining a non-`Anywhere` policy with an ordered stage is refused with `GraphError::OrderedRoutingPolicy`. |
| **Lane selection** | [`Placement`](../../../euhedral-graph/src/lanes.rs) | Chooses the lane of a stage that continues no lane: `Placement::Random` (the default) or `Placement::Fixed(f)`. A root stage uses the home lane. Any other stage continues its predecessor's lane. `LanePool::with_reserved_lanes` keeps dedicated lanes out of the choice. |

Unknown `StageId` values passed to `edge`, `validate`, or `start` return a typed `GraphError` or `StartError` rather than panicking.

## Stage Lifecycle Hooks and Non-Blocking Waits

Inside `Stage::run(&self, quantum: &Q, cx: &StageCx<'_, L>) -> Result<Submitted, StageError>`, compute on the host or submit to `cx.lane_handle()` (after `cx.waits`) and return `Submitted` with the resulting `Marker` (and an optional `HostCompletion`: make it with `HostCompletion::new()`, which also gives the `HostFire` to move into the host work and call `fire()` on from any thread when it is done; a `HostFire` dropped unfired fails the quantum). Never block inside `run`.

| Scenario | Mechanism | Semantics |
|---|---|---|
| **Pre-start host gate** | `Stage::pass_gate` + `GateRef::hold()` | Called when a stage's incoming edges arrive. Returning `false` after taking the `Gate` holds the stage until `gate.release()` (from any thread). |
| **Mid-run host gate** | `cx.hold()` + `Err(StageError::Held)` | For state that is not ready yet. Releasing the `Gate` re-runs the stage once. `gate.fail(...)`, or dropping an unreleased `Gate`, fails the quantum. |
| **Transient saturation** | `Err(StageError::Retry)` | Runs the stage again when a lane advances, or after `GraphRuntime::retry_backstop` (`DEFAULT_RETRY_BACKSTOP = 20 ms`; set it longer than your longest single kernel pass). Enqueue no device work before returning `Retry`. |
| **Skipped stage cleanup** | `Stage::abandoned(quantum, home: Option<&L>)` | Runs once for every stage that never submitted, after all incoming `ExternalEdge`s have arrived and all started work has finished. A stage that names a lane and whose `abandoned_may_enqueue()` is `true` (the default) gets `Some(home)`; a host-only stage always gets `None`. |
| **Post-device release** | `Stage::retired(quantum, committed: bool)` | Runs once per stage after the quantum's device work settles, before `retire(quantum, outcome)`. Release host buffers the device read here (`committed` is `true` iff the whole quantum succeeded and this stage submitted). |

## Quantum Pinning, Cancellation, and Retirement

1. **Drop `QuantumRef` promptly.** `StageGraph::start` returns a [`QuantumRef`](../../../euhedral-graph/src/stage_graph.rs) that keeps the quantum open so later quanta can attach `ExternalEdge`s. Drop it as soon as no later quantum needs it, including on cancellation, or the quantum never retires.
2. **Cancellation.** `kill_all_and_complete()` skips unrun stages of every quantum, waits for submitted work to finish, runs `Stage::abandoned` on unsubmitted stages, and retires each quantum with `QuantumOutcome::Killed`. `start` takes no per-quantum flag: work that must be killed separately goes in its own graph.
3. **Retirement.** `retire(quantum, outcome)` runs once, after every `Stage::retired` hook. A device fault yields `QuantumOutcome::DeviceFailed`. `retire` never runs inside the `Drop` of a `QuantumRef`, except after `complete`.
4. **Ending a graph.** After `complete_gracefully()`, `start` returns the quantum untouched with `GraphError::Closed` and the quanta already started run to their retirement. `complete()` ends the graph at once, and a quantum still running may never retire. `kill_all_and_complete()` kills every frame of every quantum, retires each running quantum as `Killed` and completes the graph. All three are thread safe.
5. **A frame the ended graph refuses.** After `complete()`, a retirement the device delivers late is refused by the graph. Call `StageGraph::set_dead_letters(handle)` once with a `DeadLetterHandle` to receive each such frame (a late retirement, late host work, a frame waiting for a marker) in the handle's handler, which runs on a lattice worker; dropping the frame there ends its quantum as failed once its device work is done (`DeviceFailed` for a retirement frame, `Failed` for a stage's frame); a frame whose device or host work is not done is let go when dropped, and its quantum stays held. Without a dead-letter handle, a frame refused after a forced complete is let go and its quantum never retires. `set_dead_letters` is thread safe.

## Shutdown

- **Drain before completing `Completions`.** Stop starting quanta and wait for `graph.live() == 0` before `Completions::complete()`. Completing earlier makes `Completions` refuse the graph's retirement and host waits, and `live()` stays above `0`.
- **Drop order.** Stage owners can rely on stage fields dropping after the graph has released its `LanePool`, provided `Completions` was completed first.
