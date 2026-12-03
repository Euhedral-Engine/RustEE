# Per-Quantum Stage Graphs (`StageGraph`)

[`StageGraph<Q, L>`](../../../euhedral-graph/src/stage_graph.rs) compiles a static DAG of [`Stage<Q, L>`](../../../euhedral-graph/src/stage_graph.rs) nodes and executes it repeatedly -- once per **quantum** `Q` -- with pooled per-run state, zero per-stage locks, and zero steady-state heap allocations after warm-up.

## Defining a Graph (`StageGraphSpec`)

Construct a [`StageGraphSpec<Q, L>`](../../../euhedral-graph/src/stage_graph.rs), add stages with `StageSpec`, connect edges, validate or build with [`GraphRuntime<L>`](../../../euhedral-graph/src/stage_graph.rs) (which pairs an `Arc<dyn FrameSink>` -- typically a [`Lake`](../../../euhedral-graph/src/lake.rs) -- with `Completions`, `LanePool<L>`, `Placement`, and `retry_backstop`), and supply a terminal `retire: Fn(Q, QuantumOutcome)` callback.

### Edges, Lane Placement, and Stage Routing

| Feature | API | Contract |
|---|---|---|
| **Submission edge** | `EdgeKind::Submission` | Successor publishes as soon as the predecessor submits. Cross-lane ordering happens on the device via `cx.waits()`. |
| **Completion edge** | `EdgeKind::Completion` | Successor waits until the predecessor's device work retires (`RetireCell` on controllable lanes, or `Completions::after_marker` on query-only `dyn DeviceQueue` pools) and any returned host `Ready` token completes. |
| **External edge** | [`ExternalEdge`](../../../euhedral-graph/src/stage_graph.rs) at `start(...)` | Makes a stage of the new quantum depend on a stage of an earlier quantum pinned via [`QuantumRef`](../../../euhedral-graph/src/stage_graph.rs). Accepts any `IntoIterator<Item = ExternalEdge>` (arrays or `Option` require zero `Vec` allocation). |
| **Ordered stage** | `StageSpec::ordered` | Frames of this stage across quanta execute sequentially in publish order on one CPU (`RoutingPolicy::Anywhere`). |
| **Locality policy** | `StageGraphSpec::set_routing_policy` | Stamps `SocketLocal` or `CacheLocal` plus the publishing thread's `CpuInfo` origin on **unordered** stages so dependent chains stay core- or socket-local. Combining a non-`Anywhere` policy with an ordered stage is refused with `GraphError::OrderedRoutingPolicy`. |
| **Lane selection** | [`Placement`](../../../euhedral-graph/src/lanes.rs) | Roots continue the quantum's round-robin compute `home` lane (`LanePool::with_reserved_lanes` excludes dedicated lanes). Other stages continue a predecessor's lane when allowed, pick randomly (`Placement::Random`), or map deterministically (`Placement::Fixed(f)`). |

Unknown `StageId` values passed to `edge`, `validate`, or `start` return a typed `GraphError` or `StartError` rather than panicking.

## Stage Lifecycle Hooks and Non-Blocking Waits

Inside `Stage::run(&self, quantum: &Q, cx: &StageCx<'_, L>) -> Result<Submitted, StageError>`, compute on the host or submit to `cx.lane_handle()` (ordering behind `cx.waits`) and return `Submitted` with the resulting `Marker` (and optional host `Ready` token). Never block inside `run`.

| Scenario | Mechanism | Exact Semantics |
|---|---|---|
| **Pre-publish host gate** | `Stage::pass_gate` + `GateRef::hold()` | Called when a stage's incoming edges arrive. Returning `false` after taking the `Gate` holds publication until an external event calls `gate.release()` (from any thread). |
| **Mid-run host gate** | `cx.hold()` + `Err(StageError::Held)` | Used when `run` discovers state is not ready yet. Releasing the `Gate` (even before `run` returns) re-runs the stage exactly once with zero retries and zero allocations. Calling `gate.fail(...)` or dropping an unreleased `Gate` fails the quantum. |
| **Transient device/pool saturation** | `Err(StageError::Retry)` | Re-offers the stage once any lane in `LanePool` advances, or after `GraphRuntime::retry_backstop` (`DEFAULT_RETRY_BACKSTOP = 20 ms`; set longer than your longest single kernel pass). Ensure zero device work was enqueued before returning `Retry` (`Lane::submit_marked` claims markers *before* running its closure). |
| **Skipped/unsubmitted cleanup** | `Stage::abandoned(quantum, home: Option<&L>)` | Runs once in stage order at quiesce for every stage that never submitted -- **only after** all incoming `ExternalEdge`s targeting this quantum have arrived and all started host completions and lane markers have finished. Stages naming a lane with `abandoned_may_enqueue() == true` (default) receive `Some(home)` covered by the quantum's home-lane retirement; host-only stages or stages returning `false` receive `None`. |
| **Post-device resource release** | `Stage::retired(quantum, committed: bool)` | Runs once in stage order after the quantum's device retirement boundary settles and before `retire(quantum, outcome)` runs. Release host/staging buffers read by device submissions here (`committed == true` iff the entire quantum succeeded and this stage submitted). |

## Quantum Pinning, Cancellation, and Retirement

1. **Drop `QuantumRef` pins promptly:** `StageGraph::start` returns a [`QuantumRef`](../../../euhedral-graph/src/stage_graph.rs) that pins the quantum open so later quanta can attach `ExternalEdge`s to it. Drop `QuantumRef` as soon as no further quantum will depend on it -- including on cancellation or stream shutdown -- or that quantum will **never retire**.
2. **Cancellation (`kill` switch):** Setting the `Arc<AtomicBool>` passed to `start` skips remaining unrun stage frames, ends queued `Completions` entries on the next poll, waits for all already-submitted lane markers, completion-edge retirements, in-flight host completions, and incoming `ExternalEdge`s to finish, runs `Stage::abandoned` on unsubmitted stages, and retires the quantum with `QuantumOutcome::Killed`.
3. **Retirement boundary (`quiesce`):**
   - **Device quanta (with `LaneControl`):** Every used lane joins the quantum's retire lane on the device via `await_marker`, one `RetireCell` is armed on that retire lane, and `Completions::after_retired` runs `Stage::retired` hooks and `retire(quantum, outcome)`. A device fault on a completion edge or boundary yields `QuantumOutcome::DeviceFailed`.
   - **Host-only quanta (touched zero lanes):** Arms no device retirement. `retire` runs at the end of the quantum's last frame, or in one pooled frame if the last hold drops externally (such as `Drop` of `QuantumRef`) -- never synchronously inside the `Drop` call unless the stage sink refuses the frame.
   - **Refused sinks and contained panics:** If the stage sink refuses frames (closed lake or full bounded sink), frames finish in place on a flat thread-local intrusive stack (constant stack depth even across 100,000 chained `QuantumRef` drops), failing the quantum cleanly so `live()` returns to `0`. Panics during in-place completion or `retire` are caught and counted in `StageGraph::contained_panics()`.

## Shutdown and Drop Contracts

- **Drain `live() == 0` before completing `Completions`:** Stop starting new quanta and wait until `graph.live() == 0` **before** calling `Completions::complete()`. Completing `Completions` while quanta still need marker or retirement registrations makes `Completions` refuse the registrations; the graph leaks those marker and retirement frames (`leaked_unreached`), leaving `live() > 0` permanently.
- **Lane release precedes stage drop:** When `StageGraph` and all its in-flight runs drop, `StageGraph` drops its `GraphRuntime` (releasing its `Arc<LanePool>`) *before* dropping the `Stage` implementations. Stage owners can rely on stage fields dropping after the graph has released its strong `LanePool` references (subject to `Completions` having been completed first so no concurrent worker poll temporarily upgrades a weak pool pointer).
