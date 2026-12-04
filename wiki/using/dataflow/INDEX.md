# Non-Blocking Dataflow (`euhedral-graph`)

[`euhedral-graph`](../../../euhedral-graph/src/lib.rs) adds stage graphs, completions, in-order resequencing, work-unit admission and device timelines on top of [`euhedral-core`](../../../euhedral-core/src/lib.rs). It spawns no thread, blocks no worker and takes no lock on the hot path. It does not re-export `euhedral-core` types (`Frame`, `LatticeSource`, `ControlPlaneLattice`).

## Execution Events: Submission vs. Completion

Every asynchronous step returns at once. Downstream work starts on one of two events:

| Event Kind | Mechanism | When to Use |
|---|---|---|
| **Submission** | The predecessor submits device work and records a [`Marker`](../../../euhedral-graph/src/lanes.rs); the successor waits behind that marker on the device (`await_marker`). | Device pipelines where the successor only enqueues device commands. |
| **Completion** | [`Completions`](../../../euhedral-graph/src/completions.rs) (or `AsyncIo`) sees readiness without blocking and emits the continuation frame. | Host stages that read results, timers, readiness tokens or quantum retirement. |

## Guides

| Guide | Scope |
|---|---|
| [`completions-and-sequencing.md`](completions-and-sequencing.md) | `Completions` (`after_marker`, `at` timers, `Ready`, `Pending`, `after_retired`, chain ordering, `LanePool` teardown order), `Sequencer` in-order conclusion, and lock-free atomic fan-in. |
| [`lakes-and-lanes.md`](lakes-and-lanes.md) | `Lake` work-unit admission (`UnitGuard`) and `LanePool` / `LaneSource` / `LaneWork` device timelines. |
| [`stage-graphs.md`](stage-graphs.md) | `StageGraph<Q, L>` specs, edges, `QuantumRef`, gates, retries, retirement and shutdown order. |
| [`work-pool.md`](work-pool.md) | `WorkPool`: partitions, waiting frames, readiness callback, thread-safe offers and close. |
