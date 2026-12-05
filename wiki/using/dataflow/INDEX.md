# Non-Blocking Dataflow (`euhedral-graph`)

[`euhedral-graph`](../../../euhedral-graph/src/lib.rs) adds stage graphs, in-order resequencing, work pools and timelines on top of [`euhedral-core`](../../../euhedral-core/src/lib.rs). It spawns no thread, blocks no worker and takes no lock on the hot path. It does not re-export `euhedral-core` types (`Frame`, `LatticeSource`, `ControlPlaneLattice`).

## Execution Events: Submission vs. Completion

Every asynchronous step returns at once. Downstream work starts on one of two events:

| Event Kind | Mechanism | When to Use |
|---|---|---|
| **Submission** | The predecessor submits timeline work and records a [`Marker`](../../../euhedral-graph/src/lanes.rs); the successor waits behind that marker on the timeline (`await_marker`). | Timeline pipelines where the successor only enqueues timeline commands. |
| **Completion** | A frame waits in a [`WorkPool`](work-pool.md) until its marker is reached, or `AsyncIo` sees readiness without blocking, and the continuation frame runs. | Host stages that read results, timers, readiness tokens or quantum retirement. |

## Guides

| Guide | Scope |
|---|---|
| [`sequencing.md`](sequencing.md) | `Sequencer` in-order conclusion, and lock-free atomic fan-in. |
| [`lanes.md`](lanes.md) | `LanePool` timelines. |
| [`stage-graphs.md`](stage-graphs.md) | `StageGraph<Q, L>` specs, edges, `QuantumRef`, gates, retries, retirement and shutdown order. |
| [`work-pool.md`](work-pool.md) | `WorkPool`: partitions, waiting frames, readiness callback, thread-safe offers and complete. |
