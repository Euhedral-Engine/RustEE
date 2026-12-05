# `euhedral-graph` (Layer 4)

[`euhedral-graph`](../../../../euhedral-graph/src/lib.rs) sits at Layer 4, building on `euhedral-core`, `euhedral-data-structures` and `euhedral-hardware-utils` with `#![deny(unsafe_code)]` (allowing narrow, documented `unsafe` only in `Sequencer`, `stage_graph`, `host_completion` and `retire_slot`). Nothing in the crate spawns a thread or blocks a worker: follow-up work starts either on **submission** (ordering behind a `Marker` on the timeline) or on **completion** (discovered when a lattice worker executes a source's reusable key frame).

Architecture: [`docs/euhedral-graph/architecture.md`](../../../../docs/euhedral-graph/architecture.md). Lifecycles: [quantum](../../../../docs/euhedral-graph/quantum-lifecycle.md), [work pool](../../../../docs/euhedral-graph/work-pool-lifecycle.md), [graph](../../../../docs/euhedral-graph/graph-lifecycle.md).

## Sub-pages

| Page | Coverage |
|---|---|
| [Sequencer](sequencer.md) | `Sequencer` (`MpscQueue` + `wip` drainer + panic propagation), and `AcqRel` fan-in pattern. |
| [Lanes & Markers](lanes-and-markers.md) | `Timeline`, `Marker` (`QueueId`), `LanePool` (`1..=64` lanes, typed `LanePool<L>`), and `LaneControl` & `RetireSlot`. |
| [`StageGraph` Internals](stage-graph.md) | Lock-free pooled `Run`s (`Owned<T>` + `TakeAllStack`), `Submission`/`Completion`/`ExternalEdge` (`QuantumRef` pins), gates (`pass_gate`, `StageCx::hold` / `StageError::Held`), `StageError::Retry` & `retry_backstop`, `set_routing_policy` (`OrderedRoutingPolicy`), kill hold invariants, `abandoned` (`abandoned_may_enqueue`) & `retired` hooks, `quiesce`, one `StepFrame` per branch that advances and parks in place, lost frames, and `Lanes at drop` order. |
