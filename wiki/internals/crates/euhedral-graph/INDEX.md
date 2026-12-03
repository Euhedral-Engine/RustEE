# `euhedral-graph` (Layer 4)

[`euhedral-graph`](../../../../euhedral-graph/src/lib.rs) sits at Layer 4 alongside `euhedral-io`, building on `euhedral-core`, `euhedral-data-structures`, `euhedral-hardware-utils`, and `euhedral-hashing` with `#![deny(unsafe_code)]` (allowing narrow, documented `unsafe` only in `ThreadUsage`, `Sequencer`, `sync::Owned`, `take_all`, and `stage_graph`). Nothing in the crate spawns a thread or blocks a worker: follow-up work starts either on **submission** (ordering behind a `Marker` on the device timeline) or on **completion** (discovered when a lattice worker executes a source's reusable poll key frame).

## Sub-pages

| Page | Coverage |
|---|---|
| [Completions, Sequencer & Lakes](completions-sequencer-and-lakes.md) | `Completions` (weak `LanePool` teardown order, `leaked_unreached` safety rule, per-hash ordered chains, `TimerHandle` heap cancellation, `Closed` marker late-registration sweep), `Sequencer` (`MpscQueue` + `wip` drainer + panic propagation), `AcqRel` fan-in pattern, `Lake` (`UnitGuard`, `Cell<Generation>`, `IdleWatch`), and `ThreadUsage`. |
| [Device Lanes & `LaneSource`](lanes-and-lane-source.md) | `DeviceQueue`, `Marker` (`QueueId`), `LanePool` (`1..=64` lanes, typed `LanePool<L>`, `Placement`, `next_home`), `LaneControl` & `RetireCell`, `LaneSource` request and key-frame pass, `LaneIntakes` (per-lane MPSC + group MPMC), `OrderKey` & `Outcome::Wait`, and quiesce-first drop order. |
| [`StageGraph` Internals](stage-graph.md) | Lock-free pooled `Run`s (`Owned<T>` + `TakeAllStack`), `Submission`/`Completion`/`ExternalEdge` (`QuantumRef` pins), gates (`pass_gate`, `StageCx::hold` / `StageError::Held`), `StageError::Retry` & `retry_backstop`, `set_routing_policy` (`OrderedRoutingPolicy`), kill hold invariants, `abandoned` (`abandoned_may_enqueue`) & `retired` hooks, `quiesce`, `StepFrame` frames over an embedded `WorkLake`, lost-frame release (`Live`), and `Lanes at drop` order. |
