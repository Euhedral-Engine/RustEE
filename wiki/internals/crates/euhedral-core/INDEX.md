# `euhedral-core` (Layer 3)

[`euhedral-core`](../../../../euhedral-core/src/lib.rs) is the central runtime layer, building on `euhedral-hashing`, `euhedral-data-structures`, and `euhedral-hardware-utils`. It defines the 64-byte cache-line `Frame` representation, the `LatticeSource` / `LatticeReceiver` flow-control graph, the socket/core/SMT execution hierarchy (`ControlPlaneLattice` -> `ControlPlaneShard` -> `ControlPlaneFragment` -> `ControlPlaneCache` -> `AbstractExecutor`), the adaptive worker decision tree and idle policy, and lock-free execution metrics.

```text
Frames:  LatticeSource -> UpstreamInterceptor -> LatticeVertex (global) -> Socket Edge
                       -> ControlPlaneShard (core vertex) -> Core Edge -> ControlPlaneCache
                       -> ControlPlaneFragment (pinned worker) -> LatticeHotSource -> Executor -> Frame::execute
Demand:  LatticeSource <- UpstreamQueue (per worker) / LatticeEdge climb <- ControlPlaneFragment / Cache
```

## Sub-pages

| Page | Coverage |
|---|---|
| [Frames, Layouts & Frame Pools](frames-and-pools.md) | `FrameHead` 40-byte header + vtable layout, 8-byte `FrameBox` / `TypedFrame<F>` (`CompactPointer`), `RawExecResult`, `CompactOrigin` & `PlacementMark`, `AbstractExecutor` panic/liveness/finalizer matrix, `FrameManager` & `FrameFactory` reuse contracts, and `PipelineFrame`. |
| [Flow Control, Routing & Ingest](flow-control-and-ingest.md) | `UpstreamInterceptor` (`wip` `Claim`, `serialize` cycle-breaking), `UpstreamRegistry` & `UpstreamQueue` productivity/contention rules, `LatticeEdge`, `LatticeVertex` (`RoutingState` generations, hash rotation), `QueueIngestSink`, `SingleUseSource`, `ArrayIngestSink`, `PipelineRunner` (`OutcomeSlot`), and `LatticeHotSource` / `LatticeHotReceiver`. |
| [Control Plane, Workers & Metrics](control-plane-and-workers.md) | `ControlPlaneLattice` (`UpdateGate`, topology rebalance, `clear`, `close`), `ControlPlaneShard` (`tick_view` + `Mailbox`), `ControlPlaneFragment` & SMT buddy routing, `ControlPlaneCache` (NUMA `first_touch`, greedy vs. poll mode, work stealing, `cap_factor`), `DecisionTree` (`BodyCost`, `Direct`/`Staged`/`Idle`, `probe_interval`), and lock-free `MetricsRegistry`. |
