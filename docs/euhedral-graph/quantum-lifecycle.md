# `euhedral-graph` Quantum Lifecycle: From `start` to Retirement

See the crate's [architecture](architecture.md) for the parts named here.

```mermaid
sequenceDiagram
  participant U as Caller
  participant G as StageGraph
  participant R as WorkPool<br/>(router, frame pool)
  participant S as WorkSource
  participant W as Lattice worker

  U->>G: start(quantum, edges, hash)
  G->>G: count the quantum,<br/>take a pooled Run, take<br/>one frame per first stage
  G->>R: offer_by_hash(frame)
  R->>S: the queue of the partition<br/>the routing hash picks
  W->>S: LatticeSource:<br/>request() or pull()
  S->>S: release ready heap tops,<br/>then pop the queue
  S-->>W: frame
  W->>W: execute: the stage<br/>runs and may submit<br/>work to its lane
  W->>R: the same frame carries on as the<br/>next stage: FrameSink offer()
  Note over R,W: the same round for every stage,<br/>with a wait in between where one is needed
  W->>G: last frame of the quantum: retired hooks,<br/>then the user's retire(quantum, outcome)
  G->>G: one live quantum less,<br/>Run back to its pool
  W->>R: frame back to the frame pool
```

- **The visit order** of a WorkSource is fixed: heap tops first, then the readiness check (on a
  `request` only), then the queue.
- **The hash given to `start`** picks the lane of the quantum's first stages (none given: one
  random hash for the whole quantum); later stages follow their predecessor's lane or the
  graph's placement.
- **A quantum retires only after every `QuantumRef` to it is dropped.**
- **Quanta are not ordered against each other.** Stages of one quantum run in the order of its
  edges. A quantum that needs another is linked to it with an `ExternalEdge`, and a
  `QuantumRef` keeps the earlier quantum from retiring while a later one may still link to it.
  Where the user needs results in start order, a `Sequencer` restores it.
- **The end of a quantum.** When its last stage frame is done, the graph joins the other lanes
  the quantum used to one of them, arms one retirement there, and a frame waits for it. On lanes
  that cannot be controlled, a frame per lane waits for the lane's last marker instead. A
  quantum that used no lane retires without waiting: in its own last frame, or in one pooled
  frame when its last hold goes elsewhere (a dropped `QuantumRef`, say), so `retire` never runs
  inside the call that dropped it.
- **The normal end of a frame.** A frame with nothing left to do goes back to the frame pool
  and is reused for other work.

