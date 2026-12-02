# Building Applications on RustEE

Applications on RustEE express computation as short, non-blocking [`Frame`](../../euhedral-core/src/frames/mod.rs) steps and expose asynchronous inputs as [`LatticeSource`](../../euhedral-core/src/generics/lattice.rs) streams. [`ControlPlaneLattice`](../../euhedral-core/src/control_plane/lattice.rs) pins one worker per effective CPU, routes frames by hash and locality policy, serializes source access, and drives completions through worker polls.

Because ownership moves with each `FrameBox` and the lattice serializes source entry, frame fields and per-source state remain plain Rust structs without locks or atomics. Application code retains explicit responsibility for shared cross-frame state, submission refusals, resource guards (`UnitGuard`, `QuantumRef`, `Claim`), and deterministic shutdown order.

For full type and method signatures, run `mise exec -- cargo doc --no-deps --workspace`. For internal runtime mechanics, consult [`../internals/INDEX.md`](../internals/INDEX.md); for performance tuning, consult [`../optimizing/INDEX.md`](../optimizing/INDEX.md).

## Guides

| Guide | Scope |
|---|---|
| [`end-to-end-wiring.md`](end-to-end-wiring.md) | Complete startup-to-shutdown skeleton connecting `ControlPlaneLattice`, `AsyncIo`, `Completions`, `Lake`, `StageGraph`, and `EuhedralHttpServer`. |
| [`execution-model.md`](execution-model.md) | Runtime guarantees vs. caller responsibilities, the eight core invariants, synchronization-free building blocks, and routing-key hashing (`euhedral-hashing`). |
| [`frames-and-lattice.md`](frames-and-lattice.md) | `Frame` lifecycle, ordered vs. unordered routing, `FrameManager` pooling, stock ingest sinks, custom `LatticeSource` authoring (`SourceCell`, `KeySlot`), and `ControlPlaneLattice` lifecycle. |
| [`dataflow/INDEX.md`](dataflow/INDEX.md) | Non-blocking dataflow (`euhedral-graph`): `Completions`, `Sequencer`, atomic fan-in, `Lake` admission, `LaneSource` device queues, and per-quantum `StageGraph` DAGs. |
| [`io-and-networking/INDEX.md`](io-and-networking/INDEX.md) | File, directory, TCP, UDP, and Linux kTLS I/O (`euhedral-io`), plus multi-protocol HTTP/1.1, HTTP/2, and HTTP/3 servers, clients, and DNS (`euhedral-net`). |
| [`memory-and-gpu/INDEX.md`](memory-and-gpu/INDEX.md) | Planned memory budgets, arenas, tiered residency, and deferred driver frees (`euhedral-memory`), plus GPU streams, shared lanes, kernels, graph replay, and device teardown (`euhedral-gpu`). |
