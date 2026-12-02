# Planned Memory and Asynchronous GPU Execution

[`euhedral-memory`](../../../euhedral-memory/src/lib.rs) (layer 5) and [`euhedral-gpu`](../../../euhedral-gpu/src/lib.rs) (layer 6) pair lock-free residency planning with non-blocking GPU submission, cross-stream markers, frame-driven retirements, runtime kernel compilation, and CUDA Graph capture/replay.

When compiled with `feature = "cuda"`, both crates share the single runtime-loaded CUDA driver ([`cuda::Driver::shared`](../../../euhedral-memory/src/cuda/mod.rs), loaded via `dlopen` / `LoadLibrary` with zero build-time CUDA toolkit link dependencies) and the same primary `Arc<Device>` context per GPU ordinal.

## Core Design Principles

1. **Plan once, allocate once, reuse:** Admit an entire session's working set through [`Planner::admit`](../../../euhedral-memory/src/admission.rs), back it with [`SlotArena`](../../../euhedral-memory/src/arena.rs) or [`ScratchArena`](../../../euhedral-memory/src/arena.rs), and lease buffers through lock-free free lists with zero steady-state backend calls.
2. **Ownership or driver serialization instead of locks:** Owned [`Stream`](../../../euhedral-gpu/src/api.rs) submitters take `&mut self` inside a `LatticeSource`, while [`Lane`](../../../euhedral-gpu/src/api.rs) handles share streams safely across `StageGraph` workers via atomic marker-ring claims and `RetireCell`s.
3. **Host workers never block on GPU progress:** Cross-stream dependencies execute on the device (`await_marker`), completions arrive as frames (`Completions::after_marker`, `retire_into`, `Completions::after_retired`), and context-stalling CUDA frees wait inside [`DeferredCalls`](../../../euhedral-memory/src/deferred.rs) until lanes are idle.

## Guides

| Guide | Scope |
|---|---|
| [`memory-planning.md`](memory-planning.md) | `Planner` budgets, owners, scopes, elastic `GiveBacks`, `admit` reservations, `SlotArena` / `ScratchArena`, `TierPool` & `Mover`, `Reaper`, `DeferredCalls` wiring contracts, `IoMemory` host leases, CUDA backends, and leak checking. |
| [`gpu-streams-and-kernels.md`](gpu-streams-and-kernels.md) | Owned `Stream` vs. shared `Lane` models, `Marker` ordering rules, retirement and sticky `Poison` fault contracts, `Module` loading (`from_source` / `from_image`), `Args` / `Launch` / `TensorMap`, and `Graph` capture/replay (`GraphCache`, `SharedGraphCache`, `GraphHold`). |
| [`device-lifecycle-and-testing.md`](device-lifecycle-and-testing.md) | The required 6-step teardown sequence to release a CUDA primary context cleanly (`primary_context_active == false`), permanent retention edge cases, and deterministic GPU-less testing with `FakeGpu`, `FakeContext`, `FakePinnedHost`, and `StageHarness`. |
