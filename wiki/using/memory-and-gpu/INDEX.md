# Planned Memory and Asynchronous GPU Execution

[`euhedral-memory`](../../../euhedral-memory/src/lib.rs) (layer 5) and [`euhedral-gpu`](../../../euhedral-gpu/src/lib.rs) (layer 6) pair memory planning with non-blocking GPU submission, cross-stream markers, retirements, runtime kernel compilation and CUDA Graph capture and replay.

When compiled with `feature = "cuda"`, both crates share one runtime-loaded CUDA driver ([`cuda::Driver::shared`](../../../euhedral-memory/src/cuda/mod.rs)); no CUDA toolkit is needed at build time.

## Core Design Principles

1. **Plan once, allocate once, reuse:** Admit a session's working set through [`Planner::admit`](../../../euhedral-memory/src/admission.rs), back it with [`SlotArena`](../../../euhedral-memory/src/arena.rs) or [`ScratchArena`](../../../euhedral-memory/src/arena.rs), and lease buffers from them.
2. **Ownership instead of locks:** An owned [`Stream`](../../../euhedral-gpu/src/api/stream.rs) takes `&mut self` inside a `LatticeSource`. A [`Lane`](../../../euhedral-gpu/src/api/lane.rs) handle is `Sync` and shared across `StageGraph` workers.
3. **Host workers never block on the GPU:** Cross-stream dependencies run on the device (`await_marker`), completions arrive as frames (a direct callback-fed [`RetirePool`](../../../euhedral-gpu/src/retire/pool.rs) via `retire_into`, or a frame waiting in a `WorkPool` for a marker), and CUDA frees that would stall the context wait in [`DeferredCalls`](../../../euhedral-memory/src/deferred.rs).

## Guides

| Guide | Scope |
|---|---|
| [`memory-planning.md`](memory-planning.md) | `Planner` budgets, owners, scopes, `GiveBacks`, `admit`, `SlotArena` / `ScratchArena`, `TierPool` and `Mover`, `Reaper`, `DeferredCalls`, `IoMemory` host leases, CUDA backends and leak checking. |
| [`gpu-streams-and-kernels.md`](gpu-streams-and-kernels.md) | Owned `Stream` vs. shared `Lane`, `Marker` rules, retirement and `Poison`, `Module` loading, `Args` / `Launch` / `TensorMap`, and `Graph` capture and replay. |
| [`device-lifecycle-and-testing.md`](device-lifecycle-and-testing.md) | The teardown order that releases a CUDA context cleanly, the cases that keep it, and GPU-less testing with `FakeGpu`, `FakeContext`, `FakePinnedHost` and `StageHarness`. |
