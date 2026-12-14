# Device Teardown Order and Deterministic GPU Testing

A process can completely release a CUDA GPU (so `euhedral_memory::cuda::Driver::primary_context_active(ordinal)` returns `false`) and re-open it cleanly any number of times, provided every strong holder of `Arc<Device>` drops in outward-in order.

## Strong Context Holders vs. Non-Holders

`Device::open` returns an `Arc<Device>` that holds the CUDA primary context. Dropping the last one releases the context.

- **Strong holders (keep primary context active):** `CudaGpu`, `CudaStream`, shared `CudaQueue` (`Lane`), `LanePool` / `SharedLanes`, `StageGraph` frames holding a pool or stream, `retire_into` continuations in flight, `CudaModule` / `CudaKernel`, `CudaGraph` / `GraphCache` / `SharedGraphCache` entries, `DeviceMemory`, `StreamPool`, `Vmm`, `PinnedHost`, `StreamCopier`, `TexObject`, `Mover` (and in-flight `Reaper` / `Moves` tokens), and closures queued inside `DeferredCalls` (plus `DeferredCalls` itself while attached to a lattice).
- **Non-holders (do not retain context):** `Block` (plain `{ addr, len }` value), `Marker`, `TensorMap`, and the process-wide `Driver::shared()` / `Nvrtc::shared()` dynamic library handles.

## Required 5-Step Device Release Sequence

Execute teardown strictly from outermost consumers inward to `Arc<Device>`:

1. **Drain the graphs:** Wait for `StageGraph::live() == 0` before completing or closing anything it publishes into.
2. **Complete and drop pools, streams, and movers:** For every lattice-attached `RetirePool` or `WorkPool`, call `complete_gracefully()` or `complete()` first (detaching from the lattice), then drop owned `Stream` submitters, `Mover` (after completing `Moves`), and `LanePool` / `SharedLanes`. Dropping streams synchronizes any trailing device work.
3. **Free blocks and drop memory backends:** Return all leased device and pinned host `Block`s/`Allocation`s to their backends, drain any `Reaper`, and drop `PinnedHost`, `DeviceMemory`, `StreamPool`, `Vmm`, and `StreamCopier`.
4. **Drop code, cached graphs, textures, and `DeferredCalls`:** Drop `CudaKernel`s, `CudaModule`s (`ModuleCache`), `CudaGraph`s (`GraphCache` / `SharedGraphCache`), `TexObject`s, and complete then drop any lattice-attached `DeferredCalls` (dropping `DeferredCalls` executes any remaining queued driver frees synchronously).
5. **Drop `CudaGpu` and any remaining `Arc<Device>`:** Dropping the last `Arc<Device>` releases the context. Verify clean teardown in tests with `assert!(!Driver::shared()?.primary_context_active(ordinal)?)`.

### Out-of-Order Drops and Permanent Retention Edge Cases

Dropping holders out of order never causes undefined behavior unless raw `Block` addresses are dereferenced after backend teardown, **except** in one safety-preserving leak case where the primary context stays retained for the remainder of the process:

- **Stranded retirement continuation dropped without dead-letter recovery:** If `RetirePool::complete()` abandons an unrun `Continuation` before its retirement arrived and no `DeadLetterHandle` is configured (or the dead-letter channel refuses the letter), `Continuation::drop` leaks the parcel on purpose rather than blocking on unfinished device work on a worker thread, keeping its stream's `Arc<Device>` alive.

## Deterministic Testing Without a GPU

Test residency, failure handling, stage graphs, and context lifecycles deterministically on any host (Linux, macOS, Windows) without GPU hardware:

| Test Harness | Crate & Feature | Capabilities |
|---|---|---|
| [`FakeGpu`](../../../euhedral-gpu/src/fake/mod.rs) & [`FakeContext`](../../../euhedral-gpu/src/fake/mod.rs) | `euhedral-gpu` (`feature = "fake"`) | Host-closure kernels (`gpu.define(...)`, `define_with_local_bytes`, `set_kernel_occupancy`), stepped execution (`run_until_idle`, per-stream stepping), context hold counting (`FakeContext::open`, `FakeContext::hold`), capacity and failure injection (`set_capacity`, `fail_allocs`, `fail_module_loads`, `free_sized`), and call logs (`FakeGpu::label_caller`, `calls()`, `memory_log()`). |
| [`FakePinnedHost`](../../../euhedral-memory/src/fake.rs) | `euhedral-memory` (`feature = "fake"`) | A host-memory `Backend` that stands in for `PinnedHost`, with held and peak byte tracking, capacity limits, failure injection and checks on free. |
| [`FakeTimeline`](../../../euhedral-graph/src/testing.rs), `StepClock` | `euhedral-graph` (`feature = "testing"`) | Stepped `Timeline` fake and a `StepClock` for timer tests. |
| [`StageHarness`](../../../euhedral-graph/src/testing/stage.rs) | `euhedral-graph` (`feature = "testing"`) | Calls one `Stage`'s `pass_gate`, `run` and `abandoned` hooks on the calling thread, with no `StageGraph` or lattice. |
