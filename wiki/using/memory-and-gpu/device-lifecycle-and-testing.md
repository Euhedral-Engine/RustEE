# Device Teardown Order and Deterministic GPU Testing

A process can completely release a CUDA GPU -- destroying its driver primary context so `euhedral_memory::cuda::Driver::primary_context_active(ordinal)` returns `false` and zero VRAM remains held -- and re-open it cleanly any number of times, provided every strong holder of `Arc<Device>` drops in outward-in order.

## Strong Context Holders vs. Non-Holders

`Device::open` retains the CUDA primary context inside one refcounted `Arc<Device>`; dropping the final `Arc<Device>` releases the context on the dropping thread.

- **Strong holders (keep primary context active):** `CudaGpu`, `CudaStream`, shared `CudaQueue` (`Lane`), `LanePool` / `SharedLanes`, `LaneSource` and `LaneIntakes`, `StageGraph` frames holding a pool or stream, `retire_into` continuations in flight, `CudaModule` / `CudaKernel`, `CudaGraph` / `GraphCache` / `SharedGraphCache` entries, `DeviceMemory`, `StreamPool`, `Vmm`, `PinnedHost`, `StreamCopier`, `TexObject`, `Mover` (and in-flight `Reaper` / `Moves` tokens), and closures queued inside `DeferredCalls` (plus `DeferredCalls` itself while attached to a lattice).
- **Non-holders (do not retain context):** `Completions` (holds `LanePool` weakly), `Block` (plain `{ addr, len }` value), `Marker`, `TensorMap`, and the process-wide `Driver::shared()` / `Nvrtc::shared()` dynamic library handles.

## Required 6-Step Device Release Sequence

Execute teardown strictly from outermost consumers inward to `Arc<Device>`:

1. **Drain marker registrations:** Poll/run [`Completions`](../../../euhedral-graph/src/completions.rs) (and wait for `StageGraph::live() == 0`) until `completions.pending() == 0`.
2. **Complete `Completions`:** Call `completions.complete()` so no further worker polls upgrade the weak `LanePool` pointer.
3. **Complete and drop lane sources, pools, streams, and movers:** For every lattice-attached `LaneSource`, call `source.complete()` first (closing intakes and detaching from the lattice), then drop `LaneIntakes`, `LaneSource`s, owned `Stream` submitters, `Mover` (after completing `Moves`), and `LanePool` / `SharedLanes`. Dropping streams synchronizes any trailing device work.
4. **Free blocks and drop memory backends:** Return all leased device and pinned host `Block`s/`Allocation`s to their backends, drain any `Reaper`, and drop `PinnedHost` (whose drop frees cached pinned slabs), `DeviceMemory`, `StreamPool`, `Vmm`, and `StreamCopier`.
5. **Drop code, cached graphs, textures, and `DeferredCalls`:** Drop `CudaKernel`s, `CudaModule`s (`ModuleCache`), `CudaGraph`s (`GraphCache` / `SharedGraphCache`), `TexObject`s, and complete then drop any lattice-attached `DeferredCalls` (dropping `DeferredCalls` executes any remaining queued driver frees synchronously).
6. **Drop `CudaGpu` and any remaining `Arc<Device>`:** Dropping the last `Arc<Device>` calls `cuDevicePrimaryCtxRelease` on the calling thread. Verify clean teardown in tests with `assert!(!Driver::shared()?.primary_context_active(ordinal)?)`.

### Out-of-Order Drops and Permanent Retention Edge Cases

Dropping holders out of order never causes undefined behavior unless raw `Block` addresses are dereferenced after backend teardown, **except** in two safety-preserving leak cases where the primary context stays retained for the remainder of the process (for internal poison-latch and callback mechanics, see [`../../internals/crates/euhedral-gpu/retirement-faults-and-reopen.md`](../../internals/crates/euhedral-gpu/retirement-faults-and-reopen.md)):

1. **Stream dropped after a sticky fault with outstanding retirements:** If a device faulted (`Poison`) or lost its context while stream retirement callbacks remain unanswered, `CudaStream::drop` intentionally leaks one `Arc` to its shared queue state so a late driver callback cannot write into freed memory. Because context faults are sticky anyway, recovery requires a new process.
2. **`LanePool` dropped while `Completions` still holds unreached marker frames:** `Completions` leaks (`mem::forget`) unreached marker frames (`leaked_unreached() > 0`) once its weak `LanePool` expires. If any leaked frame owns a strong context holder (such as a `Stream` via `retire_into`, a `Module`, or a `SharedLanes` pool whose separate `queues` view was dropped early), that holder never drops and retains the context permanently. Step 1 (`pending() == 0` before dropping `LanePool`) prevents this.

## Deterministic Testing Without a GPU

Test residency, failure handling, stage graphs, and context lifecycles deterministically on any host (Linux, macOS, Windows) without GPU hardware or wall-clock sleeps:

| Test Harness | Crate & Feature | Capabilities |
|---|---|---|
| [`FakeGpu`](../../../euhedral-gpu/src/fake/mod.rs) & [`FakeContext`](../../../euhedral-gpu/src/fake/mod.rs) | `euhedral-gpu` (`feature = "fake"`) | Host-closure kernels (`gpu.define(...)`, `define_with_local_bytes`, `set_kernel_occupancy`), stepped execution (`run_until_idle`, per-stream stepping), primary-context retain/release counting (`FakeContext::open`, `FakeContext::hold` -> `FakeContextHold`), byte capacity & OOM/load fault injection (`set_capacity`, `fail_allocs`, `fail_module_loads`, `free_sized`), and per-call thread/CPU/frame attribution (`FakeGpu::label_caller`, `calls()`, `memory_log()`). |
| [`FakePinnedHost`](../../../euhedral-memory/src/fake.rs) | `euhedral-memory` (`feature = "fake"`) | Real host-memory `Backend` mirroring `PinnedHost` 64 KiB power-of-two size classes, held/peak byte tracking, capacity limits, failure injection, and address/size validation on free. |
| [`FakeDevice`](../../../euhedral-graph/src/testing.rs), `FakeLanes`, `StepClock` | `euhedral-graph` (`feature = "testing"`) | Stepped `DeviceQueue` and `LaneSubmit` fakes plus deterministic `StepClock` for `Completions::with_step_clock` timer tests with zero `thread::sleep`. |
| [`StageHarness`](../../../euhedral-graph/src/testing/stage.rs) | `euhedral-graph` (`feature = "testing"`) | Invokes an individual `Stage`'s `pass_gate`, `run`, and `abandoned` hooks directly on the calling thread without constructing a `StageGraph` or lattice. |
