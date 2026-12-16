# vulkan

Vulkan 1.2+ GPU backend (feature `vulkan`) built on `euhedral-memory`'s dynamically loaded
`VulkanDevice`. Requires no build-time Vulkan SDK link dependency.

## Thread safety

- `VulkanGpu` and `VulkanQueue` are `Send + Sync`. Multiple lanes may share one physical
  `vk::Queue`; each physical queue serializes `vkQueueSubmit2` through its own `SubmitGate`
  (exposed via `VulkanGpu::submit_gate`).
- `VulkanQueue` submissions (`submit`, `submit_marked`, `submit_marked_after`, `submit_held`) are
  non-reentrant on the same lane even when `waits` is empty; do not submit to the same lane from
  inside its own submission closure.
- `VulkanStream` is `Send` and `!Sync` (single-owner submitter taking `&mut self`).
- Dropping `VulkanStream` or `VulkanQueue` never blocks on the device; pools with in-flight work
  are reclaimed non-blockingly by `VulkanGpu::poll_retirements`. Callers must let submitted work
  retire before dropping the last `Arc<VulkanGpu>` and `Arc<VulkanDevice>`.
- `VulkanGpu::poll_retirements`, `VulkanQueue::poll_retirements`, `RetireQueue`, and
  `CopyBackQueue` are lock-free, non-blocking, and safe inside a `HotScope`, suitable for
  `RetirePoolSpec::with_readiness`. `CopyBackProducer` is `Send` and `!Sync` (single-owner submitter).
- `MemoryBarrier`, `MemsetSpan`, `MemsetPlan`, and `VulkanArgsMode` are `Copy + Send + Sync`.
- `FillPatternLut`, `VulkanKernel`, `VulkanModule`, `VulkanSpecializationEntry`, and
  `VulkanKernelOptions` are `Send + Sync`; `VulkanGraph`, `VulkanSequence`, and `VulkanSeqEnqueue`
  are `Send` and `!Sync`.
- Dropping a `VulkanGraph` while replays are still in flight never blocks on the device; in-flight
  replay resources are reclaimed non-blockingly by `VulkanGpu::poll_retirements`.
- Dropping a `VulkanModule` or `VulkanKernel` while dispatches referencing it are still in flight
  is safe; active submissions retain the underlying compute pipeline until their timeline sequence
  retires.

## Modules, compute pipelines, and launches

- `VulkanModule::from_image(gpu, spirv)` loads precompiled SPIR-V binaries (no runtime shader
  compiler is bundled; `from_source` returns `Err(GpuError::Invalid)`). Use `validate_spirv` and
  `parse_compute_entry_points` to validate header/alignment/`SPIRV_MAGIC` (`0x07230203`) and
  extract unique `GLCompute` entry-point names.
- `VulkanModule::kernel(name)` creates a compute pipeline with default `VulkanKernelOptions`
  (`VulkanArgsMode::PushConstants`). Use `VulkanModule::kernel_vulkan(name, &options)` to select
  `VulkanArgsMode::IndirectBuffer`, validate `Launch::block` against `local_size`, or bind
  SPIR-V specialization constants (including `with_local_size_spec_ids`). `kernel_with` accepts
  only `KernelOptions::default()` and refuses CUDA-specific dynamic shared memory options.
- `LaneEnqueue::launch` validates geometry (`Launch::shared_bytes == 0`, `!Launch::programmatic`,
  positive grid/block within device limits, optional `local_size`) and arguments before recording,
  binds the pipeline only when changed (re-binding after `raw_stream()` lends the command buffer),
  and emits `vkCmdDispatch` with zero automatic barriers. Under `VulkanArgsMode::PushConstants`,
  `Args::bytes()` is zero-padded to a 4-byte multiple and pushed via `vkCmdPushConstants` (refusing
  sizes past `VulkanGpu::max_push_constants_size()` with `Err(GpuError::Args)`). Under
  `VulkanArgsMode::IndirectBuffer`, non-empty `Args::bytes()` is always copied into a lane
  `StagingRing` chunk and its 8-byte GPU virtual address is pushed via `vkCmdPushConstants`
  regardless of `max_push_constants_size` (refusing sizes past `StagingRingOptions::chunk_bytes`
  with `Err(GpuError::Args)`).

## Transfers and barriers

- Device addresses passed to `copy_to_device`, `copy_to_host`, `copy_on_device`,
  `copy_pitched_on_device`, and `memset` resolve against `VulkanDevice::device_buffers`; unknown or
  out-of-bounds ranges return `Err(GpuError::Invalid)`.
- Host pointers inside `VulkanPinnedHost` slabs transfer directly with zero staging allocation.
  Unpinned host pointers use a lazily created per-lane `StagingRing` sized by
  `VulkanGpuOptions::default_staging_options`: requests larger than the ring return
  `Err(GpuError::Invalid)`, transient exhaustion returns `Err(GpuError::Busy)` without leaking
  chunks, and `copy_to_host` completes its host-side copy before retirement or marker completion
  becomes visible (and discards pending copies without writing to `dst` on device loss or poison).
- Independent transfers and fills never insert automatic barriers; callers place explicit
  `barrier()` or `memory_barrier(...)` calls where a data dependency exists.

## Graphs and recurring sequences

- `Gpu::record` / `Gpu::record_on` run the `Sequence` closure once for real on the given streams
  or lanes and return a reusable `VulkanGraph` (`stream_count`, `pooled_instances`,
  `in_flight_instances`).
- Inside `Sequence::submit`, `VulkanSeqEnqueue` emits no automatic barriers between independent
  operations; callers place explicit `barrier()` or `memory_barrier(MemoryBarrier::...)` calls
  where needed. Same-stream `Sequence::order(s, s)` inserts a full memory barrier in place, while
  cross-stream `Sequence::order(after, before)` splits command buffers across streams and links
  them with timeline semaphores.
- `Gpu::fingerprint` computes a sequence's shape hash without touching the device. `Gpu::update`
  patches launch arguments in place (returning `Err(GpuError::ShapeChanged)` unchanged on any shape
  difference), `Gpu::unchanged` compares shape and arguments without mutating the graph, and
  `Gpu::rerecord` / `Gpu::rerecord_on` returns `Rerecorded::Updated` when the shape matches or
  `Rerecorded::Instantiated` when it changes.
- `Graph::replay` / `Graph::replay_on` supports back-to-back concurrent replays without waiting on
  the device and works directly with `GraphCache` and `SharedGraphCache` (under `LruEviction`,
  `LfuEviction`, or custom `EvictionPolicy`).

## Types

| Type | What it provides |
|---|---|
| [`VulkanGpu`](device.rs) / [`VulkanGpuOptions`](device.rs) | Opens or adopts a `VulkanDevice`, implements `Gpu`, exposes raw Vulkan handles (`raw_pipeline_cache`, `raw_pipeline_layout`, `max_push_constants_size`), `submit_gate`, and `fill_lut_buffer`, and polls live-lane retirements non-blockingly (`poll_retirements`). |
| [`VulkanModule`](module.rs) / [`VulkanKernel`](module.rs) | Precompiled SPIR-V shader module (`validate_spirv`, `parse_compute_entry_points`, `SPIRV_MAGIC`), compute pipeline options (`VulkanKernelOptions`, `VulkanArgsMode`, `VulkanSpecializationEntry`), and `VulkanKernel` (`raw_pipeline`, `raw_pipeline_layout`, `args_mode`, `local_size`). |
| [`VulkanQueue`](stream.rs) | Shared `Timeline` + `LaneControl` + `Lane` backed by a timeline `VkSemaphore`, reusable primary command buffers, a `CopyBackQueue`, and a `RetireQueue`. |
| [`VulkanStream`](stream.rs) | Single-owner `Stream` adding `Kept` retention and optional timestamp `VkQueryPool` spans (`span_begin`, `span_end`, `span_poll`, `span_cancel`). |
| [`VulkanEnqueue`](stream.rs) / [`VulkanLaneEnqueue`](stream.rs) | Submission handles implementing `launch`, `copy_to_device`, `copy_to_host`, `copy_on_device`, `copy_pitched_on_device`, `memset`, `raw_stream` lending `vk::CommandBuffer`, and explicit synchronization2 barriers (`barrier`, `memory_barrier`). |
| [`VulkanGraph`](graph.rs) / [`VulkanSequence`](graph.rs) / [`VulkanSeqEnqueue`](graph.rs) | Pre-recorded Vulkan graphs (`Graph`, `stream_count`, `pooled_instances`, `in_flight_instances`), multi-stream `Sequence` recording/probing/updating with `Sequence::order`, and `VulkanSeqEnqueue` (`memory_barrier`, `barrier`, launches, transfers, `memset`, `keep`). |
| [`CopyBackQueue`](transfer.rs) / [`FillPatternLut`](transfer.rs) / [`plan_memset`](transfer.rs) | Lock-free retirement-coupled host copy-back queue, immutable fill-pattern LUT buffer, and `memset` alignment split planner (`MemsetPlan`, `MemsetSpan`). |
| [`MemoryBarrier`](barrier.rs) / [`record_barrier`](barrier.rs) | Synchronization2 global memory barrier presets (`full`, `compute_to_compute`, `transfer_to_compute`, `compute_to_transfer`, `transfer_to_transfer`, `custom`) and `vkCmdPipelineBarrier2` dispatch. |
| [`RetireQueue`](retire.rs) / [`PendingRetire`](retire.rs) / [`RetireTarget`](retire.rs) | Lock-free timeline-indexed retirement queue with `drain_completed` and `fail_all`. |
| [`from_vulkan`](error.rs) / [`classify`](error.rs) / [`is_fault`](error.rs) | Vulkan error conversion and `VK_ERROR_DEVICE_LOST` sticky fault classification. |

## Example

```rust,no_run
use euhedral_gpu::vulkan::{MemoryBarrier, VulkanGpu, VulkanGpuOptions};
use euhedral_gpu::{Gpu, LaneEnqueue, Stream, StreamOptions};

let gpu = VulkanGpu::open(0, &VulkanGpuOptions::default())?;
let (lanes, mut streams) = gpu.open_lanes(&["compute", "copy"], StreamOptions::default())?;

streams[0].submit(|q| {
    q.barrier()?;
    q.memory_barrier(MemoryBarrier::compute_to_compute())
})?;
let done = streams[0].mark()?;
streams[1].await_marker(done)?;
streams[1].submit(|q| q.barrier())?;
let copy_done = streams[1].mark()?;

while !lanes.reached(copy_done) {
    gpu.poll_retirements();
}
assert!(lanes.reached(done));
# Ok::<(), euhedral_gpu::GpuError>(())
```
