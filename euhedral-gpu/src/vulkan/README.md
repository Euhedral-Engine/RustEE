# vulkan

Vulkan 1.2+ GPU backend (feature `vulkan`) built on `euhedral-memory`'s dynamically loaded
`VulkanDevice`. Requires no build-time Vulkan SDK link dependency.

## Thread safety

- `VulkanGpu` and `VulkanQueue` are `Send + Sync`. Multiple lanes may share one physical
  `vk::Queue`; each physical queue serializes `vkQueueSubmit2` through its own `SubmitGate`.
- `VulkanStream` is `Send` and `!Sync` (single-owner submitter taking `&mut self`). Dropping a
  stream waits for its submitted work to retire and destroys its timestamp query pool; drop on a
  shutdown path rather than inside a lattice frame.
- `VulkanGpu::poll_retirements` and `VulkanQueue::poll_retirements` are lock-free and safe inside a
  `HotScope`, suitable for `RetirePoolSpec::with_readiness`.
- `RetireQueue` is `Send + Sync`, lock-free, and safe inside a `HotScope`.
- `MemoryBarrier` is `Copy + Send + Sync`.
- `VulkanKernel` and `VulkanModule` are `Send + Sync`; `VulkanGraph` is `Send` and `!Sync`.

## Types

| Type | What it provides |
|---|---|
| [`VulkanGpu`](device.rs) / [`VulkanGpuOptions`](device.rs) | Opens or adopts a `VulkanDevice`, implements `Gpu`, exposes raw Vulkan handles, and polls live-lane retirements non-blockingly (`poll_retirements`). |
| [`VulkanQueue`](stream.rs) | Shared `Timeline` + `LaneControl` + `Lane` backed by a timeline `VkSemaphore`, reusable primary command buffers, and a `RetireQueue`. |
| [`VulkanStream`](stream.rs) | Single-owner `Stream` adding `Kept` retention and optional timestamp `VkQueryPool` spans (`span_begin`, `span_end`, `span_poll`, `span_cancel`). |
| [`VulkanEnqueue`](stream.rs) / [`VulkanLaneEnqueue`](stream.rs) | Submission handles lending the recording `vk::CommandBuffer` via `LaneStream::raw_stream` and emitting synchronization2 barriers via `barrier()` and `memory_barrier()`. |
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

streams[1].quiesce();
assert!(lanes.reached(done));
# Ok::<(), euhedral_gpu::GpuError>(())
```
