# vulkan

Dynamically loaded Vulkan 1.2+ device lifecycle, buffer lookup tables, slab allocation backends,
external memory import, and host staging rings (feature `vulkan`). No Vulkan SDK is required at
build time.

## Thread safety

- `VulkanDevice` is `Send + Sync`. Handle, queue, property, and buffer-table accessors are
  lock-free; cold lifecycle calls (`device_count`, `open`, and owned `Drop`) serialize
  process-wide. Individual `vk::Queue` submissions require external synchronization per the Vulkan
  specification. Open one `Arc<VulkanDevice>` per physical device and share it across threads,
  retiring submitted work before dropping the last handle. Owned devices destroy their `VkDevice`
  (and any dedicated `VkInstance`) directly on drop without device-idle waits; adopted devices
  created with `VulkanDevice::from_raw` never destroy caller-owned handles.
- `BufferTable` is `Send + Sync`: `lookup` is lock-free and safe inside a `HotScope`, while
  `insert` and `remove` are cold-path operations.
- `VulkanDeviceMemory` and `VulkanPinnedHost` are `Send + Sync`: steady-state pooled reuse and
  frees are lock-free; cold slab allocation, dedicated oversized allocation/free, `trim`, and
  `Drop` serialize on cold locks.
- `ExternalVulkanBuffer` and `ExportableVulkanTimelineSemaphore` are `Send + Sync`; callers
  retire GPU work referencing them before dropping them.
- `StagingRing` is `Send + Sync` (all mutating operations require `&mut self`) and `StagingChunk`
  is `Send` and `!Sync`. Dropping a ring while a chunk is still held keeps the mapping alive until
  the chunk drops; callers retire GPU transfers before dropping the ring and held chunks.

## Types

| Type | What it provides |
|---|---|
| [`VulkanDevice`](device.rs) | Opens a Vulkan 1.2+ device (`open`, `device_count`), adopts caller-owned handles (`from_raw`), and exposes raw handles, queues, properties, `find_memory_type`, `device_buffers`, and `host_buffers`. |
| [`VulkanDeviceOptions`](options.rs) | Configurable queue counts, buffer table capacity, optional application name, and extra instance/device extensions. |
| [`VulkanDeviceProperties`](options.rs) | Immutable queried device limits, subgroup size, memory types/heaps, feature flags, and `find_memory_type`. |
| [`VulkanFeatureSupport`](options.rs) | Reports enabled `external_memory_fd`, `external_memory_win32`, `external_semaphore_fd`, `external_semaphore_win32`, `maintenance4`, and `synchronization2_core`. |
| [`VulkanQueueFamily`](options.rs) / [`VulkanQueueSelection`](options.rs) | Queue family descriptor and compute/transfer queue selection (`select_queue_families`). |
| [`VulkanMemoryType`](options.rs) / [`VulkanMemoryHeap`](options.rs) | Memory type and heap descriptors from `VkPhysicalDeviceMemoryProperties`. |
| [`VulkanRawDevice`](options.rs) | Caller-owned handles passed to `VulkanDevice::from_raw`. |
| [`BufferTable`](table.rs) / [`BufferRegion`](table.rs) | Fixed-capacity address-to-`VkBuffer` region table with lock-free `lookup` and cold `insert`/`remove`. |
| [`VulkanDeviceMemory`](alloc.rs) / [`VulkanPinnedHost`](alloc.rs) / [`VulkanMemoryOptions`](alloc.rs) | `Backend` implementations for device-local and persistently mapped pinned-host memory, registered in `VulkanDevice` buffer tables. |
| [`ExternalVulkanBuffer`](external.rs) / [`ExportableVulkanTimelineSemaphore`](external.rs) / [`ShareableHandle`](external.rs) / [`import_external_memory`](external.rs) | Cross-API opaque memory import (`VK_KHR_external_memory_fd` on Unix, `VK_KHR_external_memory_win32` on Windows), registered in `device_buffers`, and exportable timeline semaphores (`VK_KHR_external_semaphore_fd` / `VK_KHR_external_semaphore_win32`). |
| [`StagingRing`](staging.rs) / [`StagingRingOptions`](staging.rs) / [`StagingChunk`](staging.rs) | Single-owner host-visible staging ring with non-blocking `try_acquire`, `release_now`, `release_on_retire`, `reclaim`, and `reclaim_from_semaphore`. |
| [`VulkanError`](error.rs) | Load, Vulkan API call, missing device, unsupported capability, and invalid argument errors, plus `classify` and `is_device_lost`. |

## Example

```rust,no_run
use std::sync::Arc;

use euhedral_memory::{Backend, LocationId};
use euhedral_memory::vulkan::{
    StagingRing, StagingRingOptions, VulkanDevice, VulkanDeviceMemory, VulkanDeviceOptions,
    VulkanMemoryOptions,
};

let device = VulkanDevice::open(0, &VulkanDeviceOptions::default())?;
let mem = VulkanDeviceMemory::new(
    Arc::clone(&device),
    LocationId(0),
    VulkanMemoryOptions::default(),
)?;
let block = mem.alloc(4096).expect("allocate device block");
let _region = device.device_buffers().lookup(block.addr, block.bytes);
// SAFETY: block came from `mem` and was not submitted to the device.
unsafe { mem.free(block) };

let mut ring = StagingRing::new(Arc::clone(&device), StagingRingOptions::default())?;
if let Some(mut chunk) = ring.try_acquire() {
    chunk.as_mut_slice()[0] = 42;
    let _ = ring.release_now(chunk);
}
# Ok::<(), euhedral_memory::vulkan::VulkanError>(())
```
