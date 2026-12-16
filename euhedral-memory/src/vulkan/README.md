# vulkan

Dynamically loaded Vulkan 1.2+ device lifecycle, feature and queue discovery, memory-type selection,
and raw-handle adoption (feature `vulkan`). No Vulkan SDK is required at build time.

Thread safety: `VulkanDevice` is `Send + Sync` for reading immutable device properties and accessing
handles. Individual `vk::Queue` submissions require external synchronization per the Vulkan
specification. Owned devices destroy their `VkDevice` and `VkInstance` directly on drop without
blocking waits; callers retire submitted work before dropping the last `Arc<VulkanDevice>`. Adopted
devices created with `VulkanDevice::from_raw` never destroy caller-owned handles.

## Types

| Type | What it provides |
|---|---|
| [`VulkanDevice`](device.rs) | Opens a Vulkan 1.2+ device (`open`, `device_count`), adopts caller-owned handles (`from_raw`), and exposes raw handles, queues, properties, and `find_memory_type`. |
| [`VulkanDeviceOptions`](options.rs) | Configurable queue counts, optional application name, and extra instance/device extensions. |
| [`VulkanDeviceProperties`](options.rs) | Immutable queried device limits, subgroup size, memory types/heaps, feature flags, and `find_memory_type`. |
| [`VulkanFeatureSupport`](options.rs) | Reports enabled `external_memory_fd`, `external_memory_win32`, `maintenance4`, and `synchronization2_core`. |
| [`VulkanQueueFamily`](options.rs) / [`VulkanQueueSelection`](options.rs) | Queue family descriptor and compute/transfer queue selection (`select_queue_families`). |
| [`VulkanMemoryType`](options.rs) / [`VulkanMemoryHeap`](options.rs) | Memory type and heap descriptors from `VkPhysicalDeviceMemoryProperties`. |
| [`VulkanRawDevice`](options.rs) | Caller-owned handles passed to `VulkanDevice::from_raw`. |
| [`VulkanError`](error.rs) | Load, Vulkan API call, missing device, unsupported capability, and invalid argument errors, plus `classify` and `is_device_lost`. |

## Example

```rust,no_run
use euhedral_memory::vulkan::{vk, VulkanDevice, VulkanDeviceOptions};

let options = VulkanDeviceOptions::default()
    .with_compute_queues(1)
    .with_transfer_queues(1);
let device = VulkanDevice::open(0, &options)?;
let _queue = device.compute_queue(0).expect("at least one compute queue");
let _device_local = device.find_memory_type(
    u32::MAX,
    vk::MemoryPropertyFlags::DEVICE_LOCAL,
    vk::MemoryPropertyFlags::empty(),
);
# Ok::<(), euhedral_memory::vulkan::VulkanError>(())
```
