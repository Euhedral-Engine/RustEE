//! Dynamically loaded Vulkan 1.2+ device lifecycle, lock-free buffer tables, slab allocators,
//! external memory import, and host staging rings (feature `vulkan`).
//!
//! Vulkan is loaded at run time through `ash::Entry::load`, so building needs no Vulkan SDK link
//! dependency and machines without a Vulkan loader fail cleanly with [`VulkanError::Load`].
//!
//! - [`VulkanDevice`]: opens a Vulkan 1.2+ physical device with required baseline features
//!   (`bufferDeviceAddress`, `timelineSemaphore`, `scalarBlockLayout`, `synchronization2`),
//!   discovers compute and optional transfer queues, owns lock-free device and host
//!   [`BufferTable`]s, or adopts caller-owned handles via [`VulkanDevice::from_raw`].
//! - [`BufferTable`] / [`BufferRegion`]: fixed-capacity address-to-`VkBuffer` region lookup table
//!   with a lock-free, zero-atomic-write read path safe inside `HotScope`.
//! - [`VulkanDeviceMemory`] / [`VulkanPinnedHost`] / [`VulkanMemoryOptions`]: [`Backend`](crate::Backend)
//!   implementations backed by `VkBuffer` slabs and lock-free power-of-two size-class reuse.
//! - [`ExternalVulkanBuffer`] / [`ExportableVulkanTimelineSemaphore`] / [`ShareableHandle`] /
//!   [`import_external_memory`]: cross-API opaque memory import (`VK_KHR_external_memory_fd` on
//!   Unix, `VK_KHR_external_memory_win32` on Windows) and exportable timeline semaphores
//!   (`VK_KHR_external_semaphore_fd` on Unix, `VK_KHR_external_semaphore_win32` on Windows).
//! - [`StagingRing`] / [`StagingRingOptions`] / [`StagingChunk`]: single-owner persistently mapped
//!   host staging ring backed by `PlainQueue` with non-blocking timeline semaphore reclamation.
//! - [`VulkanDeviceOptions`], [`VulkanDeviceProperties`], [`VulkanFeatureSupport`],
//!   [`VulkanQueueFamily`], [`VulkanQueueSelection`], [`select_queue_families`],
//!   [`VulkanMemoryType`], [`VulkanMemoryHeap`], [`VulkanRawDevice`]: configuration, immutable
//!   queried device metadata, queue selection, and raw-handle adoption inputs.
//! - [`VulkanError`]: error classification for dynamic load, API calls, device lookup, unsupported
//!   capabilities, and invalid caller inputs.

pub mod alloc;
pub mod device;
pub mod error;
pub mod external;
pub mod options;
pub mod staging;
pub mod table;

pub use alloc::{
    DEFAULT_ALIGNMENT, DEFAULT_MAX_CACHED_BYTES, DEFAULT_SLAB_BYTES, VulkanDeviceMemory,
    VulkanMemoryOptions, VulkanPinnedHost,
};
pub use ash;
pub use ash::vk;
pub use device::VulkanDevice;
pub use error::{VulkanError, classify};
pub use external::{
    ExportableVulkanTimelineSemaphore, ExternalVulkanBuffer, ShareableHandle,
    import_external_memory,
};
pub use options::{
    DEFAULT_BUFFER_TABLE_CAPACITY, VulkanDeviceOptions, VulkanDeviceProperties,
    VulkanFeatureSupport, VulkanMemoryHeap, VulkanMemoryType, VulkanQueueFamily,
    VulkanQueueSelection, VulkanRawDevice, select_queue_families,
};
pub use staging::{
    DEFAULT_STAGING_CHUNK_BYTES, DEFAULT_STAGING_CHUNK_COUNT, StagingChunk, StagingRing,
    StagingRingOptions,
};
pub use table::{BufferRegion, BufferTable};

/// Compiles the examples in the module README as doctests.
#[cfg(doctest)]
#[doc = include_str!("README.md")]
struct ReadmeDoctests;
