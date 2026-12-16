//! Dynamically loaded Vulkan 1.2+ device lifecycle, feature/queue discovery, and raw-handle adoption
//! (feature `vulkan`).
//!
//! Vulkan is loaded at run time through `ash::Entry::load`, so building needs no Vulkan SDK link
//! dependency and machines without a Vulkan loader fail cleanly with [`VulkanError::Load`].
//!
//! - [`VulkanDevice`]: opens a Vulkan 1.2+ physical device with required baseline features
//!   (`bufferDeviceAddress`, `timelineSemaphore`, `scalarBlockLayout`, `synchronization2`),
//!   discovers compute and optional transfer queues, or adopts caller-owned handles via
//!   [`VulkanDevice::from_raw`].
//! - [`VulkanDeviceOptions`], [`VulkanDeviceProperties`], [`VulkanFeatureSupport`],
//!   [`VulkanQueueFamily`], [`VulkanQueueSelection`], [`select_queue_families`],
//!   [`VulkanMemoryType`], [`VulkanMemoryHeap`], [`VulkanRawDevice`]: configuration, immutable
//!   queried device metadata, queue selection, and raw-handle adoption inputs.
//! - [`VulkanError`]: error classification for dynamic load, API calls, device lookup, unsupported
//!   capabilities, and invalid caller inputs.

pub mod device;
pub mod error;
pub mod options;

pub use ash;
pub use ash::vk;
pub use device::VulkanDevice;
pub use error::{VulkanError, classify};
pub use options::{
    VulkanDeviceOptions, VulkanDeviceProperties, VulkanFeatureSupport, VulkanMemoryHeap,
    VulkanMemoryType, VulkanQueueFamily, VulkanQueueSelection, VulkanRawDevice,
    select_queue_families,
};

/// Compiles the examples in the module README as doctests.
#[cfg(doctest)]
#[doc = include_str!("README.md")]
struct ReadmeDoctests;
