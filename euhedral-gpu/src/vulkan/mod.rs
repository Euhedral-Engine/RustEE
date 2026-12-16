//! Dynamically loaded Vulkan 1.2+ backend (feature `vulkan`).
//!
//! Wraps `euhedral-memory`'s [`VulkanDevice`](euhedral_memory::vulkan::VulkanDevice), mapping each
//! lane to a command pool, reusable primary command buffers, a Vulkan timeline `VkSemaphore`, and
//! a lock-free [`RetireQueue`].

pub mod barrier;
pub mod device;
pub mod error;
pub mod graph;
pub mod module;
pub mod retire;
pub mod stream;
pub mod transfer;

pub use barrier::{MemoryBarrier, record_barrier};
pub use device::{DEFAULT_INITIAL_COMMAND_BUFFERS_PER_LANE, VulkanGpu, VulkanGpuOptions};
pub use error::{FAULT_CALL, classify, from_vulkan, is_fault};
pub use euhedral_memory::vulkan::vk;
pub use graph::{VulkanGraph, VulkanSeqEnqueue, VulkanSequence};
pub use module::{
    SPIRV_MAGIC, VulkanArgsMode, VulkanKernel, VulkanKernelOptions, VulkanModule,
    VulkanSpecializationEntry, parse_compute_entry_points, validate_spirv,
};
pub use retire::{PendingRetire, RetireQueue, RetireTarget};
pub use stream::{VulkanEnqueue, VulkanLaneEnqueue, VulkanQueue, VulkanStream};
pub use transfer::{
    COPY_REGION_BATCH, CopyBackChunk, CopyBackProducer, CopyBackQueue, CopyBackSource,
    FILL_PATTERN_LUT_BYTES, FillPatternLut, MemsetPlan, MemsetSpan, PendingCopyBack, plan_memset,
};

/// Compiles the examples in the module README as doctests.
#[cfg(doctest)]
#[doc = include_str!("README.md")]
struct ReadmeDoctests;

#[cfg(test)]
#[path = "../../tests/unit/vulkan/mod.rs"]
mod tests;
