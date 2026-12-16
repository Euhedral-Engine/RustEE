//! Configuration, queried device metadata, and raw-handle adoption inputs for [`VulkanDevice`](super::VulkanDevice).

use std::ffi::CString;
use std::fmt;

use ash::vk;

use super::error::VulkanError;

/// Options for opening a [`VulkanDevice`](super::VulkanDevice).
///
/// Defaults request one compute queue, zero dedicated transfer queues, no extra extensions, and
/// no custom application name. Callers validate at entry via [`VulkanDeviceOptions::validate`] or
/// [`VulkanDevice::open`](super::VulkanDevice::open).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VulkanDeviceOptions {
    /// Number of compute queues to request (clamped to the selected family's `queue_count`; must be `>= 1`).
    pub compute_queues: u32,
    /// Number of transfer queues to request (`0` skips transfer queue creation; clamped to available count).
    pub transfer_queues: u32,
    /// Additional instance extensions required by the caller.
    pub extra_instance_extensions: Vec<CString>,
    /// Additional device extensions required by the caller.
    pub extra_device_extensions: Vec<CString>,
    /// Optional Vulkan application name passed in `VkApplicationInfo`.
    pub application_name: Option<CString>,
}

impl Default for VulkanDeviceOptions {
    fn default() -> Self {
        Self {
            compute_queues: 1,
            transfer_queues: 0,
            extra_instance_extensions: Vec::new(),
            extra_device_extensions: Vec::new(),
            application_name: None,
        }
    }
}

impl VulkanDeviceOptions {
    /// Sets the requested compute queue count (`>= 1`).
    pub fn with_compute_queues(mut self, count: u32) -> Self {
        self.compute_queues = count;
        self
    }

    /// Sets the requested transfer queue count (`0` disables transfer queue creation).
    pub fn with_transfer_queues(mut self, count: u32) -> Self {
        self.transfer_queues = count;
        self
    }

    /// Appends a required Vulkan instance extension name.
    pub fn with_instance_extension(mut self, extension: CString) -> Self {
        self.extra_instance_extensions.push(extension);
        self
    }

    /// Appends a required Vulkan device extension name.
    pub fn with_device_extension(mut self, extension: CString) -> Self {
        self.extra_device_extensions.push(extension);
        self
    }

    /// Sets the Vulkan application name passed to `VkApplicationInfo`.
    pub fn with_application_name(mut self, name: CString) -> Self {
        self.application_name = Some(name);
        self
    }

    /// Validates options at entry, returning [`VulkanError::Invalid`] on out-of-range settings.
    pub fn validate(&self) -> Result<(), VulkanError> {
        if self.compute_queues == 0 {
            return Err(VulkanError::Invalid(format!(
                "compute_queues must be >= 1, got {}",
                self.compute_queues
            )));
        }
        Ok(())
    }
}

/// Summary of one Vulkan queue family reported by a physical device.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VulkanQueueFamily {
    pub family_index: u32,
    pub queue_count: u32,
    pub flags: vk::QueueFlags,
    pub timestamp_valid_bits: u32,
}

/// Optional and core-vs-extension feature availability enabled on a [`VulkanDevice`](super::VulkanDevice).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct VulkanFeatureSupport {
    /// `VK_KHR_external_memory_fd` is enabled (Unix).
    pub external_memory_fd: bool,
    /// `VK_KHR_external_memory_win32` is enabled (Windows).
    pub external_memory_win32: bool,
    /// `maintenance4` is enabled (core in Vulkan 1.3 or via `VK_KHR_maintenance4` on Vulkan 1.2).
    pub maintenance4: bool,
    /// `synchronization2` comes from Vulkan 1.3 core (`true`) rather than `VK_KHR_synchronization2` (`false`).
    pub synchronization2_core: bool,
}

/// One memory type entry from `VkPhysicalDeviceMemoryProperties`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VulkanMemoryType {
    pub index: u32,
    pub heap_index: u32,
    pub property_flags: vk::MemoryPropertyFlags,
}

/// One memory heap entry from `VkPhysicalDeviceMemoryProperties`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VulkanMemoryHeap {
    pub index: u32,
    pub size: u64,
    pub flags: vk::MemoryHeapFlags,
}

/// Immutable physical device limits, memory layout, and feature flags queried at device construction.
#[derive(Clone, Debug, PartialEq)]
pub struct VulkanDeviceProperties {
    pub device_name: String,
    pub api_version: u32,
    pub vendor_id: u32,
    pub device_id: u32,
    pub max_push_constants_size: u32,
    pub timestamp_period: f32,
    pub max_compute_shared_memory_size: u32,
    pub max_compute_work_group_invocations: u32,
    pub max_compute_work_group_size: [u32; 3],
    pub max_compute_work_group_count: [u32; 3],
    pub subgroup_size: u32,
    pub memory_types: Vec<VulkanMemoryType>,
    pub memory_heaps: Vec<VulkanMemoryHeap>,
    pub features: VulkanFeatureSupport,
}

impl VulkanDeviceProperties {
    /// Selects a memory type index whose bit is set in `type_bits` and whose flags contain `required`.
    ///
    /// Among matching types, prefers one containing all of `required | preferred` (falling back to the
    /// highest number of matching `preferred` flags, breaking ties by lowest index). Returns `None` if
    /// no memory type satisfies `type_bits` and `required`.
    pub fn find_memory_type(
        &self,
        type_bits: u32,
        required: vk::MemoryPropertyFlags,
        preferred: vk::MemoryPropertyFlags,
    ) -> Option<u32> {
        let target = required | preferred;
        let mut best: Option<(u32, u32)> = None;
        for mt in &self.memory_types {
            if mt.index >= 32 || (type_bits & (1u32 << mt.index)) == 0 {
                continue;
            }
            if !mt.property_flags.contains(required) {
                continue;
            }
            if mt.property_flags.contains(target) {
                return Some(mt.index);
            }
            let score = (mt.property_flags & preferred).as_raw().count_ones();
            if best.is_none_or(|(_, best_score)| score > best_score) {
                best = Some((mt.index, score));
            }
        }
        best.map(|(index, _)| index)
    }
}

/// Caller-owned Vulkan handles adopted by [`VulkanDevice::from_raw`](super::VulkanDevice::from_raw).
///
/// Adopted handles are never destroyed when the resulting `VulkanDevice` drops.
pub struct VulkanRawDevice {
    pub entry: ash::Entry,
    pub instance: ash::Instance,
    pub physical_device: vk::PhysicalDevice,
    pub device: ash::Device,
    pub compute_family: u32,
    pub compute_queues: Vec<vk::Queue>,
    pub transfer_family: Option<u32>,
    pub transfer_queues: Vec<vk::Queue>,
    pub features: VulkanFeatureSupport,
}

impl fmt::Debug for VulkanRawDevice {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VulkanRawDevice")
            .field("instance", &self.instance.handle())
            .field("physical_device", &self.physical_device)
            .field("device", &self.device.handle())
            .field("compute_family", &self.compute_family)
            .field("compute_queues", &self.compute_queues)
            .field("transfer_family", &self.transfer_family)
            .field("transfer_queues", &self.transfer_queues)
            .field("features", &self.features)
            .finish()
    }
}

/// Queue family and queue count selection derived from physical device families and options.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct QueueSelection {
    pub compute_family: u32,
    pub compute_count: u32,
    pub transfer_family: Option<u32>,
    pub transfer_count: u32,
}

/// Chooses the compute family (and optional transfer family) from `families` for `options`.
pub(crate) fn select_queue_families(
    families: &[VulkanQueueFamily],
    options: &VulkanDeviceOptions,
) -> Result<QueueSelection, VulkanError> {
    options.validate()?;

    // Prefer dedicated compute (no GRAPHICS), then meeting requested count, then largest count, then lowest index.
    let compute = families
        .iter()
        .filter(|f| f.queue_count > 0 && f.flags.contains(vk::QueueFlags::COMPUTE))
        .max_by_key(|f| {
            let dedicated = !f.flags.contains(vk::QueueFlags::GRAPHICS);
            let enough = f.queue_count >= options.compute_queues;
            (
                dedicated,
                enough,
                f.queue_count,
                std::cmp::Reverse(f.family_index),
            )
        })
        .ok_or_else(|| VulkanError::Unsupported("no compute-capable queue family found".into()))?;

    let compute_family = compute.family_index;
    let compute_count = options.compute_queues.min(compute.queue_count);

    if options.transfer_queues == 0 {
        return Ok(QueueSelection {
            compute_family,
            compute_count,
            transfer_family: None,
            transfer_count: 0,
        });
    }

    // Prefer a distinct dedicated transfer-only family, then another transfer-capable family.
    let transfer_capable =
        vk::QueueFlags::TRANSFER | vk::QueueFlags::COMPUTE | vk::QueueFlags::GRAPHICS;
    let other_transfer = families
        .iter()
        .filter(|f| {
            f.family_index != compute_family
                && f.queue_count > 0
                && f.flags.intersects(transfer_capable)
        })
        .max_by_key(|f| {
            let dedicated = f.flags.contains(vk::QueueFlags::TRANSFER)
                && !f.flags.contains(vk::QueueFlags::GRAPHICS)
                && !f.flags.contains(vk::QueueFlags::COMPUTE);
            let enough = f.queue_count >= options.transfer_queues;
            (
                dedicated,
                enough,
                f.queue_count,
                std::cmp::Reverse(f.family_index),
            )
        });

    if let Some(tf) = other_transfer {
        return Ok(QueueSelection {
            compute_family,
            compute_count,
            transfer_family: Some(tf.family_index),
            transfer_count: options.transfer_queues.min(tf.queue_count),
        });
    }

    // Fall back to spare distinct queues on the compute family if no second family exists.
    let spare = compute.queue_count.saturating_sub(compute_count);
    if spare > 0 {
        Ok(QueueSelection {
            compute_family,
            compute_count,
            transfer_family: Some(compute_family),
            transfer_count: options.transfer_queues.min(spare),
        })
    } else {
        Ok(QueueSelection {
            compute_family,
            compute_count,
            transfer_family: None,
            transfer_count: 0,
        })
    }
}

#[cfg(test)]
#[path = "../../tests/unit/vulkan/options.rs"]
mod tests;
