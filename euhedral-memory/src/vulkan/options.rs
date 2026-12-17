//! Configuration, queried device metadata, and raw-handle adoption inputs for [`VulkanDevice`](super::VulkanDevice).

use std::cmp::Reverse;
use std::ffi::CString;
use std::fmt;

use ash::vk;

use super::error::VulkanError;

/// Default capacity for each [`BufferTable`](super::BufferTable) owned by [`VulkanDevice`](super::VulkanDevice).
pub const DEFAULT_BUFFER_TABLE_CAPACITY: usize = 4096;

/// Options for opening a [`VulkanDevice`](super::VulkanDevice).
///
/// Defaults request one compute queue, zero dedicated transfer queues, a 4096-entry buffer table
/// capacity, no extra extensions, and no custom application name. Callers validate at entry via
/// [`VulkanDeviceOptions::validate`] or [`VulkanDevice::open`](super::VulkanDevice::open).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VulkanDeviceOptions {
    /// Number of compute queues to request (clamped to the selected family's `queue_count`; must be `>= 1`).
    pub compute_queues: u32,
    /// Number of transfer queues to request (`0` skips transfer queue creation; clamped to available count).
    pub transfer_queues: u32,
    /// Fixed slot capacity for each device and host [`BufferTable`](super::BufferTable) (`>= 1`).
    pub buffer_table_capacity: usize,
    /// Additional instance extensions required by the caller.
    pub extra_instance_extensions: Vec<CString>,
    /// Additional device extensions required by the caller.
    pub extra_device_extensions: Vec<CString>,
    /// Optional Vulkan application name passed in `VkApplicationInfo`.
    ///
    /// On default opens (empty `extra_instance_extensions`), applies only when first initializing
    /// the shared process-wide `VkInstance` and is ignored once initialized (including if
    /// [`VulkanDevice::device_count`](super::VulkanDevice::device_count) ran first). Non-empty
    /// `extra_instance_extensions` creates a dedicated instance using this name.
    pub application_name: Option<CString>,
}

impl Default for VulkanDeviceOptions {
    fn default() -> Self {
        Self {
            compute_queues: 1,
            transfer_queues: 0,
            buffer_table_capacity: DEFAULT_BUFFER_TABLE_CAPACITY,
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

    /// Sets the fixed slot capacity for each [`BufferTable`](super::BufferTable) on the device (`>= 1`).
    pub fn with_buffer_table_capacity(mut self, capacity: usize) -> Self {
        self.buffer_table_capacity = capacity;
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
    ///
    /// On default opens (empty `extra_instance_extensions`), applies only when first initializing
    /// the shared process-wide `VkInstance` and is ignored once initialized (including if
    /// [`VulkanDevice::device_count`](super::VulkanDevice::device_count) ran first). Non-empty
    /// `extra_instance_extensions` creates a dedicated instance using this name.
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
        if self.buffer_table_capacity == 0 {
            return Err(VulkanError::Invalid(format!(
                "buffer_table_capacity must be >= 1, got {}",
                self.buffer_table_capacity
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
    /// `VK_KHR_external_semaphore_fd` is enabled (Unix).
    pub external_semaphore_fd: bool,
    /// `VK_KHR_external_semaphore_win32` is enabled (Windows).
    pub external_semaphore_win32: bool,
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
    pub min_memory_map_alignment: u64,
    pub memory_types: Vec<VulkanMemoryType>,
    pub memory_heaps: Vec<VulkanMemoryHeap>,
    pub features: VulkanFeatureSupport,
}

impl VulkanDeviceProperties {
    /// Selects a memory type index whose bit is set in `type_bits` and whose flags contain `required`.
    ///
    /// Among matching types, prefers one containing all of `required | preferred` (falling back to the
    /// highest number of matching `preferred` flags, breaking ties by lowest `index` regardless of slice
    /// order). Returns `None` if no memory type satisfies `type_bits` and `required`.
    pub fn find_memory_type(
        &self,
        type_bits: u32,
        required: vk::MemoryPropertyFlags,
        preferred: vk::MemoryPropertyFlags,
    ) -> Option<u32> {
        let target = required | preferred;
        self.memory_types
            .iter()
            .filter(|mt| {
                mt.index < 32
                    && (type_bits & (1u32 << mt.index)) != 0
                    && mt.property_flags.contains(required)
            })
            .max_by_key(|mt| {
                let full = mt.property_flags.contains(target);
                let score = (mt.property_flags & preferred).as_raw().count_ones();
                (full, score, Reverse(mt.index))
            })
            .map(|mt| mt.index)
    }
}

/// Caller-owned Vulkan handles adopted by [`VulkanDevice::from_raw`](super::VulkanDevice::from_raw).
///
/// Adopted handles are never destroyed when the resulting `VulkanDevice` drops.
///
/// Queue indexing contract: `compute_queues` holds queues `0..compute_queues.len()` of
/// `compute_family`. When `transfer_family` is `Some(tf)` with `tf != compute_family`,
/// `transfer_queues` holds queues `0..transfer_queues.len()` of `tf`. When
/// `transfer_family == Some(compute_family)`, `transfer_queues` must hold consecutive distinct
/// queues immediately following `compute_queues` (indices
/// `compute_queues.len()..compute_queues.len() + transfer_queues.len()`) so
/// [`VulkanDevice::raw_queue`](super::VulkanDevice::raw_queue) resolves each queue index cleanly.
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
    /// Optional fixed slot capacity for each device and host [`BufferTable`](super::BufferTable).
    /// `None` uses [`DEFAULT_BUFFER_TABLE_CAPACITY`]; `Some(0)` is rejected with
    /// [`VulkanError::Invalid`].
    pub buffer_table_capacity: Option<usize>,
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
            .field("buffer_table_capacity", &self.buffer_table_capacity)
            .finish()
    }
}

/// Queue family and queue count selection derived from physical device families and options.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VulkanQueueSelection {
    pub compute_family: u32,
    pub compute_count: u32,
    pub transfer_family: Option<u32>,
    pub transfer_count: u32,
}

/// Chooses the compute family (and optional transfer family) from `families` for `options`.
///
/// Prefers a dedicated compute family (no `GRAPHICS` flag) over a graphics+compute fallback, and
/// when `options.transfer_queues > 0` prefers a dedicated transfer-only family over another
/// transfer-capable family or spare distinct queues on the compute family. Returns
/// [`VulkanError::Invalid`] if `options` is invalid or [`VulkanError::Unsupported`] if no
/// compute-capable queue family exists.
pub fn select_queue_families(
    families: &[VulkanQueueFamily],
    options: &VulkanDeviceOptions,
) -> Result<VulkanQueueSelection, VulkanError> {
    options.validate()?;

    // Prefer dedicated compute (no GRAPHICS), then meeting requested count, then largest count, then lowest index.
    let compute = families
        .iter()
        .filter(|f| f.queue_count > 0 && f.flags.contains(vk::QueueFlags::COMPUTE))
        .max_by_key(|f| {
            let dedicated = !f.flags.contains(vk::QueueFlags::GRAPHICS);
            let enough = f.queue_count >= options.compute_queues;
            (dedicated, enough, f.queue_count, Reverse(f.family_index))
        })
        .ok_or_else(|| VulkanError::Unsupported("no compute-capable queue family found".into()))?;

    let compute_family = compute.family_index;
    let compute_count = options.compute_queues.min(compute.queue_count);

    if options.transfer_queues == 0 {
        return Ok(VulkanQueueSelection {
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
            (dedicated, enough, f.queue_count, Reverse(f.family_index))
        });

    if let Some(tf) = other_transfer {
        return Ok(VulkanQueueSelection {
            compute_family,
            compute_count,
            transfer_family: Some(tf.family_index),
            transfer_count: options.transfer_queues.min(tf.queue_count),
        });
    }

    // Fall back to spare distinct queues on the compute family if no second family exists.
    let spare = compute.queue_count.saturating_sub(compute_count);
    if spare > 0 {
        Ok(VulkanQueueSelection {
            compute_family,
            compute_count,
            transfer_family: Some(compute_family),
            transfer_count: options.transfer_queues.min(spare),
        })
    } else {
        Ok(VulkanQueueSelection {
            compute_family,
            compute_count,
            transfer_family: None,
            transfer_count: 0,
        })
    }
}

/// Validates caller-supplied compute and transfer queue families and counts against `families`.
pub(crate) fn validate_raw_queue_families(
    families: &[VulkanQueueFamily],
    compute_family: u32,
    compute_queue_count: usize,
    transfer_family: Option<u32>,
    transfer_queue_count: usize,
) -> Result<(), VulkanError> {
    let compute = families
        .iter()
        .find(|f| f.family_index == compute_family)
        .ok_or_else(|| {
            VulkanError::Invalid(format!(
                "compute_family {compute_family} out of range (device has {} queue families)",
                families.len()
            ))
        })?;
    if !compute.flags.contains(vk::QueueFlags::COMPUTE) {
        return Err(VulkanError::Invalid(format!(
            "compute_family {compute_family} lacks COMPUTE flag (flags: {:?})",
            compute.flags
        )));
    }
    if compute_queue_count > compute.queue_count as usize {
        return Err(VulkanError::Invalid(format!(
            "compute_queues length {compute_queue_count} exceeds compute_family {compute_family} queue_count {}",
            compute.queue_count
        )));
    }

    if let Some(tf) = transfer_family {
        let transfer = families
            .iter()
            .find(|f| f.family_index == tf)
            .ok_or_else(|| {
                VulkanError::Invalid(format!(
                    "transfer_family {tf} out of range (device has {} queue families)",
                    families.len()
                ))
            })?;
        let transfer_capable =
            vk::QueueFlags::TRANSFER | vk::QueueFlags::COMPUTE | vk::QueueFlags::GRAPHICS;
        if !transfer.flags.intersects(transfer_capable) {
            return Err(VulkanError::Invalid(format!(
                "transfer_family {tf} lacks TRANSFER/COMPUTE/GRAPHICS flag (flags: {:?})",
                transfer.flags
            )));
        }
        if transfer_queue_count > transfer.queue_count as usize {
            return Err(VulkanError::Invalid(format!(
                "transfer_queues length {transfer_queue_count} exceeds transfer_family {tf} queue_count {}",
                transfer.queue_count
            )));
        }
        if tf == compute_family {
            let combined = compute_queue_count.saturating_add(transfer_queue_count);
            if combined > transfer.queue_count as usize {
                return Err(VulkanError::Invalid(format!(
                    "combined compute ({compute_queue_count}) + transfer ({transfer_queue_count}) queues exceed shared family {tf} queue_count {}",
                    transfer.queue_count
                )));
            }
        }
    }

    Ok(())
}

#[cfg(test)]
#[path = "../../tests/unit/vulkan/options.rs"]
mod tests;
