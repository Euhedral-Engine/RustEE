//! Dynamically loaded Vulkan 1.2+ device lifecycle, feature/queue discovery, and raw-handle adoption.

use std::ffi::{CStr, CString, c_char};
use std::fmt;
use std::sync::{Arc, OnceLock};

use ash::vk;
use euhedral_data_structures::sync::LifecycleMutex;

use super::error::VulkanError;
use super::options::{
    DEFAULT_BUFFER_TABLE_CAPACITY, VulkanDeviceOptions, VulkanDeviceProperties,
    VulkanFeatureSupport, VulkanMemoryHeap, VulkanMemoryType, VulkanQueueFamily,
    VulkanQueueSelection, VulkanRawDevice, select_queue_families, validate_raw_queue_families,
};
use super::table::BufferTable;

/// Zero-sized witness that `VULKAN_LIFECYCLE` is held by the current thread.
struct LifecycleToken;

/// Process-wide Vulkan loader kept resident once loaded so `dlclose` never races live users.
static SHARED_ENTRY: OnceLock<ash::Entry> = OnceLock::new();

/// Process-wide default Vulkan instance kept resident for opens without extra instance extensions.
static SHARED_INSTANCE: OnceLock<(ash::Entry, ash::Instance, u32)> = OnceLock::new();

/// Serializes cold Vulkan loader, instance, and logical-device lifecycle transitions.
static VULKAN_LIFECYCLE: LifecycleMutex<LifecycleToken> = LifecycleMutex::new(LifecycleToken);

/// Drop guard that destroys a temporary `ash::Instance` on early error returns while holding `VULKAN_LIFECYCLE`.
struct InstanceGuard<'a> {
    instance: Option<ash::Instance>,
    _token: &'a LifecycleToken,
}

impl<'a> InstanceGuard<'a> {
    fn new(instance: ash::Instance, token: &'a LifecycleToken) -> Self {
        Self {
            instance: Some(instance),
            _token: token,
        }
    }

    fn get(&self) -> &ash::Instance {
        self.instance
            .as_ref()
            .expect("InstanceGuard accessed before take")
    }

    fn take(mut self) -> ash::Instance {
        self.instance
            .take()
            .expect("InstanceGuard taken at most once")
    }
}

impl Drop for InstanceGuard<'_> {
    fn drop(&mut self) {
        if let Some(instance) = self.instance.take() {
            // SAFETY: this guard owns `instance`, `VULKAN_LIFECYCLE` is held via `_token`, and no
            // live `VkDevice` remains on error paths.
            unsafe { instance.destroy_instance(None) };
        }
    }
}

/// Shared or dedicated Vulkan instance held during [`VulkanDevice::open`].
enum OpenInstance<'a> {
    Shared(ash::Instance),
    Dedicated(InstanceGuard<'a>),
}

impl OpenInstance<'_> {
    fn as_instance(&self) -> &ash::Instance {
        match self {
            Self::Shared(instance) => instance,
            Self::Dedicated(guard) => guard.get(),
        }
    }

    fn into_parts(self) -> (ash::Instance, bool) {
        match self {
            Self::Shared(instance) => (instance, false),
            Self::Dedicated(guard) => (guard.take(), true),
        }
    }
}

/// A Vulkan 1.2+ logical device with discovered compute and optional transfer queues.
///
/// Thread safety: `VulkanDevice` is `Send + Sync`. Handle, queue, property, and buffer-table
/// accessors are lock-free; cold lifecycle calls (`device_count`, `open`, and owned `Drop`)
/// serialize process-wide. Individual `vk::Queue` submissions still require external
/// synchronization per the Vulkan specification.
///
/// Lifecycle: callers should open one `Arc<VulkanDevice>` per physical device, share it across
/// threads, and retire all submitted device work before dropping the last handle. Owned devices
/// destroy their `VkDevice` (and any dedicated `VkInstance`) directly on drop without issuing
/// device-idle waits; the process-wide Vulkan loader and default instance stay resident for the
/// process. Devices adopted via [`VulkanDevice::from_raw`] never destroy caller-owned handles.
pub struct VulkanDevice {
    entry: ash::Entry,
    instance: ash::Instance,
    physical_device: vk::PhysicalDevice,
    device: ash::Device,
    owned: bool,
    owns_instance: bool,
    compute_family: u32,
    compute_queues: Vec<vk::Queue>,
    transfer_family: Option<u32>,
    transfer_queues: Vec<vk::Queue>,
    queue_families: Vec<VulkanQueueFamily>,
    properties: VulkanDeviceProperties,
    device_buffers: BufferTable,
    host_buffers: BufferTable,
}

impl fmt::Debug for VulkanDevice {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VulkanDevice")
            .field("device_name", &self.properties.device_name)
            .field("api_version", &self.properties.api_version)
            .field("owned", &self.owned)
            .field("physical_device", &self.physical_device)
            .field("device", &self.device.handle())
            .field("compute_family", &self.compute_family)
            .field("compute_queue_count", &self.compute_queues.len())
            .field("transfer_family", &self.transfer_family)
            .field("transfer_queue_count", &self.transfer_queues.len())
            .finish()
    }
}

impl VulkanDevice {
    /// Returns the number of Vulkan physical devices visible to the dynamic loader.
    ///
    /// Uses the shared process-wide default `VkInstance`, initializing it with no application name
    /// if it has not been created yet.
    pub fn device_count() -> Result<usize, VulkanError> {
        let lifecycle = VULKAN_LIFECYCLE.lock();
        let (_entry, instance, _api_version) = shared_default_instance(&lifecycle, None)?;
        // SAFETY: `instance` is a valid live `VkInstance`.
        let devices = unsafe { instance.enumerate_physical_devices() }
            .map_err(|code| VulkanError::classify("vkEnumeratePhysicalDevices", code))?;
        Ok(devices.len())
    }

    /// Loads Vulkan dynamically, validates Vulkan 1.2+ baseline features, and opens physical device `ordinal`.
    ///
    /// Required features: `bufferDeviceAddress`, `timelineSemaphore`, `scalarBlockLayout`, and
    /// `synchronization2` (core on Vulkan 1.3 or via `VK_KHR_synchronization2` on Vulkan 1.2).
    /// Enables platform external memory, platform external semaphore, and `maintenance4`
    /// automatically when supported, plus any caller-requested extensions in `options`.
    ///
    /// Default opens (empty `extra_instance_extensions`) reuse the process-wide Vulkan instance;
    /// `options.application_name` applies only when first initializing that shared instance and is
    /// ignored once initialized (including if [`VulkanDevice::device_count`] ran first). Non-empty
    /// `extra_instance_extensions` creates a dedicated `VkInstance` using `options.application_name`
    /// that is destroyed when the owned device drops. Callers should open one `Arc<VulkanDevice>`
    /// per physical device and share it across threads.
    pub fn open(ordinal: usize, options: &VulkanDeviceOptions) -> Result<Arc<Self>, VulkanError> {
        options.validate()?;

        let lifecycle = VULKAN_LIFECYCLE.lock();
        let (entry, open_instance, instance_api_version) =
            if options.extra_instance_extensions.is_empty() {
                let (entry, inst, ver) =
                    shared_default_instance(&lifecycle, options.application_name.as_deref())?;
                (entry, OpenInstance::Shared(inst), ver)
            } else {
                let (entry, guard, ver) = load_and_create_instance(
                    &lifecycle,
                    options.application_name.as_deref(),
                    &options.extra_instance_extensions,
                )?;
                (entry, OpenInstance::Dedicated(guard), ver)
            };
        let instance = open_instance.as_instance();

        // SAFETY: `instance` is a valid live `VkInstance`.
        let physical_devices = unsafe { instance.enumerate_physical_devices() }
            .map_err(|code| VulkanError::classify("vkEnumeratePhysicalDevices", code))?;
        let physical_device = *physical_devices.get(ordinal).ok_or(VulkanError::NoDevice {
            ordinal,
            count: physical_devices.len(),
        })?;

        // SAFETY: `physical_device` belongs to `instance`.
        let raw_props = unsafe { instance.get_physical_device_properties(physical_device) };
        let device_name = device_name_string(&raw_props);
        if raw_props.api_version < vk::API_VERSION_1_2 {
            return Err(VulkanError::Unsupported(format!(
                "physical device '{device_name}' supports Vulkan {}.{}, below required 1.2",
                vk::api_version_major(raw_props.api_version),
                vk::api_version_minor(raw_props.api_version),
            )));
        }
        let device_is_1_3 = instance_api_version >= vk::API_VERSION_1_3
            && raw_props.api_version >= vk::API_VERSION_1_3;

        // SAFETY: `physical_device` belongs to `instance`.
        let available_exts =
            unsafe { instance.enumerate_device_extension_properties(physical_device) }.map_err(
                |code| VulkanError::classify("vkEnumerateDeviceExtensionProperties", code),
            )?;

        for ext in &options.extra_device_extensions {
            if !has_extension(&available_exts, ext.as_c_str()) {
                return Err(VulkanError::Unsupported(format!(
                    "device '{device_name}' is missing requested extension '{}'",
                    ext.to_string_lossy()
                )));
            }
        }

        // SAFETY: `physical_device` belongs to `instance` and supports Vulkan 1.2+.
        let (features, enabled_ext_names) = unsafe {
            probe_and_collect_features(
                instance,
                physical_device,
                &device_name,
                device_is_1_3,
                &available_exts,
                &options.extra_device_extensions,
            )
        }?;

        // SAFETY: `physical_device` belongs to `instance`.
        let queue_families = unsafe { query_queue_families(instance, physical_device) };
        let selection = select_queue_families(&queue_families, options)?;

        // Query properties and build buffer tables before creating the logical device so no error
        // or unwind can leave a live `VkDevice` behind while `InstanceGuard` drops.
        // SAFETY: `physical_device` belongs to `instance` and supports Vulkan 1.2+.
        let properties = unsafe { query_device_properties(instance, physical_device, features) };
        let device_buffers = BufferTable::new(options.buffer_table_capacity)?;
        let host_buffers = BufferTable::new(options.buffer_table_capacity)?;

        // SAFETY: `physical_device` belongs to `instance`; `selection`, `features`, and extensions were validated above.
        let device = unsafe {
            create_logical_device(
                instance,
                physical_device,
                selection,
                features,
                &enabled_ext_names,
            )
        }?;

        // SAFETY: `device` was created with the queues described by `selection`.
        let (compute_queues, transfer_queues) = unsafe { fetch_queues(&device, selection) };
        let (instance, owns_instance) = open_instance.into_parts();

        Ok(Arc::new(Self {
            entry,
            instance,
            physical_device,
            device,
            owned: true,
            owns_instance,
            compute_family: selection.compute_family,
            compute_queues,
            transfer_family: selection.transfer_family,
            transfer_queues,
            queue_families,
            properties,
            device_buffers,
            host_buffers,
        }))
    }

    /// Adopts caller-owned Vulkan handles without taking ownership of `VkDevice` or `VkInstance`.
    ///
    /// Lock-free; dropping the returned `VulkanDevice` leaves the caller's handles untouched.
    ///
    /// # Safety
    /// - `raw.entry`, `raw.instance`, `raw.physical_device`, `raw.device`, and every queue in
    ///   `raw.compute_queues` and `raw.transfer_queues` must be valid, live Vulkan handles
    ///   belonging to the same instance and logical device.
    /// - `raw.device` must have been created with the baseline Vulkan 1.2+ features required by
    ///   consumers (`bufferDeviceAddress`, `timelineSemaphore`, `scalarBlockLayout`, and
    ///   `synchronization2`), and `raw.features` must accurately reflect the enabled features.
    /// - The caller must keep `raw.instance` and `raw.device` alive for at least as long as the
    ///   returned `Arc<VulkanDevice>` (and any clone of it) remains live.
    pub unsafe fn from_raw(raw: VulkanRawDevice) -> Result<Arc<Self>, VulkanError> {
        if raw.instance.handle() == vk::Instance::null() {
            return Err(VulkanError::Invalid(
                "instance handle must not be null".into(),
            ));
        }
        if raw.device.handle() == vk::Device::null() {
            return Err(VulkanError::Invalid(
                "device handle must not be null".into(),
            ));
        }
        if raw.physical_device == vk::PhysicalDevice::null() {
            return Err(VulkanError::Invalid(
                "physical_device must not be null".into(),
            ));
        }
        if raw.compute_queues.is_empty() {
            return Err(VulkanError::Invalid(
                "compute_queues must not be empty (got 0)".into(),
            ));
        }
        if let Some(idx) = raw
            .compute_queues
            .iter()
            .position(|&q| q == vk::Queue::null())
        {
            return Err(VulkanError::Invalid(format!(
                "compute_queues[{idx}] is a null VkQueue handle"
            )));
        }
        match (raw.transfer_family, raw.transfer_queues.is_empty()) {
            (Some(tf), true) => {
                return Err(VulkanError::Invalid(format!(
                    "transfer_family {tf} provided with empty transfer_queues"
                )));
            }
            (None, false) => {
                return Err(VulkanError::Invalid(format!(
                    "{} transfer_queues provided without transfer_family",
                    raw.transfer_queues.len()
                )));
            }
            _ => {}
        }
        if let Some(idx) = raw
            .transfer_queues
            .iter()
            .position(|&q| q == vk::Queue::null())
        {
            return Err(VulkanError::Invalid(format!(
                "transfer_queues[{idx}] is a null VkQueue handle"
            )));
        }
        let table_capacity = raw
            .buffer_table_capacity
            .unwrap_or(DEFAULT_BUFFER_TABLE_CAPACITY);
        if table_capacity == 0 {
            return Err(VulkanError::Invalid(
                "buffer_table_capacity must be >= 1, got 0".into(),
            ));
        }

        // Check Vulkan 1.0 properties first so Vulkan 1.1+ `get_physical_device_properties2` is
        // never called on a sub-1.2 device.
        // SAFETY: caller guarantees `raw.instance` and `raw.physical_device` are valid live handles.
        let raw_props = unsafe {
            raw.instance
                .get_physical_device_properties(raw.physical_device)
        };
        if raw_props.api_version < vk::API_VERSION_1_2 {
            let device_name = device_name_string(&raw_props);
            return Err(VulkanError::Unsupported(format!(
                "physical device '{device_name}' supports Vulkan {}.{}, below required 1.2",
                vk::api_version_major(raw_props.api_version),
                vk::api_version_minor(raw_props.api_version),
            )));
        }

        // SAFETY: caller guarantees `raw.instance` and `raw.physical_device` are valid live handles.
        let queue_families = unsafe { query_queue_families(&raw.instance, raw.physical_device) };
        validate_raw_queue_families(
            &queue_families,
            raw.compute_family,
            raw.compute_queues.len(),
            raw.transfer_family,
            raw.transfer_queues.len(),
        )?;

        // SAFETY: `raw.physical_device` belongs to `raw.instance` and supports Vulkan 1.2+.
        let properties =
            unsafe { query_device_properties(&raw.instance, raw.physical_device, raw.features) };
        let device_buffers = BufferTable::new(table_capacity)?;
        let host_buffers = BufferTable::new(table_capacity)?;

        Ok(Arc::new(Self {
            entry: raw.entry,
            instance: raw.instance,
            physical_device: raw.physical_device,
            device: raw.device,
            owned: false,
            owns_instance: false,
            compute_family: raw.compute_family,
            compute_queues: raw.compute_queues,
            transfer_family: raw.transfer_family,
            transfer_queues: raw.transfer_queues,
            queue_families,
            properties,
            device_buffers,
            host_buffers,
        }))
    }

    /// Returns the loaded `ash::Entry` function table.
    pub fn raw_entry(&self) -> &ash::Entry {
        &self.entry
    }

    /// Returns the underlying `ash::Instance`.
    pub fn raw_instance(&self) -> &ash::Instance {
        &self.instance
    }

    /// Returns the underlying `vk::PhysicalDevice`.
    pub fn raw_physical_device(&self) -> vk::PhysicalDevice {
        self.physical_device
    }

    /// Returns the underlying `ash::Device`.
    pub fn raw_device(&self) -> &ash::Device {
        &self.device
    }

    /// Returns `true` if this `VulkanDevice` owns and destroys its `VkDevice` (and any dedicated `VkInstance`) on drop.
    pub fn is_owned(&self) -> bool {
        self.owned
    }

    /// Returns the selected compute queue family index.
    pub fn compute_queue_family(&self) -> u32 {
        self.compute_family
    }

    /// Returns the number of compute queues held by this device.
    pub fn compute_queue_count(&self) -> u32 {
        self.compute_queues.len() as u32
    }

    /// Returns the selected transfer queue family index, if transfer queues were acquired.
    pub fn transfer_queue_family(&self) -> Option<u32> {
        self.transfer_family
    }

    /// Returns the number of transfer queues held by this device.
    pub fn transfer_queue_count(&self) -> u32 {
        self.transfer_queues.len() as u32
    }

    /// Returns the `vk::Queue` for `(family, index)`, or `None` if no such queue is held.
    pub fn raw_queue(&self, family: u32, index: u32) -> Option<vk::Queue> {
        let idx = index as usize;
        if family == self.compute_family {
            if let Some(&queue) = self.compute_queues.get(idx) {
                return Some(queue);
            }
            if self.transfer_family == Some(family) {
                return self
                    .transfer_queues
                    .get(idx.saturating_sub(self.compute_queues.len()))
                    .copied();
            }
            return None;
        }
        if self.transfer_family == Some(family) {
            return self.transfer_queues.get(idx).copied();
        }
        None
    }

    /// Returns compute queue `index`, or `None` if out of range.
    pub fn compute_queue(&self, index: u32) -> Option<vk::Queue> {
        self.compute_queues.get(index as usize).copied()
    }

    /// Returns transfer queue `index`, or `None` if no transfer queue exists at `index`.
    pub fn transfer_queue(&self, index: u32) -> Option<vk::Queue> {
        self.transfer_queues.get(index as usize).copied()
    }

    /// Returns all queue families reported by the physical device.
    pub fn queue_families(&self) -> &[VulkanQueueFamily] {
        &self.queue_families
    }

    /// Returns immutable physical device properties, limits, memory layout, and feature flags.
    pub fn properties(&self) -> &VulkanDeviceProperties {
        &self.properties
    }

    /// Selects a memory type index matching `type_bits` and `required`, preferring `preferred`.
    pub fn find_memory_type(
        &self,
        type_bits: u32,
        required: vk::MemoryPropertyFlags,
        preferred: vk::MemoryPropertyFlags,
    ) -> Option<u32> {
        self.properties
            .find_memory_type(type_bits, required, preferred)
    }

    /// Returns the lock-free lookup table mapping device virtual addresses to `VkBuffer` slabs.
    pub fn device_buffers(&self) -> &BufferTable {
        &self.device_buffers
    }

    /// Returns the lock-free lookup table mapping persistently mapped host addresses to `VkBuffer` slabs.
    pub fn host_buffers(&self) -> &BufferTable {
        &self.host_buffers
    }
}

impl Drop for VulkanDevice {
    fn drop(&mut self) {
        if self.owned {
            let _lifecycle = VULKAN_LIFECYCLE.lock();
            // SAFETY: this device owns `self.device` created in `open` (and `self.instance` when
            // `self.owns_instance` is true), and callers retire device work before dropping the
            // last `Arc<VulkanDevice>`.
            unsafe {
                self.device.destroy_device(None);
                if self.owns_instance {
                    self.instance.destroy_instance(None);
                }
            }
        }
    }
}

fn shared_default_instance(
    token: &LifecycleToken,
    application_name: Option<&CStr>,
) -> Result<(ash::Entry, ash::Instance, u32), VulkanError> {
    if let Some((entry, instance, version)) = SHARED_INSTANCE.get() {
        return Ok((entry.clone(), instance.clone(), *version));
    }
    let (entry, guard, version) = load_and_create_instance(token, application_name, &[])?;
    let instance = guard.take();
    // Under `VULKAN_LIFECYCLE` nobody else initializes `SHARED_INSTANCE`, so `set` succeeds.
    let _ = SHARED_INSTANCE.set((entry.clone(), instance.clone(), version));
    Ok((entry, instance, version))
}

/// Returns the process-wide Vulkan loader entry, loading it once under `VULKAN_LIFECYCLE`.
///
/// Failed loads are not cached so a later call can retry.
fn shared_entry(_token: &LifecycleToken) -> Result<ash::Entry, VulkanError> {
    if let Some(entry) = SHARED_ENTRY.get() {
        return Ok(entry.clone());
    }
    // SAFETY: loads the platform Vulkan loader library dynamically at run time under `VULKAN_LIFECYCLE`.
    let entry = unsafe { ash::Entry::load() }.map_err(|e| VulkanError::Load(e.to_string()))?;
    // Under `VULKAN_LIFECYCLE` nobody else sets the cell, so `set` succeeds.
    let _ = SHARED_ENTRY.set(entry.clone());
    Ok(entry)
}

fn load_and_create_instance<'a>(
    token: &'a LifecycleToken,
    application_name: Option<&CStr>,
    extra_extensions: &[CString],
) -> Result<(ash::Entry, InstanceGuard<'a>, u32), VulkanError> {
    let entry = shared_entry(token)?;

    // SAFETY: `entry` holds the loaded Vulkan entry points.
    let loader_version = unsafe { entry.try_enumerate_instance_version() }
        .map_err(|code| VulkanError::classify("vkEnumerateInstanceVersion", code))?
        .unwrap_or(vk::API_VERSION_1_0);

    if loader_version < vk::API_VERSION_1_2 {
        return Err(VulkanError::Unsupported(format!(
            "Vulkan loader API version {}.{} is below required 1.2",
            vk::api_version_major(loader_version),
            vk::api_version_minor(loader_version),
        )));
    }

    let instance_api_version = if loader_version >= vk::API_VERSION_1_3 {
        vk::API_VERSION_1_3
    } else {
        vk::API_VERSION_1_2
    };

    let mut unique_exts: Vec<&CStr> = Vec::with_capacity(extra_extensions.len());
    if !extra_extensions.is_empty() {
        // SAFETY: `entry` is valid and no layer filter is passed.
        let available =
            unsafe { entry.enumerate_instance_extension_properties(None) }.map_err(|code| {
                VulkanError::classify("vkEnumerateInstanceExtensionProperties", code)
            })?;
        for ext in extra_extensions {
            let name = ext.as_c_str();
            if !has_extension(&available, name) {
                return Err(VulkanError::Unsupported(format!(
                    "missing requested instance extension '{}'",
                    name.to_string_lossy()
                )));
            }
            if !unique_exts.contains(&name) {
                unique_exts.push(name);
            }
        }
    }

    let mut app_info = vk::ApplicationInfo::default().api_version(instance_api_version);
    if let Some(name) = application_name {
        app_info = app_info.application_name(name);
    }
    let ext_ptrs: Vec<*const c_char> = unique_exts.iter().map(|ext| ext.as_ptr()).collect();
    let create_info = vk::InstanceCreateInfo::default()
        .application_info(&app_info)
        .enabled_extension_names(&ext_ptrs);

    // SAFETY: `create_info`, `app_info`, and `ext_ptrs` stay valid for the duration of the call.
    let instance = unsafe { entry.create_instance(&create_info, None) }
        .map_err(|code| VulkanError::classify("vkCreateInstance", code))?;

    Ok((
        entry,
        InstanceGuard::new(instance, token),
        instance_api_version,
    ))
}

fn has_extension(available: &[vk::ExtensionProperties], target: &CStr) -> bool {
    available
        .iter()
        .any(|ext| ext.extension_name_as_c_str().ok() == Some(target))
}

fn device_name_string(props: &vk::PhysicalDeviceProperties) -> String {
    props
        .device_name_as_c_str()
        .map(|name| name.to_string_lossy().into_owned())
        .unwrap_or_default()
}

fn push_unique_ext<'a>(list: &mut Vec<&'a CStr>, name: &'a CStr) {
    if !list.contains(&name) {
        list.push(name);
    }
}

/// # Safety
/// `physical_device` must be a valid Vulkan 1.2+ physical device belonging to `instance`.
unsafe fn probe_and_collect_features<'a>(
    instance: &ash::Instance,
    physical_device: vk::PhysicalDevice,
    device_name: &str,
    device_is_1_3: bool,
    available_exts: &[vk::ExtensionProperties],
    extra_device_extensions: &'a [CString],
) -> Result<(VulkanFeatureSupport, Vec<&'a CStr>), VulkanError> {
    let mut enabled_exts: Vec<&'a CStr> = Vec::with_capacity(extra_device_extensions.len() + 6);

    #[cfg(unix)]
    let external_memory_fd = has_extension(available_exts, ash::khr::external_memory_fd::NAME);
    #[cfg(not(unix))]
    let external_memory_fd = false;

    #[cfg(windows)]
    let external_memory_win32 =
        has_extension(available_exts, ash::khr::external_memory_win32::NAME);
    #[cfg(not(windows))]
    let external_memory_win32 = false;

    #[cfg(unix)]
    let external_semaphore_fd =
        has_extension(available_exts, ash::khr::external_semaphore_fd::NAME);
    #[cfg(not(unix))]
    let external_semaphore_fd = false;

    #[cfg(windows)]
    let external_semaphore_win32 =
        has_extension(available_exts, ash::khr::external_semaphore_win32::NAME);
    #[cfg(not(windows))]
    let external_semaphore_win32 = false;

    if external_memory_fd {
        push_unique_ext(&mut enabled_exts, ash::khr::external_memory_fd::NAME);
    }
    if external_memory_win32 {
        push_unique_ext(&mut enabled_exts, ash::khr::external_memory_win32::NAME);
    }
    if external_semaphore_fd {
        push_unique_ext(&mut enabled_exts, ash::khr::external_semaphore_fd::NAME);
    }
    if external_semaphore_win32 {
        push_unique_ext(&mut enabled_exts, ash::khr::external_semaphore_win32::NAME);
    }

    let mut v12 = vk::PhysicalDeviceVulkan12Features::default();
    let maintenance4;
    let synchronization2_core;

    if device_is_1_3 {
        let mut v13 = vk::PhysicalDeviceVulkan13Features::default();
        let mut features2 = vk::PhysicalDeviceFeatures2::default()
            .push_next(&mut v12)
            .push_next(&mut v13);
        // SAFETY: `physical_device` belongs to `instance`, and all chained structs live across the call.
        unsafe { instance.get_physical_device_features2(physical_device, &mut features2) };

        require_baseline_v12(&v12, device_name)?;
        if v13.synchronization2 != vk::TRUE {
            return Err(VulkanError::Unsupported(format!(
                "device '{device_name}' lacks required Vulkan 1.3 synchronization2 feature"
            )));
        }
        maintenance4 = v13.maintenance4 == vk::TRUE;
        synchronization2_core = true;
    } else {
        if !has_extension(available_exts, ash::khr::synchronization2::NAME) {
            return Err(VulkanError::Unsupported(format!(
                "Vulkan 1.2 device '{device_name}' lacks required VK_KHR_synchronization2 extension"
            )));
        }
        let has_maint4_ext = has_extension(available_exts, ash::khr::maintenance4::NAME);
        let mut sync2 = vk::PhysicalDeviceSynchronization2Features::default();
        let mut maint4 = vk::PhysicalDeviceMaintenance4Features::default();
        let mut features2 = vk::PhysicalDeviceFeatures2::default()
            .push_next(&mut v12)
            .push_next(&mut sync2);
        if has_maint4_ext {
            features2 = features2.push_next(&mut maint4);
        }
        // SAFETY: `physical_device` belongs to `instance`, and all chained structs live across the call.
        unsafe { instance.get_physical_device_features2(physical_device, &mut features2) };

        require_baseline_v12(&v12, device_name)?;
        if sync2.synchronization2 != vk::TRUE {
            return Err(VulkanError::Unsupported(format!(
                "device '{device_name}' lacks required VK_KHR_synchronization2 feature"
            )));
        }
        push_unique_ext(&mut enabled_exts, ash::khr::synchronization2::NAME);
        maintenance4 = has_maint4_ext && maint4.maintenance4 == vk::TRUE;
        if maintenance4 {
            push_unique_ext(&mut enabled_exts, ash::khr::maintenance4::NAME);
        }
        synchronization2_core = false;
    }

    for ext in extra_device_extensions {
        push_unique_ext(&mut enabled_exts, ext.as_c_str());
    }

    Ok((
        VulkanFeatureSupport {
            external_memory_fd,
            external_memory_win32,
            external_semaphore_fd,
            external_semaphore_win32,
            maintenance4,
            synchronization2_core,
        },
        enabled_exts,
    ))
}

fn require_baseline_v12(
    v12: &vk::PhysicalDeviceVulkan12Features<'_>,
    device_name: &str,
) -> Result<(), VulkanError> {
    if v12.buffer_device_address != vk::TRUE {
        return Err(VulkanError::Unsupported(format!(
            "device '{device_name}' lacks required bufferDeviceAddress feature"
        )));
    }
    if v12.timeline_semaphore != vk::TRUE {
        return Err(VulkanError::Unsupported(format!(
            "device '{device_name}' lacks required timelineSemaphore feature"
        )));
    }
    if v12.scalar_block_layout != vk::TRUE {
        return Err(VulkanError::Unsupported(format!(
            "device '{device_name}' lacks required scalarBlockLayout feature"
        )));
    }
    Ok(())
}

/// # Safety
/// `physical_device` must belong to `instance`, and `selection`, `features`, and `enabled_exts`
/// must be valid for `physical_device`.
unsafe fn create_logical_device(
    instance: &ash::Instance,
    physical_device: vk::PhysicalDevice,
    selection: VulkanQueueSelection,
    features: VulkanFeatureSupport,
    enabled_exts: &[&CStr],
) -> Result<ash::Device, VulkanError> {
    let same_family = selection.transfer_family == Some(selection.compute_family);
    let compute_total = if same_family {
        selection.compute_count + selection.transfer_count
    } else {
        selection.compute_count
    };
    let compute_priorities = vec![1.0f32; compute_total as usize];
    let transfer_priorities = if !same_family && selection.transfer_count > 0 {
        vec![1.0f32; selection.transfer_count as usize]
    } else {
        Vec::new()
    };

    let mut queue_infos = Vec::with_capacity(2);
    queue_infos.push(
        vk::DeviceQueueCreateInfo::default()
            .queue_family_index(selection.compute_family)
            .queue_priorities(&compute_priorities),
    );
    if !same_family
        && let Some(tf) = selection.transfer_family
        && selection.transfer_count > 0
    {
        queue_infos.push(
            vk::DeviceQueueCreateInfo::default()
                .queue_family_index(tf)
                .queue_priorities(&transfer_priorities),
        );
    }

    let ext_ptrs: Vec<*const c_char> = enabled_exts.iter().map(|ext| ext.as_ptr()).collect();
    let mut v12 = vk::PhysicalDeviceVulkan12Features::default()
        .buffer_device_address(true)
        .timeline_semaphore(true)
        .scalar_block_layout(true);

    if features.synchronization2_core {
        let mut v13 = vk::PhysicalDeviceVulkan13Features::default()
            .synchronization2(true)
            .maintenance4(features.maintenance4);
        let create_info = vk::DeviceCreateInfo::default()
            .queue_create_infos(&queue_infos)
            .enabled_extension_names(&ext_ptrs)
            .push_next(&mut v12)
            .push_next(&mut v13);
        // SAFETY: `physical_device` belongs to `instance`, and all create-info pointers stay live across the call.
        unsafe { instance.create_device(physical_device, &create_info, None) }
            .map_err(|code| VulkanError::classify("vkCreateDevice", code))
    } else {
        let mut sync2 =
            vk::PhysicalDeviceSynchronization2Features::default().synchronization2(true);
        let mut maint4 = vk::PhysicalDeviceMaintenance4Features::default().maintenance4(true);
        let mut create_info = vk::DeviceCreateInfo::default()
            .queue_create_infos(&queue_infos)
            .enabled_extension_names(&ext_ptrs)
            .push_next(&mut v12)
            .push_next(&mut sync2);
        if features.maintenance4 {
            create_info = create_info.push_next(&mut maint4);
        }
        // SAFETY: `physical_device` belongs to `instance`, and all create-info pointers stay live across the call.
        unsafe { instance.create_device(physical_device, &create_info, None) }
            .map_err(|code| VulkanError::classify("vkCreateDevice", code))
    }
}

/// # Safety
/// `device` must be a valid `VkDevice` created with every queue family and queue count in `selection`.
unsafe fn fetch_queues(
    device: &ash::Device,
    selection: VulkanQueueSelection,
) -> (Vec<vk::Queue>, Vec<vk::Queue>) {
    let mut compute_queues = Vec::with_capacity(selection.compute_count as usize);
    for index in 0..selection.compute_count {
        // SAFETY: queue `(compute_family, index)` was created in `vkCreateDevice`.
        compute_queues.push(unsafe { device.get_device_queue(selection.compute_family, index) });
    }

    let mut transfer_queues = Vec::with_capacity(selection.transfer_count as usize);
    if let Some(tf) = selection.transfer_family {
        let start = if tf == selection.compute_family {
            selection.compute_count
        } else {
            0
        };
        for offset in 0..selection.transfer_count {
            // SAFETY: queue `(tf, start + offset)` was created in `vkCreateDevice`.
            transfer_queues.push(unsafe { device.get_device_queue(tf, start + offset) });
        }
    }

    (compute_queues, transfer_queues)
}

/// # Safety
/// `physical_device` must be a valid physical device belonging to `instance`.
unsafe fn query_queue_families(
    instance: &ash::Instance,
    physical_device: vk::PhysicalDevice,
) -> Vec<VulkanQueueFamily> {
    // SAFETY: `physical_device` belongs to `instance`.
    let raw = unsafe { instance.get_physical_device_queue_family_properties(physical_device) };
    raw.into_iter()
        .enumerate()
        .map(|(index, props)| VulkanQueueFamily {
            family_index: index as u32,
            queue_count: props.queue_count,
            flags: props.queue_flags,
            timestamp_valid_bits: props.timestamp_valid_bits,
        })
        .collect()
}

/// # Safety
/// `physical_device` must be a valid Vulkan 1.2+ physical device belonging to `instance`.
unsafe fn query_device_properties(
    instance: &ash::Instance,
    physical_device: vk::PhysicalDevice,
    features: VulkanFeatureSupport,
) -> VulkanDeviceProperties {
    let mut subgroup = vk::PhysicalDeviceSubgroupProperties::default();
    let mut props2 = vk::PhysicalDeviceProperties2::default().push_next(&mut subgroup);
    // SAFETY: `physical_device` belongs to `instance`, and `subgroup` stays live across the call.
    unsafe { instance.get_physical_device_properties2(physical_device, &mut props2) };

    let props = props2.properties;
    let limits = props.limits;

    // SAFETY: `physical_device` belongs to `instance`.
    let mem_props = unsafe { instance.get_physical_device_memory_properties(physical_device) };
    let memory_types = mem_props
        .memory_types_as_slice()
        .iter()
        .enumerate()
        .map(|(index, mt)| VulkanMemoryType {
            index: index as u32,
            heap_index: mt.heap_index,
            property_flags: mt.property_flags,
        })
        .collect();
    let memory_heaps = mem_props
        .memory_heaps_as_slice()
        .iter()
        .enumerate()
        .map(|(index, heap)| VulkanMemoryHeap {
            index: index as u32,
            size: heap.size,
            flags: heap.flags,
        })
        .collect();

    VulkanDeviceProperties {
        device_name: device_name_string(&props),
        api_version: props.api_version,
        vendor_id: props.vendor_id,
        device_id: props.device_id,
        max_push_constants_size: limits.max_push_constants_size,
        timestamp_period: limits.timestamp_period,
        max_compute_shared_memory_size: limits.max_compute_shared_memory_size,
        max_compute_work_group_invocations: limits.max_compute_work_group_invocations,
        max_compute_work_group_size: limits.max_compute_work_group_size,
        max_compute_work_group_count: limits.max_compute_work_group_count,
        subgroup_size: subgroup.subgroup_size,
        min_memory_map_alignment: (limits.min_memory_map_alignment as u64).max(1),
        memory_types,
        memory_heaps,
        features,
    }
}
