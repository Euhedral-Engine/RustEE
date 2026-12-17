//! External memory import (`VK_KHR_external_memory_fd` on Unix, `VK_KHR_external_memory_win32` on
//! Windows) and exportable timeline semaphores (`VK_KHR_external_semaphore_fd` on Unix,
//! `VK_KHR_external_semaphore_win32` on Windows).
//!
//! Thread safety: [`ExternalVulkanBuffer`] and [`ExportableVulkanTimelineSemaphore`] are
//! `Send + Sync`. Callers retire all device work referencing a buffer or semaphore before
//! dropping it.

use std::fmt;
#[cfg(unix)]
use std::os::fd::{AsRawFd, FromRawFd, IntoRawFd, OwnedFd};
#[cfg(windows)]
use std::os::windows::io::{AsRawHandle, FromRawHandle, OwnedHandle, RawHandle};
use std::sync::Arc;

use ash::{khr, vk};

use super::device::VulkanDevice;
use super::error::VulkanError;

/// Platform-owned shareable external memory handle (`OwnedFd` on Unix, `OwnedHandle` on Windows).
#[cfg(unix)]
pub type ShareableHandle = OwnedFd;

/// Platform-owned shareable external memory handle (`OwnedFd` on Unix, `OwnedHandle` on Windows).
#[cfg(windows)]
pub type ShareableHandle = OwnedHandle;

/// A Vulkan device-local buffer backed by imported external memory.
///
/// Registers its `[addr, addr + bytes)` GPU virtual address range in
/// [`VulkanDevice::device_buffers`] on import and unregisters and destroys the `VkBuffer` and
/// `VkDeviceMemory` on drop.
pub struct ExternalVulkanBuffer {
    device: Arc<VulkanDevice>,
    buffer: vk::Buffer,
    memory: vk::DeviceMemory,
    device_addr: u64,
    bytes: u64,
}

impl fmt::Debug for ExternalVulkanBuffer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ExternalVulkanBuffer")
            .field("buffer", &self.buffer)
            .field("memory", &self.memory)
            .field("device_addr", &format_args!("{:#x}", self.device_addr))
            .field("bytes", &self.bytes)
            .finish()
    }
}

impl ExternalVulkanBuffer {
    /// Returns the 64-bit GPU virtual address (`vkGetBufferDeviceAddress`) of this buffer.
    pub fn addr(&self) -> u64 {
        self.device_addr
    }

    /// Returns the imported buffer size in bytes.
    pub fn bytes(&self) -> u64 {
        self.bytes
    }

    /// Returns the underlying `vk::Buffer` handle.
    pub fn raw_buffer(&self) -> vk::Buffer {
        self.buffer
    }

    /// Returns the underlying imported `vk::DeviceMemory` handle.
    pub fn raw_memory(&self) -> vk::DeviceMemory {
        self.memory
    }

    /// Returns the owning [`VulkanDevice`].
    pub fn device(&self) -> &Arc<VulkanDevice> {
        &self.device
    }
}

impl Drop for ExternalVulkanBuffer {
    fn drop(&mut self) {
        let _ = self.device.device_buffers().remove(self.device_addr);
        let raw_dev = self.device.raw_device();
        // SAFETY: callers retire all GPU work referencing this buffer before dropping it.
        unsafe {
            raw_dev.destroy_buffer(self.buffer, None);
            raw_dev.free_memory(self.memory, None);
        }
    }
}

/// Imports an externally exported opaque memory handle into `device` as an [`ExternalVulkanBuffer`]
/// of `bytes` bytes with `SHADER_DEVICE_ADDRESS`, `TRANSFER_SRC`, `TRANSFER_DST`, and
/// `STORAGE_BUFFER` usage.
///
/// On Unix (`VK_KHR_external_memory_fd`), ownership of the POSIX file descriptor transfers to
/// Vulkan if and only if `vkAllocateMemory` succeeds; on any failure the descriptor is closed.
/// On Windows (`VK_KHR_external_memory_win32`), Vulkan does not take ownership of the Win32
/// `HANDLE`, so `handle` is closed when this call returns.
pub fn import_external_memory(
    device: &Arc<VulkanDevice>,
    handle: ShareableHandle,
    bytes: u64,
) -> Result<ExternalVulkanBuffer, VulkanError> {
    if bytes == 0 {
        return Err(VulkanError::Invalid(
            "external memory import size must be > 0, got 0".into(),
        ));
    }

    #[cfg(unix)]
    {
        import_external_memory_unix(device, handle, bytes)
    }
    #[cfg(windows)]
    {
        import_external_memory_windows(device, handle, bytes)
    }
}

#[cfg(unix)]
fn import_external_memory_unix(
    device: &Arc<VulkanDevice>,
    handle: ShareableHandle,
    bytes: u64,
) -> Result<ExternalVulkanBuffer, VulkanError> {
    if !device.properties().features.external_memory_fd {
        return Err(VulkanError::Unsupported(
            "device does not have VK_KHR_external_memory_fd enabled".into(),
        ));
    }

    let raw_dev = device.raw_device();
    let (buffer, req, mem_type) =
        create_external_buffer(device, bytes, vk::ExternalMemoryHandleTypeFlags::OPAQUE_FD)?;

    let raw_fd = handle.as_raw_fd();
    let mut import_info = vk::ImportMemoryFdInfoKHR::default()
        .handle_type(vk::ExternalMemoryHandleTypeFlags::OPAQUE_FD)
        .fd(raw_fd);
    let mut dedicated_info = vk::MemoryDedicatedAllocateInfo::default().buffer(buffer);
    let mut flags_info =
        vk::MemoryAllocateFlagsInfo::default().flags(vk::MemoryAllocateFlags::DEVICE_ADDRESS);
    let alloc_info = vk::MemoryAllocateInfo::default()
        .allocation_size(req.size.max(bytes))
        .memory_type_index(mem_type)
        .push_next(&mut import_info)
        .push_next(&mut dedicated_info)
        .push_next(&mut flags_info);

    // SAFETY: `alloc_info` and all chained structs stay valid across the call; `raw_fd` is owned by `handle`.
    let memory = match unsafe { raw_dev.allocate_memory(&alloc_info, None) } {
        Ok(memory) => {
            // Per Vulkan spec, `vkAllocateMemory` takes ownership of the POSIX fd on success.
            let _ = handle.into_raw_fd();
            memory
        }
        Err(code) => {
            // On failure the caller retains ownership of `handle`, so dropping it closes the fd.
            // SAFETY: `buffer` is unbound and unused.
            unsafe { raw_dev.destroy_buffer(buffer, None) };
            return Err(VulkanError::classify("vkAllocateMemory", code));
        }
    };

    finalize_external_buffer(device, buffer, memory, bytes)
}

#[cfg(windows)]
fn import_external_memory_windows(
    device: &Arc<VulkanDevice>,
    handle: ShareableHandle,
    bytes: u64,
) -> Result<ExternalVulkanBuffer, VulkanError> {
    if !device.properties().features.external_memory_win32 {
        return Err(VulkanError::Unsupported(
            "device does not have VK_KHR_external_memory_win32 enabled".into(),
        ));
    }

    let raw_dev = device.raw_device();
    let (buffer, req, mem_type) = create_external_buffer(
        device,
        bytes,
        vk::ExternalMemoryHandleTypeFlags::OPAQUE_WIN32,
    )?;

    let mut import_info = vk::ImportMemoryWin32HandleInfoKHR::default()
        .handle_type(vk::ExternalMemoryHandleTypeFlags::OPAQUE_WIN32)
        .handle(handle.as_raw_handle() as vk::HANDLE);
    let mut dedicated_info = vk::MemoryDedicatedAllocateInfo::default().buffer(buffer);
    let mut flags_info =
        vk::MemoryAllocateFlagsInfo::default().flags(vk::MemoryAllocateFlags::DEVICE_ADDRESS);
    let alloc_info = vk::MemoryAllocateInfo::default()
        .allocation_size(req.size.max(bytes))
        .memory_type_index(mem_type)
        .push_next(&mut import_info)
        .push_next(&mut dedicated_info)
        .push_next(&mut flags_info);

    // SAFETY: `alloc_info` and all chained structs stay valid across the call; `handle` stays live
    // across `allocate_memory` and is closed by `OwnedHandle::drop` afterwards per Vulkan spec.
    let memory = match unsafe { raw_dev.allocate_memory(&alloc_info, None) } {
        Ok(memory) => memory,
        Err(code) => {
            // SAFETY: `buffer` is unbound and unused.
            unsafe { raw_dev.destroy_buffer(buffer, None) };
            return Err(VulkanError::classify("vkAllocateMemory", code));
        }
    };

    finalize_external_buffer(device, buffer, memory, bytes)
}

fn create_external_buffer(
    device: &VulkanDevice,
    bytes: u64,
    handle_type: vk::ExternalMemoryHandleTypeFlags,
) -> Result<(vk::Buffer, vk::MemoryRequirements, u32), VulkanError> {
    let raw_dev = device.raw_device();
    let mut ext_buf_info = vk::ExternalMemoryBufferCreateInfo::default().handle_types(handle_type);
    let buf_info = vk::BufferCreateInfo::default()
        .size(bytes)
        .usage(
            vk::BufferUsageFlags::SHADER_DEVICE_ADDRESS
                | vk::BufferUsageFlags::TRANSFER_SRC
                | vk::BufferUsageFlags::TRANSFER_DST
                | vk::BufferUsageFlags::STORAGE_BUFFER,
        )
        .sharing_mode(vk::SharingMode::EXCLUSIVE)
        .push_next(&mut ext_buf_info);

    // SAFETY: `raw_dev` is live and `buf_info`/`ext_buf_info` stay valid across the call.
    let buffer = unsafe { raw_dev.create_buffer(&buf_info, None) }
        .map_err(|code| VulkanError::classify("vkCreateBuffer", code))?;

    // SAFETY: `buffer` belongs to `raw_dev`.
    let req = unsafe { raw_dev.get_buffer_memory_requirements(buffer) };

    let Some(mem_type) = device.find_memory_type(
        req.memory_type_bits,
        vk::MemoryPropertyFlags::DEVICE_LOCAL,
        vk::MemoryPropertyFlags::empty(),
    ) else {
        // SAFETY: `buffer` is unbound and unused.
        unsafe { raw_dev.destroy_buffer(buffer, None) };
        return Err(VulkanError::Unsupported(format!(
            "no DEVICE_LOCAL memory type for external buffer (type_bits={:#x})",
            req.memory_type_bits
        )));
    };

    Ok((buffer, req, mem_type))
}

fn finalize_external_buffer(
    device: &Arc<VulkanDevice>,
    buffer: vk::Buffer,
    memory: vk::DeviceMemory,
    bytes: u64,
) -> Result<ExternalVulkanBuffer, VulkanError> {
    let raw_dev = device.raw_device();

    // SAFETY: `buffer` and `memory` were freshly created with matching requirements.
    if let Err(code) = unsafe { raw_dev.bind_buffer_memory(buffer, memory, 0) } {
        // SAFETY: `buffer` and `memory` are unused.
        unsafe {
            raw_dev.destroy_buffer(buffer, None);
            raw_dev.free_memory(memory, None);
        }
        return Err(VulkanError::classify("vkBindBufferMemory", code));
    }

    let addr_info = vk::BufferDeviceAddressInfo::default().buffer(buffer);
    // SAFETY: `buffer` has `SHADER_DEVICE_ADDRESS` and is bound to `DEVICE_ADDRESS` memory.
    let device_addr = unsafe { raw_dev.get_buffer_device_address(&addr_info) };
    if device_addr == 0 {
        // SAFETY: `buffer` and `memory` are unused.
        unsafe {
            raw_dev.destroy_buffer(buffer, None);
            raw_dev.free_memory(memory, None);
        }
        return Err(VulkanError::Invalid(
            "vkGetBufferDeviceAddress returned 0 for external buffer".into(),
        ));
    }

    if let Err(err) = device.device_buffers().insert(device_addr, bytes, buffer) {
        // SAFETY: `buffer` and `memory` were never exposed to any caller.
        unsafe {
            raw_dev.destroy_buffer(buffer, None);
            raw_dev.free_memory(memory, None);
        }
        return Err(err);
    }

    Ok(ExternalVulkanBuffer {
        device: Arc::clone(device),
        buffer,
        memory,
        device_addr,
        bytes,
    })
}

/// A Vulkan timeline semaphore created with platform external-handle export enabled
/// (`VK_KHR_external_semaphore_fd` on Unix, `VK_KHR_external_semaphore_win32` on Windows).
///
/// Thread safety: `Send + Sync` for querying, host signaling/waiting, and exporting handles.
/// Callers retire all device work referencing the semaphore before dropping it.
pub struct ExportableVulkanTimelineSemaphore {
    device: Arc<VulkanDevice>,
    semaphore: vk::Semaphore,
}

impl fmt::Debug for ExportableVulkanTimelineSemaphore {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ExportableVulkanTimelineSemaphore")
            .field("semaphore", &self.semaphore)
            .finish()
    }
}

impl ExportableVulkanTimelineSemaphore {
    /// Creates an exportable Vulkan timeline semaphore initialized to `initial_value`.
    ///
    /// Returns [`VulkanError::Unsupported`] if the platform external semaphore extension
    /// (`VK_KHR_external_semaphore_fd` on Unix, `VK_KHR_external_semaphore_win32` on Windows)
    /// is not enabled on `device`.
    pub fn new(device: &Arc<VulkanDevice>, initial_value: u64) -> Result<Self, VulkanError> {
        #[cfg(unix)]
        let handle_type = {
            if !device.properties().features.external_semaphore_fd {
                return Err(VulkanError::Unsupported(
                    "device does not have VK_KHR_external_semaphore_fd enabled".into(),
                ));
            }
            vk::ExternalSemaphoreHandleTypeFlags::OPAQUE_FD
        };
        #[cfg(windows)]
        let handle_type = {
            if !device.properties().features.external_semaphore_win32 {
                return Err(VulkanError::Unsupported(
                    "device does not have VK_KHR_external_semaphore_win32 enabled".into(),
                ));
            }
            vk::ExternalSemaphoreHandleTypeFlags::OPAQUE_WIN32
        };

        let mut query_type_info =
            vk::SemaphoreTypeCreateInfo::default().semaphore_type(vk::SemaphoreType::TIMELINE);
        let ext_info = vk::PhysicalDeviceExternalSemaphoreInfo::default()
            .handle_type(handle_type)
            .push_next(&mut query_type_info);
        let mut ext_props = vk::ExternalSemaphoreProperties::default();
        // SAFETY: `device` holds a live Vulkan 1.2+ `VkInstance` and `VkPhysicalDevice`, and
        // `query_type_info`, `ext_info`, and `ext_props` stay valid across the call.
        unsafe {
            device
                .raw_instance()
                .get_physical_device_external_semaphore_properties(
                    device.raw_physical_device(),
                    &ext_info,
                    &mut ext_props,
                );
        }
        if !ext_props
            .external_semaphore_features
            .contains(vk::ExternalSemaphoreFeatureFlags::EXPORTABLE)
        {
            return Err(VulkanError::Unsupported(format!(
                "physical device does not support exporting timeline semaphores as {handle_type:?}"
            )));
        }

        let mut type_info = vk::SemaphoreTypeCreateInfo::default()
            .semaphore_type(vk::SemaphoreType::TIMELINE)
            .initial_value(initial_value);
        let mut export_info = vk::ExportSemaphoreCreateInfo::default().handle_types(handle_type);
        let create_info = vk::SemaphoreCreateInfo::default()
            .push_next(&mut type_info)
            .push_next(&mut export_info);

        // SAFETY: `device` is live with `timelineSemaphore` and the platform external semaphore
        // extension enabled; all chained create-info structs stay valid across the call.
        let semaphore = unsafe { device.raw_device().create_semaphore(&create_info, None) }
            .map_err(|code| VulkanError::classify("vkCreateSemaphore", code))?;

        Ok(Self {
            device: Arc::clone(device),
            semaphore,
        })
    }

    /// Exports an owned platform handle (`OwnedFd` on Unix, `OwnedHandle` on Windows) referencing
    /// this timeline semaphore for import into another API such as CUDA.
    pub fn export_handle(&self) -> Result<ShareableHandle, VulkanError> {
        #[cfg(unix)]
        {
            let ext = khr::external_semaphore_fd::Device::new(
                self.device.raw_instance(),
                self.device.raw_device(),
            );
            let info = vk::SemaphoreGetFdInfoKHR::default()
                .semaphore(self.semaphore)
                .handle_type(vk::ExternalSemaphoreHandleTypeFlags::OPAQUE_FD);
            // SAFETY: `self.semaphore` was created with `OPAQUE_FD` export enabled on `self.device`.
            let raw_fd = unsafe { ext.get_semaphore_fd(&info) }
                .map_err(|code| VulkanError::classify("vkGetSemaphoreFdKHR", code))?;
            if raw_fd < 0 {
                return Err(VulkanError::Invalid(format!(
                    "vkGetSemaphoreFdKHR returned negative fd {raw_fd}"
                )));
            }
            // SAFETY: `vkGetSemaphoreFdKHR` returned a fresh non-negative POSIX fd owned by the caller.
            Ok(unsafe { OwnedFd::from_raw_fd(raw_fd) })
        }
        #[cfg(windows)]
        {
            let ext = khr::external_semaphore_win32::Device::new(
                self.device.raw_instance(),
                self.device.raw_device(),
            );
            let info = vk::SemaphoreGetWin32HandleInfoKHR::default()
                .semaphore(self.semaphore)
                .handle_type(vk::ExternalSemaphoreHandleTypeFlags::OPAQUE_WIN32);
            // SAFETY: `self.semaphore` was created with `OPAQUE_WIN32` export enabled on `self.device`.
            let raw_handle = unsafe { ext.get_semaphore_win32_handle(&info) }
                .map_err(|code| VulkanError::classify("vkGetSemaphoreWin32HandleKHR", code))?;
            if raw_handle == 0 || raw_handle == -1 {
                return Err(VulkanError::Invalid(format!(
                    "vkGetSemaphoreWin32HandleKHR returned invalid HANDLE ({raw_handle})"
                )));
            }
            // SAFETY: `vkGetSemaphoreWin32HandleKHR` returned a fresh NT HANDLE owned by the caller.
            Ok(unsafe { OwnedHandle::from_raw_handle(raw_handle as RawHandle) })
        }
    }

    /// Underlying `vk::Semaphore` handle.
    pub fn raw_semaphore(&self) -> vk::Semaphore {
        self.semaphore
    }

    /// Owning [`VulkanDevice`].
    pub fn device(&self) -> &Arc<VulkanDevice> {
        &self.device
    }

    /// Queries the current timeline semaphore counter value via `vkGetSemaphoreCounterValue`.
    pub fn value(&self) -> Result<u64, VulkanError> {
        // SAFETY: `self.semaphore` is a live timeline semaphore belonging to `self.device`.
        unsafe {
            self.device
                .raw_device()
                .get_semaphore_counter_value(self.semaphore)
        }
        .map_err(|code| VulkanError::classify("vkGetSemaphoreCounterValue", code))
    }

    /// Signals the timeline semaphore from the host to `value` via `vkSignalSemaphore`.
    pub fn signal_host(&self, value: u64) -> Result<(), VulkanError> {
        let info = vk::SemaphoreSignalInfo::default()
            .semaphore(self.semaphore)
            .value(value);
        // SAFETY: `self.semaphore` is a live timeline semaphore belonging to `self.device`.
        unsafe { self.device.raw_device().signal_semaphore(&info) }
            .map_err(|code| VulkanError::classify("vkSignalSemaphore", code))
    }

    /// Waits on the host until the timeline semaphore reaches `value`, or until `timeout_ns`
    /// elapses. Returns `Ok(true)` when reached and `Ok(false)` on `VK_TIMEOUT`.
    ///
    /// Passing `timeout_ns > 0` blocks the calling host thread and is intended only for cold,
    /// shutdown, or drain paths; use [`Self::value`] or `timeout_ns == 0` for non-blocking checks.
    pub fn wait_host(&self, value: u64, timeout_ns: u64) -> Result<bool, VulkanError> {
        let semaphores = [self.semaphore];
        let values = [value];
        let info = vk::SemaphoreWaitInfo::default()
            .semaphores(&semaphores)
            .values(&values);
        // SAFETY: `self.semaphore` is a live timeline semaphore belonging to `self.device`, and
        // `semaphores`/`values` stay valid across the call.
        match unsafe { self.device.raw_device().wait_semaphores(&info, timeout_ns) } {
            Ok(()) => Ok(true),
            Err(vk::Result::TIMEOUT) => Ok(false),
            Err(code) => Err(VulkanError::classify("vkWaitSemaphores", code)),
        }
    }
}

impl Drop for ExportableVulkanTimelineSemaphore {
    fn drop(&mut self) {
        // SAFETY: callers retire all GPU work referencing this semaphore before dropping it.
        unsafe {
            self.device
                .raw_device()
                .destroy_semaphore(self.semaphore, None);
        }
    }
}
