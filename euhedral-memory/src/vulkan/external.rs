//! External memory import into Vulkan (`VK_KHR_external_memory_fd` on Unix,
//! `VK_KHR_external_memory_win32` on Windows).
//!
//! Thread safety: [`ExternalVulkanBuffer`] is `Send + Sync` for reading metadata and handles.
//! Callers retire all device work referencing the buffer before dropping it.

use std::fmt;
#[cfg(unix)]
use std::os::fd::{AsRawFd, IntoRawFd, OwnedFd};
#[cfg(windows)]
use std::os::windows::io::{AsRawHandle, OwnedHandle};
use std::sync::Arc;

use ash::vk;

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
