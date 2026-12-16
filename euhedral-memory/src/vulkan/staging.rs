//! Single-owner Vulkan host-visible staging ring backed by [`PlainQueue`].
//!
//! Thread safety: [`StagingRing`] and [`StagingChunk`] are `Send` and `!Sync` (owned by one stream
//! or recording thread with zero atomics and zero locks on the hot path).

use std::fmt;
use std::slice;
use std::sync::Arc;

use ash::vk;
use euhedral_data_structures::queues::PlainQueue;

use super::device::VulkanDevice;
use super::error::VulkanError;

/// Default byte size of each staging chunk (1 MiB).
pub const DEFAULT_STAGING_CHUNK_BYTES: u64 = 1024 * 1024;
/// Default number of chunks in a [`StagingRing`].
pub const DEFAULT_STAGING_CHUNK_COUNT: usize = 16;

/// Configuration for [`StagingRing`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StagingRingOptions {
    /// Byte size of each chunk (`> 0`).
    pub chunk_bytes: u64,
    /// Number of fixed chunks sliced from the ring's backing buffer (`> 0`).
    pub chunk_count: usize,
    /// Whether to enable `SHADER_DEVICE_ADDRESS` on the staging buffer and expose per-chunk GPU
    /// virtual addresses.
    pub with_device_address: bool,
}

impl Default for StagingRingOptions {
    fn default() -> Self {
        Self {
            chunk_bytes: DEFAULT_STAGING_CHUNK_BYTES,
            chunk_count: DEFAULT_STAGING_CHUNK_COUNT,
            with_device_address: true,
        }
    }
}

impl StagingRingOptions {
    /// Sets the byte size of each chunk (`> 0`).
    pub fn with_chunk_bytes(mut self, bytes: u64) -> Self {
        self.chunk_bytes = bytes;
        self
    }

    /// Sets the number of chunks in the ring (`> 0`).
    pub fn with_chunk_count(mut self, count: usize) -> Self {
        self.chunk_count = count;
        self
    }

    /// Sets whether the staging buffer enables `SHADER_DEVICE_ADDRESS`.
    pub fn with_device_address(mut self, enabled: bool) -> Self {
        self.with_device_address = enabled;
        self
    }

    /// Validates options at entry, returning [`VulkanError::Invalid`] on out-of-range values.
    pub fn validate(&self) -> Result<(), VulkanError> {
        if self.chunk_bytes == 0 {
            return Err(VulkanError::Invalid(format!(
                "chunk_bytes must be > 0, got {}",
                self.chunk_bytes
            )));
        }
        if self.chunk_count == 0 {
            return Err(VulkanError::Invalid(format!(
                "chunk_count must be > 0, got {}",
                self.chunk_count
            )));
        }
        if usize::try_from(self.chunk_bytes).is_err()
            || (self.chunk_bytes as usize) > isize::MAX as usize
        {
            return Err(VulkanError::Invalid(format!(
                "chunk_bytes {} exceeds host slice limit",
                self.chunk_bytes
            )));
        }
        let Some(total) = self.chunk_bytes.checked_mul(self.chunk_count as u64) else {
            return Err(VulkanError::Invalid(format!(
                "chunk_bytes ({}) * chunk_count ({}) overflows u64",
                self.chunk_bytes, self.chunk_count
            )));
        };
        if usize::try_from(total).is_err() || (total as usize) > isize::MAX as usize {
            return Err(VulkanError::Invalid(format!(
                "staging ring total size {total} exceeds host address limit"
            )));
        }
        Ok(())
    }
}

/// One exclusively acquired host-mapped chunk from a [`StagingRing`].
///
/// The chunk must be returned to the ring via [`StagingRing::release_on_retire`] (after submission)
/// or [`StagingRing::release_now`] (if unused) before the ring drops.
pub struct StagingChunk {
    buffer: vk::Buffer,
    offset: u64,
    ptr: *mut u8,
    len: usize,
    device_addr: Option<u64>,
    chunk_index: usize,
}

// SAFETY: a `StagingChunk` exclusively owns its disjoint `[offset, offset + len)` sub-range of the
// persistently mapped host-coherent staging buffer until returned to its owning `StagingRing`.
unsafe impl Send for StagingChunk {}

impl fmt::Debug for StagingChunk {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StagingChunk")
            .field("buffer", &self.buffer)
            .field("offset", &self.offset)
            .field("len", &self.len)
            .field("device_addr", &self.device_addr)
            .field("chunk_index", &self.chunk_index)
            .finish()
    }
}

impl StagingChunk {
    /// Borrows the chunk's mapped host bytes as an immutable slice.
    pub fn as_slice(&self) -> &[u8] {
        // SAFETY: `StagingRing::new` validated `len <= isize::MAX` and persistently mapped the
        // backing host-coherent memory; this chunk exclusively owns `[ptr, ptr + len)`.
        unsafe { slice::from_raw_parts(self.ptr, self.len) }
    }

    /// Borrows the chunk's mapped host bytes as a mutable slice.
    pub fn as_mut_slice(&mut self) -> &mut [u8] {
        // SAFETY: `StagingRing::new` validated `len <= isize::MAX` and persistently mapped the
        // backing host-coherent memory; `&mut self` guarantees exclusive access to `[ptr, ptr + len)`.
        unsafe { slice::from_raw_parts_mut(self.ptr, self.len) }
    }

    /// Returns the raw read pointer to the start of this chunk.
    pub fn as_ptr(&self) -> *const u8 {
        self.ptr
    }

    /// Returns the raw write pointer to the start of this chunk.
    pub fn as_mut_ptr(&mut self) -> *mut u8 {
        self.ptr
    }

    /// Returns the backing `vk::Buffer` handle.
    pub fn raw_buffer(&self) -> vk::Buffer {
        self.buffer
    }

    /// Returns the byte offset of this chunk within [`raw_buffer`](Self::raw_buffer).
    pub fn offset(&self) -> u64 {
        self.offset
    }

    /// Returns the chunk length in bytes.
    pub fn len(&self) -> usize {
        self.len
    }

    /// Always `false`: zero-byte chunks are refused at ring construction.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns the 64-bit GPU virtual address of this chunk when `with_device_address` was enabled.
    pub fn device_addr(&self) -> Option<u64> {
        self.device_addr
    }

    /// Returns the chunk's index within `0..ring.chunk_count()`.
    pub fn chunk_index(&self) -> usize {
        self.chunk_index
    }
}

/// Persistently mapped host-visible staging ring partitioned into fixed-size [`StagingChunk`]s.
///
/// Uses single-owner [`PlainQueue`]s for free and in-flight chunk tracking with zero atomics and
/// zero locks on the hot path. Exhaustion returns `None` from [`try_acquire`](Self::try_acquire)
/// without blocking.
///
/// Thread safety: `Send`, `!Sync` (owned by one stream or recording thread). Callers retire all
/// submitted GPU transfers referencing the ring before dropping it.
pub struct StagingRing {
    device: Arc<VulkanDevice>,
    buffer: vk::Buffer,
    memory: vk::DeviceMemory,
    mapped_ptr: *mut u8,
    device_addr: Option<u64>,
    chunk_bytes: u64,
    chunk_count: usize,
    free: PlainQueue<usize>,
    in_flight: PlainQueue<(u64, usize)>,
    in_use: Vec<bool>,
    last_retire_seq: Option<u64>,
}

// SAFETY: `StagingRing` has sole ownership of its mapped host-coherent buffer and all single-owner
// queue state; moving it between threads transfers exclusive ownership cleanly.
unsafe impl Send for StagingRing {}

impl fmt::Debug for StagingRing {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StagingRing")
            .field("buffer", &self.buffer)
            .field("device_addr", &self.device_addr)
            .field("chunk_bytes", &self.chunk_bytes)
            .field("chunk_count", &self.chunk_count)
            .field("free_chunks", &self.free_chunks())
            .field("in_flight_chunks", &self.in_flight_chunks())
            .finish()
    }
}

impl StagingRing {
    /// Creates a new staging ring on `device` with `options`.
    pub fn new(
        device: Arc<VulkanDevice>,
        options: StagingRingOptions,
    ) -> Result<Self, VulkanError> {
        options.validate()?;
        let total_bytes = options.chunk_bytes * (options.chunk_count as u64);
        let raw_dev = device.raw_device();

        let mut usage = vk::BufferUsageFlags::TRANSFER_SRC | vk::BufferUsageFlags::TRANSFER_DST;
        if options.with_device_address {
            usage |= vk::BufferUsageFlags::SHADER_DEVICE_ADDRESS;
        }
        let buf_info = vk::BufferCreateInfo::default()
            .size(total_bytes)
            .usage(usage)
            .sharing_mode(vk::SharingMode::EXCLUSIVE);

        // SAFETY: `raw_dev` is live and `buf_info` is valid.
        let buffer = unsafe { raw_dev.create_buffer(&buf_info, None) }
            .map_err(|code| VulkanError::classify("vkCreateBuffer", code))?;

        // SAFETY: `buffer` belongs to `raw_dev`.
        let req = unsafe { raw_dev.get_buffer_memory_requirements(buffer) };

        let Some(mem_type) = device.find_memory_type(
            req.memory_type_bits,
            vk::MemoryPropertyFlags::HOST_VISIBLE | vk::MemoryPropertyFlags::HOST_COHERENT,
            vk::MemoryPropertyFlags::HOST_CACHED,
        ) else {
            // SAFETY: `buffer` is unbound and unused.
            unsafe { raw_dev.destroy_buffer(buffer, None) };
            return Err(VulkanError::Unsupported(format!(
                "no HOST_VISIBLE | HOST_COHERENT memory type for staging ring (type_bits={:#x})",
                req.memory_type_bits
            )));
        };

        let memory = if options.with_device_address {
            let mut flags_info = vk::MemoryAllocateFlagsInfo::default()
                .flags(vk::MemoryAllocateFlags::DEVICE_ADDRESS);
            let alloc_info = vk::MemoryAllocateInfo::default()
                .allocation_size(req.size)
                .memory_type_index(mem_type)
                .push_next(&mut flags_info);
            // SAFETY: `alloc_info` and `flags_info` stay valid across the call.
            unsafe { raw_dev.allocate_memory(&alloc_info, None) }
        } else {
            let alloc_info = vk::MemoryAllocateInfo::default()
                .allocation_size(req.size)
                .memory_type_index(mem_type);
            // SAFETY: `alloc_info` stays valid across the call.
            unsafe { raw_dev.allocate_memory(&alloc_info, None) }
        }
        .map_err(|code| {
            // SAFETY: `buffer` is unbound and unused.
            unsafe { raw_dev.destroy_buffer(buffer, None) };
            VulkanError::classify("vkAllocateMemory", code)
        })?;

        // SAFETY: `buffer` and `memory` were freshly created with matching requirements.
        if let Err(code) = unsafe { raw_dev.bind_buffer_memory(buffer, memory, 0) } {
            // SAFETY: `buffer` and `memory` are unused.
            unsafe {
                raw_dev.destroy_buffer(buffer, None);
                raw_dev.free_memory(memory, None);
            }
            return Err(VulkanError::classify("vkBindBufferMemory", code));
        }

        let device_addr = if options.with_device_address {
            let addr_info = vk::BufferDeviceAddressInfo::default().buffer(buffer);
            // SAFETY: `buffer` has `SHADER_DEVICE_ADDRESS` and is bound to `DEVICE_ADDRESS` memory.
            let addr = unsafe { raw_dev.get_buffer_device_address(&addr_info) };
            if addr == 0 {
                // SAFETY: `buffer` and `memory` are unused.
                unsafe {
                    raw_dev.destroy_buffer(buffer, None);
                    raw_dev.free_memory(memory, None);
                }
                return Err(VulkanError::Invalid(
                    "vkGetBufferDeviceAddress returned 0 for staging ring".into(),
                ));
            }
            Some(addr)
        } else {
            None
        };

        // SAFETY: `memory` is `HOST_VISIBLE` and unmapped.
        let mapped = match unsafe {
            raw_dev.map_memory(memory, 0, vk::WHOLE_SIZE, vk::MemoryMapFlags::empty())
        } {
            Ok(ptr) => ptr,
            Err(code) => {
                // SAFETY: `buffer` and `memory` are unused and unmapped.
                unsafe {
                    raw_dev.destroy_buffer(buffer, None);
                    raw_dev.free_memory(memory, None);
                }
                return Err(VulkanError::classify("vkMapMemory", code));
            }
        };
        if mapped.is_null() {
            // SAFETY: `buffer` and `memory` are unused.
            unsafe {
                raw_dev.unmap_memory(memory);
                raw_dev.destroy_buffer(buffer, None);
                raw_dev.free_memory(memory, None);
            }
            return Err(VulkanError::Invalid(
                "vkMapMemory returned null for staging ring".into(),
            ));
        }

        let mut free = PlainQueue::bounded(options.chunk_count);
        for idx in 0..options.chunk_count {
            free.offer(idx).expect("free queue matches chunk_count");
        }
        let in_flight = PlainQueue::bounded(options.chunk_count);

        Ok(Self {
            device,
            buffer,
            memory,
            mapped_ptr: mapped.cast::<u8>(),
            device_addr,
            chunk_bytes: options.chunk_bytes,
            chunk_count: options.chunk_count,
            free,
            in_flight,
            in_use: vec![false; options.chunk_count],
            last_retire_seq: None,
        })
    }

    /// Acquires one free chunk without blocking, or returns `None` if all chunks are checked out
    /// or in flight.
    pub fn try_acquire(&mut self) -> Option<StagingChunk> {
        let chunk_index = self.free.poll()?;
        self.in_use[chunk_index] = true;
        let offset = (chunk_index as u64) * self.chunk_bytes;
        // SAFETY: `offset + chunk_bytes <= total_bytes <= isize::MAX` within the mapped slab.
        let ptr = unsafe { self.mapped_ptr.add(offset as usize) };
        let device_addr = self.device_addr.map(|base| base + offset);
        Some(StagingChunk {
            buffer: self.buffer,
            offset,
            ptr,
            len: self.chunk_bytes as usize,
            device_addr,
            chunk_index,
        })
    }

    /// Marks `chunk` as in flight until retirement sequence `seq` is reached.
    ///
    /// # Panics
    /// Panics if `chunk` does not belong to this ring, is not currently acquired, or if `seq` is
    /// smaller than a previously recorded retirement sequence.
    pub fn release_on_retire(&mut self, seq: u64, chunk: StagingChunk) {
        assert_eq!(
            chunk.buffer, self.buffer,
            "StagingChunk does not belong to this StagingRing"
        );
        assert!(
            chunk.chunk_index < self.chunk_count,
            "StagingChunk index {} out of range (chunk_count {})",
            chunk.chunk_index,
            self.chunk_count
        );
        assert!(
            self.in_use[chunk.chunk_index],
            "StagingChunk index {} is not currently acquired",
            chunk.chunk_index
        );
        if let Some(prev) = self.last_retire_seq {
            assert!(
                seq >= prev,
                "retirement seq {seq} must be monotonically non-decreasing (previous {prev})"
            );
        }
        self.in_use[chunk.chunk_index] = false;
        self.last_retire_seq = Some(seq);
        self.in_flight
            .offer((seq, chunk.chunk_index))
            .expect("in_flight capacity matches chunk_count");
    }

    /// Returns an unused `chunk` directly to the free queue (for example, on recording error
    /// before submission).
    ///
    /// # Panics
    /// Panics if `chunk` does not belong to this ring or is not currently acquired.
    pub fn release_now(&mut self, chunk: StagingChunk) {
        assert_eq!(
            chunk.buffer, self.buffer,
            "StagingChunk does not belong to this StagingRing"
        );
        assert!(
            chunk.chunk_index < self.chunk_count,
            "StagingChunk index {} out of range (chunk_count {})",
            chunk.chunk_index,
            self.chunk_count
        );
        assert!(
            self.in_use[chunk.chunk_index],
            "StagingChunk index {} is not currently acquired",
            chunk.chunk_index
        );
        self.in_use[chunk.chunk_index] = false;
        self.free
            .offer(chunk.chunk_index)
            .expect("free capacity matches chunk_count");
    }

    /// Reclaims all head in-flight chunks whose retirement sequence is `<= completed_seq`,
    /// returning how many chunks became free.
    pub fn reclaim(&mut self, completed_seq: u64) -> usize {
        let free = &mut self.free;
        let reclaimed = self.in_flight.drain_while(
            |(_seq, idx)| {
                free.offer(idx).expect("free capacity matches chunk_count");
            },
            |&(seq, _)| seq > completed_seq,
            u64::MAX,
        );
        reclaimed as usize
    }

    /// Queries timeline `semaphore` non-blockingly via `vkGetSemaphoreCounterValue` and reclaims
    /// all in-flight chunks retired at or before the returned counter value.
    pub fn reclaim_from_semaphore(
        &mut self,
        semaphore: vk::Semaphore,
    ) -> Result<usize, VulkanError> {
        if semaphore == vk::Semaphore::null() {
            return Err(VulkanError::Invalid(
                "timeline semaphore handle must not be null".into(),
            ));
        }
        // SAFETY: `semaphore` is a valid timeline `VkSemaphore` belonging to `self.device`.
        let completed = unsafe {
            self.device
                .raw_device()
                .get_semaphore_counter_value(semaphore)
        }
        .map_err(|code| VulkanError::classify("vkGetSemaphoreCounterValue", code))?;
        Ok(self.reclaim(completed))
    }

    /// Returns the number of chunks currently available for immediate acquisition.
    pub fn free_chunks(&self) -> usize {
        self.free.size_long() as usize
    }

    /// Returns the number of chunks currently waiting for retirement.
    pub fn in_flight_chunks(&self) -> usize {
        self.in_flight.size_long() as usize
    }

    /// Returns the byte size of each chunk.
    pub fn chunk_bytes(&self) -> u64 {
        self.chunk_bytes
    }

    /// Returns the total number of chunks in this ring.
    pub fn chunk_count(&self) -> usize {
        self.chunk_count
    }

    /// Returns the backing `vk::Buffer` handle.
    pub fn raw_buffer(&self) -> vk::Buffer {
        self.buffer
    }

    /// Returns the base 64-bit GPU virtual address when `with_device_address` was enabled.
    pub fn device_addr(&self) -> Option<u64> {
        self.device_addr
    }

    /// Returns the owning [`VulkanDevice`].
    pub fn device(&self) -> &Arc<VulkanDevice> {
        &self.device
    }
}

impl Drop for StagingRing {
    fn drop(&mut self) {
        let raw_dev = self.device.raw_device();
        // SAFETY: callers retire all submitted GPU transfers before dropping `StagingRing`.
        unsafe {
            raw_dev.unmap_memory(self.memory);
            raw_dev.destroy_buffer(self.buffer, None);
            raw_dev.free_memory(self.memory, None);
        }
    }
}
