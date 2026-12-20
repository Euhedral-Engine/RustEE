//! Vulkan device-local and persistently mapped pinned-host memory backends.
//!
//! Both [`VulkanDeviceMemory`] and [`VulkanPinnedHost`] implement [`Backend`] over power-of-two
//! size-class sub-allocations backed by large `VkBuffer` + `VkDeviceMemory` slabs, using
//! [`SizeClassPool`] for lock-free steady-state reuse and registering every live slab in
//! [`VulkanDevice::device_buffers`] or [`VulkanDevice::host_buffers`].
//!
//! Thread safety: both backends are `Send + Sync`. Steady-state pooled `alloc` hits and pooled
//! `free` calls are lock-free; cold slab allocation, overflow reuse, oversized dedicated
//! allocation/free, [`trim`](VulkanDeviceMemory::trim), and `Drop` serialize behind a
//! [`LifecycleMutex`].

use std::array;
use std::fmt;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

use ash::vk;
use euhedral_data_structures::pool::SizeClassPool;
use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single};
use euhedral_data_structures::sync::LifecycleMutex;

use super::device::VulkanDevice;
use super::error::VulkanError;
use super::table::BufferTable;
use crate::backend::{AllocError, Backend, Block};
use crate::planner::LocationId;

/// Default size of each pooled `VkBuffer` slab (64 MiB).
pub const DEFAULT_SLAB_BYTES: u64 = 64 * 1024 * 1024;
/// Default minimum sub-allocation alignment and smallest size class (256 bytes).
pub const DEFAULT_ALIGNMENT: u64 = 256;
/// Default retention cap for pooled blocks kept in [`SizeClassPool`] (256 MiB).
pub const DEFAULT_MAX_CACHED_BYTES: u64 = 256 * 1024 * 1024;

const MAX_CLASSES: usize = 64;
const POOLED_HANDLE: u64 = 0;
const DEDICATED_HANDLE: u64 = 1;

/// Configuration for [`VulkanDeviceMemory`] and [`VulkanPinnedHost`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VulkanMemoryOptions {
    /// Byte size of each pooled `VkBuffer` slab (`> 0`, `>= alignment`).
    pub slab_bytes: u64,
    /// Minimum alignment and smallest power-of-two size class (non-zero power of two).
    pub alignment: u64,
    /// Maximum bytes of freed sub-allocations retained in the lock-free reuse pool.
    pub max_cached_bytes: u64,
}

impl Default for VulkanMemoryOptions {
    fn default() -> Self {
        Self {
            slab_bytes: DEFAULT_SLAB_BYTES,
            alignment: DEFAULT_ALIGNMENT,
            max_cached_bytes: DEFAULT_MAX_CACHED_BYTES,
        }
    }
}

impl VulkanMemoryOptions {
    /// Sets the pooled slab byte size (`> 0`, `>= alignment`).
    pub fn with_slab_bytes(mut self, bytes: u64) -> Self {
        self.slab_bytes = bytes;
        self
    }

    /// Sets the minimum alignment and smallest size class (non-zero power of two).
    pub fn with_alignment(mut self, alignment: u64) -> Self {
        self.alignment = alignment;
        self
    }

    /// Sets the retention cap in bytes for pooled blocks held for lock-free reuse.
    pub fn with_max_cached_bytes(mut self, bytes: u64) -> Self {
        self.max_cached_bytes = bytes;
        self
    }

    /// Validates options at entry, returning [`VulkanError::Invalid`] on out-of-range values.
    pub fn validate(&self) -> Result<(), VulkanError> {
        if self.slab_bytes == 0 {
            return Err(VulkanError::Invalid(format!(
                "slab_bytes must be > 0, got {}",
                self.slab_bytes
            )));
        }
        if self.alignment == 0 || !self.alignment.is_power_of_two() {
            return Err(VulkanError::Invalid(format!(
                "alignment must be a non-zero power of two, got {}",
                self.alignment
            )));
        }
        if self.slab_bytes < self.alignment {
            return Err(VulkanError::Invalid(format!(
                "slab_bytes ({}) must be >= alignment ({})",
                self.slab_bytes, self.alignment
            )));
        }
        Ok(())
    }
}

/// Computes the granted byte size for `bytes` under validated `options`.
pub(crate) fn granted_bytes(options: &VulkanMemoryOptions, bytes: u64) -> u64 {
    let min = bytes.max(options.alignment);
    if let Some(class) = min.checked_next_power_of_two()
        && class <= options.slab_bytes
    {
        return class;
    }
    min.checked_next_multiple_of(options.alignment)
        .unwrap_or(u64::MAX)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MemoryDomain {
    Device,
    Host,
}

struct Slab {
    buffer: vk::Buffer,
    memory: vk::DeviceMemory,
    base: u64,
    size: u64,
    initial_offset: u64,
    cursor: u64,
}

impl Slab {
    fn remaining(&self) -> u64 {
        self.size - self.cursor
    }

    fn carved_bytes(&self) -> u64 {
        self.cursor - self.initial_offset
    }

    fn contains(&self, addr: u64) -> bool {
        addr >= self.base && (addr - self.base) < self.size
    }
}

struct SlabState {
    slabs: Vec<Slab>,
    dedicated: Vec<Slab>,
    overflow_cons: Consumer<(usize, u64, u64), Single>,
    cold_free: [Vec<u64>; MAX_CLASSES],
}

impl SlabState {
    fn drain_overflow(&mut self) {
        let cold_free = &mut self.cold_free;
        self.overflow_cons.drain_all(|(class_idx, addr, _bytes)| {
            cold_free[class_idx].push(addr);
        });
    }
}

struct VulkanSlabPool {
    device: Arc<VulkanDevice>,
    location: LocationId,
    domain: MemoryDomain,
    options: VulkanMemoryOptions,
    align_shift: u32,
    classes: SizeClassPool<MAX_CLASSES>,
    cached: AtomicU64,
    slab_count: AtomicUsize,
    overflow_prod: Producer<(usize, u64, u64), Multi>,
    state: LifecycleMutex<SlabState>,
}

fn alloc_err(err: VulkanError) -> AllocError {
    AllocError {
        what: err.to_string(),
    }
}

impl VulkanSlabPool {
    fn new(
        device: Arc<VulkanDevice>,
        location: LocationId,
        domain: MemoryDomain,
        options: VulkanMemoryOptions,
    ) -> Result<Self, VulkanError> {
        options.validate()?;
        let overflow = MpscQueue::new(16);
        let overflow_prod = overflow.producer();
        let overflow_cons = overflow.consumer();
        Ok(Self {
            device,
            location,
            domain,
            options,
            align_shift: options.alignment.trailing_zeros(),
            classes: SizeClassPool::new(),
            cached: AtomicU64::new(0),
            slab_count: AtomicUsize::new(0),
            overflow_prod,
            state: LifecycleMutex::new(SlabState {
                slabs: Vec::new(),
                dedicated: Vec::new(),
                overflow_cons,
                cold_free: array::from_fn(|_| Vec::new()),
            }),
        })
    }

    fn buffer_table(&self) -> &BufferTable {
        match self.domain {
            MemoryDomain::Device => self.device.device_buffers(),
            MemoryDomain::Host => self.device.host_buffers(),
        }
    }

    fn cached_bytes(&self) -> u64 {
        self.cached.load(Ordering::Acquire)
    }

    fn slab_count(&self) -> usize {
        self.slab_count.load(Ordering::Acquire)
    }

    fn granted(&self, bytes: u64) -> u64 {
        granted_bytes(&self.options, bytes)
    }

    fn alloc(&self, bytes: u64) -> Result<Block, AllocError> {
        let min = bytes.max(self.options.alignment);
        if let Some(class) = min.checked_next_power_of_two()
            && class <= self.options.slab_bytes
        {
            let class_idx = (class.trailing_zeros() - self.align_shift) as usize;
            if let Some(addr) = self.classes.pop(class_idx) {
                self.cached.fetch_sub(class, Ordering::AcqRel);
                return Ok(Block {
                    addr,
                    bytes: class,
                    handle: POOLED_HANDLE,
                });
            }
            return self.alloc_pooled_cold(class_idx, class);
        }

        let size = min
            .checked_next_multiple_of(self.options.alignment)
            .ok_or_else(|| AllocError {
                what: format!("allocation size {bytes} overflows u64"),
            })?;
        self.alloc_dedicated(size)
    }

    #[cold]
    fn alloc_pooled_cold(&self, class_idx: usize, class: u64) -> Result<Block, AllocError> {
        let mut state = self.state.lock();
        state.drain_overflow();
        if let Some(addr) = state.cold_free[class_idx].pop() {
            return Ok(Block {
                addr,
                bytes: class,
                handle: POOLED_HANDLE,
            });
        }

        if let Some(slab) = state
            .slabs
            .iter_mut()
            .rev()
            .find(|s| s.remaining() >= class)
        {
            let offset = slab.cursor;
            slab.cursor += class;
            return Ok(Block {
                addr: slab.base + offset,
                bytes: class,
                handle: POOLED_HANDLE,
            });
        }

        let mut slab = self
            .create_slab(self.options.slab_bytes)
            .map_err(alloc_err)?;
        let align_mask = self.options.alignment - 1;
        let rem = slab.base & align_mask;
        let pad = if rem == 0 {
            0
        } else {
            self.options.alignment - rem
        };
        if slab.size.saturating_sub(pad) < class {
            self.destroy_slab(&slab);
            return Err(AllocError {
                what: format!(
                    "slab at {:#x} (size {}) cannot align class {} to {}",
                    slab.base, slab.size, class, self.options.alignment
                ),
            });
        }

        slab.initial_offset = pad;
        slab.cursor = pad + class;
        let addr = slab.base + pad;
        state.slabs.push(slab);
        self.slab_count.fetch_add(1, Ordering::Release);
        Ok(Block {
            addr,
            bytes: class,
            handle: POOLED_HANDLE,
        })
    }

    #[cold]
    fn alloc_dedicated(&self, size: u64) -> Result<Block, AllocError> {
        let mut slab = self.create_slab(size).map_err(alloc_err)?;
        let align_mask = self.options.alignment - 1;
        let rem = slab.base & align_mask;
        let pad = if rem == 0 {
            0
        } else {
            self.options.alignment - rem
        };
        if slab.size.saturating_sub(pad) < size {
            self.destroy_slab(&slab);
            return Err(AllocError {
                what: format!(
                    "dedicated slab at {:#x} (size {}) cannot align {} bytes to {}",
                    slab.base, slab.size, size, self.options.alignment
                ),
            });
        }

        slab.initial_offset = pad;
        slab.cursor = pad + size;
        let addr = slab.base + pad;
        let mut state = self.state.lock();
        state.dedicated.push(slab);
        self.slab_count.fetch_add(1, Ordering::Release);
        Ok(Block {
            addr,
            bytes: size,
            handle: DEDICATED_HANDLE,
        })
    }

    unsafe fn free(&self, block: Block) {
        if block.handle == DEDICATED_HANDLE {
            self.free_dedicated(block.addr);
            return;
        }
        let class_idx = (block.bytes.trailing_zeros() - self.align_shift) as usize;
        let kept = self
            .cached
            .try_update(Ordering::AcqRel, Ordering::Acquire, |c| {
                c.checked_add(block.bytes)
                    .filter(|&next| next <= self.options.max_cached_bytes)
            })
            .is_ok();
        if kept {
            if self.classes.push(class_idx, block.addr).is_ok() {
                return;
            }
            self.cached.fetch_sub(block.bytes, Ordering::AcqRel);
        }
        let _ = self
            .overflow_prod
            .offer((class_idx, block.addr, block.bytes));
    }

    #[cold]
    fn free_dedicated(&self, addr: u64) {
        let mut state = self.state.lock();
        if let Some(pos) = state
            .dedicated
            .iter()
            .position(|s| s.base + s.initial_offset == addr)
        {
            let slab = state.dedicated.swap_remove(pos);
            self.destroy_slab(&slab);
            self.slab_count.fetch_sub(1, Ordering::Release);
        }
    }

    /// Destroys pooled slabs with zero live allocations and unregisters them from the device table.
    #[cold]
    fn trim(&self) {
        let mut state = self.state.lock();
        let mut held: Vec<(usize, u64, u64)> = Vec::new();

        for (class_idx, cold_free) in state.cold_free.iter_mut().enumerate() {
            let Some(shift) = self.align_shift.checked_add(class_idx as u32) else {
                break;
            };
            let Some(class_bytes) = 1u64.checked_shl(shift) else {
                break;
            };
            if class_bytes > self.options.slab_bytes {
                break;
            }
            self.classes.drain_class(class_idx, |addr| {
                self.cached.fetch_sub(class_bytes, Ordering::AcqRel);
                held.push((class_idx, addr, class_bytes));
            });
            for addr in cold_free.drain(..) {
                held.push((class_idx, addr, class_bytes));
            }
        }
        state.overflow_cons.drain_all(|entry| held.push(entry));

        let mut returned_per_slab = vec![0u64; state.slabs.len()];
        let mut block_slab_idx = Vec::with_capacity(held.len());
        for &(_, addr, bytes) in &held {
            let slab_idx = state.slabs.iter().position(|s| s.contains(addr));
            if let Some(si) = slab_idx {
                returned_per_slab[si] += bytes;
            }
            block_slab_idx.push(slab_idx);
        }

        let destroy_flags: Vec<bool> = state
            .slabs
            .iter()
            .enumerate()
            .map(|(si, slab)| returned_per_slab[si] == slab.carved_bytes())
            .collect();

        for ((class_idx, addr, bytes), slab_idx) in held.into_iter().zip(block_slab_idx) {
            if !slab_idx.is_some_and(|si| !destroy_flags[si]) {
                continue;
            }
            let kept = self
                .cached
                .try_update(Ordering::AcqRel, Ordering::Acquire, |c| {
                    c.checked_add(bytes)
                        .filter(|&next| next <= self.options.max_cached_bytes)
                })
                .is_ok();
            if kept {
                if self.classes.push(class_idx, addr).is_ok() {
                    continue;
                }
                self.cached.fetch_sub(bytes, Ordering::AcqRel);
            }
            state.cold_free[class_idx].push(addr);
        }

        let mut idx = 0;
        let mut destroyed = 0usize;
        state.slabs.retain(|slab| {
            let drop_it = destroy_flags[idx];
            idx += 1;
            if drop_it {
                self.destroy_slab(slab);
                destroyed += 1;
                false
            } else {
                true
            }
        });
        if destroyed > 0 {
            self.slab_count.fetch_sub(destroyed, Ordering::Release);
        }
    }

    fn create_slab(&self, needed: u64) -> Result<Slab, VulkanError> {
        let raw_dev = self.device.raw_device();
        let usage = match self.domain {
            MemoryDomain::Device => {
                vk::BufferUsageFlags::SHADER_DEVICE_ADDRESS
                    | vk::BufferUsageFlags::TRANSFER_SRC
                    | vk::BufferUsageFlags::TRANSFER_DST
                    | vk::BufferUsageFlags::STORAGE_BUFFER
            }
            MemoryDomain::Host => {
                vk::BufferUsageFlags::TRANSFER_SRC | vk::BufferUsageFlags::TRANSFER_DST
            }
        };

        let make_buffer = |size: u64| -> Result<(vk::Buffer, vk::MemoryRequirements), VulkanError> {
            let buf_info = vk::BufferCreateInfo::default()
                .size(size)
                .usage(usage)
                .sharing_mode(vk::SharingMode::EXCLUSIVE);
            // SAFETY: `raw_dev` is live and `buf_info` is valid.
            let buffer = unsafe { raw_dev.create_buffer(&buf_info, None) }
                .map_err(|code| VulkanError::classify("vkCreateBuffer", code))?;
            // SAFETY: `buffer` was just created on `raw_dev`.
            let req = unsafe { raw_dev.get_buffer_memory_requirements(buffer) };
            Ok((buffer, req))
        };

        let (size, buffer, req) = match self.domain {
            MemoryDomain::Host => {
                let min_map_align = self.device.properties().min_memory_map_alignment;
                let alloc_size = if self.options.alignment > min_map_align {
                    needed
                        .checked_add(self.options.alignment - 1)
                        .ok_or_else(|| {
                            VulkanError::Invalid(format!(
                                "host slab size {needed} + alignment slack {} overflows u64",
                                self.options.alignment - 1
                            ))
                        })?
                } else {
                    needed
                };
                let (buffer, req) = make_buffer(alloc_size)?;
                (alloc_size, buffer, req)
            }
            MemoryDomain::Device => {
                let (buffer, req) = make_buffer(needed)?;
                if self.options.alignment > req.alignment {
                    // SAFETY: `buffer` is unbound and unused.
                    unsafe { raw_dev.destroy_buffer(buffer, None) };
                    let alloc_size =
                        needed
                            .checked_add(self.options.alignment - 1)
                            .ok_or_else(|| {
                                VulkanError::Invalid(format!(
                                    "device slab size {needed} + alignment slack {} overflows u64",
                                    self.options.alignment - 1
                                ))
                            })?;
                    let (buffer, req) = make_buffer(alloc_size)?;
                    (alloc_size, buffer, req)
                } else {
                    (needed, buffer, req)
                }
            }
        };

        let (required, preferred) = match self.domain {
            MemoryDomain::Device => (
                vk::MemoryPropertyFlags::DEVICE_LOCAL,
                vk::MemoryPropertyFlags::empty(),
            ),
            MemoryDomain::Host => (
                vk::MemoryPropertyFlags::HOST_VISIBLE | vk::MemoryPropertyFlags::HOST_COHERENT,
                vk::MemoryPropertyFlags::HOST_CACHED,
            ),
        };
        let Some(mem_type) =
            self.device
                .find_memory_type(req.memory_type_bits, required, preferred)
        else {
            // SAFETY: `buffer` is unbound and unused.
            unsafe { raw_dev.destroy_buffer(buffer, None) };
            return Err(VulkanError::Unsupported(format!(
                "no suitable {:?} memory type for flags {:?} (type_bits={:#x})",
                self.domain, required, req.memory_type_bits
            )));
        };

        let memory = match self.domain {
            MemoryDomain::Device => {
                let mut flags_info = vk::MemoryAllocateFlagsInfo::default()
                    .flags(vk::MemoryAllocateFlags::DEVICE_ADDRESS);
                let alloc_info = vk::MemoryAllocateInfo::default()
                    .allocation_size(req.size)
                    .memory_type_index(mem_type)
                    .push_next(&mut flags_info);
                // SAFETY: `alloc_info` and `flags_info` stay live across the call.
                unsafe { raw_dev.allocate_memory(&alloc_info, None) }
            }
            MemoryDomain::Host => {
                let alloc_info = vk::MemoryAllocateInfo::default()
                    .allocation_size(req.size)
                    .memory_type_index(mem_type);
                // SAFETY: `alloc_info` stays live across the call.
                unsafe { raw_dev.allocate_memory(&alloc_info, None) }
            }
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

        let base = match self.domain {
            MemoryDomain::Device => {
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
                        "vkGetBufferDeviceAddress returned 0".into(),
                    ));
                }
                device_addr
            }
            MemoryDomain::Host => {
                // SAFETY: `memory` is `HOST_VISIBLE` and not mapped.
                let ptr = match unsafe {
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
                if ptr.is_null() {
                    // SAFETY: `buffer` and `memory` are unused.
                    unsafe {
                        raw_dev.unmap_memory(memory);
                        raw_dev.destroy_buffer(buffer, None);
                        raw_dev.free_memory(memory, None);
                    }
                    return Err(VulkanError::Invalid("vkMapMemory returned null".into()));
                }
                ptr.cast::<u8>().expose_provenance() as u64
            }
        };

        if let Err(err) = self.buffer_table().insert(base, size, buffer) {
            // SAFETY: `buffer` and `memory` were never exposed to any caller.
            unsafe {
                if self.domain == MemoryDomain::Host {
                    raw_dev.unmap_memory(memory);
                }
                raw_dev.destroy_buffer(buffer, None);
                raw_dev.free_memory(memory, None);
            }
            return Err(err);
        }

        Ok(Slab {
            buffer,
            memory,
            base,
            size,
            initial_offset: 0,
            cursor: 0,
        })
    }

    fn destroy_slab(&self, slab: &Slab) {
        destroy_slab_inner(&self.device, self.domain, slab);
    }
}

fn destroy_slab_inner(device: &VulkanDevice, domain: MemoryDomain, slab: &Slab) {
    let table = match domain {
        MemoryDomain::Device => device.device_buffers(),
        MemoryDomain::Host => device.host_buffers(),
    };
    let _ = table.remove(slab.base);
    let raw_dev = device.raw_device();
    // SAFETY: callers retire GPU work before freeing blocks, trimming idle slabs, or dropping the allocator.
    unsafe {
        if domain == MemoryDomain::Host {
            raw_dev.unmap_memory(slab.memory);
        }
        raw_dev.destroy_buffer(slab.buffer, None);
        raw_dev.free_memory(slab.memory, None);
    }
}

impl Drop for VulkanSlabPool {
    fn drop(&mut self) {
        let state = self.state.get_mut();
        for slab in state.slabs.drain(..) {
            destroy_slab_inner(&self.device, self.domain, &slab);
        }
        for slab in state.dedicated.drain(..) {
            destroy_slab_inner(&self.device, self.domain, &slab);
        }
        self.slab_count.store(0, Ordering::Release);
    }
}

/// Device-local Vulkan allocation backend implementing [`Backend`].
///
/// Sub-allocates power-of-two size classes (from `options.alignment` up to `options.slab_bytes`)
/// from large device-local `VkBuffer` slabs with `SHADER_DEVICE_ADDRESS` enabled, reusing freed
/// blocks lock-free through [`SizeClassPool`]. Requests above `options.slab_bytes` use dedicated
/// `VkBuffer` slabs freed directly on [`Backend::free`]. Every live slab is registered in
/// [`VulkanDevice::device_buffers`].
///
/// Thread safety: `Send + Sync`.
pub struct VulkanDeviceMemory {
    pool: VulkanSlabPool,
}

impl fmt::Debug for VulkanDeviceMemory {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VulkanDeviceMemory")
            .field("location", &self.pool.location)
            .field("options", &self.pool.options)
            .field("slab_count", &self.slab_count())
            .field("cached_bytes", &self.cached_bytes())
            .finish()
    }
}

impl VulkanDeviceMemory {
    /// Creates a new device-local Vulkan memory backend for `location`.
    pub fn new(
        device: Arc<VulkanDevice>,
        location: LocationId,
        options: VulkanMemoryOptions,
    ) -> Result<Self, VulkanError> {
        Ok(Self {
            pool: VulkanSlabPool::new(device, location, MemoryDomain::Device, options)?,
        })
    }

    /// Returns the total bytes of freed sub-allocations currently retained for lock-free reuse.
    pub fn cached_bytes(&self) -> u64 {
        self.pool.cached_bytes()
    }

    /// Returns the number of live `VkBuffer` slabs (pooled and dedicated) owned by this backend.
    pub fn slab_count(&self) -> usize {
        self.pool.slab_count()
    }

    /// Returns the immutable configuration this backend was constructed with.
    pub fn options(&self) -> &VulkanMemoryOptions {
        &self.pool.options
    }

    /// Returns the underlying [`VulkanDevice`].
    pub fn device(&self) -> &Arc<VulkanDevice> {
        &self.pool.device
    }

    /// Unregisters and destroys pooled slabs that have no live allocations.
    pub fn trim(&self) {
        self.pool.trim();
    }
}

impl Backend for VulkanDeviceMemory {
    fn location(&self) -> LocationId {
        self.pool.location
    }

    fn granted(&self, bytes: u64) -> u64 {
        self.pool.granted(bytes)
    }

    fn alloc(&self, bytes: u64) -> Result<Block, AllocError> {
        self.pool.alloc(bytes)
    }

    unsafe fn free(&self, block: Block) {
        // SAFETY: the caller guarantees `block` came from this backend, is freed once, and is unused.
        unsafe { self.pool.free(block) };
    }

    fn free_blocks(&self) -> bool {
        false
    }
}

/// Persistently mapped pinned-host Vulkan allocation backend implementing [`Backend`].
///
/// Sub-allocates power-of-two size classes from host-visible, host-coherent (preferring
/// host-cached) `VkBuffer` slabs mapped persistently via `vkMapMemory`. Each returned
/// [`Block::addr`] is the host virtual address, allowing direct wrapping in
/// [`HostAllocation`](crate::HostAllocation) and [`IoMemory`](crate::IoMemory). Every live slab is
/// registered in [`VulkanDevice::host_buffers`].
///
/// Thread safety: `Send + Sync`.
pub struct VulkanPinnedHost {
    pool: VulkanSlabPool,
}

impl fmt::Debug for VulkanPinnedHost {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VulkanPinnedHost")
            .field("location", &self.pool.location)
            .field("options", &self.pool.options)
            .field("slab_count", &self.slab_count())
            .field("cached_bytes", &self.cached_bytes())
            .finish()
    }
}

impl VulkanPinnedHost {
    /// Creates a new persistently mapped pinned-host Vulkan memory backend for `location`.
    pub fn new(
        device: Arc<VulkanDevice>,
        location: LocationId,
        options: VulkanMemoryOptions,
    ) -> Result<Self, VulkanError> {
        Ok(Self {
            pool: VulkanSlabPool::new(device, location, MemoryDomain::Host, options)?,
        })
    }

    /// Returns the total bytes of freed sub-allocations currently retained for lock-free reuse.
    pub fn cached_bytes(&self) -> u64 {
        self.pool.cached_bytes()
    }

    /// Returns the number of live `VkBuffer` slabs (pooled and dedicated) owned by this backend.
    pub fn slab_count(&self) -> usize {
        self.pool.slab_count()
    }

    /// Returns the immutable configuration this backend was constructed with.
    pub fn options(&self) -> &VulkanMemoryOptions {
        &self.pool.options
    }

    /// Returns the underlying [`VulkanDevice`].
    pub fn device(&self) -> &Arc<VulkanDevice> {
        &self.pool.device
    }

    /// Unregisters, unmaps, and destroys pooled slabs that have no live allocations.
    pub fn trim(&self) {
        self.pool.trim();
    }
}

impl Backend for VulkanPinnedHost {
    fn location(&self) -> LocationId {
        self.pool.location
    }

    fn granted(&self, bytes: u64) -> u64 {
        self.pool.granted(bytes)
    }

    fn alloc(&self, bytes: u64) -> Result<Block, AllocError> {
        self.pool.alloc(bytes)
    }

    unsafe fn free(&self, block: Block) {
        // SAFETY: the caller guarantees `block` came from this backend, is freed once, and is unused.
        unsafe { self.pool.free(block) };
    }

    fn free_blocks(&self) -> bool {
        false
    }
}
