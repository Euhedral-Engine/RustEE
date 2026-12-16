//! Non-serializing Vulkan transfer and fill recording, fill-pattern LUT, and lock-free
//! retirement-coupled host copy-back queue.
//!
//! Thread safety: [`FillPatternLut`] and [`CopyBackQueue`] are `Send + Sync` (lock-free on hot
//! paths, safe inside a `HotScope`). [`CopyBackProducer`], [`CopyBackChunk`], and
//! [`PendingCopyBack`] are `Send`.

use std::fmt;
use std::ptr;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

use euhedral_core::utils::spin_wait::await_while;
use euhedral_data_structures::queues::{
    Consumer, MpscQueue, Multi, PlainQueue, Producer, Single, SpscQueue,
};
use euhedral_data_structures::sync::ClaimCell;
use euhedral_memory::vulkan::{
    BufferRegion, StagingChunk, StagingRing, StagingRingOptions, VulkanDevice, VulkanError, vk,
};

use crate::GpuError;
use crate::api::check_pitched;

use super::error::{from_vulkan, is_fault};
use super::module::PipelineHandle;

/// Stack-allocated batch size for `vkCmdCopyBuffer` regions (zero heap allocation).
pub const COPY_REGION_BATCH: usize = 64;

/// Byte size of the host-visible fill-pattern lookup buffer (`256 * 4` bytes: `[b; 4]` at `b << 2`).
pub const FILL_PATTERN_LUT_BYTES: u64 = 256 * 4;

/// One contiguous byte span within a Vulkan buffer for [`MemsetPlan`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MemsetSpan {
    /// Byte offset from the start of the backing `vk::Buffer`.
    pub offset: u64,
    /// Span length in bytes (`> 0`).
    pub size: u64,
}

/// Disjoint head/body/tail split for filling an arbitrary byte range in a Vulkan buffer.
///
/// - `head` (when `Some`) has length in `1..=3` and brings the cursor to a 4-byte boundary.
/// - `body` (when `Some`) has 4-byte-aligned `offset` and 4-byte-multiple `size >= 4` for
///   `vkCmdFillBuffer`.
/// - `tail` (when `Some`) has length in `1..=3` and covers remaining unaligned trailing bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MemsetPlan {
    pub head: Option<MemsetSpan>,
    pub body: Option<MemsetSpan>,
    pub tail: Option<MemsetSpan>,
}

/// Splits `[offset, offset + bytes)` into disjoint unaligned head, 4-byte-aligned body, and
/// unaligned tail spans.
///
/// Returns `Err(GpuError::Invalid)` if `offset + bytes` overflows `u64`.
pub fn plan_memset(offset: u64, bytes: u64) -> Result<MemsetPlan, GpuError> {
    if offset.checked_add(bytes).is_none() {
        return Err(GpuError::Invalid(format!(
            "memset range [{offset:#x}, +{bytes}) overflows u64"
        )));
    }
    if bytes == 0 {
        return Ok(MemsetPlan {
            head: None,
            body: None,
            tail: None,
        });
    }

    let misalign = offset & 3;
    let (head, cursor, rem) = if misalign != 0 {
        let head_len = (4 - misalign).min(bytes);
        (
            Some(MemsetSpan {
                offset,
                size: head_len,
            }),
            offset + head_len,
            bytes - head_len,
        )
    } else {
        (None, offset, bytes)
    };

    let body_len = rem & !3;
    let body = if body_len > 0 {
        Some(MemsetSpan {
            offset: cursor,
            size: body_len,
        })
    } else {
        None
    };

    let tail_offset = cursor + body_len;
    let tail_len = rem & 3;
    let tail = if tail_len > 0 {
        Some(MemsetSpan {
            offset: tail_offset,
            size: tail_len,
        })
    } else {
        None
    };

    Ok(MemsetPlan { head, body, tail })
}

/// Immutable 1024-byte `TRANSFER_SRC` buffer holding `[b, b, b, b]` at offset `b << 2` for every
/// byte value `b` in `0..=255`, used for unaligned `memset` head/tail copies without consuming
/// staging-ring chunks.
///
/// Thread safety: `Send + Sync` (read-only on the GPU after construction).
pub struct FillPatternLut {
    device: Arc<VulkanDevice>,
    buffer: vk::Buffer,
    memory: vk::DeviceMemory,
}

// SAFETY: `buffer` and `memory` are immutable after construction and destroyed only in `&mut self`
// drop; `VulkanDevice` is `Send + Sync`.
unsafe impl Send for FillPatternLut {}
// SAFETY: as above.
unsafe impl Sync for FillPatternLut {}

impl fmt::Debug for FillPatternLut {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FillPatternLut")
            .field("buffer", &self.buffer)
            .field("memory", &self.memory)
            .finish()
    }
}

impl FillPatternLut {
    /// Allocates and initializes the 1024-byte fill-pattern lookup buffer on `device`.
    pub fn new(device: Arc<VulkanDevice>) -> Result<Self, GpuError> {
        let raw_dev = device.raw_device();
        let buf_info = vk::BufferCreateInfo::default()
            .size(FILL_PATTERN_LUT_BYTES)
            .usage(vk::BufferUsageFlags::TRANSFER_SRC)
            .sharing_mode(vk::SharingMode::EXCLUSIVE);
        // SAFETY: `raw_dev` is live and `buf_info` is valid.
        let buffer = unsafe { raw_dev.create_buffer(&buf_info, None) }
            .map_err(|code| from_vulkan(VulkanError::classify("vkCreateBuffer", code)))?;

        // SAFETY: `buffer` belongs to `raw_dev`.
        let req = unsafe { raw_dev.get_buffer_memory_requirements(buffer) };
        let Some(mem_type) = device.find_memory_type(
            req.memory_type_bits,
            vk::MemoryPropertyFlags::HOST_VISIBLE | vk::MemoryPropertyFlags::HOST_COHERENT,
            vk::MemoryPropertyFlags::DEVICE_LOCAL,
        ) else {
            // SAFETY: `buffer` is unbound and unused.
            unsafe { raw_dev.destroy_buffer(buffer, None) };
            return Err(GpuError::Load(format!(
                "no HOST_VISIBLE | HOST_COHERENT memory type for fill-pattern LUT (type_bits={:#x})",
                req.memory_type_bits
            )));
        };

        let alloc_info = vk::MemoryAllocateInfo::default()
            .allocation_size(req.size)
            .memory_type_index(mem_type);
        // SAFETY: `alloc_info` is valid on `raw_dev`.
        let memory = match unsafe { raw_dev.allocate_memory(&alloc_info, None) } {
            Ok(memory) => memory,
            Err(code) => {
                // SAFETY: `buffer` is unbound and unused.
                unsafe { raw_dev.destroy_buffer(buffer, None) };
                return Err(from_vulkan(VulkanError::classify("vkAllocateMemory", code)));
            }
        };

        // SAFETY: `buffer` and `memory` were freshly created with matching requirements.
        if let Err(code) = unsafe { raw_dev.bind_buffer_memory(buffer, memory, 0) } {
            // SAFETY: `buffer` and `memory` are unused.
            unsafe {
                raw_dev.destroy_buffer(buffer, None);
                raw_dev.free_memory(memory, None);
            }
            return Err(from_vulkan(VulkanError::classify(
                "vkBindBufferMemory",
                code,
            )));
        }

        // SAFETY: `memory` is `HOST_VISIBLE | HOST_COHERENT` and unmapped.
        let mapped = match unsafe {
            raw_dev.map_memory(
                memory,
                0,
                FILL_PATTERN_LUT_BYTES,
                vk::MemoryMapFlags::empty(),
            )
        } {
            Ok(ptr) if !ptr.is_null() => ptr.cast::<u8>(),
            Ok(_) => {
                // SAFETY: `buffer` and `memory` are unused.
                unsafe {
                    raw_dev.unmap_memory(memory);
                    raw_dev.destroy_buffer(buffer, None);
                    raw_dev.free_memory(memory, None);
                }
                return Err(GpuError::Invalid(
                    "vkMapMemory returned null for fill-pattern LUT".into(),
                ));
            }
            Err(code) => {
                // SAFETY: `buffer` and `memory` are unused and unmapped.
                unsafe {
                    raw_dev.destroy_buffer(buffer, None);
                    raw_dev.free_memory(memory, None);
                }
                return Err(from_vulkan(VulkanError::classify("vkMapMemory", code)));
            }
        };

        let mut table = [0u8; FILL_PATTERN_LUT_BYTES as usize];
        for b in 0u8..=255 {
            let base = (b as usize) << 2;
            table[base..base + 4].fill(b);
        }
        // SAFETY: `mapped` is valid for `FILL_PATTERN_LUT_BYTES` writable host-coherent bytes and
        // does not overlap `table`; `unmap_memory` ends the mapping before any GPU submission.
        unsafe {
            ptr::copy_nonoverlapping(table.as_ptr(), mapped, table.len());
            raw_dev.unmap_memory(memory);
        }

        Ok(Self {
            device,
            buffer,
            memory,
        })
    }

    /// Returns the underlying `vk::Buffer` handle.
    pub fn raw_buffer(&self) -> vk::Buffer {
        self.buffer
    }
}

impl Drop for FillPatternLut {
    fn drop(&mut self) {
        let raw_dev = self.device.raw_device();
        // SAFETY: `VulkanGpu` contract requires callers to retire GPU work before dropping `VulkanGpu`.
        unsafe {
            raw_dev.destroy_buffer(self.buffer, None);
            raw_dev.free_memory(self.memory, None);
        }
    }
}

/// Host-readable staging buffer slice consumed by [`CopyBackQueue`].
pub trait CopyBackSource: Send {
    /// Returns the mapped host bytes of this staging chunk.
    fn as_bytes(&self) -> &[u8];
}

impl CopyBackSource for StagingChunk {
    fn as_bytes(&self) -> &[u8] {
        self.as_slice()
    }
}

/// Persistently mapped host-visible staging buffer owned by a recorded Vulkan graph instance.
///
/// Holds `Arc<VulkanDevice>` rather than `Arc<VulkanGpu>` so deferred destruction entries never
/// form a reference cycle.
pub(crate) struct GraphStagingBacking {
    device: Arc<VulkanDevice>,
    buffer: vk::Buffer,
    memory: vk::DeviceMemory,
    mapped_ptr: *mut u8,
    size: usize,
    device_addr: Option<u64>,
}

// SAFETY: `GraphStagingBacking` owns a persistently mapped host-coherent buffer; disjoint regions
// are accessed exclusively by the owning `RecordedInstance` (or read by `CopyBackQueue` after the
// GPU write retires) and freed only when the last `Arc` drops.
unsafe impl Send for GraphStagingBacking {}
// SAFETY: as above; all metadata fields are immutable after construction.
unsafe impl Sync for GraphStagingBacking {}

impl fmt::Debug for GraphStagingBacking {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("GraphStagingBacking")
            .field("buffer", &self.buffer)
            .field("size", &self.size)
            .field("device_addr", &self.device_addr)
            .finish()
    }
}

impl Drop for GraphStagingBacking {
    fn drop(&mut self) {
        let raw_dev = self.device.raw_device();
        // SAFETY: last reference across the owning `RecordedInstance`, deferred destruction queue,
        // and any `CopyBackQueue` segments; GPU work referencing `buffer` has retired or the device
        // is lost.
        unsafe {
            raw_dev.unmap_memory(self.memory);
            raw_dev.destroy_buffer(self.buffer, None);
            raw_dev.free_memory(self.memory, None);
        }
    }
}

impl GraphStagingBacking {
    pub(crate) fn new(
        device: Arc<VulkanDevice>,
        size: usize,
        with_device_address: bool,
    ) -> Result<Arc<Self>, GpuError> {
        if size == 0 || size > isize::MAX as usize {
            return Err(GpuError::Invalid(format!(
                "graph staging buffer size must be in 1..={}, got {size}",
                isize::MAX
            )));
        }
        let raw_dev = device.raw_device();
        let mut usage = vk::BufferUsageFlags::TRANSFER_SRC | vk::BufferUsageFlags::TRANSFER_DST;
        if with_device_address {
            usage |= vk::BufferUsageFlags::SHADER_DEVICE_ADDRESS;
        }
        let buf_info = vk::BufferCreateInfo::default()
            .size(size as u64)
            .usage(usage)
            .sharing_mode(vk::SharingMode::EXCLUSIVE);
        // SAFETY: `raw_dev` is live and `buf_info` has positive size.
        let buffer = unsafe { raw_dev.create_buffer(&buf_info, None) }
            .map_err(|code| from_vulkan(VulkanError::classify("vkCreateBuffer", code)))?;

        // SAFETY: `buffer` belongs to `raw_dev`.
        let req = unsafe { raw_dev.get_buffer_memory_requirements(buffer) };
        let Some(mem_type) = device.find_memory_type(
            req.memory_type_bits,
            vk::MemoryPropertyFlags::HOST_VISIBLE | vk::MemoryPropertyFlags::HOST_COHERENT,
            vk::MemoryPropertyFlags::HOST_CACHED,
        ) else {
            // SAFETY: `buffer` is unbound and unused.
            unsafe { raw_dev.destroy_buffer(buffer, None) };
            return Err(GpuError::Load(format!(
                "no HOST_VISIBLE | HOST_COHERENT memory type for graph staging buffer (type_bits={:#x})",
                req.memory_type_bits
            )));
        };

        let memory = if with_device_address {
            let mut flags_info = vk::MemoryAllocateFlagsInfo::default()
                .flags(vk::MemoryAllocateFlags::DEVICE_ADDRESS);
            let alloc_info = vk::MemoryAllocateInfo::default()
                .allocation_size(req.size)
                .memory_type_index(mem_type)
                .push_next(&mut flags_info);
            // SAFETY: `alloc_info` and `flags_info` stay live across the call on `raw_dev`.
            unsafe { raw_dev.allocate_memory(&alloc_info, None) }
        } else {
            let alloc_info = vk::MemoryAllocateInfo::default()
                .allocation_size(req.size)
                .memory_type_index(mem_type);
            // SAFETY: `alloc_info` is valid on `raw_dev`.
            unsafe { raw_dev.allocate_memory(&alloc_info, None) }
        }
        .map_err(|code| {
            // SAFETY: `buffer` is unbound and unused.
            unsafe { raw_dev.destroy_buffer(buffer, None) };
            from_vulkan(VulkanError::classify("vkAllocateMemory", code))
        })?;

        // SAFETY: `buffer` and `memory` were freshly created with matching requirements.
        if let Err(code) = unsafe { raw_dev.bind_buffer_memory(buffer, memory, 0) } {
            // SAFETY: `buffer` and `memory` are unused.
            unsafe {
                raw_dev.destroy_buffer(buffer, None);
                raw_dev.free_memory(memory, None);
            }
            return Err(from_vulkan(VulkanError::classify(
                "vkBindBufferMemory",
                code,
            )));
        }

        let device_addr = if with_device_address {
            let addr_info = vk::BufferDeviceAddressInfo::default().buffer(buffer);
            // SAFETY: `buffer` has `SHADER_DEVICE_ADDRESS` and is bound to `DEVICE_ADDRESS` memory.
            let addr = unsafe { raw_dev.get_buffer_device_address(&addr_info) };
            if addr == 0 || (addr & 7) != 0 {
                // SAFETY: `buffer` and `memory` are unused.
                unsafe {
                    raw_dev.destroy_buffer(buffer, None);
                    raw_dev.free_memory(memory, None);
                }
                return Err(GpuError::Invalid(format!(
                    "graph staging buffer device address {addr:#x} is null or not 8-byte aligned"
                )));
            }
            Some(addr)
        } else {
            None
        };

        // SAFETY: `memory` is `HOST_VISIBLE | HOST_COHERENT` and unmapped.
        let mapped = match unsafe {
            raw_dev.map_memory(memory, 0, vk::WHOLE_SIZE, vk::MemoryMapFlags::empty())
        } {
            Ok(ptr) if !ptr.is_null() => ptr.cast::<u8>(),
            Ok(_) => {
                // SAFETY: `buffer` and `memory` are unused.
                unsafe {
                    raw_dev.unmap_memory(memory);
                    raw_dev.destroy_buffer(buffer, None);
                    raw_dev.free_memory(memory, None);
                }
                return Err(GpuError::Invalid(
                    "vkMapMemory returned null for graph staging buffer".into(),
                ));
            }
            Err(code) => {
                // SAFETY: `buffer` and `memory` are unused and unmapped.
                unsafe {
                    raw_dev.destroy_buffer(buffer, None);
                    raw_dev.free_memory(memory, None);
                }
                return Err(from_vulkan(VulkanError::classify("vkMapMemory", code)));
            }
        };

        Ok(Arc::new(Self {
            device,
            buffer,
            memory,
            mapped_ptr: mapped,
            size,
            device_addr,
        }))
    }

    pub(crate) fn raw_buffer(&self) -> vk::Buffer {
        self.buffer
    }

    pub(crate) fn size(&self) -> usize {
        self.size
    }

    pub(crate) fn device_addr(&self) -> Option<u64> {
        self.device_addr
    }

    pub(crate) fn mapped_ptr(&self) -> *mut u8 {
        self.mapped_ptr
    }
}

/// Host-readable slice within a [`GraphStagingBacking`] queued for retirement-coupled copy-back.
#[derive(Debug)]
pub(crate) struct GraphStagingSlice {
    backing: Arc<GraphStagingBacking>,
    offset: usize,
    len: usize,
}

// SAFETY: `backing` keeps the persistently mapped buffer alive; `[offset, offset + len)` lies
// within `backing.size` and is read only after the GPU write retires.
unsafe impl Send for GraphStagingSlice {}

impl GraphStagingSlice {
    pub(crate) fn new(backing: Arc<GraphStagingBacking>, offset: usize, len: usize) -> Self {
        debug_assert!(
            offset
                .checked_add(len)
                .is_some_and(|end| end <= backing.size)
        );
        Self {
            backing,
            offset,
            len,
        }
    }
}

impl CopyBackSource for GraphStagingSlice {
    fn as_bytes(&self) -> &[u8] {
        // SAFETY: `offset + len <= backing.size <= isize::MAX`; `backing` keeps the mapping live.
        unsafe { std::slice::from_raw_parts(self.backing.mapped_ptr.add(self.offset), self.len) }
    }
}

/// Internal copy-back source unifying direct lane staging chunks and graph staging slices.
#[derive(Debug)]
pub(crate) enum VulkanCopyBackSource {
    Lane(StagingChunk),
    Graph(GraphStagingSlice),
}

impl CopyBackSource for VulkanCopyBackSource {
    fn as_bytes(&self) -> &[u8] {
        match self {
            Self::Lane(chunk) => chunk.as_bytes(),
            Self::Graph(slice) => slice.as_bytes(),
        }
    }
}

/// One staged host-copy segment queued for retirement-coupled copy into user memory `dst`.
pub struct CopyBackChunk<C> {
    chunk: C,
    dst: *mut u8,
    len: usize,
}

// SAFETY: `CopyBackChunk::new` requires `[dst, dst + len)` to be valid, writable, unaliased, and
// live until retirement completes or `discard_all` returns; `C` is `Send` and exclusively owned.
unsafe impl<C: Send> Send for CopyBackChunk<C> {}

impl<C: fmt::Debug> fmt::Debug for CopyBackChunk<C> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CopyBackChunk")
            .field("chunk", &self.chunk)
            .field("dst", &self.dst)
            .field("len", &self.len)
            .finish()
    }
}

impl<C: CopyBackSource> CopyBackChunk<C> {
    /// Creates a copy-back segment targeting `[dst, dst + len)` from `chunk`.
    ///
    /// Returns `Err(GpuError::Invalid)` if `len > 0 && dst.is_null()` or if `len` exceeds
    /// `chunk.as_bytes().len()`.
    ///
    /// # Safety
    /// When `len > 0`, `[dst, dst + len)` must point to a valid, writable, non-aliasing host
    /// allocation that remains live until the owning [`CopyBackQueue`] either advances
    /// [`CopyBackQueue::visible_completed`] to or past this entry's sequence or completes
    /// [`CopyBackQueue::discard_all`].
    pub unsafe fn new(chunk: C, dst: *mut u8, len: usize) -> Result<Self, GpuError> {
        if len > 0 && dst.is_null() {
            return Err(GpuError::Invalid(
                "copy-back destination host pointer must not be null for non-zero length".into(),
            ));
        }
        let cap = chunk.as_bytes().len();
        if len > cap {
            return Err(GpuError::Invalid(format!(
                "copy-back length {len} exceeds staging chunk length {cap}"
            )));
        }
        Ok(Self { chunk, dst, len })
    }
}

impl<C> CopyBackChunk<C> {
    /// Borrows the underlying staging chunk.
    pub fn chunk(&self) -> &C {
        &self.chunk
    }

    /// Returns the destination host pointer.
    pub fn dst(&self) -> *mut u8 {
        self.dst
    }

    /// Returns the byte count copied into [`dst`](Self::dst).
    pub fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` when `len == 0`.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Consumes this segment and returns the underlying staging chunk.
    pub fn into_chunk(self) -> C {
        self.chunk
    }
}

/// All staged host-copy segments belonging to one submission at timeline sequence `seq`.
#[derive(Debug)]
pub struct PendingCopyBack<C> {
    pub seq: u64,
    pub chunks: Vec<CopyBackChunk<C>>,
}

/// Sticky high bit folded into [`CopyBackQueue::pending_state`] once [`CopyBackQueue::discard_all`]
/// marks the queue failed, ensuring `pending_state` is permanently non-zero after failure begins.
const FAILED_BIT: usize = 1usize << (usize::BITS - 1);
const PENDING_MASK: usize = !FAILED_BIT;

struct CopyBackState<C> {
    incoming_rx: Consumer<PendingCopyBack<C>, Single>,
    pending: PlainQueue<PendingCopyBack<C>>,
    max_seq: u64,
    ordered: bool,
}

impl<C> CopyBackState<C> {
    fn ingest(&mut self) {
        self.incoming_rx.drain(
            |entry| {
                if self.pending.is_empty() {
                    self.max_seq = entry.seq;
                    self.ordered = true;
                } else if entry.seq < self.max_seq {
                    self.ordered = false;
                } else {
                    self.max_seq = entry.seq;
                }
                let _ = self.pending.offer(entry);
            },
            u64::MAX,
        );
    }
}

/// Single-producer handle for enqueuing retirement-coupled host copy-backs into a
/// [`CopyBackQueue`].
///
/// Thread safety: `Send` and `!Sync` (enforces single-producer submission at compile time).
pub struct CopyBackProducer<C: CopyBackSource> {
    incoming_tx: Producer<PendingCopyBack<C>, Single>,
    queue: Arc<CopyBackQueue<C>>,
}

impl<C: CopyBackSource> fmt::Debug for CopyBackProducer<C> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CopyBackProducer")
            .field("queue", &self.queue)
            .finish()
    }
}

impl<C: CopyBackSource> CopyBackProducer<C> {
    /// Enqueues a pending copy-back for submission sequence `entry.seq`.
    ///
    /// If [`CopyBackQueue::discard_all`] has already marked the queue failed, returns all chunks
    /// to the return channel immediately without writing to any destination pointer.
    ///
    /// # Safety
    /// - Every [`CopyBackChunk`] in `entry.chunks` must hold a valid, writable, non-aliasing host
    ///   destination range `[dst, dst + len)` that remains live until either
    ///   [`CopyBackQueue::visible_completed`] reaches `entry.seq` or
    ///   [`CopyBackQueue::discard_all`] returns.
    /// - `push` for `entry.seq` must happen-before any thread calls
    ///   [`CopyBackQueue::drain_through`] with `hw_completed >= entry.seq`.
    pub unsafe fn push(&mut self, entry: PendingCopyBack<C>) {
        // Atomically increment pending count only while `FAILED_BIT` is clear, guarding against
        // overflowing into `FAILED_BIT`. Incrementing before offering ensures `drain_through`'s
        // fast path cannot observe `pending_state == 0` once `entry.seq` becomes visible.
        let reserved =
            self.queue
                .pending_state
                .try_update(Ordering::SeqCst, Ordering::Acquire, |cur| {
                    if (cur & FAILED_BIT) != 0 {
                        return None;
                    }
                    let count = cur & PENDING_MASK;
                    assert!(count < PENDING_MASK, "CopyBackQueue pending count overflow");
                    Some(cur + 1)
                });
        if reserved.is_err() {
            for seg in entry.chunks {
                let _ = self.queue.returned_tx.offer(seg.into_chunk());
            }
            return;
        }

        let seq = entry.seq;
        // Unbounded SPSC queue never refuses and has zero multi-producer slot holes.
        let _ = self.incoming_tx.offer(entry);
        self.queue.incoming_epoch.fetch_add(1, Ordering::SeqCst);
        if self.queue.is_failed_seq_cst() || seq <= self.queue.max_hw.load(Ordering::SeqCst) {
            self.queue.drain_loop();
        }
    }
}

/// Lock-free retirement-coupled queue copying finished device-to-host staging chunks into caller
/// destination buffers before advancing [`visible_completed`](Self::visible_completed).
///
/// Thread safety: `Send + Sync`, lock-free on hot paths, and safe inside a `HotScope`.
/// Submissions enter through the single-owner [`CopyBackProducer`] returned by [`new`](Self::new).
pub struct CopyBackQueue<C: CopyBackSource> {
    returned_tx: Producer<C, Multi>,
    incoming_epoch: AtomicU64,
    max_hw: AtomicU64,
    visible_completed: AtomicU64,
    /// Low bits hold the pending entry count; `FAILED_BIT` is permanently set on `discard_all`.
    pending_state: AtomicUsize,
    state: ClaimCell<CopyBackState<C>>,
}

impl<C: CopyBackSource> fmt::Debug for CopyBackQueue<C> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let state = self.pending_state.load(Ordering::Relaxed);
        f.debug_struct("CopyBackQueue")
            .field(
                "visible_completed",
                &self.visible_completed.load(Ordering::Relaxed),
            )
            .field("max_hw", &self.max_hw.load(Ordering::Relaxed))
            .field("pending_count", &(state & PENDING_MASK))
            .field("failed", &((state & FAILED_BIT) != 0))
            .finish()
    }
}

impl<C: CopyBackSource> CopyBackQueue<C> {
    /// Creates an empty queue paired with its single-owner [`CopyBackProducer`] and the
    /// single-consumer channel receiving spent chunks after copy-back (or fault discard).
    pub fn new() -> (CopyBackProducer<C>, Arc<Self>, Consumer<C, Single>) {
        let incoming = SpscQueue::new(32);
        let incoming_tx = incoming.producer();
        let incoming_rx = incoming.consumer();

        let returned = MpscQueue::new(32);
        let returned_tx = returned.producer();
        let returned_rx = returned.consumer();

        let queue = Arc::new(Self {
            returned_tx,
            incoming_epoch: AtomicU64::new(0),
            max_hw: AtomicU64::new(0),
            visible_completed: AtomicU64::new(0),
            pending_state: AtomicUsize::new(0),
            state: ClaimCell::new(CopyBackState {
                incoming_rx,
                pending: PlainQueue::new(16),
                max_seq: 0,
                ordered: true,
            }),
        });
        let producer = CopyBackProducer {
            incoming_tx,
            queue: queue.clone(),
        };
        (producer, queue, returned_rx)
    }

    /// Returns the highest timeline sequence for which all queued copy-backs have already been
    /// written into their host destinations with `Acquire` visibility.
    pub fn visible_completed(&self) -> u64 {
        self.visible_completed.load(Ordering::Acquire)
    }

    /// Returns `true` when at least one copy-back entry is still pending.
    pub fn has_pending(&self) -> bool {
        (self.pending_state.load(Ordering::Acquire) & PENDING_MASK) != 0
    }

    /// Returns `true` once [`discard_all`](Self::discard_all) has marked the queue failed.
    pub fn is_failed(&self) -> bool {
        (self.pending_state.load(Ordering::Acquire) & FAILED_BIT) != 0
    }

    fn is_failed_seq_cst(&self) -> bool {
        (self.pending_state.load(Ordering::SeqCst) & FAILED_BIT) != 0
    }

    /// Completes all pending copy-backs with `seq <= hw_completed`, advances
    /// [`visible_completed`](Self::visible_completed) with `Release` ordering only after their
    /// bytes are written, and returns the resulting visible watermark.
    ///
    /// Lock-free and non-blocking: if another thread is actively copying, returns the already
    /// published `visible_completed` watermark rather than blocking.
    pub fn drain_through(&self, hw_completed: u64) -> u64 {
        let state = self.pending_state.load(Ordering::Acquire);
        if (state & FAILED_BIT) != 0 {
            self.drain_loop();
            return self.visible_completed.load(Ordering::Acquire);
        }
        let vis = self.visible_completed.load(Ordering::Acquire);
        if hw_completed <= vis {
            return vis;
        }
        // Single atomic load proves both `!failed` (`FAILED_BIT == 0`) and zero pending entries.
        if state == 0 {
            let prev = self
                .visible_completed
                .fetch_max(hw_completed, Ordering::Release);
            return prev.max(hw_completed);
        }
        self.max_hw.fetch_max(hw_completed, Ordering::SeqCst);
        self.drain_loop();
        self.visible_completed.load(Ordering::Acquire)
    }

    /// Marks the queue failed on device loss or poison, waits for any active copy turn to exit,
    /// and discards all pending entries without writing to any destination pointer.
    pub fn discard_all(&self) {
        // Set `FAILED_BIT` strictly before discarding any entry so `pending_state` is permanently
        // non-zero and `drain_through`'s fast path can never observe `state == 0` after failure.
        self.pending_state.fetch_or(FAILED_BIT, Ordering::SeqCst);
        loop {
            let mut guard = loop {
                if let Some(guard) = self.state.try_claim() {
                    break guard;
                }
                await_while(|| self.state.is_claimed());
            };
            let seen_epoch = self.incoming_epoch.load(Ordering::Acquire);
            guard.ingest();
            while let Some(entry) = guard.pending.poll() {
                self.discard_entry(entry);
            }
            guard.ordered = true;
            guard.max_seq = 0;
            guard.release_seq_cst();
            if self.incoming_epoch.load(Ordering::SeqCst) == seen_epoch {
                break;
            }
        }
    }

    fn drain_loop(&self) {
        loop {
            let Some(mut guard) = self.state.try_claim() else {
                return;
            };
            // Load `target_hw` strictly BEFORE `seen_epoch` and `guard.ingest()` so every entry
            // whose push happened-before `max_hw` reached `target_hw` is guaranteed to be ingested
            // before `visible_completed` can advance to `target_hw`.
            let target_hw = self.max_hw.load(Ordering::Acquire);
            let seen_epoch = self.incoming_epoch.load(Ordering::Acquire);
            guard.ingest();
            let mut failed = self.is_failed();

            if failed {
                while let Some(entry) = guard.pending.poll() {
                    self.discard_entry(entry);
                }
                guard.ordered = true;
                guard.max_seq = 0;
            } else {
                failed = self.copy_ready(&mut guard, target_hw);
                if !failed && !self.is_failed() {
                    self.visible_completed
                        .fetch_max(target_hw, Ordering::Release);
                }
            }
            guard.release_seq_cst();

            if self.incoming_epoch.load(Ordering::SeqCst) != seen_epoch
                || (!failed && self.max_hw.load(Ordering::SeqCst) > target_hw)
                || (!failed && self.is_failed_seq_cst())
            {
                continue;
            }
            break;
        }
    }

    /// Copies every pending entry with `seq <= target_hw` into its host destination, switching to
    /// discard mode if `FAILED_BIT` is set concurrently. Returns `true` if failure was observed.
    fn copy_ready(&self, state: &mut CopyBackState<C>, target_hw: u64) -> bool {
        if state.ordered {
            while let Some(front) = state.pending.peek() {
                if self.is_failed() {
                    while let Some(entry) = state.pending.poll() {
                        self.discard_entry(entry);
                    }
                    state.ordered = true;
                    state.max_seq = 0;
                    return true;
                }
                if front.seq > target_hw {
                    break;
                }
                if let Some(entry) = state.pending.poll() {
                    self.copy_entry(entry);
                }
            }
            if state.pending.is_empty() {
                state.max_seq = 0;
            }
            return false;
        }

        // Rare out-of-order path: single pass over `pending`, copying ready entries and keeping
        // entries with `seq > target_hw`.
        let total = state.pending.size_long() as usize;
        let mut still_ordered = true;
        let mut prev_kept = 0u64;
        let mut has_kept = false;
        for _ in 0..total {
            if self.is_failed() {
                while let Some(entry) = state.pending.poll() {
                    self.discard_entry(entry);
                }
                state.ordered = true;
                state.max_seq = 0;
                return true;
            }
            let Some(entry) = state.pending.poll() else {
                break;
            };
            if entry.seq <= target_hw {
                self.copy_entry(entry);
                continue;
            }
            if has_kept && entry.seq < prev_kept {
                still_ordered = false;
            }
            prev_kept = entry.seq;
            has_kept = true;
            let _ = state.pending.offer(entry);
        }
        state.ordered = still_ordered;
        state.max_seq = if has_kept { prev_kept } else { 0 };
        false
    }

    fn copy_entry(&self, entry: PendingCopyBack<C>) {
        for seg in entry.chunks {
            let len = seg.len;
            let dst = seg.dst;
            let chunk = seg.chunk;
            if len > 0 {
                let src = chunk.as_bytes();
                debug_assert!(len <= src.len());
                // SAFETY: `CopyBackChunk::new` and `CopyBackProducer::push` guarantee `[dst, dst + len)`
                // is valid, writable, non-aliasing, and live until `visible_completed` reaches `seq`;
                // `entry.seq <= target_hw` guarantees the GPU write to `chunk` has retired.
                unsafe {
                    ptr::copy_nonoverlapping(src.as_ptr(), dst, len);
                }
            }
            let _ = self.returned_tx.offer(chunk);
        }
        let prev = self.pending_state.fetch_sub(1, Ordering::Release);
        debug_assert!((prev & PENDING_MASK) > 0);
    }

    fn discard_entry(&self, entry: PendingCopyBack<C>) {
        for seg in entry.chunks {
            let _ = self.returned_tx.offer(seg.chunk);
        }
        let prev = self.pending_state.fetch_sub(1, Ordering::Release);
        debug_assert!((prev & PENDING_MASK) > 0);
    }
}

/// Per-submission staging buffers and bound pipelines held until `vkQueueSubmit2` commits, rolled
/// back automatically on recording error, submission error, or panic unwind.
#[derive(Debug, Default)]
pub(crate) struct TransferScratch {
    pub(crate) htod_chunks: Vec<StagingChunk>,
    pub(crate) dtoh_chunks: Vec<CopyBackChunk<VulkanCopyBackSource>>,
    pub(crate) used_pipelines: Vec<Arc<PipelineHandle>>,
    pub(crate) vk_fail: Option<(&'static str, vk::Result)>,
}

/// Resolves `[addr, addr + bytes)` in `device.device_buffers()` or returns `GpuError::Invalid`.
pub(crate) fn resolve_device(
    device: &VulkanDevice,
    addr: u64,
    bytes: usize,
    role: &str,
) -> Result<BufferRegion, GpuError> {
    device
        .device_buffers()
        .lookup(addr, bytes as u64)
        .ok_or_else(|| {
            GpuError::Invalid(format!(
                "{role} device address {addr:#x} (+{bytes} bytes) is not within a registered Vulkan device buffer"
            ))
        })
}

/// Returns the total byte capacity of a [`StagingRing`] configured with `options`.
pub(crate) fn staging_total_bytes(options: &StagingRingOptions) -> u64 {
    options.chunk_bytes * (options.chunk_count as u64)
}

/// Ensures `staging` is initialized on first unpinned transfer, recording any `VK_ERROR_DEVICE_LOST`
/// in `vk_fail` for post-gate poisoning.
pub(crate) fn ensure_staging<'a>(
    staging: &'a mut Option<StagingRing>,
    device: &Arc<VulkanDevice>,
    options: StagingRingOptions,
    vk_fail: &mut Option<(&'static str, vk::Result)>,
) -> Result<&'a mut StagingRing, GpuError> {
    if staging.is_none() {
        match StagingRing::new(device.clone(), options) {
            Ok(ring) => *staging = Some(ring),
            Err(err) => {
                if let VulkanError::Call { call, code } = &err
                    && is_fault(*code)
                {
                    *vk_fail = Some((call, *code));
                }
                return Err(from_vulkan(err));
            }
        }
    }
    Ok(staging.as_mut().expect("initialized above"))
}

/// Acquires `needed` chunks from `ring` without blocking; on exhaustion, invokes `poll_and_reclaim`
/// once and retries, rolling back any partial chunks on refusal (`GpuError::Busy`).
pub(crate) fn acquire_staging_chunks(
    ring: &mut StagingRing,
    needed: usize,
    mut poll_and_reclaim: impl FnMut(&mut StagingRing) -> Result<(), (&'static str, vk::Result)>,
    vk_fail: &mut Option<(&'static str, vk::Result)>,
) -> Result<Vec<StagingChunk>, GpuError> {
    let mut acquired = Vec::with_capacity(needed);
    let mut retried = false;
    while acquired.len() < needed {
        if let Some(chunk) = ring.try_acquire() {
            acquired.push(chunk);
            continue;
        }
        if !retried {
            retried = true;
            if let Err((call, code)) = poll_and_reclaim(ring) {
                for chunk in acquired {
                    let _ = ring.release_now(chunk);
                }
                *vk_fail = Some((call, code));
                return Err(from_vulkan(VulkanError::classify(call, code)));
            }
            continue;
        }
        for chunk in acquired {
            let _ = ring.release_now(chunk);
        }
        return Err(GpuError::Busy);
    }
    Ok(acquired)
}

/// Records `vkCmdCopyBuffer` from a pinned host buffer or staging chunks into `dst`.
///
/// # Safety
/// `cmd` must be a recording command buffer on `device`; `[src, src + bytes)` must be valid for
/// host reads and unaliased with the destination device memory.
#[allow(clippy::too_many_arguments)]
pub(crate) unsafe fn record_copy_to_device(
    device: &Arc<VulkanDevice>,
    staging_options: StagingRingOptions,
    cmd: vk::CommandBuffer,
    dst: u64,
    src: *const u8,
    bytes: usize,
    staging: &mut Option<StagingRing>,
    scratch: &mut TransferScratch,
    poll_and_reclaim: impl FnMut(&mut StagingRing) -> Result<(), (&'static str, vk::Result)>,
) -> Result<(), GpuError> {
    if bytes == 0 {
        return Ok(());
    }
    if src.is_null() {
        return Err(GpuError::Invalid(
            "copy_to_device source host pointer must not be null".into(),
        ));
    }
    let dst_region = resolve_device(device, dst, bytes, "copy_to_device destination")?;
    let raw_dev = device.raw_device();

    // Fast path: zero-copy direct DMA when `src` lies in a `VulkanPinnedHost` slab.
    if let Some(host_region) = device
        .host_buffers()
        .lookup(src.addr() as u64, bytes as u64)
    {
        let region = [vk::BufferCopy {
            src_offset: host_region.offset,
            dst_offset: dst_region.offset,
            size: bytes as u64,
        }];
        // SAFETY: `cmd` is recording on `raw_dev`; both buffer regions were validated in bounds.
        unsafe { raw_dev.cmd_copy_buffer(cmd, host_region.buffer, dst_region.buffer, &region) };
        return Ok(());
    }

    let total_capacity = staging_total_bytes(&staging_options);
    if (bytes as u64) > total_capacity {
        return Err(GpuError::Invalid(format!(
            "unpinned copy_to_device of {bytes} bytes exceeds staging ring capacity of {total_capacity} bytes"
        )));
    }

    let ring = ensure_staging(staging, device, staging_options, &mut scratch.vk_fail)?;
    let chunk_bytes = ring.chunk_bytes() as usize;
    let needed = bytes.div_ceil(chunk_bytes);
    let mut chunks = acquire_staging_chunks(ring, needed, poll_and_reclaim, &mut scratch.vk_fail)?;
    let staging_buf = ring.raw_buffer();

    let mut regions = [vk::BufferCopy::default(); COPY_REGION_BATCH];
    let mut batch_len = 0usize;
    let mut host_off = 0usize;
    let mut dev_off = dst_region.offset;

    for chunk in &mut chunks {
        let n = (bytes - host_off).min(chunk.len());
        // SAFETY: caller guarantees `[src, src + bytes)` is readable; `chunk` exclusively owns
        // `chunk.len() >= n` host-coherent bytes disjoint from `src`.
        unsafe {
            ptr::copy_nonoverlapping(src.add(host_off), chunk.as_mut_ptr(), n);
        }
        regions[batch_len] = vk::BufferCopy {
            src_offset: chunk.offset(),
            dst_offset: dev_off,
            size: n as u64,
        };
        batch_len += 1;
        if batch_len == COPY_REGION_BATCH {
            // SAFETY: `cmd` is recording; all batched regions lie within `staging_buf` and `dst_region`.
            unsafe { raw_dev.cmd_copy_buffer(cmd, staging_buf, dst_region.buffer, &regions) };
            batch_len = 0;
        }
        host_off += n;
        dev_off += n as u64;
    }
    if batch_len > 0 {
        // SAFETY: as above.
        unsafe {
            raw_dev.cmd_copy_buffer(cmd, staging_buf, dst_region.buffer, &regions[..batch_len])
        };
    }

    scratch.htod_chunks.extend(chunks);
    Ok(())
}

/// Records `vkCmdCopyBuffer` from `src` into a pinned host buffer or staging chunks queued for
/// retirement-coupled copy into `dst`.
///
/// # Safety
/// `cmd` must be a recording command buffer on `device`; `[dst, dst + bytes)` must be valid for
/// host writes, unaliased, and remain live until the submission retires.
#[allow(clippy::too_many_arguments)]
pub(crate) unsafe fn record_copy_to_host(
    device: &Arc<VulkanDevice>,
    staging_options: StagingRingOptions,
    cmd: vk::CommandBuffer,
    dst: *mut u8,
    src: u64,
    bytes: usize,
    staging: &mut Option<StagingRing>,
    scratch: &mut TransferScratch,
    poll_and_reclaim: impl FnMut(&mut StagingRing) -> Result<(), (&'static str, vk::Result)>,
) -> Result<(), GpuError> {
    if bytes == 0 {
        return Ok(());
    }
    if dst.is_null() {
        return Err(GpuError::Invalid(
            "copy_to_host destination host pointer must not be null".into(),
        ));
    }
    let src_region = resolve_device(device, src, bytes, "copy_to_host source")?;
    let raw_dev = device.raw_device();

    // Fast path: zero-copy direct DMA when `dst` lies in a `VulkanPinnedHost` slab.
    if let Some(host_region) = device
        .host_buffers()
        .lookup(dst.addr() as u64, bytes as u64)
    {
        let region = [vk::BufferCopy {
            src_offset: src_region.offset,
            dst_offset: host_region.offset,
            size: bytes as u64,
        }];
        // SAFETY: `cmd` is recording on `raw_dev`; both buffer regions were validated in bounds.
        unsafe { raw_dev.cmd_copy_buffer(cmd, src_region.buffer, host_region.buffer, &region) };
        return Ok(());
    }

    let total_capacity = staging_total_bytes(&staging_options);
    if (bytes as u64) > total_capacity {
        return Err(GpuError::Invalid(format!(
            "unpinned copy_to_host of {bytes} bytes exceeds staging ring capacity of {total_capacity} bytes"
        )));
    }

    let ring = ensure_staging(staging, device, staging_options, &mut scratch.vk_fail)?;
    let chunk_bytes = ring.chunk_bytes() as usize;
    let needed = bytes.div_ceil(chunk_bytes);
    let chunks = acquire_staging_chunks(ring, needed, poll_and_reclaim, &mut scratch.vk_fail)?;
    let staging_buf = ring.raw_buffer();

    let mut regions = [vk::BufferCopy::default(); COPY_REGION_BATCH];
    let mut batch_len = 0usize;
    let mut host_off = 0usize;
    let mut dev_off = src_region.offset;

    for chunk in chunks {
        let n = (bytes - host_off).min(chunk.len());
        regions[batch_len] = vk::BufferCopy {
            src_offset: dev_off,
            dst_offset: chunk.offset(),
            size: n as u64,
        };
        batch_len += 1;
        if batch_len == COPY_REGION_BATCH {
            // SAFETY: `cmd` is recording; all batched regions lie within `src_region` and `staging_buf`.
            unsafe { raw_dev.cmd_copy_buffer(cmd, src_region.buffer, staging_buf, &regions) };
            batch_len = 0;
        }
        // SAFETY: caller guarantees `[dst, dst + bytes)` is a single live writable allocation.
        let dst_ptr = unsafe { dst.add(host_off) };
        // SAFETY: `[dst_ptr, dst_ptr + n)` is valid, writable, non-aliasing, and live until retirement.
        let seg = unsafe { CopyBackChunk::new(VulkanCopyBackSource::Lane(chunk), dst_ptr, n) }
            .expect("validated non-null dst and n <= chunk.len()");
        scratch.dtoh_chunks.push(seg);
        host_off += n;
        dev_off += n as u64;
    }
    if batch_len > 0 {
        // SAFETY: as above.
        unsafe {
            raw_dev.cmd_copy_buffer(cmd, src_region.buffer, staging_buf, &regions[..batch_len])
        };
    }

    Ok(())
}

/// Records `vkCmdCopyBuffer` between two registered device buffers.
///
/// # Safety
/// `cmd` must be a recording command buffer on `device`; the source and destination device ranges
/// must not overlap and must stay live until retirement.
pub(crate) unsafe fn record_copy_on_device(
    device: &VulkanDevice,
    cmd: vk::CommandBuffer,
    dst: u64,
    src: u64,
    bytes: usize,
) -> Result<(), GpuError> {
    if bytes == 0 {
        return Ok(());
    }
    let dst_region = resolve_device(device, dst, bytes, "copy_on_device destination")?;
    let src_region = resolve_device(device, src, bytes, "copy_on_device source")?;
    let region = [vk::BufferCopy {
        src_offset: src_region.offset,
        dst_offset: dst_region.offset,
        size: bytes as u64,
    }];
    // SAFETY: `cmd` is recording on `device`; both buffer regions were validated in bounds.
    unsafe {
        device
            .raw_device()
            .cmd_copy_buffer(cmd, src_region.buffer, dst_region.buffer, &region)
    };
    Ok(())
}

/// Records pitched device-to-device copy via `vkCmdCopyBuffer` (collapsing contiguous layouts to
/// one region and batching non-contiguous rows in stack chunks of [`COPY_REGION_BATCH`]).
///
/// # Safety
/// `cmd` must be a recording command buffer on `device`; source and destination row ranges must
/// not overlap and must stay live until retirement.
#[allow(clippy::too_many_arguments)]
pub(crate) unsafe fn record_copy_pitched_on_device(
    device: &VulkanDevice,
    cmd: vk::CommandBuffer,
    dst: u64,
    dst_pitch: usize,
    src: u64,
    src_pitch: usize,
    row_bytes: usize,
    rows: usize,
) -> Result<(), GpuError> {
    let (dst_span, src_span) = check_pitched(dst_pitch, src_pitch, row_bytes, rows)?;
    if rows == 0 || row_bytes == 0 {
        return Ok(());
    }
    let dst_region = resolve_device(device, dst, dst_span, "copy_pitched_on_device destination")?;
    let src_region = resolve_device(device, src, src_span, "copy_pitched_on_device source")?;
    let raw_dev = device.raw_device();

    if rows == 1 || (dst_pitch == row_bytes && src_pitch == row_bytes) {
        let region = [vk::BufferCopy {
            src_offset: src_region.offset,
            dst_offset: dst_region.offset,
            size: (row_bytes * rows) as u64,
        }];
        // SAFETY: `cmd` is recording; `row_bytes * rows` equals `dst_span`/`src_span` (validated).
        unsafe { raw_dev.cmd_copy_buffer(cmd, src_region.buffer, dst_region.buffer, &region) };
        return Ok(());
    }

    let mut batch = [vk::BufferCopy::default(); COPY_REGION_BATCH];
    let mut batch_len = 0usize;
    let src_stride = src_pitch as u64;
    let dst_stride = dst_pitch as u64;
    let width = row_bytes as u64;

    for row in 0..rows {
        let r = row as u64;
        batch[batch_len] = vk::BufferCopy {
            src_offset: src_region.offset + r * src_stride,
            dst_offset: dst_region.offset + r * dst_stride,
            size: width,
        };
        batch_len += 1;
        if batch_len == COPY_REGION_BATCH {
            // SAFETY: `cmd` is recording; every row lies within validated `src_span` and `dst_span`.
            unsafe { raw_dev.cmd_copy_buffer(cmd, src_region.buffer, dst_region.buffer, &batch) };
            batch_len = 0;
        }
    }
    if batch_len > 0 {
        // SAFETY: as above.
        unsafe {
            raw_dev.cmd_copy_buffer(
                cmd,
                src_region.buffer,
                dst_region.buffer,
                &batch[..batch_len],
            )
        };
    }

    Ok(())
}

/// Records `memset` onto `dst` using `vkCmdFillBuffer` for the 4-byte-aligned body and
/// `vkCmdCopyBuffer` from `fill_lut` for any 1..3-byte unaligned head or tail.
///
/// # Safety
/// `cmd` must be a recording command buffer on `device`; `fill_lut` must be the device's
/// initialized [`FillPatternLut`] buffer; `[dst, dst + bytes)` must stay live until retirement.
pub(crate) unsafe fn record_memset(
    device: &VulkanDevice,
    fill_lut: vk::Buffer,
    cmd: vk::CommandBuffer,
    dst: u64,
    value: u8,
    bytes: usize,
) -> Result<(), GpuError> {
    if bytes == 0 {
        return Ok(());
    }
    let dst_region = resolve_device(device, dst, bytes, "memset destination")?;
    let plan = plan_memset(dst_region.offset, bytes as u64)?;
    let raw_dev = device.raw_device();
    let lut_offset = (value as u64) << 2;

    if let Some(head) = plan.head {
        let region = [vk::BufferCopy {
            src_offset: lut_offset,
            dst_offset: head.offset,
            size: head.size,
        }];
        // SAFETY: `cmd` is recording; `head.size <= 3` fits inside `[lut_offset, lut_offset + 4)`
        // and inside `dst_region`.
        unsafe { raw_dev.cmd_copy_buffer(cmd, fill_lut, dst_region.buffer, &region) };
    }
    if let Some(body) = plan.body {
        let word = u32::from_ne_bytes([value; 4]);
        // SAFETY: `cmd` is recording; `body.offset` and `body.size` are 4-byte aligned and in bounds.
        unsafe { raw_dev.cmd_fill_buffer(cmd, dst_region.buffer, body.offset, body.size, word) };
    }
    if let Some(tail) = plan.tail {
        let region = [vk::BufferCopy {
            src_offset: lut_offset,
            dst_offset: tail.offset,
            size: tail.size,
        }];
        // SAFETY: `cmd` is recording; `tail.size <= 3` fits inside `[lut_offset, lut_offset + 4)`
        // and inside `dst_region`.
        unsafe { raw_dev.cmd_copy_buffer(cmd, fill_lut, dst_region.buffer, &region) };
    }

    Ok(())
}
