//! The CUDA allocation backends.

use std::ffi::c_void;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use euhedral_core::generics::SourceCell;
use euhedral_data_structures::pool::SizeClassPool;
use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single};

use super::{
    AccessDesc, AllocationProp, CuDevicePtr, CuMemHandle, CuMemPool, CuResult, CuStream, CudaError,
    Device, MEM_ACCESS_FLAGS_READWRITE, MEM_ALLOC_GRANULARITY_MINIMUM, MEM_ALLOCATION_TYPE_PINNED,
    MEM_HANDLE_TYPE_NONE, MEM_HANDLE_TYPE_SHAREABLE, MEM_LOCATION_TYPE_DEVICE,
    MEMPOOL_ATTR_RELEASE_THRESHOLD, MemLocation, STREAM_NON_BLOCKING, ShareableHandle,
};
use crate::backend::{AllocError, Backend, Block};
use crate::planner::LocationId;

/// The `OBJECT_ATTRIBUTES` an exportable allocation is created with (`win32HandleMetaData`): only its length set, so
/// the handle gets the default security descriptor and no name. The driver requires it for an NT handle
/// (`CU_MEM_HANDLE_TYPE_WIN32`); no other handle type reads it.
fn default_object_attributes() -> *mut c_void {
    #[cfg(windows)]
    {
        /// `OBJECT_ATTRIBUTES` (winternl.h): 48 bytes on 64-bit Windows.
        #[repr(C)]
        struct ObjectAttributes {
            length: u32,
            root_directory: *mut c_void,
            object_name: *mut c_void,
            attributes: u32,
            security_descriptor: *mut c_void,
            security_quality_of_service: *mut c_void,
        }
        // SAFETY: immutable, and every pointer in it is null.
        unsafe impl Sync for ObjectAttributes {}
        static DEFAULT: ObjectAttributes = ObjectAttributes {
            length: size_of::<ObjectAttributes>() as u32,
            root_directory: std::ptr::null_mut(),
            object_name: std::ptr::null_mut(),
            attributes: 0,
            security_descriptor: std::ptr::null_mut(),
            security_quality_of_service: std::ptr::null_mut(),
        };
        (&raw const DEFAULT).cast_mut().cast()
    }
    #[cfg(not(windows))]
    std::ptr::null_mut()
}

/// `CUDA_ERROR_OUT_OF_MEMORY`.
const OUT_OF_MEMORY: i32 = 2;

fn is_out_of_memory(e: &CudaError) -> bool {
    e.code == OUT_OF_MEMORY
}

/// Runs a driver allocation call directly in production builds; in unit tests, allows
/// deterministic first-attempt `CUDA_ERROR_OUT_OF_MEMORY` injection on the calling thread.
#[inline]
fn run_driver_alloc(size: usize, call: impl FnOnce() -> CuResult) -> CuResult {
    #[cfg(test)]
    {
        oom_fault::intercept(size, call)
    }
    #[cfg(not(test))]
    {
        let _ = size;
        call()
    }
}

fn err(e: CudaError) -> AllocError {
    AllocError {
        what: e.to_string(),
    }
}

/// `cuMemAlloc` / `cuMemFree`. The free synchronizes the device: run it on a reaper.
#[derive(Debug)]
pub struct DeviceMemory {
    pub device: Arc<Device>,
    pub location: LocationId,
}

impl DeviceMemory {
    /// Frees `block` on `device` now, whatever the device's deferral: for a call the owner queued itself (to keep something alive
    /// until the memory is really free). Waits for the device.
    ///
    /// # Safety
    /// A block of a `DeviceMemory` of this device, freed once, unused by host and device.
    pub unsafe fn free_block(device: &Device, block: Block) {
        if let Ok(_c) = device.enter() {
            // SAFETY: the caller's contract.
            unsafe { (device.driver.fns.mem_free)(block.addr) };
        }
    }
}

impl Backend for DeviceMemory {
    fn location(&self) -> LocationId {
        self.location
    }

    fn granted(&self, bytes: u64) -> u64 {
        // cuMemAlloc rounds to 2 MiB pages for large requests and sub-allocates small ones; account what was asked
        // rounded to 512 bytes (its alignment).
        bytes.next_multiple_of(512)
    }

    fn alloc(&self, bytes: u64) -> Result<Block, AllocError> {
        let d = &self.device;
        let _c = d.enter().map_err(err)?;
        let mut ptr = 0;
        let make = |ptr: &mut CuDevicePtr| {
            d.check(
                "cuMemAlloc",
                run_driver_alloc(bytes as usize, || {
                    // SAFETY: out pointer; the context is current.
                    unsafe { (d.driver.fns.mem_alloc)(ptr, bytes as usize) }
                }),
            )
        };
        let mut made = make(&mut ptr);
        if made.as_ref().is_err_and(is_out_of_memory) && d.reclaim_deferred() {
            // The memory was waiting in the device's deferred calls, which are made now: an allocation is a build-time call.
            made = make(&mut ptr);
        }
        made.map_err(err)?;
        Ok(Block {
            addr: ptr,
            bytes,
            handle: 0,
        })
    }

    /// With a deferral attached to the device ([`Device::attach_deferral`]) the free is queued and made at a moment with
    /// nothing in flight; without one it is made here and waits for the device.
    unsafe fn free(&self, block: Block) {
        self.device
            .defer_or_run(crate::Place::Device, block.bytes, move |d| {
                // SAFETY: the caller's contract (a block of this backend, unused).
                unsafe { Self::free_block(d, block) };
            });
    }

    fn free_blocks(&self) -> bool {
        // A free waits for the device unless the device defers it.
        self.device.deferral().is_none()
    }
}

/// Stream-ordered allocation from the device's default pool. Frees are queued on the stream (they never wait);
/// the pool keeps freed memory up to its release threshold, so a steady working set is reused without the driver.
#[derive(Debug)]
pub struct StreamPool {
    pub device: Arc<Device>,
    pub location: LocationId,
    pub stream: CuStream,
    pool: CuMemPool,
}

// SAFETY: the stream and pool handles are process-wide; calls on them are thread-safe per the driver.
unsafe impl Send for StreamPool {}
// SAFETY: as above.
unsafe impl Sync for StreamPool {}

impl StreamPool {
    /// A pool on its own non-blocking stream, keeping up to `keep` bytes of freed memory.
    pub fn new(device: Arc<Device>, location: LocationId, keep: u64) -> Result<Self, CudaError> {
        let d = &device;
        let _c = d.enter()?;
        let mut stream = std::ptr::null_mut();
        // SAFETY: out pointer; the context is current.
        d.check("cuStreamCreate", unsafe {
            (d.driver.fns.stream_create)(&mut stream, STREAM_NON_BLOCKING)
        })?;
        let mut pool = std::ptr::null_mut();
        // SAFETY: out pointer.
        d.check("cuDeviceGetDefaultMemPool", unsafe {
            (d.driver.fns.device_get_default_mem_pool)(&mut pool, d.ordinal)
        })?;
        let mut threshold = keep;
        // SAFETY: the attribute takes a cuuint64_t.
        d.check("cuMemPoolSetAttribute", unsafe {
            (d.driver.fns.mem_pool_set_attribute)(
                pool,
                MEMPOOL_ATTR_RELEASE_THRESHOLD,
                (&raw mut threshold).cast(),
            )
        })?;
        drop(_c);
        Ok(StreamPool {
            device,
            location,
            stream,
            pool,
        })
    }

    /// Gives pool memory above `keep` bytes back to the device.
    pub fn trim(&self, keep: u64) -> Result<(), CudaError> {
        let d = &self.device;
        let _c = d.enter()?;
        // SAFETY: the device's pool.
        d.check("cuMemPoolTrimTo", unsafe {
            (d.driver.fns.mem_pool_trim_to)(self.pool, keep as usize)
        })
    }
}

impl Backend for StreamPool {
    fn location(&self) -> LocationId {
        self.location
    }

    fn granted(&self, bytes: u64) -> u64 {
        bytes.next_multiple_of(512)
    }

    fn alloc(&self, bytes: u64) -> Result<Block, AllocError> {
        let d = &self.device;
        let _c = d.enter().map_err(err)?;
        let mut ptr = 0;
        let make = |ptr: &mut CuDevicePtr| {
            d.check(
                "cuMemAllocAsync",
                run_driver_alloc(bytes as usize, || {
                    // SAFETY: out pointer; our stream.
                    unsafe { (d.driver.fns.mem_alloc_async)(ptr, bytes as usize, self.stream) }
                }),
            )
        };
        let mut made = make(&mut ptr);
        if made.as_ref().is_err_and(is_out_of_memory) && d.reclaim_deferred() {
            made = make(&mut ptr);
        }
        made.map_err(err)?;
        Ok(Block {
            addr: ptr,
            bytes,
            handle: 0,
        })
    }

    unsafe fn free(&self, block: Block) {
        let d = &self.device;
        if let Ok(_c) = d.enter() {
            // SAFETY: the caller's contract; the free is ordered on the stream.
            unsafe { (d.driver.fns.mem_free_async)(block.addr, self.stream) };
        }
    }

    fn free_blocks(&self) -> bool {
        false
    }
}

impl Drop for StreamPool {
    fn drop(&mut self) {
        let d = &self.device;
        if let Ok(_c) = d.enter() {
            // SAFETY: our stream; synchronized so its queued frees ran.
            unsafe {
                (d.driver.fns.stream_synchronize)(self.stream);
                (d.driver.fns.stream_destroy)(self.stream);
            }
        }
    }
}

/// A VMM allocation: physical memory (`cuMemCreate`) mapped at a reserved address, optionally exportable as a
/// [`ShareableHandle`]: a POSIX fd for Vulkan (`VK_EXTERNAL_MEMORY_HANDLE_TYPE_OPAQUE_FD_BIT`) on Unix, an NT handle
/// (`..._OPAQUE_WIN32_BIT`) on Windows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VmmBlock {
    pub ptr: CuDevicePtr,
    /// Bytes mapped: the request rounded up to the granularity.
    pub size: u64,
    pub handle: CuMemHandle,
}

/// `cuMemCreate` + `cuMemAddressReserve` + `cuMemMap` + `cuMemSetAccess`; the free is the reverse.
#[derive(Debug)]
pub struct Vmm {
    pub device: Arc<Device>,
    pub location: LocationId,
    pub exportable: bool,
    pub granularity: u64,
}

impl Vmm {
    pub fn new(
        device: Arc<Device>,
        location: LocationId,
        exportable: bool,
    ) -> Result<Self, CudaError> {
        let prop = Self::prop(&device, exportable);
        let _c = device.enter()?;
        let mut g = 0usize;
        // SAFETY: out pointer, a valid property.
        device.check("cuMemGetAllocationGranularity", unsafe {
            (device.driver.fns.mem_get_allocation_granularity)(
                &mut g,
                &prop,
                MEM_ALLOC_GRANULARITY_MINIMUM,
            )
        })?;
        drop(_c);
        Ok(Vmm {
            device,
            location,
            exportable,
            granularity: g as u64,
        })
    }

    fn prop(device: &Device, exportable: bool) -> AllocationProp {
        AllocationProp {
            kind: MEM_ALLOCATION_TYPE_PINNED,
            requested_handle_types: if exportable {
                MEM_HANDLE_TYPE_SHAREABLE
            } else {
                MEM_HANDLE_TYPE_NONE
            },
            location: MemLocation {
                kind: MEM_LOCATION_TYPE_DEVICE,
                id: device.ordinal,
            },
            win32_handle_meta_data: if exportable {
                default_object_attributes()
            } else {
                std::ptr::null_mut()
            },
            compression_type: 0,
            gpu_direct_rdma_capable: 0,
            usage: 0,
            reserved: [0; 4],
        }
    }

    /// A block of at least `bytes`. When the device is out of memory and calls are waiting in its deferral, they are made
    /// and the allocation is tried once more.
    pub fn alloc_vmm(&self, bytes: u64) -> Result<VmmBlock, CudaError> {
        match self.alloc_vmm_once(bytes) {
            Err(e) if is_out_of_memory(&e) && self.device.reclaim_deferred() => {
                self.alloc_vmm_once(bytes)
            }
            other => other,
        }
    }

    fn alloc_vmm_once(&self, bytes: u64) -> Result<VmmBlock, CudaError> {
        let d = &self.device;
        let f = &d.driver.fns;
        let size = bytes.max(1).next_multiple_of(self.granularity) as usize;
        let prop = Self::prop(d, self.exportable);
        let _c = d.enter()?;
        let mut handle = 0;
        d.check(
            "cuMemCreate",
            run_driver_alloc(size, || {
                // SAFETY: out pointer, a valid property, flags 0.
                unsafe { (f.mem_create)(&mut handle, size, &prop, 0) }
            }),
        )?;
        let mut ptr = 0;
        // SAFETY: out pointer; a reservation of `size` at the granularity.
        if let Err(e) = d.check("cuMemAddressReserve", unsafe {
            (f.mem_address_reserve)(&mut ptr, size, self.granularity as usize, 0, 0)
        }) {
            // SAFETY: the handle just created.
            unsafe { (f.mem_release)(handle) };
            return Err(e);
        }
        // SAFETY: the reserved range and the handle, same size.
        let mapped = d
            .check("cuMemMap", unsafe { (f.mem_map)(ptr, size, 0, handle, 0) })
            .and_then(|()| {
                let access = AccessDesc {
                    location: MemLocation {
                        kind: MEM_LOCATION_TYPE_DEVICE,
                        id: d.ordinal,
                    },
                    flags: MEM_ACCESS_FLAGS_READWRITE,
                };
                // SAFETY: the mapped range; one descriptor.
                d.check("cuMemSetAccess", unsafe {
                    (f.mem_set_access)(ptr, size, &access, 1)
                })
            });
        if let Err(e) = mapped {
            // SAFETY: undo the reservation and the handle (an unmap of an unmapped range fails harmlessly).
            unsafe {
                (f.mem_unmap)(ptr, size);
                (f.mem_address_free)(ptr, size);
                (f.mem_release)(handle);
            }
            return Err(e);
        }
        Ok(VmmBlock {
            ptr,
            size: size as u64,
            handle,
        })
    }

    /// A new shareable handle for the allocation (the caller owns it; the other API's import takes it): a POSIX fd
    /// on Unix, an NT handle on Windows.
    pub fn export_fd(&self, block: &VmmBlock) -> Result<ShareableHandle, CudaError> {
        let d = &self.device;
        let _c = d.enter()?;
        #[cfg(unix)]
        let mut raw: i32 = -1;
        #[cfg(windows)]
        let mut raw: *mut c_void = std::ptr::null_mut();
        // SAFETY: an out pointer of the handle's type (`int` for a POSIX fd, `HANDLE` for an NT handle).
        d.check("cuMemExportToShareableHandle", unsafe {
            (d.driver.fns.mem_export_to_shareable_handle)(
                (&raw mut raw).cast::<c_void>(),
                block.handle,
                MEM_HANDLE_TYPE_SHAREABLE,
                0,
            )
        })?;
        // SAFETY: a new handle from the driver, owned by the caller.
        #[cfg(unix)]
        let owned = unsafe { std::os::fd::FromRawFd::from_raw_fd(raw) };
        // SAFETY: as above.
        #[cfg(windows)]
        let owned = unsafe { std::os::windows::io::FromRawHandle::from_raw_handle(raw) };
        Ok(owned)
    }

    /// # Safety
    /// A block of this backend, freed once, unused by host and device.
    pub unsafe fn free_vmm(&self, block: VmmBlock) {
        let d = &self.device;
        let f = &d.driver.fns;
        if let Ok(_c) = d.enter() {
            // SAFETY: the caller's contract; the reverse of `alloc_vmm`.
            unsafe {
                (f.mem_unmap)(block.ptr, block.size as usize);
                (f.mem_address_free)(block.ptr, block.size as usize);
                (f.mem_release)(block.handle);
            }
        }
    }
}

impl Backend for Vmm {
    fn location(&self) -> LocationId {
        self.location
    }

    fn granted(&self, bytes: u64) -> u64 {
        bytes.max(1).next_multiple_of(self.granularity)
    }

    fn alloc(&self, bytes: u64) -> Result<Block, AllocError> {
        let b = self.alloc_vmm(bytes).map_err(err)?;
        Ok(Block {
            addr: b.ptr,
            bytes: b.size,
            handle: b.handle,
        })
    }

    unsafe fn free(&self, block: Block) {
        // SAFETY: the caller's contract.
        unsafe {
            self.free_vmm(VmmBlock {
                ptr: block.addr,
                size: block.bytes,
                handle: block.handle,
            })
        };
    }

    fn free_blocks(&self) -> bool {
        true
    }
}

/// Pinned host memory (`cuMemHostAlloc`), with released buffers kept by power-of-two size class up to `keep` bytes:
/// a pinned free synchronizes the device (it waits for all queued CUDA work), so it happens only on
/// [`PinnedHost::trim`]. Lock-free: lazy per-class pool and overflow queue.
pub struct PinnedHost {
    pub device: Arc<Device>,
    pub location: LocationId,
    keep: u64,
    classes: SizeClassPool<CLASSES>,
    cached: AtomicU64,
    // Held so the queue outlives its two ends.
    _overflow_queue: MpscQueue<(u64, u64)>,
    overflow_prod: Producer<(u64, u64), Multi>,
    overflow_cons: SourceCell<Consumer<(u64, u64), Single>>,
}

impl std::fmt::Debug for PinnedHost {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("PinnedHost")
            .field("keep", &self.keep)
            .field("cached", &self.cached())
            .finish()
    }
}

/// The smallest pinned size class (64 KiB).
pub const PINNED_MIN_CLASS: u64 = 64 << 10;
const CLASSES: usize = 48;

impl PinnedHost {
    pub fn new(device: Arc<Device>, location: LocationId, keep: u64) -> Self {
        let overflow = MpscQueue::new(16);
        let overflow_prod = overflow.producer();
        let overflow_cons = SourceCell::new(overflow.consumer());
        PinnedHost {
            device,
            location,
            keep,
            classes: SizeClassPool::new(),
            cached: AtomicU64::new(0),
            _overflow_queue: overflow,
            overflow_prod,
            overflow_cons,
        }
    }

    pub fn class_of(bytes: u64) -> u64 {
        bytes.max(PINNED_MIN_CLASS).next_power_of_two()
    }

    fn index(class: u64) -> usize {
        (class.trailing_zeros() - PINNED_MIN_CLASS.trailing_zeros()) as usize
    }

    /// Bytes of released buffers kept for reuse.
    pub fn cached(&self) -> u64 {
        self.cached.load(Ordering::Acquire)
    }

    fn drain_classes(&self, gone: &mut Vec<(u64, u64)>) {
        for i in 0..CLASSES {
            let class = PINNED_MIN_CLASS << i;
            self.classes.drain_class(i, |a| {
                self.cached.fetch_sub(class, Ordering::AcqRel);
                gone.push((a, class));
            });
        }
    }

    fn release_blocks(&self, gone: Vec<(u64, u64)>) {
        if gone.is_empty() {
            return;
        }
        let bytes = gone.iter().map(|&(_, bytes)| bytes).sum();
        // The frees wait for the device: with a deferral attached to the device they are queued and made at a moment with
        // nothing in flight, else now.
        self.device
            .defer_or_run(crate::Place::Host, bytes, move |d| {
                // SAFETY: released buffers of this backend, unused.
                unsafe { Self::free_host(d, &gone) };
            });
    }

    /// Frees the released buffers beyond the limit (and all of them with `everything`). Synchronizes the device.
    pub fn trim(&self, everything: bool) {
        let mut gone = Vec::new();
        if let Some(mut cons) = self.overflow_cons.try_enter() {
            cons.drain_all(|pair| gone.push(pair));
        }
        if everything {
            self.drain_classes(&mut gone);
        }
        self.release_blocks(gone);
    }

    /// Frees the buffers at `released` (address, bytes) on `device` now, whatever the device's deferral, as
    /// [`DeviceMemory::free_block`]. Waits for the device.
    ///
    /// # Safety
    /// Buffers of a `PinnedHost` of this device (address, bytes), each freed once and unused by host and device.
    pub unsafe fn free_host(device: &Device, released: &[(u64, u64)]) {
        if let Ok(_c) = device.enter() {
            for &(a, _) in released {
                // SAFETY: the caller's contract.
                unsafe { (device.driver.fns.mem_free_host)(a as *mut c_void) };
            }
        }
    }
}

impl Backend for PinnedHost {
    fn location(&self) -> LocationId {
        self.location
    }

    fn granted(&self, bytes: u64) -> u64 {
        Self::class_of(bytes)
    }

    fn alloc(&self, bytes: u64) -> Result<Block, AllocError> {
        let class = Self::class_of(bytes);
        if let Some(addr) = self.classes.pop(Self::index(class)) {
            self.cached.fetch_sub(class, Ordering::AcqRel);
            return Ok(Block {
                addr,
                bytes: class,
                handle: 0,
            });
        }
        let d = &self.device;
        let _c = d.enter().map_err(err)?;
        let mut p = std::ptr::null_mut();
        let make = |p: &mut *mut c_void| {
            d.check(
                "cuMemHostAlloc",
                run_driver_alloc(class as usize, || {
                    // SAFETY: out pointer; flags 0 (portable to this context).
                    unsafe { (d.driver.fns.mem_host_alloc)(p, class as usize, 0) }
                }),
            )
        };
        let mut made = make(&mut p);
        if made.as_ref().is_err_and(is_out_of_memory) && d.reclaim_deferred() {
            made = make(&mut p);
        }
        made.map_err(err)?;
        Ok(Block {
            addr: p as u64,
            bytes: class,
            handle: 0,
        })
    }

    unsafe fn free(&self, block: Block) {
        let kept = self
            .cached
            .try_update(Ordering::AcqRel, Ordering::Acquire, |c| {
                (c + block.bytes <= self.keep).then_some(c + block.bytes)
            })
            .is_ok();
        let i = Self::index(block.bytes);
        if kept && self.classes.push(i, block.addr).is_ok() {
            return;
        }
        if kept {
            self.cached.fetch_sub(block.bytes, Ordering::AcqRel);
        }
        let _ = self.overflow_prod.offer((block.addr, block.bytes));
    }

    fn free_blocks(&self) -> bool {
        // A release only caches; `trim` is the blocking part.
        false
    }
}

impl Drop for PinnedHost {
    fn drop(&mut self) {
        let mut gone = Vec::new();
        self.overflow_cons
            .get_mut()
            .drain_all(|pair| gone.push(pair));
        self.drain_classes(&mut gone);
        self.release_blocks(gone);
    }
}

#[cfg(test)]
mod oom_fault {
    use std::cell::Cell;

    use super::{CuResult, OUT_OF_MEMORY};

    thread_local! {
        static REMAINING_OOMS: Cell<u32> = const { Cell::new(0) };
        static ATTEMPTS: Cell<u32> = const { Cell::new(0) };
        static LAST_SIZE: Cell<usize> = const { Cell::new(0) };
    }

    pub(super) struct Guard;

    impl Drop for Guard {
        fn drop(&mut self) {
            REMAINING_OOMS.set(0);
            ATTEMPTS.set(0);
            LAST_SIZE.set(0);
        }
    }

    /// Causes the next `count` driver allocation calls on this thread to fail with
    /// `CUDA_ERROR_OUT_OF_MEMORY`, resetting on drop.
    pub(super) fn inject(count: u32) -> Guard {
        REMAINING_OOMS.set(count);
        ATTEMPTS.set(0);
        LAST_SIZE.set(0);
        Guard
    }

    pub(super) fn remaining() -> u32 {
        REMAINING_OOMS.get()
    }

    pub(super) fn attempts() -> u32 {
        ATTEMPTS.get()
    }

    pub(super) fn last_size() -> usize {
        LAST_SIZE.get()
    }

    pub(super) fn intercept(size: usize, call: impl FnOnce() -> CuResult) -> CuResult {
        ATTEMPTS.set(ATTEMPTS.get().saturating_add(1));
        LAST_SIZE.set(size);
        let left = REMAINING_OOMS.get();
        if left > 0 {
            REMAINING_OOMS.set(left - 1);
            return OUT_OF_MEMORY;
        }
        call()
    }
}

#[cfg(test)]
#[path = "../../tests/unit/cuda/backends.rs"]
mod tests;
