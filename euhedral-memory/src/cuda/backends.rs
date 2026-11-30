//! The CUDA allocation backends.

use std::ffi::c_void;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use euhedral_data_structures::queues::{Consumer, MpmcQueue, Multi, Producer};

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
/// a pinned free synchronizes the device (3 ms per 64 MiB idle; it waits for all queued CUDA work), so it happens
/// only on [`PinnedHost::trim`]. Lock-free: one queue per size class.
pub struct PinnedHost {
    pub device: Arc<Device>,
    pub location: LocationId,
    keep: u64,
    classes: Vec<(Producer<u64, Multi>, Consumer<u64, Multi>)>,
    cached: AtomicU64,
    overflow: Ends<(u64, u64)>,
}

impl std::fmt::Debug for PinnedHost {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("PinnedHost")
            .field("keep", &self.keep)
            .field("cached", &self.cached())
            .finish()
    }
}

/// A lock-free queue's two ends.
type Ends<T> = (Producer<T, Multi>, Consumer<T, Multi>);

/// The smallest pinned size class (64 KiB).
pub const PINNED_MIN_CLASS: u64 = 64 << 10;
const CLASSES: usize = 48;

impl PinnedHost {
    pub fn new(device: Arc<Device>, location: LocationId, keep: u64) -> Self {
        let classes = (0..CLASSES)
            .map(|_| {
                let q = MpmcQueue::<u64>::new(16);
                (q.producer(), q.consumer())
            })
            .collect();
        let o = MpmcQueue::new(16);
        PinnedHost {
            device,
            location,
            keep,
            classes,
            cached: AtomicU64::new(0),
            overflow: (o.producer(), o.consumer()),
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

    /// Frees the released buffers beyond the limit (and all of them with `everything`). Synchronizes the device.
    pub fn trim(&self, everything: bool) {
        let mut gone = Vec::new();
        self.overflow
            .1
            .drain_all(|(a, bytes)| gone.push((a, bytes)));
        if everything {
            for (i, (_, c)) in self.classes.iter().enumerate() {
                let class = PINNED_MIN_CLASS << i;
                c.drain_all(|a| {
                    self.cached.fetch_sub(class, Ordering::AcqRel);
                    gone.push((a, class));
                });
            }
        }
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
        if let Some(addr) = self
            .classes
            .get(Self::index(class))
            .and_then(|(_, c)| c.poll())
        {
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
        if kept && i < CLASSES && self.classes[i].0.offer(block.addr).is_ok() {
            return;
        }
        if kept {
            self.cached.fetch_sub(block.bytes, Ordering::AcqRel);
        }
        let _ = self.overflow.0.offer((block.addr, block.bytes));
    }

    fn free_blocks(&self) -> bool {
        // A release only caches; `trim` is the blocking part.
        false
    }
}

impl Drop for PinnedHost {
    fn drop(&mut self) {
        self.trim(true);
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
mod tests {
    use std::env;
    use std::ffi::c_void;
    use std::ptr;
    use std::slice;
    use std::sync::Arc;

    use super::super::Driver;
    use super::{
        CuDevicePtr, CuStream, Device, DeviceMemory, OUT_OF_MEMORY, PinnedHost,
        STREAM_NON_BLOCKING, StreamPool, Vmm, oom_fault,
    };
    use crate::{Backend, Bounds, DeferredCalls, LocationId, Place};

    const DEFERRED_BYTES: u64 = 1 << 20;
    const RETRY_BYTES: u64 = 3 << 20;

    fn skip(reason: &str) {
        eprintln!("DEVICE-TEST-SKIPPED: {reason}");
        assert!(
            env::var_os("EUHEDRAL_DEVICE_REQUIRED").is_none(),
            "EUHEDRAL_DEVICE_REQUIRED is set and the test would have skipped: {reason}"
        );
    }

    fn device() -> Option<Arc<Device>> {
        let driver = match Driver::shared() {
            Ok(driver) => driver,
            Err(e) => {
                skip(&format!("no CUDA driver ({e})"));
                return None;
            }
        };
        match Device::open(driver, 0) {
            Ok(device) => Some(device),
            Err(e) => {
                skip(&format!("no CUDA device ({e:?})"));
                None
            }
        }
    }

    /// Destroys a temporary test stream on drop so cleanup runs even if an assertion fails.
    struct TempStream<'a> {
        device: &'a Device,
        stream: CuStream,
    }

    impl Drop for TempStream<'_> {
        fn drop(&mut self) {
            if let Ok(_c) = self.device.enter() {
                // SAFETY: `self.stream` was created on this device's primary context and is unused after drop.
                unsafe {
                    (self.device.driver.fns.stream_synchronize)(self.stream);
                    (self.device.driver.fns.stream_destroy)(self.stream);
                }
            }
        }
    }

    /// Synchronizes a stream on drop if not yet synchronized, so async copies into stack locals
    /// complete before those locals leave scope on unwind (including on borrowed streams).
    struct SyncOnDrop<'a> {
        device: &'a Device,
        stream: CuStream,
        synced: bool,
    }

    impl Drop for SyncOnDrop<'_> {
        fn drop(&mut self) {
            if !self.synced
                && let Ok(_c) = self.device.enter()
            {
                // SAFETY: `self.stream` is a live stream on this device's primary context;
                // synchronizing before stack locals leave scope prevents DMA into a popped frame.
                unsafe {
                    (self.device.driver.fns.stream_synchronize)(self.stream);
                }
            }
        }
    }

    /// Fills the entire device allocation with a sentinel byte and reads back its first and last
    /// bytes to confirm the retried allocation is mapped and usable across all `bytes`.
    fn verify_device_block_usable(
        dev: &Device,
        stream: Option<CuStream>,
        ptr: CuDevicePtr,
        bytes: u64,
    ) {
        assert!(
            bytes >= 1,
            "verify_device_block_usable requires bytes >= 1, got {bytes}"
        );
        const SENTINEL: u8 = 0xA5;
        let _c = dev.enter().unwrap();
        let temp = stream.is_none().then(|| {
            let mut created = ptr::null_mut();
            // SAFETY: out pointer; the context is current.
            dev.check("cuStreamCreate", unsafe {
                (dev.driver.fns.stream_create)(&mut created, STREAM_NON_BLOCKING)
            })
            .unwrap();
            TempStream {
                device: dev,
                stream: created,
            }
        });
        let s = stream.unwrap_or_else(|| temp.as_ref().unwrap().stream);
        // SAFETY: `ptr` is a valid device allocation of `bytes` bytes on this context and stream.
        dev.check("cuMemsetD8Async", unsafe {
            (dev.driver.fns.memset_d8_async)(ptr, SENTINEL, bytes as usize, s)
        })
        .unwrap();
        let mut first = 0u8;
        let mut last = 0u8;
        // Declared after `first` and `last` so it drops before them on unwind, synchronizing `s`
        // before the stack locals leave scope.
        let mut sync_guard = SyncOnDrop {
            device: dev,
            stream: s,
            synced: false,
        };
        // SAFETY: copying 1 byte from the first and last addresses of `[ptr, ptr + bytes)` into
        // local buffers that stay live until `cuStreamSynchronize` returns (or `sync_guard` drops).
        dev.check("cuMemcpyDtoHAsync(first)", unsafe {
            (dev.driver.fns.memcpy_dtoh_async)((&raw mut first).cast::<c_void>(), ptr, 1, s)
        })
        .unwrap();
        // SAFETY: as above; `bytes >= 1`, so `ptr + bytes - 1` is the last valid byte of the block.
        dev.check("cuMemcpyDtoHAsync(last)", unsafe {
            (dev.driver.fns.memcpy_dtoh_async)(
                (&raw mut last).cast::<c_void>(),
                ptr + bytes - 1,
                1,
                s,
            )
        })
        .unwrap();
        // SAFETY: `s` is a live stream on the current context.
        dev.check("cuStreamSynchronize", unsafe {
            (dev.driver.fns.stream_synchronize)(s)
        })
        .unwrap();
        sync_guard.synced = true;
        assert_eq!(first, SENTINEL, "first byte of retried device allocation");
        assert_eq!(last, SENTINEL, "last byte of retried device allocation");
    }

    fn sync_context(dev: &Device) {
        let _c = dev.enter().unwrap();
        // SAFETY: the primary context is current.
        dev.check("cuCtxSynchronize", unsafe {
            (dev.driver.fns.ctx_synchronize)()
        })
        .unwrap();
    }

    /// Allocates one small `DeviceMemory` block, attaches `DeferredCalls` to `dev`, and queues its
    /// free so `calls.pending() == 1`.
    fn defer_device_block(dev: &Arc<Device>) -> (Arc<DeferredCalls>, DeviceMemory) {
        let mem = DeviceMemory {
            device: dev.clone(),
            location: LocationId(0),
        };
        let first = mem.alloc(DEFERRED_BYTES).unwrap();
        let calls = DeferredCalls::new(Bounds::default());
        dev.attach_deferral(calls.handle())
            .expect("the first deferral");
        // SAFETY: `first` came from `mem` and nothing uses it.
        unsafe { mem.free(first) };
        assert_eq!(calls.pending(), 1);
        assert_eq!(calls.pending_bytes(Place::Device), DEFERRED_BYTES);
        (calls, mem)
    }

    #[test]
    fn device_memory_oom_reclaims_deferred_frees_and_retries_successfully() {
        let Some(dev) = device() else { return };
        let (calls, mem) = defer_device_block(&dev);

        let _fault = oom_fault::inject(1);
        let block = mem.alloc(RETRY_BYTES).unwrap();
        assert_ne!(block.addr, 0);
        assert_eq!(block.bytes, RETRY_BYTES);
        assert_eq!(calls.pending(), 0, "deferred free ran before retry");
        assert_eq!(calls.pending_bytes(Place::Device), 0);
        assert_eq!(oom_fault::attempts(), 2);
        assert_eq!(oom_fault::remaining(), 0);
        assert_eq!(oom_fault::last_size(), RETRY_BYTES as usize);
        drop(_fault);

        verify_device_block_usable(&dev, None, block.addr, block.bytes);
        // SAFETY: `block` came from `mem` and the verification stream has synchronized.
        unsafe { mem.free(block) };
        assert_eq!(calls.drain(), 1);
        assert_eq!(calls.pending(), 0);
        sync_context(&dev);
    }

    #[test]
    fn device_memory_double_oom_reclaims_once_and_returns_error() {
        let Some(dev) = device() else { return };
        let (calls, mem) = defer_device_block(&dev);

        let _fault = oom_fault::inject(2);
        let err = mem.alloc(RETRY_BYTES).unwrap_err();
        assert!(
            err.what.contains("CUDA_ERROR_OUT_OF_MEMORY"),
            "unexpected error: {err}"
        );
        assert_eq!(calls.pending(), 0, "deferred free still ran once");
        assert_eq!(calls.pending_bytes(Place::Device), 0);
        assert_eq!(oom_fault::attempts(), 2, "retried once without looping");
        assert_eq!(oom_fault::remaining(), 0);
        drop(_fault);

        // With nothing waiting to reclaim, a single OOM does not retry.
        let _fault = oom_fault::inject(1);
        let err = mem.alloc(RETRY_BYTES).unwrap_err();
        assert!(err.what.contains("CUDA_ERROR_OUT_OF_MEMORY"));
        assert_eq!(oom_fault::attempts(), 1);
        assert_eq!(oom_fault::remaining(), 0);
    }

    #[test]
    fn stream_pool_oom_reclaims_deferred_frees_and_retries_successfully() {
        let Some(dev) = device() else { return };
        let (calls, _mem) = defer_device_block(&dev);
        let pool = StreamPool::new(dev.clone(), LocationId(0), 0).unwrap();

        let _fault = oom_fault::inject(1);
        let block = pool.alloc(RETRY_BYTES).unwrap();
        assert_ne!(block.addr, 0);
        assert_eq!(block.bytes, RETRY_BYTES);
        assert_eq!(calls.pending(), 0, "deferred free ran before retry");
        assert_eq!(calls.pending_bytes(Place::Device), 0);
        assert_eq!(oom_fault::attempts(), 2);
        assert_eq!(oom_fault::remaining(), 0);
        assert_eq!(oom_fault::last_size(), RETRY_BYTES as usize);
        drop(_fault);

        verify_device_block_usable(&dev, Some(pool.stream), block.addr, block.bytes);
        // SAFETY: `block` came from `pool` and is unused on `pool.stream`.
        unsafe { pool.free(block) };
        {
            let _c = dev.enter().unwrap();
            // SAFETY: `pool.stream` is live on this context.
            dev.check("cuStreamSynchronize", unsafe {
                (dev.driver.fns.stream_synchronize)(pool.stream)
            })
            .unwrap();
        }
        drop(pool);
        sync_context(&dev);
    }

    #[test]
    fn stream_pool_double_oom_reclaims_once_and_returns_error() {
        let Some(dev) = device() else { return };
        let (calls, _mem) = defer_device_block(&dev);
        let pool = StreamPool::new(dev.clone(), LocationId(0), 0).unwrap();

        let _fault = oom_fault::inject(2);
        let err = pool.alloc(RETRY_BYTES).unwrap_err();
        assert!(
            err.what.contains("CUDA_ERROR_OUT_OF_MEMORY"),
            "unexpected error: {err}"
        );
        assert_eq!(calls.pending(), 0, "deferred free still ran once");
        assert_eq!(calls.pending_bytes(Place::Device), 0);
        assert_eq!(oom_fault::attempts(), 2, "retried once without looping");
        assert_eq!(oom_fault::remaining(), 0);
        drop(_fault);

        // With nothing waiting to reclaim, a single OOM does not retry.
        let _fault = oom_fault::inject(1);
        let err = pool.alloc(RETRY_BYTES).unwrap_err();
        assert!(err.what.contains("CUDA_ERROR_OUT_OF_MEMORY"));
        assert_eq!(oom_fault::attempts(), 1);
        assert_eq!(oom_fault::remaining(), 0);
    }

    #[test]
    fn vmm_oom_reclaims_deferred_frees_and_retries_successfully() {
        let Some(dev) = device() else { return };
        let (calls, _mem) = defer_device_block(&dev);
        let vmm = Vmm::new(dev.clone(), LocationId(0), false).unwrap();
        let requested = vmm.granularity + (1 << 20);
        let expected_size = requested.next_multiple_of(vmm.granularity);

        let _fault = oom_fault::inject(1);
        let block = vmm.alloc_vmm(requested).unwrap();
        assert_ne!(block.ptr, 0);
        assert_ne!(block.handle, 0);
        assert!(block.size >= requested);
        assert_eq!(block.size, expected_size);
        assert_eq!(block.size % vmm.granularity, 0);
        assert_eq!(calls.pending(), 0, "deferred free ran before retry");
        assert_eq!(calls.pending_bytes(Place::Device), 0);
        assert_eq!(oom_fault::attempts(), 2);
        assert_eq!(oom_fault::remaining(), 0);
        assert_eq!(oom_fault::last_size(), expected_size as usize);
        drop(_fault);

        verify_device_block_usable(&dev, None, block.ptr, block.size);
        // SAFETY: `block` came from `vmm` and the verification stream has synchronized.
        unsafe { vmm.free_vmm(block) };
        sync_context(&dev);
    }

    #[test]
    fn vmm_double_oom_reclaims_once_and_returns_error() {
        let Some(dev) = device() else { return };
        let (calls, _mem) = defer_device_block(&dev);
        let vmm = Vmm::new(dev.clone(), LocationId(0), false).unwrap();
        let requested = vmm.granularity + (1 << 20);

        let _fault = oom_fault::inject(2);
        let err = vmm.alloc_vmm(requested).unwrap_err();
        assert_eq!(err.code, OUT_OF_MEMORY);
        assert_eq!(err.call, "cuMemCreate");
        assert_eq!(calls.pending(), 0, "deferred free still ran once");
        assert_eq!(calls.pending_bytes(Place::Device), 0);
        assert_eq!(oom_fault::attempts(), 2, "retried once without looping");
        assert_eq!(oom_fault::remaining(), 0);
        drop(_fault);

        // With nothing waiting to reclaim, a single OOM does not retry.
        let _fault = oom_fault::inject(1);
        let err = vmm.alloc_vmm(requested).unwrap_err();
        assert_eq!(err.code, OUT_OF_MEMORY);
        assert_eq!(oom_fault::attempts(), 1);
        assert_eq!(oom_fault::remaining(), 0);
    }

    #[test]
    fn pinned_host_oom_reclaims_deferred_frees_and_retries_successfully() {
        let Some(dev) = device() else { return };
        let pinned = PinnedHost::new(dev.clone(), LocationId(1), 0);
        let first = pinned.alloc(DEFERRED_BYTES).unwrap();
        let calls = DeferredCalls::new(Bounds::default());
        dev.attach_deferral(calls.handle())
            .expect("the first deferral");
        // SAFETY: `first` came from `pinned` and nothing uses it.
        unsafe { pinned.free(first) };
        pinned.trim(true);
        assert_eq!(calls.pending(), 1);
        assert_eq!(calls.pending_bytes(Place::Host), DEFERRED_BYTES);

        let expected_size = PinnedHost::class_of(RETRY_BYTES);
        let _fault = oom_fault::inject(1);
        let block = pinned.alloc(RETRY_BYTES).unwrap();
        assert_ne!(block.addr, 0);
        assert!(block.bytes >= RETRY_BYTES);
        assert_eq!(block.bytes, expected_size);
        assert_eq!(calls.pending(), 0, "deferred free ran before retry");
        assert_eq!(calls.pending_bytes(Place::Host), 0);
        assert_eq!(oom_fault::attempts(), 2);
        assert_eq!(oom_fault::remaining(), 0);
        assert_eq!(oom_fault::last_size(), expected_size as usize);
        drop(_fault);

        // SAFETY: `block` is a live `block.bytes` pinned host buffer owned solely by this test.
        let bytes =
            unsafe { slice::from_raw_parts_mut(block.addr as *mut u8, block.bytes as usize) };
        bytes[0] = 0x5A;
        bytes[block.bytes as usize - 1] = 0xA5;
        assert_eq!(bytes[0], 0x5A);
        assert_eq!(bytes[block.bytes as usize - 1], 0xA5);

        // SAFETY: `block` came from `pinned` and nothing uses it.
        unsafe { pinned.free(block) };
        pinned.trim(true);
        assert_eq!(calls.drain(), 1);
        assert_eq!(calls.pending(), 0);
        assert_eq!(pinned.cached(), 0);
        sync_context(&dev);
    }

    #[test]
    fn pinned_host_double_oom_reclaims_once_and_returns_error() {
        let Some(dev) = device() else { return };
        let pinned = PinnedHost::new(dev.clone(), LocationId(1), 0);
        let first = pinned.alloc(DEFERRED_BYTES).unwrap();
        let calls = DeferredCalls::new(Bounds::default());
        dev.attach_deferral(calls.handle())
            .expect("the first deferral");
        // SAFETY: `first` came from `pinned` and nothing uses it.
        unsafe { pinned.free(first) };
        pinned.trim(true);
        assert_eq!(calls.pending(), 1);
        assert_eq!(calls.pending_bytes(Place::Host), DEFERRED_BYTES);

        let _fault = oom_fault::inject(2);
        let err = pinned.alloc(RETRY_BYTES).unwrap_err();
        assert!(
            err.what.contains("CUDA_ERROR_OUT_OF_MEMORY"),
            "unexpected error: {err}"
        );
        assert_eq!(calls.pending(), 0, "deferred free still ran once");
        assert_eq!(calls.pending_bytes(Place::Host), 0);
        assert_eq!(oom_fault::attempts(), 2, "retried once without looping");
        assert_eq!(oom_fault::remaining(), 0);
        drop(_fault);

        // With nothing waiting to reclaim, a single OOM does not retry.
        let _fault = oom_fault::inject(1);
        let err = pinned.alloc(RETRY_BYTES).unwrap_err();
        assert!(err.what.contains("CUDA_ERROR_OUT_OF_MEMORY"));
        assert_eq!(oom_fault::attempts(), 1);
        assert_eq!(oom_fault::remaining(), 0);
    }
}
