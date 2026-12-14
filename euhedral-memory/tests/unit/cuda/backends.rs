use std::env;
use std::ffi::c_void;
use std::ptr;
use std::slice;
use std::sync::Arc;

use super::super::Driver;
use super::{
    CuDevicePtr, CuStream, Device, DeviceMemory, OUT_OF_MEMORY, PinnedHost, STREAM_NON_BLOCKING,
    StreamPool, Vmm,
};
use crate::{Backend, Bounds, DeferredCalls, LocationId, Place};

pub(super) mod oom_fault {
    use std::cell::Cell;

    use super::super::{CuResult, OUT_OF_MEMORY};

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

    pub(in crate::cuda::backends) fn intercept(
        size: usize,
        call: impl FnOnce() -> CuResult,
    ) -> CuResult {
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
        (dev.driver.fns.memcpy_dtoh_async)((&raw mut last).cast::<c_void>(), ptr + bytes - 1, 1, s)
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
    let bytes = unsafe { slice::from_raw_parts_mut(block.addr as *mut u8, block.bytes as usize) };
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
