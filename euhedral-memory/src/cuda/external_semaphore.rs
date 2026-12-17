//! CUDA external timeline semaphore import (`cuImportExternalSemaphore`) and asynchronous stream
//! wait/signal operations.

use std::fmt;
#[cfg(unix)]
use std::mem;
use std::ptr;
use std::sync::Arc;

use super::{
    CUDA_ERROR_INVALID_VALUE, CuExternalSemaphore, CuStream, CudaError, Device,
    EXTERNAL_SEMAPHORE_HANDLE_TYPE_TIMELINE_OPAQUE, ExternalHandle, ExternalSemaphoreHandleDesc,
    ExternalSemaphoreSignalParams, ExternalSemaphoreWaitParams, Handle, ShareableHandle,
};
use crate::Place;

/// An imported CUDA external timeline semaphore (`CUexternalSemaphore`).
///
/// Dropping destroys the semaphore via [`Device::defer_or_run`], so teardown queues when a
/// [`DeferredCalls`](crate::DeferredCalls) deferral is attached to the device.
///
/// Thread safety: `ExternalSemaphore` is `Send + Sync`. Callers must ensure all queued waits and
/// signals on this semaphore have completed before dropping it.
pub struct ExternalSemaphore {
    device: Arc<Device>,
    sem: CuExternalSemaphore,
}

// SAFETY: `CUexternalSemaphore` belongs to the device's primary context and is usable from any
// thread with that context current per the CUDA driver API.
unsafe impl Send for ExternalSemaphore {}
// SAFETY: as above; `wait_async` and `signal_async` only read the immutable handle.
unsafe impl Sync for ExternalSemaphore {}

impl fmt::Debug for ExternalSemaphore {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ExternalSemaphore")
            .field("ordinal", &self.device.ordinal)
            .field("sem", &self.sem)
            .finish()
    }
}

impl ExternalSemaphore {
    /// Imports a platform shareable timeline semaphore handle exported by another API (such as
    /// Vulkan's `VK_KHR_external_semaphore_fd` on Unix or `VK_KHR_external_semaphore_win32` on
    /// Windows).
    ///
    /// On Unix (`CU_EXTERNAL_SEMAPHORE_HANDLE_TYPE_TIMELINE_SEMAPHORE_FD`), ownership of the
    /// POSIX file descriptor transfers to CUDA if and only if `cuImportExternalSemaphore`
    /// succeeds; on error the descriptor is closed. On Windows
    /// (`CU_EXTERNAL_SEMAPHORE_HANDLE_TYPE_TIMELINE_SEMAPHORE_WIN32`), CUDA does not take
    /// ownership of the NT `HANDLE`, so `handle` is closed when this call returns.
    pub fn import_timeline(
        device: Arc<Device>,
        handle: ShareableHandle,
    ) -> Result<Self, CudaError> {
        let _c = device.enter()?;
        let mut desc = ExternalSemaphoreHandleDesc {
            kind: EXTERNAL_SEMAPHORE_HANDLE_TYPE_TIMELINE_OPAQUE,
            handle: ExternalHandle {
                win32: [ptr::null_mut(); 2],
            },
            flags: 0,
            reserved: [0; 16],
        };
        #[cfg(unix)]
        {
            use std::os::fd::AsRawFd;
            desc.handle.fd = handle.as_raw_fd();
        }
        #[cfg(windows)]
        {
            use std::os::windows::io::AsRawHandle;
            desc.handle.win32 = [handle.as_raw_handle(), ptr::null_mut()];
        }

        let mut sem: CuExternalSemaphore = ptr::null_mut();
        // SAFETY: `desc` is valid, `device` context is current, and `handle` stays live across the call.
        let imported = device.check("cuImportExternalSemaphore", unsafe {
            (device.driver.fns.import_external_semaphore)(&mut sem, &desc)
        });

        #[cfg(unix)]
        if imported.is_ok() {
            // Per CUDA driver API, ownership of the POSIX fd transfers to CUDA on success.
            mem::forget(handle);
        }
        imported?;

        if sem.is_null() {
            return Err(CudaError {
                call: "cuImportExternalSemaphore",
                code: CUDA_ERROR_INVALID_VALUE,
                name: "CUDA_ERROR_INVALID_VALUE: driver returned null external semaphore".into(),
            });
        }

        drop(_c);
        Ok(Self { device, sem })
    }

    /// Underlying `CUexternalSemaphore` handle.
    pub fn raw(&self) -> CuExternalSemaphore {
        self.sem
    }

    /// Owning CUDA [`Device`].
    pub fn device(&self) -> &Arc<Device> {
        &self.device
    }

    /// Enqueues an asynchronous wait on `stream` until this timeline semaphore reaches `value`.
    ///
    /// # Safety
    /// `stream` must be a live CUDA stream belonging to `self.device`'s primary context or the
    /// null default stream (`std::ptr::null_mut()`).
    pub unsafe fn wait_async(&self, stream: CuStream, value: u64) -> Result<(), CudaError> {
        let _c = self.device.enter()?;
        let params = ExternalSemaphoreWaitParams::timeline(value);
        // SAFETY: `self.sem` is a live imported timeline semaphore on `self.device`, `params` is
        // valid for 1 semaphore, and `stream` satisfies the caller's safety contract.
        self.device.check("cuWaitExternalSemaphoresAsync", unsafe {
            (self.device.driver.fns.wait_external_semaphores_async)(&self.sem, &params, 1, stream)
        })
    }

    /// Enqueues an asynchronous signal on `stream` advancing this timeline semaphore to `value`.
    ///
    /// # Safety
    /// `stream` must be a live CUDA stream belonging to `self.device`'s primary context or the
    /// null default stream (`std::ptr::null_mut()`).
    pub unsafe fn signal_async(&self, stream: CuStream, value: u64) -> Result<(), CudaError> {
        let _c = self.device.enter()?;
        let params = ExternalSemaphoreSignalParams::timeline(value);
        // SAFETY: `self.sem` is a live imported timeline semaphore on `self.device`, `params` is
        // valid for 1 semaphore, and `stream` satisfies the caller's safety contract.
        self.device
            .check("cuSignalExternalSemaphoresAsync", unsafe {
                (self.device.driver.fns.signal_external_semaphores_async)(
                    &self.sem, &params, 1, stream,
                )
            })
    }
}

impl Drop for ExternalSemaphore {
    fn drop(&mut self) {
        let sem = Handle(self.sem);
        self.device.defer_or_run(Place::Device, 0, move |d| {
            if let Ok(_c) = d.enter() {
                // SAFETY: `sem` was imported on `d`, destroyed once, and all waits/signals completed.
                unsafe { (d.driver.fns.destroy_external_semaphore)(sem.get()) };
            }
        });
    }
}
