//! Retirement through the driver's stream callback (`cuStreamAddCallback`).
//!
//! # Device-error contract
//!
//! Every armed retirement--on an owned [`CudaStream`](super::CudaStream) or a shared [`CudaQueue`]--fills its [`RetireSlot`] with `0` on
//! success or the driver's non-zero `CUresult` status on a stream or context fault. The exception is the next
//! paragraph.
//!
//! This implementation deliberately uses `cuStreamAddCallback` instead of `cuLaunchHostFunc`. `cuLaunchHostFunc`
//! takes no `CUresult` status and is **not called** when a CUDA context enters an error state; replacing
//! `cuStreamAddCallback` with `cuLaunchHostFunc` without adding an explicit fault-sweep mechanism that observes
//! context errors and answers every armed retirement would violate this contract and hang callers on a device fault.
//! The `cuStreamAddCallback` entry point is therefore required when the CUDA backend loads.
//!
//! When a retirement is armed on a stream waiting behind a marker of another lane that faulted, that stream's
//! `cuStreamWaitEvent` may never unblock and its callback may not fire on its own. Nothing in the crate looks for that:
//! the caller's health check queries the lanes' queues (`Timeline::completed` poisons the device on a failed event
//! query) and declares the device dead (`LanePool::declare_dead`), which releases every frame waiting on a retirement
//! of the device.
//!
//! # Callback discipline
//!
//! The callback runs on a thread the driver owns. It stores the status into the armed [`RetireSlot`], which marks the
//! retirement arrived. It makes no driver call, takes no lock, runs and drops no frame, and frees nothing (other than
//! dropping its `Arc<RetireSlot>` reference when no caller still holds it).

use std::ffi::c_void;
use std::panic::{AssertUnwindSafe, catch_unwind};

use std::sync::Arc;

use euhedral_data_structures::sync::HotScope;
use euhedral_graph::RetireSlot;
use euhedral_memory::cuda::{CuResult, CuStream};

use crate::{GpuError, RetireNotify};

use super::stream::CudaQueue;

/// The callback of a retirement that names its slot: it stores the status there and does nothing else.
fn tell_slot(user: *mut c_void, status: CuResult) {
    let _hot = HotScope::enter();
    // SAFETY: `user` is the pointer `arm_slot` made with `Arc::into_raw`, which this callback takes back: the reference
    // count it held keeps the slot alive until here, however the lane has gone since.
    let slot = unsafe { Arc::from_raw(user.cast::<RetireSlot>()) };
    // A panic must not cross into the driver; a store cannot normally panic.
    let _ = catch_unwind(AssertUnwindSafe(|| slot.arrive(status)));
    // The lane that armed the retirement keeps its own reference for as long as it uses the slot; the last drop of a
    // slot nobody holds any more is the only free this callback can make.
    drop(slot);
}

/// `CUstreamCallback` of [`CudaQueue::arm_slot`].
unsafe extern "system" fn trampoline_slot(_stream: CuStream, status: CuResult, user: *mut c_void) {
    tell_slot(user, status);
}

/// Callback for a retirement armed with a [`RetireNotify`] target.
///
/// Makes no driver calls, takes no locks, and never executes or drops frames.
fn tell_notify(user: *mut c_void, status: CuResult) {
    let _hot = HotScope::enter();
    // SAFETY: `user` is the pointer `arm_notify` made with `Box::into_raw(Box::new(notify))`,
    // which this callback takes back once.
    let notify = unsafe { Box::from_raw(user.cast::<Arc<dyn RetireNotify>>()) };
    let _ = catch_unwind(AssertUnwindSafe(|| notify.notify(status)));
    drop(notify);
}

/// `CUstreamCallback` of [`CudaQueue::arm_notify`].
unsafe extern "system" fn trampoline_notify(
    _stream: CuStream,
    status: CuResult,
    user: *mut c_void,
) {
    tell_notify(user, status);
}

impl CudaQueue {
    /// Enqueues a `cuStreamAddCallback` after the work enqueued so far that stores the work's status in `slot`. The
    /// context is current. Nothing is allocated: the user data is a clone of the `Arc`. The callback runs exactly once
    /// and delivers the driver's non-zero `CUresult` status on a stream or context fault (see the module-level
    /// device-error contract).
    pub(crate) fn arm_slot(&self, slot: &Arc<RetireSlot>) -> Result<(), GpuError> {
        let user = Arc::into_raw(slot.clone()).cast_mut().cast::<c_void>();
        let fns = &self.gpu.fns;
        let _shared = self.gate.enter_shared();
        // SAFETY: a stream of this device; the user data is the reference the callback takes back; the context is
        // current.
        let armed = self.gpu.check("cuStreamAddCallback", unsafe {
            (fns.stream_add_callback)(self.raw, trampoline_slot, user, 0)
        });
        drop(_shared);
        if armed.is_err() {
            // SAFETY: the driver refused the callback, so nothing else holds the reference made above.
            drop(unsafe { Arc::from_raw(user.cast::<RetireSlot>()) });
        }
        armed
    }

    /// Enqueues a `cuStreamAddCallback` after work enqueued so far that invokes `notify`. The
    /// context is current. Reclaims the boxed trait object if the driver refuses the callback.
    pub(crate) fn arm_notify(&self, notify: Arc<dyn RetireNotify>) -> Result<(), GpuError> {
        let user = Box::into_raw(Box::new(notify)).cast::<c_void>();
        let fns = &self.gpu.fns;
        let _shared = self.gate.enter_shared();
        // SAFETY: a stream of this device; `user` is the boxed `Arc<dyn RetireNotify>` reclaimed
        // once by `trampoline_notify`; the context is current.
        let armed = self.gpu.check("cuStreamAddCallback", unsafe {
            (fns.stream_add_callback)(self.raw, trampoline_notify, user, 0)
        });
        drop(_shared);
        if armed.is_err() {
            // SAFETY: the driver refused the callback, so nothing else holds the box made above.
            drop(unsafe { Box::from_raw(user.cast::<Arc<dyn RetireNotify>>()) });
        }
        armed
    }
}
