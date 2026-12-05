//! Retirement through the driver's stream callback (`cuStreamAddCallback`).
//!
//! # Device-error contract
//!
//! Every armed retirement--whether on an owned [`CudaStream`] (pushed into its [`RetireSink`]) or on a shared
//! [`CudaQueue`] (stored in its [`RetireSlot`])--delivers **exactly one** callback carrying `0` on success or the
//! driver's non-zero `CUresult` status on a stream or context fault, rather than hanging unanswered. The exception is
//! the next paragraph.
//!
//! This implementation deliberately uses `cuStreamAddCallback` instead of `cuLaunchHostFunc`. `cuLaunchHostFunc`
//! takes no `CUresult` status and is **not called** when a CUDA context enters an error state; replacing
//! `cuStreamAddCallback` with `cuLaunchHostFunc` without adding an explicit fault-sweep mechanism that observes
//! context errors and answers every armed retirement (both owned stream retirement queues and shared-lane
//! [`RetireSlot`]s) would violate this contract and hang callers on a device fault. The `cuStreamAddCallback` entry
//! point is therefore required when the CUDA backend loads.
//!
//! When a retirement is armed on a stream waiting behind a marker of another lane that faulted, that stream's
//! `cuStreamWaitEvent` may never unblock and its callback may not fire on its own. Nothing in the crate looks for that:
//! the caller's health check queries the lanes' queues (`DeviceQueue::completed` poisons the device on a failed event
//! query) and declares the device dead (`LanePool::declare_dead`), which releases every frame waiting on a retirement
//! of the device. An owned stream's `Retirements::poll` still answers outstanding retirements with
//! [`POISONED_STATUS`](crate::POISONED_STATUS) once the device is poisoned.
//!
//! # Callback discipline
//!
//! The callback runs on a thread the driver owns. For an owned stream it reads a pointer to the stream's
//! [`RetireSink`] (its user data, stable for the stream's life), pushes the status of the work before it onto the
//! stream's lock-free retirement queue, and returns; for a shared lane it stores the status into the armed
//! [`RetireSlot`], which marks the retirement arrived (the frame waiting for it sits in a work pool, not in the slot): one store. It makes no
//! driver call, takes no lock, runs and drops no frame, frees nothing (other than dropping its `Arc<RetireSlot>`
//! reference when no caller still holds it), and touches no listener: the stream's owner drains the queue
//! (`Stream::poll_retired`) and dispatches.

use std::ffi::c_void;
use std::panic::{AssertUnwindSafe, catch_unwind};

use std::sync::Arc;

use euhedral_data_structures::sync::HotScope;
use euhedral_graph::RetireSlot;
use euhedral_memory::cuda::{CuResult, CuStream};

use crate::GpuError;
use crate::retire::RetireSink;

use super::stream::{CudaQueue, CudaStream};

fn tell(user: *mut c_void, status: CuResult) {
    let _hot = HotScope::enter();
    // SAFETY: `user` is the pointer `arm` made from the stream's `RetireSink`, which the stream's shared queue side
    // owns; the stream's drop waits for every callback before that side can go.
    let sink = unsafe { &*user.cast::<RetireSink>() };
    // A panic must not cross into the driver; a push cannot normally panic.
    let _ = catch_unwind(AssertUnwindSafe(|| sink.push(status)));
}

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

/// `CUstreamCallback`: the driver passes the status of the work before it.
unsafe extern "system" fn trampoline(_stream: CuStream, status: CuResult, user: *mut c_void) {
    tell(user, status);
}

impl CudaStream {
    /// Enqueues a `cuStreamAddCallback` after the work enqueued so far. The context is current. Nothing is allocated:
    /// the user data is the stream's own sink. The callback runs exactly once and delivers the driver's non-zero
    /// `CUresult` status on a stream or context fault (see the module-level device-error contract).
    pub(crate) fn arm_callback(&self) -> Result<(), GpuError> {
        let user = std::ptr::from_ref(self.queue.sink())
            .cast_mut()
            .cast::<c_void>();
        let fns = &self.gpu.fns;
        // SAFETY: a stream of this device and the sink the callback reads; the context is current.
        self.gpu.check("cuStreamAddCallback", unsafe {
            (fns.stream_add_callback)(self.raw, trampoline, user, 0)
        })
    }
}

impl CudaQueue {
    /// Enqueues a `cuStreamAddCallback` after the work enqueued so far that stores the work's status in `slot`. The
    /// context is current. Nothing is allocated: the user data is a clone of the `Arc`. The callback runs exactly once
    /// and delivers the driver's non-zero `CUresult` status on a stream or context fault (see the module-level
    /// device-error contract).
    pub(crate) fn arm_slot(&self, slot: &Arc<RetireSlot>) -> Result<(), GpuError> {
        let user = Arc::into_raw(slot.clone()).cast_mut().cast::<c_void>();
        let fns = &self.gpu.fns;
        // SAFETY: a stream of this device; the user data is the reference the callback takes back; the context is
        // current.
        let armed = self.gpu.check("cuStreamAddCallback", unsafe {
            (fns.stream_add_callback)(self.raw, trampoline_slot, user, 0)
        });
        if armed.is_err() {
            // SAFETY: the driver refused the callback, so nothing else holds the reference made above.
            drop(unsafe { Arc::from_raw(user.cast::<RetireSlot>()) });
        }
        armed
    }
}
