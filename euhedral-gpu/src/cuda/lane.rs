//! A CUDA stream as a shared lane: any worker submits to it through `&self`, as a stage of a graph does.
//!
//! The state workers share is atomic (the event pool, see `event_pool`); the driver serializes the launches it gets on the
//! stream. A retirement names the slot its callback fills (see `retire`), so nothing is claimed or queued.

use std::sync::Arc;

use euhedral_graph::{ControlError, LaneControl, LaneId, Marker, RetireSlot};

use crate::{
    Args, GpuError, GraphHold, Lane, LaneEnqueue, LaneStream, Launch, POISONED_STATUS, RawStream,
};

use euhedral_memory::cuda::CuStream;

use crate::lanes::ExclusiveSubmitGuard;

use super::stream::CudaQueue;
use super::{CudaEnqueue, CudaGpu, CudaKernel, from_cuda};

/// What a submission to a shared CUDA lane enqueues.
#[derive(Debug)]
pub struct CudaLaneEnqueue<'a> {
    inner: CudaEnqueue<'a>,
}

impl<'a> CudaLaneEnqueue<'a> {
    fn new(queue: &'a CudaQueue, exclusive: Option<ExclusiveSubmitGuard<'a>>) -> Self {
        Self {
            inner: CudaEnqueue::on_lane_direct(&queue.gpu, queue, exclusive),
        }
    }

    fn has_exclusive(&self) -> bool {
        self.inner.exclusive.borrow().is_some()
    }
}

impl LaneEnqueue for CudaLaneEnqueue<'_> {
    type Kernel = CudaKernel;

    unsafe fn launch(
        &mut self,
        kernel: &CudaKernel,
        launch: Launch,
        args: &Args,
    ) -> Result<(), GpuError> {
        // SAFETY: caller upholds the `LaneEnqueue::launch` contract.
        unsafe { self.inner.launch(kernel, launch, args) }
    }

    unsafe fn copy_to_device(
        &mut self,
        dst: u64,
        src: *const u8,
        bytes: usize,
    ) -> Result<(), GpuError> {
        // SAFETY: caller upholds the `LaneEnqueue::copy_to_device` contract.
        unsafe { self.inner.copy_to_device(dst, src, bytes) }
    }

    unsafe fn copy_to_host(
        &mut self,
        dst: *mut u8,
        src: u64,
        bytes: usize,
    ) -> Result<(), GpuError> {
        // SAFETY: caller upholds the `LaneEnqueue::copy_to_host` contract.
        unsafe { self.inner.copy_to_host(dst, src, bytes) }
    }

    unsafe fn copy_on_device(&mut self, dst: u64, src: u64, bytes: usize) -> Result<(), GpuError> {
        // SAFETY: caller upholds the `LaneEnqueue::copy_on_device` contract.
        unsafe { self.inner.copy_on_device(dst, src, bytes) }
    }

    unsafe fn copy_pitched_on_device(
        &mut self,
        dst: u64,
        dst_pitch: usize,
        src: u64,
        src_pitch: usize,
        row_bytes: usize,
        rows: usize,
    ) -> Result<(), GpuError> {
        // SAFETY: caller upholds the `LaneEnqueue::copy_pitched_on_device` contract.
        unsafe {
            self.inner
                .copy_pitched_on_device(dst, dst_pitch, src, src_pitch, row_bytes, rows)
        }
    }

    unsafe fn memset(&mut self, dst: u64, value: u8, bytes: usize) -> Result<(), GpuError> {
        // SAFETY: caller upholds the `LaneEnqueue::memset` contract.
        unsafe { self.inner.memset(dst, value, bytes) }
    }
}

impl LaneStream for CudaLaneEnqueue<'_> {
    type Raw = CuStream;

    fn raw_stream(&self) -> Option<RawStream<'_, CuStream>> {
        self.inner.raw_stream()
    }
}

fn control_error(error: GpuError) -> ControlError {
    match error {
        GpuError::Busy => ControlError::Busy,
        GpuError::Invalid(what) => ControlError::Invalid(what),
        other => ControlError::Failed(other.to_string()),
    }
}

#[cfg(feature = "test-hooks")]
std::thread_local! {
    static FAIL_NEXT_SUBMIT_ENTRY: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

#[cfg(feature = "test-hooks")]
impl CudaQueue {
    /// Injects a context entry failure in the next plain shared submission on this thread.
    #[doc(hidden)]
    pub fn fail_next_submit_entry_for_tests() {
        FAIL_NEXT_SUBMIT_ENTRY.set(true);
    }
}

impl Lane for CudaQueue {
    type Gpu = CudaGpu;
    type Enqueue<'a> = CudaLaneEnqueue<'a>;
    type Held<'a> = CudaEnqueue<'a>;

    fn lane(&self) -> LaneId {
        self.lane
    }

    fn submit<R>(
        &self,
        f: impl FnOnce(&mut CudaLaneEnqueue<'_>) -> Result<R, GpuError>,
    ) -> Result<R, GpuError> {
        self.check_shared_submission()?;
        self.gpu.poison.check()?;
        #[cfg(feature = "test-hooks")]
        if FAIL_NEXT_SUBMIT_ENTRY.replace(false) {
            return Err(GpuError::Call {
                call: "cuCtxPushCurrent",
                code: 201,
                name: "CUDA_ERROR_INVALID_CONTEXT".into(),
            });
        }
        let _c = self.gpu.device().enter().map_err(from_cuda)?;
        f(&mut CudaLaneEnqueue::new(self, None))
    }

    fn submit_held<R>(
        &self,
        hold: &mut GraphHold,
        f: impl FnOnce(&mut CudaEnqueue<'_>) -> Result<R, GpuError>,
    ) -> Result<R, GpuError> {
        self.check_shared_submission()?;
        self.gpu.poison.check()?;
        let _c = self.gpu.device().enter().map_err(from_cuda)?;
        f(&mut CudaEnqueue::on_lane(&self.gpu, self, None, hold))
    }

    fn submit_marked_after<R>(
        &self,
        waits: &[Marker],
        f: impl FnOnce(&mut CudaLaneEnqueue<'_>) -> Result<R, GpuError>,
    ) -> Result<(R, Marker), GpuError> {
        self.check_shared_submission()?;
        self.gpu.poison.check()?;
        for &marker in waits {
            self.validate_wait(marker)?;
        }
        let _c = self.gpu.device().enter().map_err(from_cuda)?;
        // Reserve the marker before any waits or work so `Err(Busy)` leaves the lane untouched.
        let claim = self.reserve()?;
        // Pre-acquire exclusive gate access when waits are present so waits and work serialize
        // together on `self.raw`.
        let pre = (!waits.is_empty()).then(|| self.gate.enter_exclusive());
        for &marker in waits {
            self.await_now(self.raw, marker)?;
        }
        let mut enq = CudaLaneEnqueue::new(self, pre);
        let result = f(&mut enq)?;
        let _mark_shared = (!enq.has_exclusive()).then(|| self.gate.enter_shared());
        let marker = self.record_claim(claim)?;
        drop(_mark_shared);
        drop(enq);
        Ok((result, marker))
    }

    fn mark(&self) -> Result<Marker, GpuError> {
        self.check_shared_submission()?;
        let _c = self.gpu.device().enter().map_err(from_cuda)?;
        self.mark_now()
    }
}

impl LaneControl for CudaQueue {
    fn await_marker(&self, marker: Marker) -> Result<(), ControlError> {
        self.check_shared_submission().map_err(control_error)?;
        let _c = self
            .gpu
            .device()
            .enter()
            .map_err(|e| control_error(from_cuda(e)))?;
        let _shared = self.gate.enter_shared();
        self.await_now(self.raw, marker).map_err(control_error)
    }

    fn notify_retired(&self, slot: &Arc<RetireSlot>) -> Result<(), ControlError> {
        self.check_shared_submission().map_err(control_error)?;
        self.gpu.poison.check().map_err(control_error)?;
        let _c = self
            .gpu
            .device()
            .enter()
            .map_err(|e| control_error(from_cuda(e)))?;
        self.arm_slot(slot).map_err(control_error)
    }

    fn confirm_retired(&self, status: i32) -> Option<ControlError> {
        if let Err(err) = self.check_shared_submission() {
            return Some(control_error(err));
        }
        let poisoned = || {
            self.gpu
                .poison
                .get()
                .map(|cause| ControlError::Failed(GpuError::Poisoned(Box::new(cause)).to_string()))
        };
        if status == POISONED_STATUS {
            return poisoned()
                .or_else(|| Some(ControlError::Failed(GpuError::DeclaredDead.to_string())));
        }
        if status == 0 {
            return poisoned();
        }
        // Asking the driver for the error's name is a plain call. A device fault poisons the device there, so the
        // retirement that carries the fault reports what a retirement behind it reports.
        let err = self
            .gpu
            .check("device work", status)
            .err()
            .unwrap_or(GpuError::Call {
                call: "device work",
                code: status,
                name: "unknown".into(),
            });
        if matches!(err, GpuError::Fault { .. }) {
            poisoned()
        } else {
            Some(control_error(err))
        }
    }
}
