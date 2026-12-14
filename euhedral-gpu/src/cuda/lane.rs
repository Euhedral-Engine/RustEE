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

use super::stream::{CudaQueue, LaneFork};
use super::{CudaEnqueue, CudaGpu, CudaKernel, from_cuda};

/// What a submission to a shared CUDA lane enqueues.
#[derive(Debug)]
pub struct CudaLaneEnqueue<'a> {
    inner: CudaEnqueue<'a>,
}

impl<'a> CudaLaneEnqueue<'a> {
    fn new(queue: &'a CudaQueue, fork: &'a LaneFork<'a>) -> Self {
        Self {
            inner: CudaEnqueue::on_lane_direct(&queue.gpu, queue, fork),
        }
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
        self.gpu.poison.check()?;
        let _c = self.gpu.device().enter().map_err(from_cuda)?;
        let fork = LaneFork::new(self);
        let result = f(&mut CudaLaneEnqueue::new(self, &fork));
        fork.finish()?;
        result
    }

    fn submit_held<R>(
        &self,
        hold: &mut GraphHold,
        f: impl FnOnce(&mut CudaEnqueue<'_>) -> Result<R, GpuError>,
    ) -> Result<R, GpuError> {
        self.gpu.poison.check()?;
        let _c = self.gpu.device().enter().map_err(from_cuda)?;
        let fork = LaneFork::new(self);
        let result = f(&mut CudaEnqueue::on_lane(&self.gpu, self, &fork, hold));
        let finished = fork.finish();
        if fork.stranded() {
            // Work may still read what the body kept, and nothing can wait for it.
            hold.leak();
        }
        finished?;
        result
    }

    fn submit_marked_after<R>(
        &self,
        waits: &[Marker],
        f: impl FnOnce(&mut CudaLaneEnqueue<'_>) -> Result<R, GpuError>,
    ) -> Result<(R, Marker), GpuError> {
        self.gpu.poison.check()?;
        for &marker in waits {
            self.validate_wait(marker)?;
        }
        let _c = self.gpu.device().enter().map_err(from_cuda)?;
        // The refusal comes here, before any wait or work: the claim is made first.
        let claim = self.reserve()?;
        for &marker in waits {
            self.await_now(self.raw, marker)?;
        }
        let fork = LaneFork::new(self);
        let result = f(&mut CudaLaneEnqueue::new(self, &fork));
        // The lane joins the private stream before the marker is recorded: the marker covers the library work too.
        fork.finish()?;
        let result = result?;
        let marker = self.record_claim(claim)?;
        Ok((result, marker))
    }

    fn mark(&self) -> Result<Marker, GpuError> {
        let _c = self.gpu.device().enter().map_err(from_cuda)?;
        self.mark_now()
    }
}

impl LaneControl for CudaQueue {
    fn await_marker(&self, marker: Marker) -> Result<(), ControlError> {
        let _c = self
            .gpu
            .device()
            .enter()
            .map_err(|e| control_error(from_cuda(e)))?;
        self.await_now(self.raw, marker).map_err(control_error)
    }

    fn notify_retired(&self, slot: &Arc<RetireSlot>) -> Result<(), ControlError> {
        self.gpu.poison.check().map_err(control_error)?;
        let _c = self
            .gpu
            .device()
            .enter()
            .map_err(|e| control_error(from_cuda(e)))?;
        self.arm_slot(slot).map_err(control_error)
    }

    fn confirm_retired(&self, status: i32) -> Option<ControlError> {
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
