//! A fake stream as a shared lane: any thread submits to it through `&self`. The fake device keeps its queues in one
//! state behind a lock, which stands for the hardware (see `FakeGpu`); the lane adds no lock of its own.

use std::cell::RefCell;
use std::sync::Arc;

use euhedral_graph::{ControlError, LaneControl, LaneId, Marker, RetireSlot, Timeline};

use crate::{
    Args, Gpu, GpuError, GraphHold, Lane, LaneEnqueue, LaneStream, Launch, POISONED_STATUS,
    RawStream,
};

use super::enqueue::Real;
use super::stream::FakeQueue;
use super::{FakeEnqueue, FakeGpu, FakeKernel, FakeLibraryCall, QOp};

thread_local! {
    /// `FakeQueue` addresses currently holding exclusive submission access on this thread.
    static EXCLUSIVE_LANES: RefCell<Vec<usize>> = const { RefCell::new(Vec::new()) };
}

/// Same-thread guard mirroring `CudaQueue`'s `ExclusiveSubmitGuard` so re-entering the same lane
/// inside `submit_marked_after` (with waits), `raw_stream`, or `replay_on` panics deterministically
/// on the fake backend instead of silently passing and deadlocking on CUDA.
#[derive(Debug)]
pub(crate) struct FakeExclusiveGuard {
    key: usize,
}

impl FakeExclusiveGuard {
    pub(crate) fn enter(queue: &FakeQueue) -> Self {
        queue.assert_not_reentrant();
        let key = std::ptr::from_ref(queue) as usize;
        EXCLUSIVE_LANES.with(|lanes| lanes.borrow_mut().push(key));
        Self { key }
    }
}

impl Drop for FakeExclusiveGuard {
    fn drop(&mut self) {
        EXCLUSIVE_LANES.with(|lanes| {
            let mut lanes = lanes.borrow_mut();
            if let Some(pos) = lanes.iter().rposition(|&k| k == self.key) {
                lanes.remove(pos);
            }
        });
    }
}

/// What a submission to a shared fake lane enqueues.
#[derive(Debug)]
pub struct FakeLaneEnqueue<'a> {
    inner: FakeEnqueue<'a>,
}

impl<'a> FakeLaneEnqueue<'a> {
    /// Queues an opaque library call on the shared fake lane.
    pub fn library_call(&mut self, call: &FakeLibraryCall) -> Result<(), GpuError> {
        self.inner.library_call(call)
    }

    fn new(queue: &'a FakeQueue, exclusive: Option<FakeExclusiveGuard>) -> Self {
        Self {
            inner: FakeEnqueue::on_lane_direct(queue, exclusive),
        }
    }
}

impl LaneEnqueue for FakeLaneEnqueue<'_> {
    type Kernel = FakeKernel;

    unsafe fn launch(
        &mut self,
        kernel: &FakeKernel,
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

fn control_error(error: GpuError) -> ControlError {
    match error {
        GpuError::Busy => ControlError::Busy,
        GpuError::Invalid(what) => ControlError::Invalid(what),
        other => ControlError::Failed(other.to_string()),
    }
}

/// The fake device's stream behind a lane: what a library call "enqueues on" in a test.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FakeRawStream {
    /// The lane's id in its pool.
    pub lane: LaneId,
    /// The lane's global index on the fake device.
    pub global: usize,
}

impl LaneStream for FakeLaneEnqueue<'_> {
    type Raw = FakeRawStream;

    fn raw_stream(&self) -> Option<RawStream<'_, FakeRawStream>> {
        self.inner.raw_stream()
    }
}

impl FakeQueue {
    /// Panics if the current thread already holds exclusive submission access on this lane.
    pub(crate) fn assert_not_reentrant(&self) {
        let key = std::ptr::from_ref(self) as usize;
        let reentered = EXCLUSIVE_LANES.with(|lanes| lanes.borrow().contains(&key));
        assert!(
            !reentered,
            "re-entered shared lane {} while holding exclusive access (from submit_marked_after \
             with waits, raw_stream, or replay_on); this deadlocks on CudaQueue",
            self.lane.0
        );
    }

    /// Appends an operation to this lane.
    pub(crate) fn push_op(&self, op: QOp) {
        self.gpu.push(self.global(), self.lane.0, op);
    }

    /// Validates `marker` against this lane's pool and returns `Some((target, value))` when a device wait is needed.
    fn validate_wait(&self, marker: Marker) -> Result<Option<(usize, u64)>, GpuError> {
        let offset = match marker.lane.0.checked_sub(self.first) {
            Some(offset) if usize::from(offset) < self.count => usize::from(offset),
            _ => {
                return Err(GpuError::Invalid(format!(
                    "{} lane {} is not a lane of this stream's pool",
                    marker.queue, marker.lane.0
                )));
            }
        };
        let target = self.base + offset;
        let st = self.gpu.lock();
        let lane = &st.lanes[target];
        // A marker of another queue is refused, whatever its lane and value say.
        if lane.id != marker.queue {
            return Err(GpuError::Invalid(format!(
                "{} lane {} is not a lane of this stream's pool",
                marker.queue, marker.lane.0
            )));
        }
        if marker.value == 0 {
            return Ok(None);
        }
        if marker.value > lane.marks_enqueued {
            return Err(GpuError::Invalid("a marker that was never made".into()));
        }
        if target == self.global() || marker.value <= lane.marks_run {
            return Ok(None);
        }
        Ok(Some((target, marker.value)))
    }

    /// Later work on this lane waits for `marker`.
    pub(crate) fn await_now(&self, marker: Marker) -> Result<(), GpuError> {
        self.gpu.alive()?;
        if let Some((target, value)) = self.validate_wait(marker)? {
            self.gpu.push(
                self.global(),
                self.lane.0,
                QOp::Await {
                    lane: target,
                    value,
                },
            );
        }
        Ok(())
    }
}

impl Lane for FakeQueue {
    type Gpu = FakeGpu;
    type Enqueue<'a> = FakeLaneEnqueue<'a>;
    type Held<'a> = FakeEnqueue<'a>;

    fn lane(&self) -> LaneId {
        self.lane
    }

    fn submit<R>(
        &self,
        f: impl FnOnce(&mut FakeLaneEnqueue<'_>) -> Result<R, GpuError>,
    ) -> Result<R, GpuError> {
        self.assert_not_reentrant();
        self.gpu.alive()?;
        f(&mut FakeLaneEnqueue::new(self, None))
    }

    fn submit_held<R>(
        &self,
        hold: &mut GraphHold,
        f: impl FnOnce(&mut FakeEnqueue<'_>) -> Result<R, GpuError>,
    ) -> Result<R, GpuError> {
        self.assert_not_reentrant();
        self.gpu.alive()?;
        f(&mut FakeEnqueue {
            target: Some(Real::Lane(self)),
            rec: None,
            hold: Some(hold),
            exclusive: RefCell::new(None),
        })
    }

    fn submit_marked_after<R>(
        &self,
        waits: &[Marker],
        f: impl FnOnce(&mut FakeLaneEnqueue<'_>) -> Result<R, GpuError>,
    ) -> Result<(R, Marker), GpuError> {
        self.assert_not_reentrant();
        self.gpu.alive()?;
        for &marker in waits {
            self.validate_wait(marker)?;
        }
        // The refusal comes here, before any wait or work.
        self.gpu.reserve_mark(self.global())?;
        // Given back on an error and on a panic in `f`; kept once the marker is pushed.
        let mut reservation = Reservation {
            queue: self,
            kept: false,
        };
        let pre = (!waits.is_empty()).then(|| FakeExclusiveGuard::enter(self));
        for &marker in waits {
            self.await_now(marker)?;
        }
        let mut enq = FakeLaneEnqueue::new(self, pre);
        let result = f(&mut enq)?;
        let value = self.gpu.push_reserved_mark(self.global(), self.lane.0);
        reservation.kept = true;
        drop(enq);
        Ok((result, Marker::new(Timeline::id(self), self.lane, value)))
    }

    fn mark(&self) -> Result<Marker, GpuError> {
        self.assert_not_reentrant();
        self.gpu.alive()?;
        let value = self.gpu.push_mark(self.global(), self.lane.0)?;
        Ok(Marker::new(Timeline::id(self), self.lane, value))
    }
}

/// A marker slot reserved ahead of the work: given back when dropped unless the marker was pushed.
struct Reservation<'a> {
    queue: &'a FakeQueue,
    kept: bool,
}

impl Drop for Reservation<'_> {
    fn drop(&mut self) {
        if !self.kept {
            self.queue.gpu.cancel_reserved_mark(self.queue.global());
        }
    }
}

impl LaneControl for FakeQueue {
    fn await_marker(&self, marker: Marker) -> Result<(), ControlError> {
        self.assert_not_reentrant();
        self.await_now(marker).map_err(control_error)
    }

    fn notify_retired(&self, slot: &Arc<RetireSlot>) -> Result<(), ControlError> {
        self.assert_not_reentrant();
        self.gpu.alive().map_err(control_error)?;
        self.gpu.push(
            self.global(),
            self.lane.0,
            QOp::Notify { slot: slot.clone() },
        );
        Ok(())
    }

    fn confirm_retired(&self, status: i32) -> Option<ControlError> {
        let poisoned = || {
            self.gpu
                .poisoned()
                .map(|cause| ControlError::Failed(GpuError::Poisoned(Box::new(cause)).to_string()))
        };
        if status == POISONED_STATUS {
            return poisoned()
                .or_else(|| Some(ControlError::Failed(GpuError::DeclaredDead.to_string())));
        }
        if status != 0 {
            // The status is the device's own report of the fault.
            self.gpu.observe_fault();
        }
        poisoned()
    }
}
