//! What a CUDA submission enqueues: onto a stream, and while recording also onto the stream's shadow.

use std::any::Any;
use std::cell::RefCell;
use std::ffi::c_void;

use euhedral_memory::PitchedCopy;
use euhedral_memory::cuda::{CuStream, Memcpy2D};

use crate::api::check_pitched;
use crate::lanes::ExclusiveSubmitGuard;
use crate::lanes::hold::{Frozen, freeze};
use crate::shape::{CopyKind, ShapeHasher};
use crate::{
    Args, Enqueue, GpuError, GraphHold, Kernel, LaneEnqueue, LaneStream, Launch, MAX_ARGS,
    RawStream,
};

use super::fns::{CAPTURE_STATUS_ACTIVE, CaptureInfo, CuGraph, CuGraphNode};
use super::launch::{issue, launch_call, supported};
use super::{CudaGpu, CudaKernel, CudaQueue, CudaStream};

/// Which pass a sequence is running.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Mode {
    /// Run for real, capture the same work on shadow streams, and keep what is needed to update it.
    Record,
    /// Fingerprint only.
    Probe,
    /// Fingerprint, and stage the arguments of each launch.
    Update,
}

/// A graph node handle that moves between threads.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Node(
    #[allow(dead_code, reason = "read by the update pass, which comes next")] pub CuGraphNode,
);

// SAFETY: a node handle is an identifier; the graph it belongs to is only changed through the driver's calls.
unsafe impl Send for Node {}
// SAFETY: as above.
unsafe impl Sync for Node {}

/// What a pass collects.
#[derive(Debug)]
pub(crate) struct Recording {
    pub(crate) mode: Mode,
    /// Each launch: the kernel, the geometry and the arguments, in launch order.
    pub(crate) launches: Vec<(CudaKernel, Launch, Args)>,
    /// The captured node of each launch (a record pass).
    pub(crate) nodes: Vec<Node>,
    pub(crate) hasher: ShapeHasher,
    /// The values the closure kept while recording.
    pub(crate) kept: Vec<Box<dyn Any + Send>>,
    /// The same, frozen once the run ended, to be shared by the streams, the graph and every replay.
    pub(crate) frozen: Frozen,
    /// The arguments of each launch (an update pass): the first `staged_len` are this pass's. The values are reused from one
    /// pass to the next, so an update allocates only when a graph has more launches than any before it.
    pub(crate) staged: Vec<Args>,
    pub(crate) staged_len: usize,
    /// The first reason the capture cannot be used. The real work is unaffected.
    pub(crate) failed: Option<GpuError>,
    /// Whether a body asked for the raw stream in this pass (answered `None`: a pass has none to lend).
    pub(crate) asked: std::cell::Cell<bool>,
}

impl Recording {
    pub(crate) fn new(mode: Mode) -> Self {
        Self {
            mode,
            launches: Vec::new(),
            nodes: Vec::new(),
            hasher: ShapeHasher::default(),
            kept: Vec::new(),
            frozen: freeze(Vec::new()),
            staged: Vec::new(),
            staged_len: 0,
            failed: None,
            asked: std::cell::Cell::new(false),
        }
    }

    /// Readies a recording kept from an earlier pass for another: the collections are emptied and their storage stays.
    pub(crate) fn reset(&mut self, mode: Mode) {
        self.mode = mode;
        self.launches.clear();
        self.nodes.clear();
        self.hasher.clear();
        self.kept.clear();
        self.frozen = None;
        self.staged_len = 0;
        self.failed = None;
        self.asked.set(false);
    }
}

/// Where an operation goes: an owned stream, or a shared lane.
#[derive(Debug)]
pub(crate) enum Dest<'a> {
    Stream(&'a mut CudaStream),
    Lane(&'a CudaQueue),
}

impl Dest<'_> {
    pub(crate) fn raw(&self) -> CuStream {
        match self {
            Dest::Stream(s) => s.raw,
            Dest::Lane(l) => l.raw,
        }
    }

    pub(crate) fn reborrow(&mut self) -> Dest<'_> {
        match self {
            Dest::Stream(s) => Dest::Stream(s),
            Dest::Lane(l) => Dest::Lane(l),
        }
    }
}

/// The stream or lane an operation goes to, and the shadow that captures it while recording.
#[derive(Debug)]
pub(crate) struct Target<'a> {
    pub(crate) dest: Dest<'a>,
    pub(crate) shadow: Option<CuStream>,
}

/// What a CUDA submission enqueues.
#[derive(Debug)]
pub struct CudaEnqueue<'a> {
    pub(crate) gpu: &'a CudaGpu,
    pub(crate) target: Option<Target<'a>>,
    /// The pass collecting the operations, and the sequence's index of the stream.
    pub(crate) rec: Option<(&'a mut Recording, usize)>,
    /// Where the values a body keeps go when it runs directly on a shared lane, which keeps none.
    pub(crate) hold: Option<&'a mut GraphHold>,
    /// Exclusive submit-gate guard held for the remainder of a shared-lane closure once acquired
    /// (either pre-acquired for cross-lane waits or acquired lazily by `raw_stream()`).
    pub(crate) exclusive: RefCell<Option<ExclusiveSubmitGuard<'a>>>,
}

impl<'a> CudaEnqueue<'a> {
    pub(crate) fn on_stream(gpu: &'a CudaGpu, stream: &'a mut CudaStream) -> Self {
        Self {
            gpu,
            target: Some(Target {
                dest: Dest::Stream(stream),
                shadow: None,
            }),
            rec: None,
            hold: None,
            exclusive: RefCell::new(None),
        }
    }

    /// A direct run on a shared lane: what the body keeps goes to `hold`.
    pub(crate) fn on_lane(
        gpu: &'a CudaGpu,
        lane: &'a CudaQueue,
        exclusive: Option<ExclusiveSubmitGuard<'a>>,
        hold: &'a mut GraphHold,
    ) -> Self {
        Self {
            gpu,
            target: Some(Target {
                dest: Dest::Lane(lane),
                shadow: None,
            }),
            rec: None,
            hold: Some(hold),
            exclusive: RefCell::new(exclusive),
        }
    }

    /// A direct run on a shared lane with no hold.
    pub(crate) fn on_lane_direct(
        gpu: &'a CudaGpu,
        lane: &'a CudaQueue,
        exclusive: Option<ExclusiveSubmitGuard<'a>>,
    ) -> Self {
        Self {
            gpu,
            target: Some(Target {
                dest: Dest::Lane(lane),
                shadow: None,
            }),
            rec: None,
            hold: None,
            exclusive: RefCell::new(exclusive),
        }
    }

    /// Runs `op` on the real stream and, while recording, on its shadow. A failure on the shadow only marks the
    /// capture failed.
    fn run(&mut self, call: &'static str, op: impl Fn(CuStream) -> i32) -> Result<(), GpuError> {
        let Some(target) = &self.target else {
            return Ok(());
        };
        let _shared = match &target.dest {
            Dest::Lane(lane) if self.exclusive.borrow().is_none() => Some(lane.gate.enter_shared()),
            _ => None,
        };
        self.gpu.check(call, op(target.dest.raw()))?;
        drop(_shared);
        if let (Some(shadow), Some((rec, _))) = (target.shadow, &mut self.rec)
            && rec.failed.is_none()
            && let Err(e) = self.gpu.check(call, op(shadow))
        {
            rec.failed = Some(GpuError::Capture(format!(
                "{call} on the recording stream: {e}"
            )));
        }
        Ok(())
    }

    /// The node the shadow's last launch created: the capture's only current dependency.
    fn capture_node(gpu: &CudaGpu, shadow: CuStream) -> Result<CuGraphNode, GpuError> {
        let (mut status, mut id, mut graph) = (0i32, 0u64, std::ptr::null_mut() as CuGraph);
        let mut deps: *const CuGraphNode = std::ptr::null();
        let mut count = 0usize;
        // SAFETY: out pointers; the shadow is a stream of this device; the context is current.
        let code = unsafe {
            match gpu.fns.capture_info {
                CaptureInfo::V3(info) => {
                    let mut edges: *const c_void = std::ptr::null();
                    info(
                        shadow,
                        &mut status,
                        &mut id,
                        &mut graph,
                        &mut deps,
                        &mut edges,
                        &mut count,
                    )
                }
                CaptureInfo::V2(info) => info(
                    shadow,
                    &mut status,
                    &mut id,
                    &mut graph,
                    &mut deps,
                    &mut count,
                ),
            }
        };
        gpu.check("cuStreamGetCaptureInfo", code)?;
        if status != CAPTURE_STATUS_ACTIVE || count != 1 || deps.is_null() {
            return Err(GpuError::Capture(format!(
                "a launch left the capture in status {status} with {count} dependencies (expected one node)"
            )));
        }
        // SAFETY: the driver reported `count` (one) dependency at `deps`.
        Ok(unsafe { *deps })
    }
}

impl LaneEnqueue for CudaEnqueue<'_> {
    type Kernel = CudaKernel;

    unsafe fn launch(
        &mut self,
        kernel: &CudaKernel,
        launch: Launch,
        args: &Args,
    ) -> Result<(), GpuError> {
        // First, in every mode: a launch the kernel is not opted in for is refused before it is recorded, probed or
        // issued (one load and a compare).
        kernel.check_shared(&launch)?;
        if let Some((rec, stream)) = &mut self.rec {
            rec.hasher
                .launch(*stream, kernel.id(), &launch, args.layout());
            match rec.mode {
                Mode::Record => rec.launches.push((kernel.clone(), launch, args.clone())),
                Mode::Update => {
                    match rec.staged.get_mut(rec.staged_len) {
                        Some(slot) => slot.assign(args),
                        None => rec.staged.push(args.clone()),
                    }
                    rec.staged_len += 1;
                }
                Mode::Probe => {}
            }
        }
        if self.target.is_none() {
            return Ok(());
        }
        if let Some(expected) = kernel.parameter_sizes()
            && (expected.len() != args.len()
                || expected
                    .iter()
                    .zip(args.sizes())
                    .any(|(e, g)| *e as usize != g))
        {
            let got: Vec<usize> = args.sizes().collect();
            return Err(GpuError::Args(format!(
                "{}: expected sizes {expected:?}, got {got:?}",
                kernel.name()
            )));
        }
        let fns = &self.gpu.fns;
        supported(fns, &launch)?;
        // The argument addresses go on the stack: a launch allocates nothing.
        let mut pointers = [std::ptr::null_mut::<c_void>(); MAX_ARGS];
        if args.pointers_into(&mut pointers).is_none() {
            return Err(GpuError::Args(format!(
                "{}: {} arguments, at most {MAX_ARGS}",
                kernel.name(),
                args.len()
            )));
        }
        let (func, params) = (kernel.raw(), pointers.as_mut_ptr());
        // SAFETY: the caller's contract (arguments match the kernel; addresses valid until retired); the pointers
        // address `args`, which outlives the call; the context is current.
        self.run(launch_call(&launch), |stream| unsafe {
            issue(fns, func, &launch, stream, params)
        })?;
        // While recording: the node this launch made.
        if let (
            Some(Target {
                shadow: Some(shadow),
                ..
            }),
            Some((rec, _)),
        ) = (&self.target, &mut self.rec)
            && rec.failed.is_none()
        {
            match Self::capture_node(self.gpu, *shadow) {
                Ok(node) => rec.nodes.push(Node(node)),
                Err(e) => rec.failed = Some(e),
            }
        }
        Ok(())
    }

    unsafe fn copy_to_device(
        &mut self,
        dst: u64,
        src: *const u8,
        bytes: usize,
    ) -> Result<(), GpuError> {
        if let Some((rec, stream)) = &mut self.rec {
            rec.hasher
                .copy(*stream, CopyKind::ToDevice, dst, src as u64, bytes as u64);
        }
        let f = self.gpu.device().driver.fns.memcpy_htod_async;
        // SAFETY: the caller's contract (valid ranges untouched until retired); the context is current.
        self.run("cuMemcpyHtoDAsync", |s| unsafe {
            f(dst, src.cast::<c_void>(), bytes, s)
        })
    }

    unsafe fn copy_to_host(
        &mut self,
        dst: *mut u8,
        src: u64,
        bytes: usize,
    ) -> Result<(), GpuError> {
        if let Some((rec, stream)) = &mut self.rec {
            rec.hasher
                .copy(*stream, CopyKind::ToHost, dst as u64, src, bytes as u64);
        }
        let f = self.gpu.device().driver.fns.memcpy_dtoh_async;
        // SAFETY: as above.
        self.run("cuMemcpyDtoHAsync", |s| unsafe {
            f(dst.cast::<c_void>(), src, bytes, s)
        })
    }

    unsafe fn copy_on_device(&mut self, dst: u64, src: u64, bytes: usize) -> Result<(), GpuError> {
        if let Some((rec, stream)) = &mut self.rec {
            rec.hasher
                .copy(*stream, CopyKind::OnDevice, dst, src, bytes as u64);
        }
        let f = self.gpu.device().driver.fns.memcpy_dtod_async;
        // SAFETY: as above.
        self.run("cuMemcpyDtoDAsync", |s| unsafe { f(dst, src, bytes, s) })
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
        check_pitched(dst_pitch, src_pitch, row_bytes, rows)?;
        if let Some((rec, stream)) = &mut self.rec {
            rec.hasher.copy_pitched(
                *stream,
                [dst, dst_pitch as u64],
                [src, src_pitch as u64],
                row_bytes as u64,
                rows as u64,
            );
        }
        if rows == 0 || row_bytes == 0 {
            return Ok(());
        }
        if rows == 1 || (dst_pitch == row_bytes && src_pitch == row_bytes) {
            let f = self.gpu.device().driver.fns.memcpy_dtod_async;
            // SAFETY: as above; the rows are contiguous, so the range is `rows * row_bytes` (no overflow: it is the
            // span `check_pitched` computed).
            return self.run("cuMemcpyDtoDAsync", |s| unsafe {
                f(dst, src, row_bytes * rows, s)
            });
        }
        let description = Memcpy2D::pitched(
            true,
            true,
            &PitchedCopy {
                src,
                src_pitch: src_pitch as u64,
                dst,
                dst_pitch: dst_pitch as u64,
                row_bytes: row_bytes as u64,
                rows: rows as u64,
            },
        );
        let f = self.gpu.device().driver.fns.memcpy_2d_async;
        // SAFETY: as above, for every row; the description outlives the calls, which read it before they return.
        self.run("cuMemcpy2DAsync", |s| unsafe { f(&description, s) })
    }

    unsafe fn memset(&mut self, dst: u64, value: u8, bytes: usize) -> Result<(), GpuError> {
        if let Some((rec, stream)) = &mut self.rec {
            rec.hasher.memset(*stream, dst, value, bytes as u64);
        }
        let f = self.gpu.device().driver.fns.memset_d8_async;
        // SAFETY: as above.
        self.run("cuMemsetD8Async", |s| unsafe { f(dst, value, bytes, s) })
    }
}

impl Enqueue for CudaEnqueue<'_> {
    fn keep_with<T: Any + Send>(&mut self, make: impl FnOnce() -> T) {
        if matches!(&self.rec, Some((rec, _)) if rec.mode != Mode::Record) {
            return;
        }
        self.keep(Box::new(make()));
    }

    fn keep(&mut self, value: Box<dyn Any + Send>) {
        match (&mut self.rec, &mut self.target) {
            // In a recording the value belongs to the graph.
            (Some((rec, _)), _) if rec.mode == Mode::Record => rec.kept.push(value),
            (Some(_), _) => drop(value),
            (
                None,
                Some(Target {
                    dest: Dest::Stream(stream),
                    ..
                }),
            ) => {
                let seq = stream.retire.next_seq();
                stream.kept.push(seq, value);
            }
            (
                None,
                Some(Target {
                    dest: Dest::Lane(_),
                    ..
                }),
            ) => match &mut self.hold {
                Some(hold) => hold.add_value(value),
                None => drop(value),
            },
            (None, None) => drop(value),
        }
    }
}

impl LaneStream for CudaEnqueue<'_> {
    type Raw = CuStream;

    fn raw_stream(&self) -> Option<RawStream<'_, CuStream>> {
        // A pass of a recurring sequence has no stream to lend: what runs on it would not be recorded. The request is
        // noted, so the caller runs a body that does library work directly.
        if let Some((rec, _)) = &self.rec {
            rec.asked.set(true);
            return None;
        }
        let target = self.target.as_ref()?;
        match &target.dest {
            // Acquire exclusive access on the lane's SubmitGate for the rest of this submission
            // closure so library calls serialize safely on the lane's stream.
            Dest::Lane(lane) => {
                self.exclusive
                    .borrow_mut()
                    .get_or_insert_with(|| lane.gate.enter_exclusive());
                Some(RawStream::new(lane.raw))
            }
            // An owned stream has one submitter: lend its own stream directly.
            dest => Some(RawStream::new(dest.raw())),
        }
    }
}
