//! Pre-recorded Vulkan command-buffer graphs, multi-stream sequence ordering, and pooled
//! concurrent replay instances.
//!
//! Thread safety: [`VulkanGraph`], [`VulkanSequence`], and [`VulkanSeqEnqueue`] are `Send` and
//! `!Sync` (single-owner `&mut self`, zero locks and zero atomics on replay). Dropping a
//! [`VulkanGraph`] while replays are still in flight never blocks on the device; in-flight
//! instances move into [`VulkanGpu`]'s non-blocking deferred teardown queue.

use std::any::Any;
use std::cell::Cell;
use std::fmt;
use std::ptr;
use std::sync::Arc;

use euhedral_data_structures::queues::PlainQueue;
use euhedral_graph::Marker;
use euhedral_memory::vulkan::{VulkanDevice, ash, vk};

use crate::api::check_pitched;
use crate::lanes::hold::{Frozen, freeze};
use crate::shape::{CopyKind, ShapeHasher};
use crate::{
    Args, Enqueue, Fingerprint, GpuError, Graph, GraphHold, Kernel, LaneEnqueue, LaneStream,
    Launch, RawStream, Rerecorded, Sequence, SubmitGate,
};

use super::barrier::{MemoryBarrier, record_barrier};
use super::device::{DeferredDestroy, VulkanGpu};
use super::module::{PipelineHandle, VulkanArgsMode, VulkanKernel};
use super::stream::{
    GraphSubmitFailure, GraphSubmitOutcome, ResolvedWait, TimelineState, VulkanQueue, VulkanStream,
};
use super::transfer::{
    CopyBackChunk, CopyBackQueue, GraphStagingBacking, GraphStagingSlice, VulkanCopyBackSource,
    plan_memset, record_copy_on_device, record_copy_pitched_on_device, record_memset,
    resolve_device, staging_total_bytes,
};

/// Raw host read pointer preserving Rust provenance inside a recorded graph plan.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HostReadPtr(pub(crate) *const u8);

// SAFETY: `Gpu::record` requires host pointers named by a sequence to stay valid and unaliased
// until the graph drops and its replays retire; `VulkanGraph` is `Send` and `!Sync`.
unsafe impl Send for HostReadPtr {}

/// Raw host write pointer preserving Rust provenance inside a recorded graph plan.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HostWritePtr(pub(crate) *mut u8);

// SAFETY: as `HostReadPtr`.
unsafe impl Send for HostWritePtr {}

/// One recorded operation inside a [`SegmentPlan`].
#[derive(Clone, Copy, Debug)]
pub(crate) enum GraphOp {
    Launch {
        launch_idx: usize,
    },
    CopyToDevice {
        dst: u64,
        src: HostReadPtr,
        bytes: usize,
    },
    CopyToHost {
        dst: HostWritePtr,
        src: u64,
        bytes: usize,
    },
    CopyOnDevice {
        dst: u64,
        src: u64,
        bytes: usize,
    },
    CopyPitchedOnDevice {
        dst: u64,
        dst_pitch: usize,
        src: u64,
        src_pitch: usize,
        row_bytes: usize,
        rows: usize,
    },
    Memset {
        dst: u64,
        value: u8,
        bytes: usize,
    },
    Barrier(MemoryBarrier),
}

/// One launch recorded in a [`GraphPlan`].
#[derive(Clone, Debug)]
pub(crate) struct LaunchRecord {
    pub(crate) kernel: VulkanKernel,
    pub(crate) launch: Launch,
    pub(crate) args: Args,
}

/// Cross-stream dependency pointing to a previously emitted segment on `src_stream`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct SegmentEdge {
    pub(crate) src_stream: usize,
    /// 1-based ordinal of the segment on `src_stream` whose completion satisfies this edge.
    pub(crate) src_signal_ordinal: u64,
}

/// One topologically ordered command-buffer segment belonging to a single logical stream.
#[derive(Debug)]
pub(crate) struct SegmentPlan {
    pub(crate) stream: usize,
    /// 0-based ordinal of this segment within `stream`.
    pub(crate) stream_seg_idx: usize,
    pub(crate) ops: Vec<GraphOp>,
    pub(crate) wait_edges: Vec<SegmentEdge>,
}

#[derive(Debug, Default)]
struct StreamCursor {
    current_ops: Vec<GraphOp>,
    current_waits: Vec<SegmentEdge>,
    emitted_count: usize,
}

/// Pure, device-free planner that splits multi-stream sequences into topologically sorted
/// command-buffer segments on cross-stream `order(after, before)` boundaries and emits inline
/// `MemoryBarrier::full()` on same-stream `order(s, s)`.
#[derive(Debug)]
pub(crate) struct SegmentBuilder {
    cursors: Vec<StreamCursor>,
    segments: Vec<SegmentPlan>,
}

impl SegmentBuilder {
    pub(crate) fn new(streams: usize) -> Result<Self, GpuError> {
        if streams == 0 {
            return Err(GpuError::Invalid(
                "a sequence needs at least one stream".into(),
            ));
        }
        let mut cursors = Vec::with_capacity(streams);
        for _ in 0..streams {
            cursors.push(StreamCursor::default());
        }
        Ok(Self {
            cursors,
            segments: Vec::new(),
        })
    }

    pub(crate) fn push_op(&mut self, stream: usize, op: GraphOp) -> Result<(), GpuError> {
        let Some(cursor) = self.cursors.get_mut(stream) else {
            return Err(GpuError::Invalid(format!(
                "stream {stream} is not one of the sequence's {}",
                self.cursors.len()
            )));
        };
        cursor.current_ops.push(op);
        Ok(())
    }

    fn flush_stream(&mut self, stream: usize) {
        let cursor = &mut self.cursors[stream];
        if cursor.current_ops.is_empty() {
            return;
        }
        let ops = std::mem::take(&mut cursor.current_ops);
        let wait_edges = std::mem::take(&mut cursor.current_waits);
        let stream_seg_idx = cursor.emitted_count;
        cursor.emitted_count += 1;
        self.segments.push(SegmentPlan {
            stream,
            stream_seg_idx,
            ops,
            wait_edges,
        });
    }

    pub(crate) fn order(&mut self, after: usize, before: usize) -> Result<(), GpuError> {
        let streams = self.cursors.len();
        if after >= streams || before >= streams {
            return Err(GpuError::Invalid(format!(
                "order({after}, {before}) names a stream outside the sequence's {streams}"
            )));
        }
        if after == before {
            self.cursors[after]
                .current_ops
                .push(GraphOp::Barrier(MemoryBarrier::full()));
            return Ok(());
        }

        self.flush_stream(after);

        let mut deps: Vec<SegmentEdge> =
            Vec::with_capacity(1 + self.cursors[after].current_waits.len());
        if self.cursors[after].emitted_count > 0 {
            deps.push(SegmentEdge {
                src_stream: after,
                src_signal_ordinal: self.cursors[after].emitted_count as u64,
            });
        }
        deps.extend_from_slice(&self.cursors[after].current_waits);

        if deps.is_empty() {
            return Ok(());
        }

        if !self.cursors[before].current_ops.is_empty() {
            self.flush_stream(before);
        }

        let target_waits = &mut self.cursors[before].current_waits;
        for dep in deps {
            if dep.src_stream == before {
                continue;
            }
            if let Some(existing) = target_waits
                .iter_mut()
                .find(|edge| edge.src_stream == dep.src_stream)
            {
                existing.src_signal_ordinal =
                    existing.src_signal_ordinal.max(dep.src_signal_ordinal);
            } else {
                target_waits.push(dep);
            }
        }
        Ok(())
    }

    pub(crate) fn finalize(mut self) -> (Vec<SegmentPlan>, Vec<usize>) {
        for stream in 0..self.cursors.len() {
            self.flush_stream(stream);
        }
        let counts = self.cursors.iter().map(|c| c.emitted_count).collect();
        (self.segments, counts)
    }
}

/// Complete recorded plan for a [`VulkanGraph`].
#[derive(Debug)]
pub(crate) struct GraphPlan {
    pub(crate) streams: usize,
    pub(crate) segments: Vec<SegmentPlan>,
    pub(crate) stream_segment_counts: Vec<usize>,
    pub(crate) launches: Vec<LaunchRecord>,
    pub(crate) fingerprint: Fingerprint,
}

impl GraphPlan {
    fn has_aux_segments(&self) -> bool {
        self.stream_segment_counts.iter().skip(1).any(|&c| c > 0)
    }
}

/// Sequence pass mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PassMode {
    Record,
    Probe,
    Update,
}

/// Reusable scratch storage for `update` and `unchanged` passes.
#[derive(Debug, Default)]
struct ScratchPass {
    hasher: ShapeHasher,
    staged: Vec<Args>,
    staged_len: usize,
}

impl ScratchPass {
    fn reset(&mut self) {
        self.hasher.clear();
        self.staged_len = 0;
    }

    fn push_args(&mut self, args: &Args) {
        match self.staged.get_mut(self.staged_len) {
            Some(slot) => slot.assign(args),
            None => self.staged.push(args.clone()),
        }
        self.staged_len += 1;
    }
}

/// Enqueue handle yielded by [`VulkanSequence::submit`] during recording, probe, and update passes.
///
/// Implements [`LaneEnqueue`], [`LaneStream`], and [`Enqueue`], plus
/// [`memory_barrier`](Self::memory_barrier) for explicit synchronization2 memory barriers.
/// Consecutive operations emit no automatic pipeline barriers.
///
/// Thread safety: `Send` and `!Sync` (borrowed for the duration of a `submit` closure).
#[derive(Debug)]
pub struct VulkanSeqEnqueue<'a> {
    gpu: &'a VulkanGpu,
    stream: usize,
    mode: PassMode,
    hasher: &'a mut ShapeHasher,
    builder: Option<&'a mut SegmentBuilder>,
    launches: Option<&'a mut Vec<LaunchRecord>>,
    kept: Option<&'a mut Vec<Box<dyn Any + Send>>>,
    staged: Option<&'a mut ScratchPass>,
    asked: &'a mut Cell<bool>,
}

impl VulkanSeqEnqueue<'_> {
    /// Emits an explicit synchronization2 memory barrier on this stream.
    pub fn memory_barrier(&mut self, barrier: MemoryBarrier) -> Result<(), GpuError> {
        self.gpu.poison.check()?;
        self.hasher.barrier(
            self.stream,
            barrier.src_stage.as_raw(),
            barrier.src_access.as_raw(),
            barrier.dst_stage.as_raw(),
            barrier.dst_access.as_raw(),
        );
        if let Some(builder) = self.builder.as_deref_mut() {
            builder.push_op(self.stream, GraphOp::Barrier(barrier))?;
        }
        Ok(())
    }
}

impl LaneEnqueue for VulkanSeqEnqueue<'_> {
    type Kernel = VulkanKernel;

    unsafe fn launch(
        &mut self,
        kernel: &VulkanKernel,
        launch: Launch,
        args: &Args,
    ) -> Result<(), GpuError> {
        self.gpu.poison.check()?;
        self.gpu.validate_launch(kernel, launch, args)?;
        self.hasher
            .launch(self.stream, kernel.id(), &launch, args.layout());
        match self.mode {
            PassMode::Record => {
                let launches = self
                    .launches
                    .as_deref_mut()
                    .expect("record pass owns launches");
                let launch_idx = launches.len();
                launches.push(LaunchRecord {
                    kernel: kernel.clone(),
                    launch,
                    args: args.clone(),
                });
                let builder = self
                    .builder
                    .as_deref_mut()
                    .expect("record pass owns segment builder");
                builder.push_op(self.stream, GraphOp::Launch { launch_idx })?;
            }
            PassMode::Update => {
                let staged = self
                    .staged
                    .as_deref_mut()
                    .expect("update pass owns scratch");
                staged.push_args(args);
            }
            PassMode::Probe => {}
        }
        Ok(())
    }

    unsafe fn copy_to_device(
        &mut self,
        dst: u64,
        src: *const u8,
        bytes: usize,
    ) -> Result<(), GpuError> {
        self.gpu.poison.check()?;
        if bytes > 0 && src.is_null() {
            return Err(GpuError::Invalid(
                "copy_to_device source host pointer must not be null".into(),
            ));
        }
        if self.mode == PassMode::Record && bytes > 0 {
            let device = self.gpu.device();
            let _ = resolve_device(device, dst, bytes, "copy_to_device destination")?;
            if device
                .host_buffers()
                .lookup(src.addr() as u64, bytes as u64)
                .is_none()
            {
                let cap = staging_total_bytes(&self.gpu.options().default_staging_options);
                if (bytes as u64) > cap {
                    return Err(GpuError::Invalid(format!(
                        "unpinned copy_to_device of {bytes} bytes exceeds staging ring capacity of {cap} bytes"
                    )));
                }
            }
        }
        self.hasher.copy(
            self.stream,
            CopyKind::ToDevice,
            dst,
            src.addr() as u64,
            bytes as u64,
        );
        if let Some(builder) = self.builder.as_deref_mut() {
            builder.push_op(
                self.stream,
                GraphOp::CopyToDevice {
                    dst,
                    src: HostReadPtr(src),
                    bytes,
                },
            )?;
        }
        Ok(())
    }

    unsafe fn copy_to_host(
        &mut self,
        dst: *mut u8,
        src: u64,
        bytes: usize,
    ) -> Result<(), GpuError> {
        self.gpu.poison.check()?;
        if bytes > 0 && dst.is_null() {
            return Err(GpuError::Invalid(
                "copy_to_host destination host pointer must not be null".into(),
            ));
        }
        if self.mode == PassMode::Record && bytes > 0 {
            let device = self.gpu.device();
            let _ = resolve_device(device, src, bytes, "copy_to_host source")?;
            if device
                .host_buffers()
                .lookup(dst.addr() as u64, bytes as u64)
                .is_none()
            {
                let cap = staging_total_bytes(&self.gpu.options().default_staging_options);
                if (bytes as u64) > cap {
                    return Err(GpuError::Invalid(format!(
                        "unpinned copy_to_host of {bytes} bytes exceeds staging ring capacity of {cap} bytes"
                    )));
                }
            }
        }
        self.hasher.copy(
            self.stream,
            CopyKind::ToHost,
            dst.addr() as u64,
            src,
            bytes as u64,
        );
        if let Some(builder) = self.builder.as_deref_mut() {
            builder.push_op(
                self.stream,
                GraphOp::CopyToHost {
                    dst: HostWritePtr(dst),
                    src,
                    bytes,
                },
            )?;
        }
        Ok(())
    }

    unsafe fn copy_on_device(&mut self, dst: u64, src: u64, bytes: usize) -> Result<(), GpuError> {
        self.gpu.poison.check()?;
        if self.mode == PassMode::Record && bytes > 0 {
            let device = self.gpu.device();
            let _ = resolve_device(device, dst, bytes, "copy_on_device destination")?;
            let _ = resolve_device(device, src, bytes, "copy_on_device source")?;
        }
        self.hasher
            .copy(self.stream, CopyKind::OnDevice, dst, src, bytes as u64);
        if let Some(builder) = self.builder.as_deref_mut() {
            builder.push_op(self.stream, GraphOp::CopyOnDevice { dst, src, bytes })?;
        }
        Ok(())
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
        self.gpu.poison.check()?;
        let (dst_span, src_span) = check_pitched(dst_pitch, src_pitch, row_bytes, rows)?;
        if self.mode == PassMode::Record && rows > 0 && row_bytes > 0 {
            let device = self.gpu.device();
            let _ = resolve_device(device, dst, dst_span, "copy_pitched_on_device destination")?;
            let _ = resolve_device(device, src, src_span, "copy_pitched_on_device source")?;
        }
        self.hasher.copy_pitched(
            self.stream,
            [dst, dst_pitch as u64],
            [src, src_pitch as u64],
            row_bytes as u64,
            rows as u64,
        );
        if let Some(builder) = self.builder.as_deref_mut() {
            builder.push_op(
                self.stream,
                GraphOp::CopyPitchedOnDevice {
                    dst,
                    dst_pitch,
                    src,
                    src_pitch,
                    row_bytes,
                    rows,
                },
            )?;
        }
        Ok(())
    }

    unsafe fn memset(&mut self, dst: u64, value: u8, bytes: usize) -> Result<(), GpuError> {
        self.gpu.poison.check()?;
        if self.mode == PassMode::Record && bytes > 0 {
            let region = resolve_device(self.gpu.device(), dst, bytes, "memset destination")?;
            let _ = plan_memset(region.offset, bytes as u64)?;
        }
        self.hasher.memset(self.stream, dst, value, bytes as u64);
        if let Some(builder) = self.builder.as_deref_mut() {
            builder.push_op(self.stream, GraphOp::Memset { dst, value, bytes })?;
        }
        Ok(())
    }

    fn barrier(&mut self) -> Result<(), GpuError> {
        self.memory_barrier(MemoryBarrier::full())
    }
}

impl LaneStream for VulkanSeqEnqueue<'_> {
    type Raw = vk::CommandBuffer;

    fn raw_stream(&self) -> Option<RawStream<'_, vk::CommandBuffer>> {
        self.asked.set(true);
        None
    }
}

impl Enqueue for VulkanSeqEnqueue<'_> {
    fn keep_with<T: Any + Send>(&mut self, make: impl FnOnce() -> T) {
        if self.mode != PassMode::Record {
            return;
        }
        self.keep(Box::new(make()));
    }

    fn keep(&mut self, value: Box<dyn Any + Send>) {
        if self.mode == PassMode::Record
            && let Some(kept) = self.kept.as_deref_mut()
        {
            kept.push(value);
        }
    }
}

/// Recurring submission sequence over Vulkan streams (`record`, `fingerprint`, `update`,
/// `unchanged`, and `rerecord`).
///
/// Thread safety: `Send` and `!Sync` (single-owner `&mut self`).
#[derive(Debug)]
pub struct VulkanSequence<'a> {
    gpu: &'a VulkanGpu,
    streams: usize,
    mode: PassMode,
    hasher: ShapeHasher,
    builder: Option<SegmentBuilder>,
    launches: Vec<LaunchRecord>,
    kept: Vec<Box<dyn Any + Send>>,
    scratch: Option<&'a mut ScratchPass>,
    asked: Cell<bool>,
}

impl<'a> VulkanSequence<'a> {
    fn new_record(gpu: &'a VulkanGpu, streams: usize) -> Result<Self, GpuError> {
        let builder = SegmentBuilder::new(streams)?;
        let mut hasher = ShapeHasher::default();
        hasher.streams(streams);
        Ok(Self {
            gpu,
            streams,
            mode: PassMode::Record,
            hasher,
            builder: Some(builder),
            launches: Vec::new(),
            kept: Vec::new(),
            scratch: None,
            asked: Cell::new(false),
        })
    }

    fn new_probe(gpu: &'a VulkanGpu, streams: usize) -> Result<Self, GpuError> {
        if streams == 0 {
            return Err(GpuError::Invalid(
                "a sequence needs at least one stream".into(),
            ));
        }
        let mut hasher = ShapeHasher::default();
        hasher.streams(streams);
        Ok(Self {
            gpu,
            streams,
            mode: PassMode::Probe,
            hasher,
            builder: None,
            launches: Vec::new(),
            kept: Vec::new(),
            scratch: None,
            asked: Cell::new(false),
        })
    }

    fn new_update(
        gpu: &'a VulkanGpu,
        streams: usize,
        scratch: &'a mut ScratchPass,
    ) -> Result<Self, GpuError> {
        if streams == 0 {
            return Err(GpuError::Invalid(
                "a sequence needs at least one stream".into(),
            ));
        }
        scratch.reset();
        scratch.hasher.streams(streams);
        Ok(Self {
            gpu,
            streams,
            mode: PassMode::Update,
            hasher: ShapeHasher::default(),
            builder: None,
            launches: Vec::new(),
            kept: Vec::new(),
            scratch: Some(scratch),
            asked: Cell::new(false),
        })
    }

    fn finish_record(self) -> Result<(GraphPlan, Frozen), GpuError> {
        if self.asked.get() {
            return Err(GpuError::Invalid(
                "a body asked for the driver stream in a recording pass, which has none to lend: the library call did not run (a body that does library work is run directly, which a probe pass finds out first)".into(),
            ));
        }
        let fingerprint = self.hasher.finish();
        let builder = self.builder.expect("record sequence owns builder");
        let (segments, stream_segment_counts) = builder.finalize();
        let plan = GraphPlan {
            streams: self.streams,
            segments,
            stream_segment_counts,
            launches: self.launches,
            fingerprint,
        };
        Ok((plan, freeze(self.kept)))
    }
}

impl Sequence for VulkanSequence<'_> {
    type Kernel = VulkanKernel;
    type Enqueue<'a> = VulkanSeqEnqueue<'a>;

    fn submit(
        &mut self,
        stream: usize,
        f: impl FnOnce(&mut VulkanSeqEnqueue<'_>) -> Result<(), GpuError>,
    ) -> Result<(), GpuError> {
        if stream >= self.streams {
            return Err(GpuError::Invalid(format!(
                "stream {stream} is not one of the sequence's {}",
                self.streams
            )));
        }
        match self.mode {
            PassMode::Update => {
                let scratch = self
                    .scratch
                    .as_deref_mut()
                    .expect("update pass has scratch");
                // Split borrow: `hasher` and `staged` live inside `scratch`.
                let mut staged_scratch = ScratchPass {
                    hasher: ShapeHasher::default(),
                    staged: std::mem::take(&mut scratch.staged),
                    staged_len: scratch.staged_len,
                };
                let result = {
                    let mut enq = VulkanSeqEnqueue {
                        gpu: self.gpu,
                        stream,
                        mode: self.mode,
                        hasher: &mut scratch.hasher,
                        builder: None,
                        launches: None,
                        kept: None,
                        staged: Some(&mut staged_scratch),
                        asked: &mut self.asked,
                    };
                    f(&mut enq)
                };
                scratch.staged = staged_scratch.staged;
                scratch.staged_len = staged_scratch.staged_len;
                result
            }
            PassMode::Record | PassMode::Probe => {
                let mut enq = VulkanSeqEnqueue {
                    gpu: self.gpu,
                    stream,
                    mode: self.mode,
                    hasher: &mut self.hasher,
                    builder: self.builder.as_mut(),
                    launches: (self.mode == PassMode::Record).then_some(&mut self.launches),
                    kept: (self.mode == PassMode::Record).then_some(&mut self.kept),
                    staged: None,
                    asked: &mut self.asked,
                };
                f(&mut enq)
            }
        }
    }

    fn order(&mut self, after: usize, before: usize) -> Result<(), GpuError> {
        if after >= self.streams || before >= self.streams {
            return Err(GpuError::Invalid(format!(
                "order({after}, {before}) names a stream outside the sequence's {}",
                self.streams
            )));
        }
        match self.mode {
            PassMode::Update => {
                self.scratch
                    .as_deref_mut()
                    .expect("update pass has scratch")
                    .hasher
                    .order(after, before);
            }
            PassMode::Record => {
                self.hasher.order(after, before);
                self.builder
                    .as_mut()
                    .expect("record pass owns builder")
                    .order(after, before)?;
            }
            PassMode::Probe => {
                self.hasher.order(after, before);
            }
        }
        Ok(())
    }

    fn library_stream_requested(&self) -> bool {
        self.asked.get()
    }
}

/// Recorded auxiliary physical queue handle and submission gate for stream indices `1..N`.
#[derive(Clone, Debug)]
struct AuxQueue {
    raw_queue: vk::Queue,
    queue_family: u32,
    vk_queue_gate: Arc<SubmitGate>,
}

// SAFETY: `vk::Queue` is synchronized externally by `vk_queue_gate`.
unsafe impl Send for AuxQueue {}
// SAFETY: as above.
unsafe impl Sync for AuxQueue {}

impl PartialEq for AuxQueue {
    fn eq(&self, other: &Self) -> bool {
        self.raw_queue == other.raw_queue && self.queue_family == other.queue_family
    }
}

impl Eq for AuxQueue {}

/// Unpinned host-to-device copy slice refreshed from `src` into a free instance's staging buffer
/// right before each replay submission.
#[derive(Clone, Copy, Debug)]
struct HtodPatch {
    src: HostReadPtr,
    offset: usize,
    len: usize,
}

/// Unpinned device-to-host copy slice queued into the primary lane's `CopyBackQueue` on replay.
#[derive(Clone, Copy, Debug)]
struct DtohEntry {
    dst: HostWritePtr,
    offset: usize,
    len: usize,
}

/// One pre-recorded, reusable Vulkan command-buffer instance for a [`VulkanGraph`].
#[derive(Debug)]
struct RecordedInstance {
    /// One `vk::CommandPool` per unique queue family index in this recording.
    cmd_pools: Vec<(u32, vk::CommandPool)>,
    /// One pre-recorded primary `vk::CommandBuffer` per `plan.segments[i]`.
    segment_cmds: Vec<vk::CommandBuffer>,
    /// Internal fork timeline semaphore (`Some` only when auxiliary streams have segments).
    fork_sem: Option<vk::Semaphore>,
    /// One internal timeline semaphore per stream (`0..streams`) when auxiliary streams exist.
    stream_sems: Vec<vk::Semaphore>,
    fork_counter: u64,
    sem_counters: Vec<u64>,
    pipelines: Vec<Arc<PipelineHandle>>,
    staging: Option<Arc<GraphStagingBacking>>,
    htod_patches: Vec<HtodPatch>,
    dtoh_entries: Vec<DtohEntry>,
    /// `GraphPlan` generation this instance was recorded for (`0` = invalidated / needs re-record).
    plan_gen: u64,
}

// SAFETY: `RecordedInstance` is exclusively owned by `VulkanGraph` (which is `Send + !Sync`) or
// moved by value into `DeferredDestroy`; all Vulkan handles belong to the graph's live device.
unsafe impl Send for RecordedInstance {}

impl RecordedInstance {
    fn allocate(
        gpu: &VulkanGpu,
        primary_queue_family: u32,
        aux_queues: &[AuxQueue],
        plan: &GraphPlan,
    ) -> Result<Self, GpuError> {
        let raw_dev = gpu.raw_device();
        let mut families: Vec<u32> = Vec::new();
        for seg in &plan.segments {
            let fam = if seg.stream == 0 {
                primary_queue_family
            } else {
                aux_queues[seg.stream - 1].queue_family
            };
            if !families.contains(&fam) {
                families.push(fam);
            }
        }

        let mut cmd_pools: Vec<(u32, vk::CommandPool)> = Vec::with_capacity(families.len());
        let mut segment_cmds: Vec<vk::CommandBuffer> = Vec::with_capacity(plan.segments.len());
        let mut fork_sem: Option<vk::Semaphore> = None;
        let mut stream_sems: Vec<vk::Semaphore> = Vec::new();

        let setup = (|| -> Result<(), GpuError> {
            for &fam in &families {
                let pool_info = vk::CommandPoolCreateInfo::default().queue_family_index(fam);
                // SAFETY: `raw_dev` is live and `fam` is a valid queue family index on this device.
                let pool = unsafe { raw_dev.create_command_pool(&pool_info, None) }
                    .map_err(|code| gpu.check("vkCreateCommandPool", code).unwrap_err())?;
                cmd_pools.push((fam, pool));
            }

            // Allocate command buffers per family in batch, then map back to segment order.
            let mut per_family_cmds: Vec<Vec<vk::CommandBuffer>> =
                Vec::with_capacity(cmd_pools.len());
            for &(fam, pool) in &cmd_pools {
                let count = plan
                    .segments
                    .iter()
                    .filter(|seg| {
                        let seg_fam = if seg.stream == 0 {
                            primary_queue_family
                        } else {
                            aux_queues[seg.stream - 1].queue_family
                        };
                        seg_fam == fam
                    })
                    .count();
                if count == 0 {
                    per_family_cmds.push(Vec::new());
                    continue;
                }
                let alloc_info = vk::CommandBufferAllocateInfo::default()
                    .command_pool(pool)
                    .level(vk::CommandBufferLevel::PRIMARY)
                    .command_buffer_count(count as u32);
                // SAFETY: `pool` belongs to `raw_dev` and `count > 0`.
                let cmds = unsafe { raw_dev.allocate_command_buffers(&alloc_info) }
                    .map_err(|code| gpu.check("vkAllocateCommandBuffers", code).unwrap_err())?;
                per_family_cmds.push(cmds);
            }

            let mut next_in_family = vec![0usize; cmd_pools.len()];
            for seg in &plan.segments {
                let fam = if seg.stream == 0 {
                    primary_queue_family
                } else {
                    aux_queues[seg.stream - 1].queue_family
                };
                let fam_pos = cmd_pools
                    .iter()
                    .position(|(f, _)| *f == fam)
                    .expect("segment queue family has a pool");
                let cmd = per_family_cmds[fam_pos][next_in_family[fam_pos]];
                next_in_family[fam_pos] += 1;
                segment_cmds.push(cmd);
            }

            if plan.has_aux_segments() {
                fork_sem = Some(create_timeline_semaphore(gpu)?);
                stream_sems.reserve(plan.streams);
                for _ in 0..plan.streams {
                    stream_sems.push(create_timeline_semaphore(gpu)?);
                }
            }
            Ok(())
        })();

        if let Err(err) = setup {
            destroy_handles(raw_dev, &cmd_pools, fork_sem, &stream_sems);
            return Err(err);
        }

        let sem_count = stream_sems.len();
        Ok(Self {
            cmd_pools,
            segment_cmds,
            fork_sem,
            stream_sems,
            fork_counter: 0,
            sem_counters: vec![0; sem_count],
            pipelines: Vec::new(),
            staging: None,
            htod_patches: Vec::new(),
            dtoh_entries: Vec::new(),
            plan_gen: 0,
        })
    }

    /// Resets existing command pools (when `reset_pools` is `true`) and records every segment of
    /// `plan` into this instance's reusable primary command buffers.
    fn record_from_plan(
        &mut self,
        gpu: &VulkanGpu,
        plan: &GraphPlan,
        plan_gen: u64,
        reset_pools: bool,
    ) -> Result<(), GpuError> {
        let device = gpu.device();
        let raw_dev = gpu.raw_device();

        if reset_pools {
            for &(_, pool) in &self.cmd_pools {
                // SAFETY: `self` is exclusively owned and not in flight (`timeline >= last_seq`).
                unsafe { raw_dev.reset_command_pool(pool, vk::CommandPoolResetFlags::empty()) }
                    .map_err(|code| gpu.check("vkResetCommandPool", code).unwrap_err())?;
            }
        }

        // Compute required staging size and device-address requirement across all segments.
        let (staging_bytes, need_device_addr) = compute_staging_layout(device, plan)?;
        if staging_bytes > 0 {
            let reusable = self.staging.as_ref().is_some_and(|existing| {
                existing.size() >= staging_bytes
                    && (!need_device_addr || existing.device_addr().is_some())
            });
            if !reusable {
                self.staging = Some(GraphStagingBacking::new(
                    gpu,
                    staging_bytes,
                    need_device_addr,
                )?);
            }
        }

        self.pipelines.clear();
        self.htod_patches.clear();
        self.dtoh_entries.clear();
        self.plan_gen = 0;

        let staging_ref = self.staging.as_deref();
        let mut staging_cursor = 0usize;
        let mut stack_buf = [0u8; 256];
        let mut heap_buf: Vec<u8> = Vec::new();

        for (seg_idx, seg) in plan.segments.iter().enumerate() {
            let cmd = self.segment_cmds[seg_idx];
            // Reusable primary command buffer: empty usage flags (no ONE_TIME_SUBMIT, no
            // SIMULTANEOUS_USE_BIT).
            let begin_info = vk::CommandBufferBeginInfo::default();
            // SAFETY: `cmd` is in the initial state and exclusively owned by `&mut self`.
            unsafe { raw_dev.begin_command_buffer(cmd, &begin_info) }
                .map_err(|code| gpu.check("vkBeginCommandBuffer", code).unwrap_err())?;

            let mut bound_pipeline: Option<vk::Pipeline> = None;

            for op in &seg.ops {
                match *op {
                    GraphOp::Launch { launch_idx } => {
                        let rec = &plan.launches[launch_idx];
                        gpu.validate_launch(&rec.kernel, rec.launch, &rec.args)?;
                        let raw = rec.args.bytes();
                        let push_bytes: &[u8] = match rec.kernel.args_mode() {
                            VulkanArgsMode::PushConstants => {
                                let padded = raw.len().next_multiple_of(4);
                                if padded == 0 {
                                    &[]
                                } else if (raw.len() & 3) == 0 {
                                    raw
                                } else if padded <= stack_buf.len() {
                                    stack_buf[..padded].fill(0);
                                    stack_buf[..raw.len()].copy_from_slice(raw);
                                    &stack_buf[..padded]
                                } else {
                                    heap_buf.clear();
                                    heap_buf.resize(padded, 0);
                                    heap_buf[..raw.len()].copy_from_slice(raw);
                                    &heap_buf
                                }
                            }
                            VulkanArgsMode::IndirectBuffer => {
                                if raw.is_empty() {
                                    stack_buf[..8].copy_from_slice(&0u64.to_ne_bytes());
                                    &stack_buf[..8]
                                } else {
                                    let backing = staging_ref.expect(
                                        "non-empty IndirectBuffer launch requires staging buffer",
                                    );
                                    staging_cursor = align_up_8(staging_cursor)?;
                                    let offset = staging_cursor;
                                    staging_cursor = offset + raw.len();
                                    let base_addr = backing
                                        .device_addr()
                                        .expect("staging buffer allocated with device address");
                                    let arg_addr = base_addr + (offset as u64);
                                    // SAFETY: `self` is exclusively owned and not in flight;
                                    // `[offset, offset + raw.len())` lies inside `backing`.
                                    unsafe {
                                        ptr::copy_nonoverlapping(
                                            raw.as_ptr(),
                                            backing.mapped_ptr().add(offset),
                                            raw.len(),
                                        );
                                    }
                                    stack_buf[..8].copy_from_slice(&arg_addr.to_ne_bytes());
                                    &stack_buf[..8]
                                }
                            }
                        };

                        let pipeline = rec.kernel.raw_pipeline();
                        if bound_pipeline != Some(pipeline) {
                            // SAFETY: `cmd` is recording on `gpu`; `pipeline` belongs to `gpu` and
                            // is retained in `self.pipelines`.
                            unsafe {
                                raw_dev.cmd_bind_pipeline(
                                    cmd,
                                    vk::PipelineBindPoint::COMPUTE,
                                    pipeline,
                                );
                            }
                            bound_pipeline = Some(pipeline);
                            let handle = rec.kernel.pipeline_handle();
                            if !self
                                .pipelines
                                .iter()
                                .any(|existing| Arc::ptr_eq(existing, handle))
                            {
                                self.pipelines.push(Arc::clone(handle));
                            }
                        }

                        if !push_bytes.is_empty() {
                            // SAFETY: `cmd` is recording; `push_bytes.len()` is a validated
                            // 4-byte-aligned push-constant payload.
                            unsafe {
                                raw_dev.cmd_push_constants(
                                    cmd,
                                    rec.kernel.raw_pipeline_layout(),
                                    vk::ShaderStageFlags::COMPUTE,
                                    0,
                                    push_bytes,
                                );
                            }
                        }

                        // SAFETY: `cmd` is recording; compute pipeline and push constants are set,
                        // and `rec.launch.grid` was validated positive within device limits.
                        unsafe {
                            raw_dev.cmd_dispatch(
                                cmd,
                                rec.launch.grid.x,
                                rec.launch.grid.y,
                                rec.launch.grid.z,
                            );
                        }
                    }
                    GraphOp::CopyToDevice { dst, src, bytes } => {
                        if bytes == 0 {
                            continue;
                        }
                        let dst_region =
                            resolve_device(device, dst, bytes, "copy_to_device destination")?;
                        if let Some(host_region) = device
                            .host_buffers()
                            .lookup(src.0.addr() as u64, bytes as u64)
                        {
                            let region = [vk::BufferCopy {
                                src_offset: host_region.offset,
                                dst_offset: dst_region.offset,
                                size: bytes as u64,
                            }];
                            // SAFETY: `cmd` is recording; both buffer regions were validated.
                            unsafe {
                                raw_dev.cmd_copy_buffer(
                                    cmd,
                                    host_region.buffer,
                                    dst_region.buffer,
                                    &region,
                                );
                            }
                        } else {
                            let backing = staging_ref
                                .expect("unpinned copy_to_device requires staging buffer");
                            staging_cursor = align_up_8(staging_cursor)?;
                            let offset = staging_cursor;
                            staging_cursor = offset + bytes;
                            let region = [vk::BufferCopy {
                                src_offset: offset as u64,
                                dst_offset: dst_region.offset,
                                size: bytes as u64,
                            }];
                            // SAFETY: `cmd` is recording; staging slice and `dst_region` are in bounds.
                            unsafe {
                                raw_dev.cmd_copy_buffer(
                                    cmd,
                                    backing.raw_buffer(),
                                    dst_region.buffer,
                                    &region,
                                );
                            }
                            self.htod_patches.push(HtodPatch {
                                src,
                                offset,
                                len: bytes,
                            });
                        }
                    }
                    GraphOp::CopyToHost { dst, src, bytes } => {
                        if bytes == 0 {
                            continue;
                        }
                        let src_region = resolve_device(device, src, bytes, "copy_to_host source")?;
                        if let Some(host_region) = device
                            .host_buffers()
                            .lookup(dst.0.addr() as u64, bytes as u64)
                        {
                            let region = [vk::BufferCopy {
                                src_offset: src_region.offset,
                                dst_offset: host_region.offset,
                                size: bytes as u64,
                            }];
                            // SAFETY: `cmd` is recording; both buffer regions were validated.
                            unsafe {
                                raw_dev.cmd_copy_buffer(
                                    cmd,
                                    src_region.buffer,
                                    host_region.buffer,
                                    &region,
                                );
                            }
                        } else {
                            let backing =
                                staging_ref.expect("unpinned copy_to_host requires staging buffer");
                            staging_cursor = align_up_8(staging_cursor)?;
                            let offset = staging_cursor;
                            staging_cursor = offset + bytes;
                            let region = [vk::BufferCopy {
                                src_offset: src_region.offset,
                                dst_offset: offset as u64,
                                size: bytes as u64,
                            }];
                            // SAFETY: `cmd` is recording; `src_region` and staging slice are in bounds.
                            unsafe {
                                raw_dev.cmd_copy_buffer(
                                    cmd,
                                    src_region.buffer,
                                    backing.raw_buffer(),
                                    &region,
                                );
                            }
                            self.dtoh_entries.push(DtohEntry {
                                dst,
                                offset,
                                len: bytes,
                            });
                        }
                    }
                    GraphOp::CopyOnDevice { dst, src, bytes } => {
                        // SAFETY: caller upholds `LaneEnqueue::copy_on_device`; `cmd` is recording.
                        unsafe { record_copy_on_device(device, cmd, dst, src, bytes)? };
                    }
                    GraphOp::CopyPitchedOnDevice {
                        dst,
                        dst_pitch,
                        src,
                        src_pitch,
                        row_bytes,
                        rows,
                    } => {
                        // SAFETY: caller upholds `LaneEnqueue::copy_pitched_on_device`; `cmd` is recording.
                        unsafe {
                            record_copy_pitched_on_device(
                                device, cmd, dst, dst_pitch, src, src_pitch, row_bytes, rows,
                            )?;
                        }
                    }
                    GraphOp::Memset { dst, value, bytes } => {
                        // SAFETY: caller upholds `LaneEnqueue::memset`; `cmd` is recording.
                        unsafe {
                            record_memset(device, gpu.fill_lut_buffer(), cmd, dst, value, bytes)?;
                        }
                    }
                    GraphOp::Barrier(barrier) => {
                        // SAFETY: `cmd` is recording on `gpu`.
                        unsafe { record_barrier(gpu, cmd, barrier) };
                    }
                }
            }

            // SAFETY: `cmd` is recording and all operations succeeded.
            unsafe { raw_dev.end_command_buffer(cmd) }
                .map_err(|code| gpu.check("vkEndCommandBuffer", code).unwrap_err())?;
        }

        self.plan_gen = plan_gen;
        Ok(())
    }

    /// Copies current host source bytes into this idle instance's unpinned `copy_to_device`
    /// staging slices right before submission.
    fn refresh_htod_staging(&self) {
        if self.htod_patches.is_empty() {
            return;
        }
        let backing = self
            .staging
            .as_ref()
            .expect("htod patches require staging buffer");
        for patch in &self.htod_patches {
            // SAFETY: `Gpu::record` requires host pointers to remain valid until the graph drops;
            // `self` is exclusively owned and not in flight; `[patch.offset, +patch.len)` lies in
            // `backing`.
            unsafe {
                ptr::copy_nonoverlapping(
                    patch.src.0,
                    backing.mapped_ptr().add(patch.offset),
                    patch.len,
                );
            }
        }
    }

    /// Builds retirement-coupled copy-back segments for this instance's unpinned `copy_to_host`
    /// operations.
    fn build_dtoh_chunks(&self) -> Result<Vec<CopyBackChunk<VulkanCopyBackSource>>, GpuError> {
        if self.dtoh_entries.is_empty() {
            return Ok(Vec::new());
        }
        let backing = self
            .staging
            .as_ref()
            .expect("dtoh entries require staging buffer");
        let mut chunks = Vec::with_capacity(self.dtoh_entries.len());
        for entry in &self.dtoh_entries {
            let slice = GraphStagingSlice::new(Arc::clone(backing), entry.offset, entry.len);
            // SAFETY: `Gpu::record` requires host destination pointers to remain valid, writable,
            // and unaliased until retirement completes.
            let chunk = unsafe {
                CopyBackChunk::new(VulkanCopyBackSource::Graph(slice), entry.dst.0, entry.len)
            }?;
            chunks.push(chunk);
        }
        Ok(chunks)
    }

    /// Destroys all Vulkan handles owned by this non-in-flight instance immediately.
    fn destroy_now(self, raw_dev: &ash::Device) {
        destroy_handles(raw_dev, &self.cmd_pools, self.fork_sem, &self.stream_sems);
        drop(self.staging);
        drop(self.pipelines);
    }

    /// Moves all Vulkan handles into a [`DeferredDestroy`] entry to be freed non-blockingly once
    /// `timeline` reaches `target_seq` (or on `VK_ERROR_DEVICE_LOST`).
    fn into_deferred(
        self,
        timeline: Arc<TimelineState>,
        target_seq: u64,
        copy_backs: Option<Arc<CopyBackQueue<VulkanCopyBackSource>>>,
        waits: Vec<Arc<TimelineState>>,
        kept: Frozen,
    ) -> DeferredDestroy {
        let mut pools_iter = self.cmd_pools.into_iter().map(|(_, pool)| pool);
        let cmd_pool = pools_iter.next();
        let extra_cmd_pools: Vec<vk::CommandPool> = pools_iter.collect();
        let mut semaphores =
            Vec::with_capacity(usize::from(self.fork_sem.is_some()) + self.stream_sems.len());
        if let Some(fork) = self.fork_sem {
            semaphores.push(fork);
        }
        semaphores.extend(self.stream_sems);
        DeferredDestroy {
            timeline,
            target_seq,
            cmd_pool,
            extra_cmd_pools,
            semaphores,
            query_pool: None,
            waits,
            pipelines: self.pipelines,
            staging: None,
            graph_staging: self.staging,
            kept,
            copy_backs,
            returned_rx: None,
            retires: None,
        }
    }
}

fn create_timeline_semaphore(gpu: &VulkanGpu) -> Result<vk::Semaphore, GpuError> {
    let mut type_info = vk::SemaphoreTypeCreateInfo::default()
        .semaphore_type(vk::SemaphoreType::TIMELINE)
        .initial_value(0);
    let create_info = vk::SemaphoreCreateInfo::default().push_next(&mut type_info);
    // SAFETY: `create_info` and `type_info` stay live across the call on this valid device.
    unsafe { gpu.raw_device().create_semaphore(&create_info, None) }
        .map_err(|code| gpu.check("vkCreateSemaphore", code).unwrap_err())
}

fn destroy_handles(
    raw_dev: &ash::Device,
    cmd_pools: &[(u32, vk::CommandPool)],
    fork_sem: Option<vk::Semaphore>,
    stream_sems: &[vk::Semaphore],
) {
    for &(_, pool) in cmd_pools {
        // SAFETY: caller guarantees no command buffer from `pool` is in flight (or device is lost).
        unsafe { raw_dev.destroy_command_pool(pool, None) };
    }
    if let Some(sem) = fork_sem {
        // SAFETY: caller guarantees `sem` is unused by any in-flight queue submission.
        unsafe { raw_dev.destroy_semaphore(sem, None) };
    }
    for &sem in stream_sems {
        // SAFETY: as above.
        unsafe { raw_dev.destroy_semaphore(sem, None) };
    }
}

fn align_up_8(value: usize) -> Result<usize, GpuError> {
    value
        .checked_add(7)
        .map(|v| v & !7)
        .ok_or_else(|| GpuError::Invalid("graph staging buffer layout overflow".into()))
}

fn compute_staging_layout(
    device: &VulkanDevice,
    plan: &GraphPlan,
) -> Result<(usize, bool), GpuError> {
    let mut cursor = 0usize;
    let mut need_device_addr = false;

    for seg in &plan.segments {
        for op in &seg.ops {
            match *op {
                GraphOp::Launch { launch_idx } => {
                    let rec = &plan.launches[launch_idx];
                    if rec.kernel.args_mode() == VulkanArgsMode::IndirectBuffer
                        && !rec.args.bytes().is_empty()
                    {
                        cursor = align_up_8(cursor)?;
                        cursor = cursor.checked_add(rec.args.bytes().len()).ok_or_else(|| {
                            GpuError::Invalid("graph staging buffer size overflow".into())
                        })?;
                        need_device_addr = true;
                    }
                }
                GraphOp::CopyToDevice { src, bytes, .. } if bytes > 0 => {
                    if device
                        .host_buffers()
                        .lookup(src.0.addr() as u64, bytes as u64)
                        .is_none()
                    {
                        cursor = align_up_8(cursor)?;
                        cursor = cursor.checked_add(bytes).ok_or_else(|| {
                            GpuError::Invalid("graph staging buffer size overflow".into())
                        })?;
                    }
                }
                GraphOp::CopyToHost { dst, bytes, .. } if bytes > 0 => {
                    if device
                        .host_buffers()
                        .lookup(dst.0.addr() as u64, bytes as u64)
                        .is_none()
                    {
                        cursor = align_up_8(cursor)?;
                        cursor = cursor.checked_add(bytes).ok_or_else(|| {
                            GpuError::Invalid("graph staging buffer size overflow".into())
                        })?;
                    }
                }
                _ => {}
            }
        }
    }
    Ok((cursor, need_device_addr))
}

#[derive(Debug)]
struct InFlightInstance {
    timeline: Arc<TimelineState>,
    copy_backs: Arc<CopyBackQueue<VulkanCopyBackSource>>,
    seq: u64,
    has_dtoh: bool,
    kept: Frozen,
    instance: RecordedInstance,
}

/// Recorded executable sequence of Vulkan operations backed by pooled reusable primary
/// `VkCommandBuffer`s.
///
/// Thread safety: `Send` and `!Sync` (all replaying, updating, and re-recording methods take
/// `&mut self`, with zero locks and zero atomics on the graph itself). Dropping a `VulkanGraph`
/// while replays are still in flight never blocks on the device; in-flight instances are reclaimed
/// non-blockingly by [`VulkanGpu::poll_retirements`].
pub struct VulkanGraph {
    gpu: Arc<VulkanGpu>,
    primary_queue_family: u32,
    aux_queues: Vec<AuxQueue>,
    plan: GraphPlan,
    plan_gen: u64,
    kept: Frozen,
    scratch: ScratchPass,
    free_instances: PlainQueue<RecordedInstance>,
    in_flight: PlainQueue<InFlightInstance>,
}

impl fmt::Debug for VulkanGraph {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VulkanGraph")
            .field("primary_queue_family", &self.primary_queue_family)
            .field("streams", &self.plan.streams)
            .field("launches", &self.plan.launches.len())
            .field("fingerprint", &self.plan.fingerprint)
            .field("plan_gen", &self.plan_gen)
            .field("free_instances", &self.free_instances.size_long())
            .field("in_flight_instances", &self.in_flight.size_long())
            .finish()
    }
}

impl Drop for VulkanGraph {
    fn drop(&mut self) {
        self.retire_all_instances_nonblocking();
    }
}

impl VulkanGraph {
    /// Returns the [`VulkanGpu`] this graph belongs to.
    pub fn gpu(&self) -> &Arc<VulkanGpu> {
        &self.gpu
    }

    /// Returns the number of streams this graph was recorded over.
    pub fn stream_count(&self) -> usize {
        self.plan.streams
    }

    /// Returns the total number of recorded command-buffer instances currently held in this
    /// graph's pool (both idle and in flight).
    pub fn pooled_instances(&self) -> usize {
        (self.free_instances.size_long() + self.in_flight.size_long()) as usize
    }

    /// Returns the number of currently in-flight replay instances tracked by this graph.
    pub fn in_flight_instances(&self) -> usize {
        self.in_flight.size_long() as usize
    }

    /// Polls in-flight instances non-blockingly and moves retired ones back to `free_instances`.
    fn poll_in_flight(&mut self) -> Result<(), GpuError> {
        let raw_dev = self.gpu.raw_device();
        let count = self.in_flight.size_long() as usize;
        for _ in 0..count {
            let Some(entry) = self.in_flight.poll() else {
                break;
            };
            let hw_raw = match entry.timeline.poll_nonblocking_raw(raw_dev) {
                Ok(hw_raw) => hw_raw,
                Err(code) => {
                    let err = self.gpu.fail("vkGetSemaphoreCounterValue", code);
                    if self.gpu.is_device_lost() {
                        entry.instance.destroy_now(raw_dev);
                    } else {
                        let _ = self.in_flight.offer(entry);
                    }
                    return Err(err);
                }
            };
            let completed = hw_raw.min(entry.timeline.issued());
            let ready = if entry.has_dtoh {
                let visible = entry.copy_backs.drain_through(completed);
                completed >= entry.seq && (visible >= entry.seq || entry.copy_backs.is_failed())
            } else {
                completed >= entry.seq
            };
            if ready {
                drop(entry.kept);
                let _ = self.free_instances.offer(entry.instance);
            } else {
                let _ = self.in_flight.offer(entry);
            }
        }
        Ok(())
    }

    /// Takes a free instance matching `self.plan_gen` if available, else resets and re-records an
    /// older free instance, else allocates and records a fresh instance.
    fn acquire_recorded_instance(&mut self) -> Result<RecordedInstance, GpuError> {
        let free_count = self.free_instances.size_long() as usize;
        let mut stale: Option<RecordedInstance> = None;
        for _ in 0..free_count {
            let Some(inst) = self.free_instances.poll() else {
                break;
            };
            if inst.plan_gen == self.plan_gen {
                if let Some(old) = stale {
                    let _ = self.free_instances.offer(old);
                }
                return Ok(inst);
            }
            if let Some(prev) = stale.replace(inst) {
                let _ = self.free_instances.offer(prev);
            }
        }

        if let Some(mut inst) = stale {
            match inst.record_from_plan(&self.gpu, &self.plan, self.plan_gen, true) {
                Ok(()) => return Ok(inst),
                Err(err) => {
                    inst.plan_gen = 0;
                    let _ = self.free_instances.offer(inst);
                    return Err(err);
                }
            }
        }

        let mut fresh = RecordedInstance::allocate(
            &self.gpu,
            self.primary_queue_family,
            &self.aux_queues,
            &self.plan,
        )?;
        if let Err(err) = fresh.record_from_plan(&self.gpu, &self.plan, self.plan_gen, false) {
            fresh.destroy_now(self.gpu.raw_device());
            return Err(err);
        }
        Ok(fresh)
    }

    /// Submits `inst` on `lane` after `explicit_waits` and `extra_waits`, returning the issued
    /// timeline sequence on `lane`. On error, returns `(err, failure)` classifying whether any
    /// queue submission reached the device and whether the lane's timeline was signaled.
    fn submit_instance(
        gpu: &VulkanGpu,
        aux_queues: &[AuxQueue],
        plan: &GraphPlan,
        lane: &VulkanQueue,
        explicit_waits: Vec<ResolvedWait>,
        extra_waits: Vec<ResolvedWait>,
        inst: &mut RecordedInstance,
    ) -> Result<u64, (GpuError, GraphSubmitFailure)> {
        inst.refresh_htod_staging();
        let dtoh_chunks = inst
            .build_dtoh_chunks()
            .map_err(|e| (e, GraphSubmitFailure::BeforeSubmit))?;
        let has_aux = plan.has_aux_segments();

        lane.submit_graph_replay(
            explicit_waits,
            extra_waits,
            dtoh_chunks,
            |primary_queue, primary_gate, initial_waits, primary_sem, seq| {
                if !has_aux {
                    submit_single_stream(
                        gpu,
                        inst,
                        primary_queue,
                        primary_gate,
                        initial_waits,
                        primary_sem,
                        seq,
                    )
                } else {
                    submit_multi_stream(
                        gpu,
                        aux_queues,
                        plan,
                        inst,
                        primary_queue,
                        primary_gate,
                        initial_waits,
                        primary_sem,
                        seq,
                    )
                }
            },
        )
    }

    fn replay_on_lane_inner(
        &mut self,
        lane: &VulkanQueue,
        waits: &[Marker],
        extra_waits: Vec<ResolvedWait>,
    ) -> Result<u64, GpuError> {
        self.gpu.poison.check()?;
        if !std::ptr::eq(Arc::as_ptr(lane.gpu()), Arc::as_ptr(&self.gpu)) {
            return Err(GpuError::Invalid(
                "target lane belongs to a different VulkanGpu device".into(),
            ));
        }
        if lane.queue_family_index() != self.primary_queue_family {
            return Err(GpuError::Invalid(format!(
                "target lane queue family {} does not match graph primary queue family {}",
                lane.queue_family_index(),
                self.primary_queue_family
            )));
        }
        let mut explicit_waits: Vec<ResolvedWait> = Vec::with_capacity(waits.len());
        for &marker in waits {
            if let Some(resolved) = lane.validate_wait(marker)? {
                explicit_waits.push(resolved);
            }
        }

        self.poll_in_flight()?;
        let mut inst = self.acquire_recorded_instance()?;
        let has_dtoh = !inst.dtoh_entries.is_empty();

        match Self::submit_instance(
            &self.gpu,
            &self.aux_queues,
            &self.plan,
            lane,
            explicit_waits,
            extra_waits,
            &mut inst,
        ) {
            Ok(seq) => {
                let _ = self.in_flight.offer(InFlightInstance {
                    timeline: lane.timeline().clone(),
                    copy_backs: lane.copy_backs().clone(),
                    seq,
                    has_dtoh,
                    kept: self.kept.clone(),
                    instance: inst,
                });
                Ok(seq)
            }
            Err((err, GraphSubmitFailure::PartialSignaled(partial_seq))) => {
                // Partial submit already signaled `partial_seq`; keep instance and recorded
                // buffers alive until retired.
                let _ = self.in_flight.offer(InFlightInstance {
                    timeline: lane.timeline().clone(),
                    copy_backs: lane.copy_backs().clone(),
                    seq: partial_seq,
                    has_dtoh: false,
                    kept: self.kept.clone(),
                    instance: inst,
                });
                Err(err)
            }
            Err((err, GraphSubmitFailure::PartialUnsignaled { kept_waits })) => {
                defer_partial_unsignaled(
                    &self.gpu,
                    lane.timeline().clone(),
                    inst,
                    kept_waits,
                    self.kept.clone(),
                );
                Err(err)
            }
            Err((err, GraphSubmitFailure::BeforeSubmit)) => {
                if self.gpu.is_device_lost() {
                    inst.destroy_now(self.gpu.raw_device());
                } else {
                    let _ = self.free_instances.offer(inst);
                }
                Err(err)
            }
        }
    }

    pub(crate) fn fingerprint_pass<F>(
        gpu: &VulkanGpu,
        streams: usize,
        f: F,
    ) -> Result<Fingerprint, GpuError>
    where
        F: FnOnce(&mut VulkanSequence<'_>) -> Result<(), GpuError>,
    {
        let mut seq = VulkanSequence::new_probe(gpu, streams)?;
        f(&mut seq)?;
        Ok(seq.hasher.finish())
    }

    pub(crate) fn record_streams<F>(
        gpu: &Arc<VulkanGpu>,
        streams: &mut [&mut VulkanStream],
        f: F,
    ) -> Result<Self, GpuError>
    where
        F: FnOnce(&mut VulkanSequence<'_>) -> Result<(), GpuError>,
    {
        let mut seq = VulkanSequence::new_record(gpu, streams.len())?;
        f(&mut seq)?;
        let (plan, frozen) = seq.finish_record()?;

        let lanes: Vec<&VulkanQueue> = streams.iter().map(|s| s.queue_ref().as_ref()).collect();
        let graph = Self::build_and_run_initial(gpu, &lanes, plan, frozen)?;

        for stream in streams.iter_mut() {
            stream.push_kept_frozen(&graph.kept);
        }
        Ok(graph)
    }

    pub(crate) fn record_lanes<F>(
        gpu: &Arc<VulkanGpu>,
        lanes: &[&VulkanQueue],
        hold: &mut GraphHold,
        f: F,
    ) -> Result<Self, GpuError>
    where
        F: FnOnce(&mut VulkanSequence<'_>) -> Result<(), GpuError>,
    {
        let mut seq = VulkanSequence::new_record(gpu, lanes.len())?;
        f(&mut seq)?;
        let (plan, frozen) = seq.finish_record()?;

        let graph = Self::build_and_run_initial(gpu, lanes, plan, frozen)?;
        hold.add_frozen(&graph.kept);
        Ok(graph)
    }

    fn build_and_run_initial(
        gpu: &Arc<VulkanGpu>,
        lanes: &[&VulkanQueue],
        plan: GraphPlan,
        kept: Frozen,
    ) -> Result<Self, GpuError> {
        let primary = lanes[0];
        let primary_queue_family = primary.queue_family_index();
        let aux_queues = collect_aux_queues(lanes);

        let extra_waits = collect_initial_aux_waits(lanes)?;
        let mut inst = RecordedInstance::allocate(gpu, primary_queue_family, &aux_queues, &plan)?;
        if let Err(err) = inst.record_from_plan(gpu, &plan, 1, false) {
            inst.destroy_now(gpu.raw_device());
            return Err(err);
        }

        let has_dtoh = !inst.dtoh_entries.is_empty();
        let seq = match Self::submit_instance(
            gpu,
            &aux_queues,
            &plan,
            primary,
            Vec::new(),
            extra_waits,
            &mut inst,
        ) {
            Ok(seq) => seq,
            Err((err, GraphSubmitFailure::PartialSignaled(partial_seq))) => {
                gpu.defer_destroy(inst.into_deferred(
                    primary.timeline().clone(),
                    partial_seq,
                    None,
                    Vec::new(),
                    kept,
                ));
                return Err(err);
            }
            Err((err, GraphSubmitFailure::PartialUnsignaled { kept_waits })) => {
                defer_partial_unsignaled(gpu, primary.timeline().clone(), inst, kept_waits, kept);
                return Err(err);
            }
            Err((err, GraphSubmitFailure::BeforeSubmit)) => {
                inst.destroy_now(gpu.raw_device());
                return Err(err);
            }
        };

        let mut in_flight = PlainQueue::new(4);
        let _ = in_flight.offer(InFlightInstance {
            timeline: primary.timeline().clone(),
            copy_backs: primary.copy_backs().clone(),
            seq,
            has_dtoh,
            kept: kept.clone(),
            instance: inst,
        });

        let graph = Self {
            gpu: gpu.clone(),
            primary_queue_family,
            aux_queues,
            plan,
            plan_gen: 1,
            kept,
            scratch: ScratchPass::default(),
            free_instances: PlainQueue::new(4),
            in_flight,
        };

        sync_aux_lanes_after_record(lanes, &graph.plan, seq)?;
        Ok(graph)
    }

    pub(crate) fn rerecord_streams<F>(
        &mut self,
        streams: &mut [&mut VulkanStream],
        f: F,
    ) -> Result<Rerecorded, GpuError>
    where
        F: FnOnce(&mut VulkanSequence<'_>) -> Result<(), GpuError>,
    {
        let mut seq = VulkanSequence::new_record(&self.gpu, streams.len())?;
        f(&mut seq)?;
        let (new_plan, new_frozen) = seq.finish_record()?;

        let lanes: Vec<&VulkanQueue> = streams.iter().map(|s| s.queue_ref().as_ref()).collect();
        let outcome = self.apply_rerecord(&lanes, new_plan, new_frozen)?;

        for stream in streams.iter_mut() {
            stream.push_kept_frozen(&self.kept);
        }
        Ok(outcome)
    }

    pub(crate) fn rerecord_lanes<F>(
        &mut self,
        lanes: &[&VulkanQueue],
        hold: &mut GraphHold,
        f: F,
    ) -> Result<Rerecorded, GpuError>
    where
        F: FnOnce(&mut VulkanSequence<'_>) -> Result<(), GpuError>,
    {
        let mut seq = VulkanSequence::new_record(&self.gpu, lanes.len())?;
        f(&mut seq)?;
        let (new_plan, new_frozen) = seq.finish_record()?;

        let outcome = self.apply_rerecord(lanes, new_plan, new_frozen)?;
        hold.add_frozen(&self.kept);
        Ok(outcome)
    }

    fn apply_rerecord(
        &mut self,
        lanes: &[&VulkanQueue],
        new_plan: GraphPlan,
        new_frozen: Frozen,
    ) -> Result<Rerecorded, GpuError> {
        let primary = lanes[0];
        let new_primary_family = primary.queue_family_index();
        let new_aux = collect_aux_queues(lanes);
        let extra_waits = collect_initial_aux_waits(lanes)?;
        let next_gen = next_plan_gen(self.plan_gen);

        let same_shape = new_plan.fingerprint == self.plan.fingerprint
            && new_primary_family == self.primary_queue_family
            && new_aux == self.aux_queues;

        if same_shape {
            self.poll_in_flight()?;
            let mut inst = if let Some(mut reused) = self.free_instances.poll() {
                match reused.record_from_plan(&self.gpu, &new_plan, next_gen, true) {
                    Ok(()) => reused,
                    Err(err) => {
                        reused.plan_gen = 0;
                        let _ = self.free_instances.offer(reused);
                        return Err(err);
                    }
                }
            } else {
                let mut fresh =
                    RecordedInstance::allocate(&self.gpu, new_primary_family, &new_aux, &new_plan)?;
                if let Err(err) = fresh.record_from_plan(&self.gpu, &new_plan, next_gen, false) {
                    fresh.destroy_now(self.gpu.raw_device());
                    return Err(err);
                }
                fresh
            };

            let has_dtoh = !inst.dtoh_entries.is_empty();
            let seq = match Self::submit_instance(
                &self.gpu,
                &new_aux,
                &new_plan,
                primary,
                Vec::new(),
                extra_waits,
                &mut inst,
            ) {
                Ok(seq) => seq,
                Err((err, GraphSubmitFailure::PartialSignaled(partial_seq))) => {
                    let _ = self.in_flight.offer(InFlightInstance {
                        timeline: primary.timeline().clone(),
                        copy_backs: primary.copy_backs().clone(),
                        seq: partial_seq,
                        has_dtoh: false,
                        kept: new_frozen,
                        instance: inst,
                    });
                    return Err(err);
                }
                Err((err, GraphSubmitFailure::PartialUnsignaled { kept_waits })) => {
                    defer_partial_unsignaled(
                        &self.gpu,
                        primary.timeline().clone(),
                        inst,
                        kept_waits,
                        new_frozen,
                    );
                    return Err(err);
                }
                Err((err, GraphSubmitFailure::BeforeSubmit)) => {
                    if self.gpu.is_device_lost() {
                        inst.destroy_now(self.gpu.raw_device());
                    } else {
                        inst.plan_gen = 0;
                        let _ = self.free_instances.offer(inst);
                    }
                    return Err(err);
                }
            };

            self.plan = new_plan;
            self.plan_gen = next_gen;
            self.kept = new_frozen;
            let _ = self.in_flight.offer(InFlightInstance {
                timeline: primary.timeline().clone(),
                copy_backs: primary.copy_backs().clone(),
                seq,
                has_dtoh,
                kept: self.kept.clone(),
                instance: inst,
            });
            sync_aux_lanes_after_record(lanes, &self.plan, seq)?;
            return Ok(Rerecorded::Updated);
        }

        // Shape or queue topology changed: build and execute a fresh instance before swapping out
        // and retiring old instances cleanly via non-blocking deferred teardown.
        let mut fresh =
            RecordedInstance::allocate(&self.gpu, new_primary_family, &new_aux, &new_plan)?;
        if let Err(err) = fresh.record_from_plan(&self.gpu, &new_plan, next_gen, false) {
            fresh.destroy_now(self.gpu.raw_device());
            return Err(err);
        }

        let has_dtoh = !fresh.dtoh_entries.is_empty();
        let seq = match Self::submit_instance(
            &self.gpu,
            &new_aux,
            &new_plan,
            primary,
            Vec::new(),
            extra_waits,
            &mut fresh,
        ) {
            Ok(seq) => seq,
            Err((err, GraphSubmitFailure::PartialSignaled(partial_seq))) => {
                self.gpu.defer_destroy(fresh.into_deferred(
                    primary.timeline().clone(),
                    partial_seq,
                    None,
                    Vec::new(),
                    new_frozen,
                ));
                return Err(err);
            }
            Err((err, GraphSubmitFailure::PartialUnsignaled { kept_waits })) => {
                defer_partial_unsignaled(
                    &self.gpu,
                    primary.timeline().clone(),
                    fresh,
                    kept_waits,
                    new_frozen,
                );
                return Err(err);
            }
            Err((err, GraphSubmitFailure::BeforeSubmit)) => {
                fresh.destroy_now(self.gpu.raw_device());
                return Err(err);
            }
        };

        self.retire_all_instances_nonblocking();
        self.primary_queue_family = new_primary_family;
        self.aux_queues = new_aux;
        self.plan = new_plan;
        self.plan_gen = next_gen;
        self.kept = new_frozen;
        let _ = self.in_flight.offer(InFlightInstance {
            timeline: primary.timeline().clone(),
            copy_backs: primary.copy_backs().clone(),
            seq,
            has_dtoh,
            kept: self.kept.clone(),
            instance: fresh,
        });
        sync_aux_lanes_after_record(lanes, &self.plan, seq)?;
        Ok(Rerecorded::Instantiated)
    }

    fn retire_all_instances_nonblocking(&mut self) {
        let raw_dev = self.gpu.raw_device();
        let mut device_lost = self.gpu.is_device_lost();
        while let Some(inst) = self.free_instances.poll() {
            inst.destroy_now(raw_dev);
        }
        while let Some(entry) = self.in_flight.poll() {
            let ready = if device_lost {
                true
            } else {
                match entry.timeline.poll_nonblocking_raw(raw_dev) {
                    Ok(hw_raw) => {
                        let completed = hw_raw.min(entry.timeline.issued());
                        if entry.has_dtoh {
                            let visible = entry.copy_backs.drain_through(completed);
                            completed >= entry.seq
                                && (visible >= entry.seq || entry.copy_backs.is_failed())
                        } else {
                            completed >= entry.seq
                        }
                    }
                    Err(code) => {
                        let _ = self.gpu.fail("vkGetSemaphoreCounterValue", code);
                        device_lost = self.gpu.is_device_lost();
                        device_lost
                    }
                }
            };
            if ready {
                entry.instance.destroy_now(raw_dev);
                drop(entry.kept);
            } else {
                let copy_backs = entry.has_dtoh.then_some(entry.copy_backs);
                self.gpu.defer_destroy(entry.instance.into_deferred(
                    entry.timeline,
                    entry.seq,
                    copy_backs,
                    Vec::new(),
                    entry.kept,
                ));
            }
        }
    }

    pub(crate) fn update_pass<F>(&mut self, f: F) -> Result<(), GpuError>
    where
        F: FnOnce(&mut VulkanSequence<'_>) -> Result<(), GpuError>,
    {
        let streams = self.plan.streams;
        let mut scratch = std::mem::take(&mut self.scratch);
        let run = {
            let mut seq = VulkanSequence::new_update(&self.gpu, streams, &mut scratch)?;
            f(&mut seq)
        };
        let now = scratch.hasher.finish();
        let staged_len = scratch.staged_len;
        if let Err(err) = run {
            self.scratch = scratch;
            return Err(err);
        }
        if now != self.plan.fingerprint || staged_len != self.plan.launches.len() {
            self.scratch = scratch;
            return Err(GpuError::ShapeChanged {
                recorded: self.plan.fingerprint,
                now,
            });
        }
        let mut changed = false;
        for (staged, launch) in scratch.staged[..staged_len]
            .iter()
            .zip(&mut self.plan.launches)
        {
            if launch.args != *staged {
                launch.args.assign(staged);
                changed = true;
            }
        }
        if changed {
            self.plan_gen = next_plan_gen(self.plan_gen);
        }
        self.scratch = scratch;
        Ok(())
    }

    pub(crate) fn unchanged_pass<F>(&mut self, f: F) -> Result<Option<bool>, GpuError>
    where
        F: FnOnce(&mut VulkanSequence<'_>) -> Result<(), GpuError>,
    {
        let streams = self.plan.streams;
        let mut scratch = std::mem::take(&mut self.scratch);
        let run = {
            let mut seq = VulkanSequence::new_update(&self.gpu, streams, &mut scratch)?;
            f(&mut seq)
        };
        let now = scratch.hasher.finish();
        let staged_len = scratch.staged_len;
        if let Err(err) = run {
            self.scratch = scratch;
            return Err(err);
        }
        let shape_ok = now == self.plan.fingerprint && staged_len == self.plan.launches.len();
        let same = shape_ok
            && scratch.staged[..staged_len]
                .iter()
                .zip(&self.plan.launches)
                .all(|(staged, launch)| launch.args == *staged);
        self.scratch = scratch;
        if shape_ok {
            Ok(Some(same))
        } else {
            Err(GpuError::ShapeChanged {
                recorded: self.plan.fingerprint,
                now,
            })
        }
    }
}

impl Graph for VulkanGraph {
    type Gpu = VulkanGpu;

    fn fingerprint(&self) -> Fingerprint {
        self.plan.fingerprint
    }

    fn launches(&self) -> usize {
        self.plan.launches.len()
    }

    fn replay(&mut self, stream: &mut VulkanStream) -> Result<(), GpuError> {
        let queue = stream.queue_ref().clone();
        let _seq = self.replay_on_lane_inner(&queue, &[], Vec::new())?;
        stream.push_kept_frozen(&self.kept);
        Ok(())
    }

    fn replay_on(
        &mut self,
        lane: &VulkanQueue,
        waits: &[Marker],
        hold: &mut GraphHold,
    ) -> Result<(), GpuError> {
        let _seq = self.replay_on_lane_inner(lane, waits, Vec::new())?;
        hold.add_frozen(&self.kept);
        Ok(())
    }
}

fn next_plan_gen(current: u64) -> u64 {
    let next = current.wrapping_add(1);
    if next == 0 { 1 } else { next }
}

/// Retains an instance whose partial submission reached a device queue without signaling the
/// primary timeline: destroys handles immediately only when `VK_ERROR_DEVICE_LOST` was observed,
/// otherwise defers with `target_seq = u64::MAX` so in-flight handles, waited peer timelines, and
/// kept host buffers are never freed prematurely.
fn defer_partial_unsignaled(
    gpu: &VulkanGpu,
    timeline: Arc<TimelineState>,
    inst: RecordedInstance,
    kept_waits: Vec<Arc<TimelineState>>,
    kept: Frozen,
) {
    if gpu.is_device_lost() {
        inst.destroy_now(gpu.raw_device());
        drop(kept_waits);
        drop(kept);
    } else {
        gpu.defer_destroy(inst.into_deferred(timeline, u64::MAX, None, kept_waits, kept));
    }
}

fn collect_aux_queues(lanes: &[&VulkanQueue]) -> Vec<AuxQueue> {
    lanes
        .iter()
        .skip(1)
        .map(|lane| AuxQueue {
            raw_queue: lane.raw_queue(),
            queue_family: lane.queue_family_index(),
            vk_queue_gate: lane.vk_queue_gate().clone(),
        })
        .collect()
}

fn collect_initial_aux_waits(lanes: &[&VulkanQueue]) -> Result<Vec<ResolvedWait>, GpuError> {
    let mut waits = Vec::with_capacity(lanes.len().saturating_sub(1));
    for aux in lanes.iter().skip(1) {
        let seq = aux.flush_pending_waits_and_seq()?;
        if seq > 0 {
            waits.push(ResolvedWait {
                timeline: aux.timeline().clone(),
                value: seq,
            });
        }
    }
    Ok(waits)
}

fn sync_aux_lanes_after_record(
    lanes: &[&VulkanQueue],
    plan: &GraphPlan,
    primary_seq: u64,
) -> Result<(), GpuError> {
    let primary_timeline = lanes[0].timeline();
    for (idx, aux) in lanes.iter().enumerate().skip(1) {
        if plan.stream_segment_counts.get(idx).copied().unwrap_or(0) > 0 {
            let _ = aux.await_timeline_and_advance(primary_timeline.clone(), primary_seq)?;
        }
    }
    Ok(())
}

fn submit_single_stream(
    gpu: &VulkanGpu,
    inst: &RecordedInstance,
    primary_queue: vk::Queue,
    primary_gate: &SubmitGate,
    initial_waits: &[vk::SemaphoreSubmitInfo<'_>],
    primary_sem: vk::Semaphore,
    seq: u64,
) -> GraphSubmitOutcome {
    let signal_infos = [vk::SemaphoreSubmitInfo::default()
        .semaphore(primary_sem)
        .value(seq)
        .stage_mask(vk::PipelineStageFlags2::ALL_COMMANDS)];
    let cmd_infos: Vec<vk::CommandBufferSubmitInfo<'static>> = inst
        .segment_cmds
        .iter()
        .map(|&cmd| vk::CommandBufferSubmitInfo::default().command_buffer(cmd))
        .collect();
    let submit_info = vk::SubmitInfo2::default()
        .wait_semaphore_infos(initial_waits)
        .command_buffer_infos(&cmd_infos)
        .signal_semaphore_infos(&signal_infos);

    let submit_res = {
        let _qguard = primary_gate.enter_exclusive();
        // SAFETY: `primary_gate` provides external synchronization on `primary_queue`; all
        // command buffers are executable, wait semaphores are retained, and `primary_sem` is live.
        unsafe { gpu.queue_submit2_raw(primary_queue, &[submit_info], vk::Fence::null()) }
    };
    match submit_res {
        Ok(()) => GraphSubmitOutcome::Submitted,
        Err(code) => GraphSubmitOutcome::FailedBeforeSubmit("vkQueueSubmit2", code),
    }
}

#[allow(
    clippy::too_many_arguments,
    reason = "multi-stream fork-segment-join submission shares lane-locked parameters"
)]
fn submit_multi_stream(
    gpu: &VulkanGpu,
    aux_queues: &[AuxQueue],
    plan: &GraphPlan,
    inst: &mut RecordedInstance,
    primary_queue: vk::Queue,
    primary_gate: &SubmitGate,
    initial_waits: &[vk::SemaphoreSubmitInfo<'_>],
    primary_sem: vk::Semaphore,
    seq: u64,
) -> GraphSubmitOutcome {
    let fork_sem = inst.fork_sem.expect("multi-stream instance has fork_sem");
    let fork_val = inst.fork_counter + 1;
    let bases = inst.sem_counters.clone();

    // Step 1: Fork submit on primary queue waiting on `initial_waits` and signaling `fork_sem`.
    let fork_signal = [vk::SemaphoreSubmitInfo::default()
        .semaphore(fork_sem)
        .value(fork_val)
        .stage_mask(vk::PipelineStageFlags2::ALL_COMMANDS)];
    let fork_submit = vk::SubmitInfo2::default()
        .wait_semaphore_infos(initial_waits)
        .signal_semaphore_infos(&fork_signal);
    let fork_res = {
        let _qguard = primary_gate.enter_exclusive();
        // SAFETY: `primary_gate` serializes `primary_queue`; semaphores are live.
        unsafe { gpu.queue_submit2_raw(primary_queue, &[fork_submit], vk::Fence::null()) }
    };
    if let Err(code) = fork_res {
        return GraphSubmitOutcome::FailedBeforeSubmit("vkQueueSubmit2", code);
    }
    inst.fork_counter = fork_val;

    // Step 2: Submit all segments in topological order across primary and auxiliary queues.
    let mut submitted_per_stream = vec![0u64; plan.streams];
    for (seg_idx, seg) in plan.segments.iter().enumerate() {
        let s = seg.stream;
        let (target_queue, target_gate): (vk::Queue, &SubmitGate) = if s == 0 {
            (primary_queue, primary_gate)
        } else {
            let aux = &aux_queues[s - 1];
            (aux.raw_queue, aux.vk_queue_gate.as_ref())
        };

        let mut seg_waits: Vec<vk::SemaphoreSubmitInfo<'static>> =
            Vec::with_capacity(1 + seg.wait_edges.len());
        if seg.stream_seg_idx == 0 {
            seg_waits.push(
                vk::SemaphoreSubmitInfo::default()
                    .semaphore(fork_sem)
                    .value(fork_val)
                    .stage_mask(vk::PipelineStageFlags2::ALL_COMMANDS),
            );
        } else {
            seg_waits.push(
                vk::SemaphoreSubmitInfo::default()
                    .semaphore(inst.stream_sems[s])
                    .value(bases[s] + seg.stream_seg_idx as u64)
                    .stage_mask(vk::PipelineStageFlags2::ALL_COMMANDS),
            );
        }
        for edge in &seg.wait_edges {
            seg_waits.push(
                vk::SemaphoreSubmitInfo::default()
                    .semaphore(inst.stream_sems[edge.src_stream])
                    .value(bases[edge.src_stream] + edge.src_signal_ordinal)
                    .stage_mask(vk::PipelineStageFlags2::ALL_COMMANDS),
            );
        }

        let next_val = bases[s] + (seg.stream_seg_idx as u64) + 1;
        let seg_signal = [vk::SemaphoreSubmitInfo::default()
            .semaphore(inst.stream_sems[s])
            .value(next_val)
            .stage_mask(vk::PipelineStageFlags2::ALL_COMMANDS)];
        let cmd_info =
            [vk::CommandBufferSubmitInfo::default().command_buffer(inst.segment_cmds[seg_idx])];
        let seg_submit = vk::SubmitInfo2::default()
            .wait_semaphore_infos(&seg_waits)
            .command_buffer_infos(&cmd_info)
            .signal_semaphore_infos(&seg_signal);

        let seg_res = {
            let _qguard = target_gate.enter_exclusive();
            // SAFETY: `target_gate` serializes `target_queue`; command buffer is executable and all
            // waited/signaled semaphores belong to `inst` and were signaled earlier in topo order.
            unsafe { gpu.queue_submit2_raw(target_queue, &[seg_submit], vk::Fence::null()) }
        };
        if let Err(code) = seg_res {
            for stream in 0..plan.streams {
                inst.sem_counters[stream] = bases[stream] + submitted_per_stream[stream];
            }
            let signaled = best_effort_join(
                gpu,
                inst,
                fork_sem,
                fork_val,
                &bases,
                &submitted_per_stream,
                primary_queue,
                primary_gate,
                primary_sem,
                seq,
            );
            return GraphSubmitOutcome::FailedPartial {
                call: "vkQueueSubmit2",
                code,
                signaled_seq: signaled,
            };
        }
        submitted_per_stream[s] = (seg.stream_seg_idx as u64) + 1;
    }

    for stream in 0..plan.streams {
        inst.sem_counters[stream] = bases[stream] + submitted_per_stream[stream];
    }

    // Step 3: Join submit on primary queue waiting on every active stream's final semaphore and
    // signaling `primary_sem` to `seq`.
    let mut join_waits: Vec<vk::SemaphoreSubmitInfo<'static>> =
        Vec::with_capacity(plan.streams + 1);
    for (s, &count) in submitted_per_stream.iter().enumerate() {
        if count > 0 {
            join_waits.push(
                vk::SemaphoreSubmitInfo::default()
                    .semaphore(inst.stream_sems[s])
                    .value(bases[s] + count)
                    .stage_mask(vk::PipelineStageFlags2::ALL_COMMANDS),
            );
        }
    }
    if join_waits.is_empty() {
        join_waits.push(
            vk::SemaphoreSubmitInfo::default()
                .semaphore(fork_sem)
                .value(fork_val)
                .stage_mask(vk::PipelineStageFlags2::ALL_COMMANDS),
        );
    }
    let join_signal = [vk::SemaphoreSubmitInfo::default()
        .semaphore(primary_sem)
        .value(seq)
        .stage_mask(vk::PipelineStageFlags2::ALL_COMMANDS)];
    let join_submit = vk::SubmitInfo2::default()
        .wait_semaphore_infos(&join_waits)
        .signal_semaphore_infos(&join_signal);

    let join_res = {
        let _qguard = primary_gate.enter_exclusive();
        // SAFETY: `primary_gate` serializes `primary_queue`; all waited semaphores were submitted
        // above and `primary_sem` is live.
        unsafe { gpu.queue_submit2_raw(primary_queue, &[join_submit], vk::Fence::null()) }
    };
    match join_res {
        Ok(()) => GraphSubmitOutcome::Submitted,
        Err(code) => GraphSubmitOutcome::FailedPartial {
            call: "vkQueueSubmit2",
            code,
            signaled_seq: false,
        },
    }
}

#[allow(
    clippy::too_many_arguments,
    reason = "error-recovery join helper matching submit_multi_stream state"
)]
fn best_effort_join(
    gpu: &VulkanGpu,
    inst: &RecordedInstance,
    fork_sem: vk::Semaphore,
    fork_val: u64,
    bases: &[u64],
    submitted_per_stream: &[u64],
    primary_queue: vk::Queue,
    primary_gate: &SubmitGate,
    primary_sem: vk::Semaphore,
    seq: u64,
) -> bool {
    let mut waits: Vec<vk::SemaphoreSubmitInfo<'static>> =
        Vec::with_capacity(1 + submitted_per_stream.len());
    waits.push(
        vk::SemaphoreSubmitInfo::default()
            .semaphore(fork_sem)
            .value(fork_val)
            .stage_mask(vk::PipelineStageFlags2::ALL_COMMANDS),
    );
    for (s, &count) in submitted_per_stream.iter().enumerate() {
        if count > 0 {
            waits.push(
                vk::SemaphoreSubmitInfo::default()
                    .semaphore(inst.stream_sems[s])
                    .value(bases[s] + count)
                    .stage_mask(vk::PipelineStageFlags2::ALL_COMMANDS),
            );
        }
    }
    let signal = [vk::SemaphoreSubmitInfo::default()
        .semaphore(primary_sem)
        .value(seq)
        .stage_mask(vk::PipelineStageFlags2::ALL_COMMANDS)];
    let info = vk::SubmitInfo2::default()
        .wait_semaphore_infos(&waits)
        .signal_semaphore_infos(&signal);
    let _qguard = primary_gate.enter_exclusive();
    // SAFETY: `primary_gate` serializes `primary_queue`; all waited semaphores were already
    // submitted before the failure.
    unsafe { gpu.queue_submit2_raw(primary_queue, &[info], vk::Fence::null()) }.is_ok()
}
