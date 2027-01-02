use std::collections::VecDeque;
use std::error::Error;
use std::io;
use std::net::{Ipv4Addr, SocketAddr, SocketAddrV4};
use std::panic::{AssertUnwindSafe, catch_unwind, panic_any};
use std::path::Path;
#[cfg(windows)]
use std::ptr::null_mut;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use euhedral_core::frames::{Failure, Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use euhedral_core::generics::{
    AbstractExecutor, KeyPacing, LatticeReceiver, LatticeSource, LatticeTerminal,
};
use euhedral_core::impls::DefaultExecutor;
use euhedral_core::ingest::{DeadLetterHandle, DeadLetterReason, IngestSink, QueueIngestSink};
use euhedral_graph::Timeline;

#[cfg(any(target_os = "linux", target_os = "android"))]
use super::AsyncIoInner;
#[cfg(any(target_os = "linux", target_os = "android"))]
use super::Platform;
use super::stages::{DirectSubmitResult, IoStageEngine};
use super::transport::{
    BlockingStepResult, CancelBinder, CompletionTarget, DirectCompletion, DirectKind, IoTimeline,
    PollEmit, PrimitiveOp, StepOutcome, SubmitPrimitiveError, Transport,
};
#[cfg(windows)]
use super::win::WinTransport;
use super::{
    AsyncIo, AsyncIoOptions, Buf, Continuation, DirEntry, IoBackend, IoBuf, IoDone, IoDoneOwned,
    IoMemory, MAX_PIECE, OpId, OpOptions, OpenSpec, RawFile, RawSock, ReadOptions, Refused, Then,
};

impl AsyncIo {
    #[cfg(any(target_os = "linux", target_os = "android"))]
    pub(crate) fn from_engine(engine: Platform) -> Arc<Self> {
        Self::from_engine_with(engine, AsyncIoOptions::default())
    }

    /// Builds an unattached `AsyncIo` around `engine` with validated `options` (tests).
    #[cfg(any(target_os = "linux", target_os = "android"))]
    pub(crate) fn from_engine_with(engine: Platform, options: AsyncIoOptions) -> Arc<Self> {
        Self::build_with(engine, options, None).expect("validated test options")
    }

    /// Builds an unattached `AsyncIo` around `transport` with validated `options` (tests).
    #[cfg(windows)]
    pub(crate) fn from_transport_with(
        transport: Arc<WinTransport>,
        options: AsyncIoOptions,
    ) -> Arc<Self> {
        let engine =
            IoStageEngine::unattached(transport, &options).expect("validated test options");
        Arc::new(Self {
            engine,
            options,
            attached: false,
        })
    }

    /// First partition's readiness pacing state, if enabled (test introspection).
    pub(crate) fn first_pacing(&self) -> Option<&KeyPacing> {
        #[cfg(any(target_os = "linux", target_os = "android"))]
        match &self.inner {
            AsyncIoInner::Uring(engine) => engine.first_pacing(),
            AsyncIoInner::Positional(engine) => engine.first_pacing(),
        }
        #[cfg(windows)]
        {
            self.engine.first_pacing()
        }
    }
}

#[derive(Default)]
struct Record {
    executed: Mutex<Vec<u64>>,
    finished: Mutex<Vec<u64>>,
    failed: Mutex<Vec<u64>>,
    dropped: Mutex<Vec<u64>>,
}

impl Record {
    fn executed(&self) -> Vec<u64> {
        self.executed.lock().unwrap().clone()
    }

    fn finished(&self) -> Vec<u64> {
        self.finished.lock().unwrap().clone()
    }

    fn failed(&self) -> Vec<u64> {
        self.failed.lock().unwrap().clone()
    }

    fn dropped(&self) -> Vec<u64> {
        self.dropped.lock().unwrap().clone()
    }

    /// No lifecycle method ran on any frame.
    fn assert_no_lifecycle_call(&self) {
        assert!(self.executed().is_empty(), "execute ran");
        assert!(self.finished().is_empty(), "do_finally ran");
        assert!(self.failed().is_empty(), "do_finally_with_error ran");
    }
}

enum DropPanic {
    None,
    Message(&'static str),
    PanickingPayload,
}

struct PanickingPayload;

impl Drop for PanickingPayload {
    fn drop(&mut self) {
        panic!("panic payload drop failed");
    }
}

struct TrackedFrame {
    id: u64,
    record: Arc<Record>,
    drop_panic: DropPanic,
}

impl Drop for TrackedFrame {
    fn drop(&mut self) {
        self.record.dropped.lock().unwrap().push(self.id);
        match self.drop_panic {
            DropPanic::None => {}
            DropPanic::Message(msg) => panic!("{msg}"),
            DropPanic::PanickingPayload => panic_any(PanickingPayload),
        }
    }
}

impl TrackedFrame {
    fn with(header: FrameHeader, record: &Arc<Record>, drop_panic: DropPanic) -> FrameBox {
        let id = header.id_hash();
        FrameBox::new(
            header,
            Self {
                id,
                record: record.clone(),
                drop_panic,
            },
        )
    }

    fn boxed(id: u64, record: &Arc<Record>) -> FrameBox {
        Self::with(FrameHeader::new(id), record, DropPanic::None)
    }

    /// A frame whose kill switch is already set.
    fn killed(id: u64, record: &Arc<Record>) -> FrameBox {
        let switch = Arc::new(AtomicBool::new(true));
        let header = FrameHeader::with_kill_switch(id, Some(switch));
        Self::with(header, record, DropPanic::None)
    }

    fn panicking_on_drop(id: u64, record: &Arc<Record>) -> FrameBox {
        let panic = DropPanic::Message("frame drop panicked");
        Self::with(FrameHeader::new(id), record, panic)
    }

    fn panicking_payload_on_drop(id: u64, record: &Arc<Record>) -> FrameBox {
        let panic = DropPanic::PanickingPayload;
        Self::with(FrameHeader::new(id), record, panic)
    }
}

impl Frame for TrackedFrame {
    fn execute(&mut self, header: &mut FrameHeader) -> Result<(), FrameError> {
        self.record.executed.lock().unwrap().push(header.id_hash());
        Ok(())
    }

    fn do_finally(frame: TypedFrame<Self>) {
        frame
            .record
            .finished
            .lock()
            .unwrap()
            .push(frame.header().id_hash());
    }

    fn do_finally_with_error(frame: TypedFrame<Self>, _error: FrameError) {
        frame
            .record
            .failed
            .lock()
            .unwrap()
            .push(frame.header().id_hash());
    }
}

struct CompletedFakeTransport {
    timeline: Arc<IoTimeline>,
    completed: Mutex<VecDeque<(Buf, DirectCompletion)>>,
}

impl Default for CompletedFakeTransport {
    fn default() -> Self {
        Self {
            timeline: Arc::new(IoTimeline::new("fake")),
            completed: Mutex::new(VecDeque::new()),
        }
    }
}

impl CompletedFakeTransport {
    fn remaining(&self) -> usize {
        self.completed.lock().unwrap().len()
    }
}

impl Transport for CompletedFakeTransport {
    fn backend(&self) -> IoBackend {
        IoBackend::IoUring
    }

    fn timelines(&self) -> Vec<Arc<dyn Timeline>> {
        vec![self.timeline.clone()]
    }

    fn try_submit_primitive<'a>(
        &self,
        _op: PrimitiveOp,
        buf: Buf,
        _limit: Option<Duration>,
        binder: Option<CancelBinder>,
        target: CompletionTarget<'a>,
    ) -> Result<OpId, SubmitPrimitiveError<'a>> {
        let CompletionTarget::Direct(direct) = target else {
            unreachable!("unit test transport only submits Direct ops");
        };
        let id = OpId::new(1, 0, 1);
        if let Some(b) = binder {
            let _ = b.bind(id);
        }
        self.completed.lock().unwrap().push_back((buf, direct));
        Ok(id)
    }

    fn cancel(&self, _id: OpId) {}

    fn poll_partition(&self, _partition: usize, limit: u64, sink: &mut dyn PollEmit) -> usize {
        let mut reaped = 0usize;
        let mut queue = self.completed.lock().unwrap();
        while (reaped as u64) < limit {
            let Some((buf, direct)) = queue.pop_front() else {
                break;
            };
            reaped += 1;
            direct.finish(buf, Ok(StepOutcome::Unit), sink);
        }
        reaped
    }

    fn execute_blocking_step(
        &self,
        _op: &PrimitiveOp,
        _buf: Option<&mut Buf>,
    ) -> BlockingStepResult {
        BlockingStepResult::Done(StepOutcome::Unit)
    }
}

fn new_stage_engine(
    dead_letters: Option<DeadLetterHandle>,
) -> (
    Arc<CompletedFakeTransport>,
    Arc<IoStageEngine<CompletedFakeTransport>>,
) {
    let transport = Arc::new(CompletedFakeTransport::default());
    let options = AsyncIoOptions {
        dead_letters,
        poll_pacing_base: Duration::ZERO,
        poll_pacing_max: Duration::ZERO,
        ..AsyncIoOptions::default()
    };
    let engine =
        IoStageEngine::unattached(transport.clone(), &options).expect("build stage engine");
    (transport, engine)
}

#[derive(Default)]
struct CollectReceiver {
    frames: Mutex<Vec<FrameBox>>,
}

impl CollectReceiver {
    fn ids(&self) -> Vec<u64> {
        self.frames
            .lock()
            .unwrap()
            .iter()
            .map(|frame| frame.header().id_hash())
            .collect()
    }
}

impl LatticeTerminal for CollectReceiver {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for CollectReceiver {
    fn push(&self, frame: FrameBox) {
        self.frames.lock().unwrap().push(frame);
    }

    fn on_complete(&self) {}

    fn on_error(&self, _error: Failure) {}
}

/// What a dead-letter handler saw, in the order it saw it.
type Seen = Arc<Mutex<Vec<(u64, DeadLetterReason)>>>;

/// Pushes each frame through the default executor on the calling thread.
struct RunInline;

impl LatticeTerminal for RunInline {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for RunInline {
    fn push(&self, frame: FrameBox) {
        DefaultExecutor::new().run(frame);
    }

    fn on_complete(&self) {}

    fn on_error(&self, _error: Failure) {}
}

/// A sink behind a dead-letter handle whose handler records the frame and the reason, then
/// drops the frame; the test drives the sink by hand with `request`.
fn recording_queue() -> (Arc<QueueIngestSink>, DeadLetterHandle, Seen) {
    let seen = Seen::default();
    let record = seen.clone();
    let queue = Arc::new(QueueIngestSink::new());
    let handle = DeadLetterHandle::new(queue.clone(), move |frame, reason| {
        record
            .lock()
            .unwrap()
            .push((frame.header().id_hash(), reason));
    });
    queue.delegate().add_downstream(Arc::new(RunInline));
    (queue, handle, seen)
}

/// Enqueues `frames` as completed `BlockingOp` quanta and runs their stages through the unattached
/// source so every frame sits in `IoStageEngine`'s completed queue ready for `pull` or `request`.
fn enqueue_completed_frames(engine: &IoStageEngine<CompletedFakeTransport>, frames: Vec<FrameBox>) {
    for frame in frames {
        let quantum = super::stages::IoQuantum::blocking(
            super::stages::BlockingOpKind::Single {
                op: PrimitiveOp::SyncFile {
                    file: 0,
                    data_only: true,
                },
                fills: false,
            },
            None,
            Then::Unit(Box::new(move |_| frame)),
        );
        engine.start_quantum(quantum, None).expect("start quantum");
    }
    let source = engine.source().expect("unattached source");
    while engine.live() > 0 {
        let mut step_frames = Vec::new();
        source.pull(&mut |f| step_frames.push(f), &mut |_| false, u64::MAX);
        assert!(
            !step_frames.is_empty(),
            "live quanta must produce step frames"
        );
        for frame in step_frames {
            DefaultExecutor::new().run(frame);
        }
    }
}

#[test]
fn dropping_engine_without_a_queue_drops_queued_frames_plainly_in_hand_out_order() {
    let record = Arc::new(Record::default());
    let (_transport, engine) = new_stage_engine(None);
    let frames = [1, 2, 3, 4].map(|id| TrackedFrame::boxed(id, &record));
    enqueue_completed_frames(&engine, frames.into());

    // Pull frame 1 and stop on frame 2: `drain_while` leaves 2, 3, and 4 queued in order.
    let mut handed = Vec::new();
    let pulled = engine.pull(
        &mut |frame| handed.push(frame),
        &mut |frame| frame.header().id_hash() == 2,
        8,
    );
    assert_eq!(pulled, 1);
    assert_eq!(handed[0].header().id_hash(), 1);
    assert!(record.dropped().is_empty());

    drop(engine);

    assert_eq!(
        record.dropped(),
        vec![2, 3, 4],
        "dropping engine must drop queued frames in hand-out order"
    );
    record.assert_no_lifecycle_call();
}

#[test]
fn dropping_engine_sends_alive_ready_frames_to_the_queue() {
    let record = Arc::new(Record::default());
    let (queue, handle, seen) = recording_queue();
    let (_transport, engine) = new_stage_engine(Some(handle));
    let frames = [10, 20, 30].map(|id| TrackedFrame::boxed(id, &record));
    enqueue_completed_frames(&engine, frames.into());

    drop(engine);

    assert!(record.dropped().is_empty(), "the frames wait for a worker");
    queue.delegate().request(u64::MAX);
    let reason = DeadLetterReason::SourceDropped;
    assert_eq!(
        *seen.lock().unwrap(),
        vec![(10, reason), (20, reason), (30, reason)]
    );
    assert_eq!(record.dropped(), vec![10, 20, 30]);
    record.assert_no_lifecycle_call();
}

#[test]
fn dropping_engine_sends_a_stopped_front_frame_to_the_queue() {
    let record = Arc::new(Record::default());
    let (queue, handle, seen) = recording_queue();
    let (_transport, engine) = new_stage_engine(Some(handle));
    enqueue_completed_frames(&engine, vec![TrackedFrame::boxed(42, &record)]);

    let pulled = engine.pull(
        &mut |_| panic!("stop matched the only frame"),
        &mut |_| true,
        8,
    );
    assert_eq!(pulled, 0);
    assert!(seen.lock().unwrap().is_empty());

    drop(engine);

    queue.delegate().request(u64::MAX);
    assert_eq!(
        *seen.lock().unwrap(),
        vec![(42, DeadLetterReason::SourceDropped)]
    );
    record.assert_no_lifecycle_call();
}

#[test]
fn dropping_engine_sends_all_stopped_and_ready_alive_frames_once_each_in_order() {
    let record = Arc::new(Record::default());
    let (queue, handle, seen) = recording_queue();
    let (_transport, engine) = new_stage_engine(Some(handle));
    let frames = [1, 2, 3, 4].map(|id| TrackedFrame::boxed(id, &record));
    enqueue_completed_frames(&engine, frames.into());
    let pulled = engine.pull(&mut |_| {}, &mut |frame| frame.header().id_hash() == 1, 8);
    assert_eq!(pulled, 0);

    drop(engine);
    queue.delegate().request(u64::MAX);
    queue.delegate().request(u64::MAX);

    let reason = DeadLetterReason::SourceDropped;
    assert_eq!(
        *seen.lock().unwrap(),
        vec![(1, reason), (2, reason), (3, reason), (4, reason)]
    );
    record.assert_no_lifecycle_call();
}

#[test]
fn dropping_engine_drops_a_killed_frame_plainly_without_reaching_the_queue() {
    let record = Arc::new(Record::default());
    let (queue, handle, seen) = recording_queue();
    let (_transport, engine) = new_stage_engine(Some(handle));
    let frames = vec![
        TrackedFrame::killed(1, &record),
        TrackedFrame::boxed(2, &record),
    ];
    enqueue_completed_frames(&engine, frames);

    drop(engine);

    assert_eq!(record.dropped(), vec![1], "the dead frame drops at once");
    queue.delegate().request(u64::MAX);
    assert_eq!(
        *seen.lock().unwrap(),
        vec![(2, DeadLetterReason::SourceDropped)]
    );
    record.assert_no_lifecycle_call();
}

#[test]
fn dropping_engine_drops_alive_frames_plainly_once_the_queue_is_complete() {
    let record = Arc::new(Record::default());
    let (queue, handle, seen) = recording_queue();
    let (_transport, engine) = new_stage_engine(Some(handle));
    enqueue_completed_frames(&engine, vec![TrackedFrame::boxed(5, &record)]);
    queue.complete();

    drop(engine);

    assert_eq!(record.dropped(), vec![5]);
    assert!(seen.lock().unwrap().is_empty());
    record.assert_no_lifecycle_call();
}

#[test]
fn readiness_emits_direct_completions_within_demand_and_pull_does_not_poll_transport() {
    let record = Arc::new(Record::default());
    let (transport, engine) = new_stage_engine(None);
    let source = engine.source().expect("unattached source");
    let downstream = Arc::new(CollectReceiver::default());
    source.clone().add_downstream(downstream.clone());

    for id in [1_u64, 2, 3, 4, 5] {
        let frame = TrackedFrame::boxed(id, &record);
        let res = engine
            .submit_direct(
                PrimitiveOp::SyncFile {
                    file: 0,
                    data_only: true,
                },
                IoBuf::default().into(),
                DirectKind::Single,
                Then::Unit(Box::new(move |_| frame)),
                None,
                None,
            )
            .expect("submit direct");
        assert!(matches!(res, DirectSubmitResult::Direct(_)));
    }
    assert_eq!(engine.pending(), 5);
    assert_eq!(transport.remaining(), 5);

    // `pull()` never polls the transport.
    assert_eq!(
        engine.pull(
            &mut |_| panic!("pull must not poll transport"),
            &mut |_| false,
            8
        ),
        0
    );
    assert_eq!(transport.remaining(), 5);

    // `request(2)` polls at most 2 and emits them straight to downstream in one hop.
    source.request(2);
    assert_eq!(downstream.ids(), vec![1, 2]);
    assert_eq!(engine.pending(), 3);
    assert_eq!(transport.remaining(), 3);

    // `request(3)` drains the remaining 3 directly.
    source.request(3);
    assert_eq!(downstream.ids(), vec![1, 2, 3, 4, 5]);
    assert_eq!(engine.pending(), 0);
    assert_eq!(transport.remaining(), 0);
    record.assert_no_lifecycle_call();
}

#[test]
fn dropping_engine_contains_frame_drop_panics_across_queued_frames() {
    let record = Arc::new(Record::default());
    let (_transport, engine) = new_stage_engine(None);
    let frames = vec![
        TrackedFrame::panicking_on_drop(1, &record),
        TrackedFrame::boxed(2, &record),
        TrackedFrame::panicking_payload_on_drop(3, &record),
        TrackedFrame::boxed(4, &record),
    ];
    enqueue_completed_frames(&engine, frames);

    let pulled = engine.pull(
        &mut |_| panic!("stop matched frame 1"),
        &mut |frame| frame.header().id_hash() == 1,
        8,
    );
    assert_eq!(pulled, 0);

    drop(engine);

    assert_eq!(
        record.dropped(),
        vec![1, 2, 3, 4],
        "a panic in a frame's drop or its payload's drop must not skip remaining queued frames"
    );
    record.assert_no_lifecycle_call();
}

#[test]
fn dropping_engine_during_unwind_contains_frame_drop_panics_without_aborting() {
    let record = Arc::new(Record::default());
    let (_transport, engine) = new_stage_engine(None);
    let frames = vec![
        TrackedFrame::panicking_on_drop(10, &record),
        TrackedFrame::boxed(20, &record),
        TrackedFrame::panicking_payload_on_drop(30, &record),
        TrackedFrame::boxed(40, &record),
    ];
    enqueue_completed_frames(&engine, frames);

    let pulled = engine.pull(
        &mut |_| panic!("stop matched frame 10"),
        &mut |frame| frame.header().id_hash() == 10,
        8,
    );
    assert_eq!(pulled, 0);

    let outer = catch_unwind(AssertUnwindSafe(move || {
        let _guard = engine;
        panic!("outer unwind");
    }));
    let err = outer.expect_err("outer panic should unwind past engine drop");
    assert_eq!(err.downcast_ref::<&str>().copied(), Some("outer unwind"));
    assert_eq!(
        record.dropped(),
        vec![10, 20, 30, 40],
        "dropping engine during unwind must drop every queued frame in order"
    );
    record.assert_no_lifecycle_call();
}

#[test]
fn io_backend_discriminants_round_trip_and_reject_unknown_values() {
    let cases = [
        (IoBackend::IoUring, 0u8),
        (IoBackend::Positional, 1u8),
        (IoBackend::Iocp, 2u8),
        (IoBackend::IoRing, 3u8),
    ];
    for (backend, expected) in cases {
        assert_eq!(backend as u8, expected);
        assert_eq!(backend.as_u8(), expected);
        assert_eq!(u8::from(backend), expected);
        assert_eq!(IoBackend::from_u8(expected), Some(backend));
    }
    for unknown in 4..=u8::MAX {
        assert_eq!(IoBackend::from_u8(unknown), None, "unknown code {unknown}");
    }
}

#[test]
fn io_backend_display_names_all_variants() {
    assert_eq!(IoBackend::IoUring.to_string(), "io_uring");
    assert_eq!(IoBackend::Positional.to_string(), "positional");
    assert_eq!(IoBackend::Iocp.to_string(), "iocp");
    assert_eq!(IoBackend::IoRing.to_string(), "ioring");
}

#[test]
fn async_io_backend_is_callable_without_platform_cfg() {
    let io = AsyncIo::open().unwrap();
    let backend = io.backend();
    assert_eq!(IoBackend::from_u8(backend.as_u8()), Some(backend));
    assert!(!backend.to_string().is_empty());
}

#[cfg(unix)]
fn dummy_file() -> RawFile {
    -1
}

#[cfg(windows)]
fn dummy_file() -> RawFile {
    null_mut()
}

#[cfg(unix)]
fn dummy_sock() -> RawSock {
    -1
}

#[cfg(windows)]
fn dummy_sock() -> RawSock {
    0
}

fn loopback() -> SocketAddr {
    SocketAddr::V4(SocketAddrV4::new(Ipv4Addr::LOCALHOST, 9))
}

/// Owned state moved into a continuation: records whether it was dropped without running, or
/// carries its identity into the frame when the continuation is invoked.
struct DropGuard {
    id: u64,
    dropped: Arc<AtomicBool>,
}

impl DropGuard {
    fn new(id: u64) -> (Self, Arc<AtomicBool>) {
        let dropped = Arc::new(AtomicBool::new(false));
        (
            Self {
                id,
                dropped: dropped.clone(),
            },
            dropped,
        )
    }
}

impl Drop for DropGuard {
    fn drop(&mut self) {
        self.dropped.store(true, Ordering::Release);
    }
}

/// Custom `IoMemory` implementation that tracks drop and preserves an identity tag.
struct OwnedMemory {
    tag: u64,
    bytes: Vec<u8>,
    dropped: Arc<AtomicBool>,
}

impl OwnedMemory {
    fn new(tag: u64, bytes: Vec<u8>) -> (Self, Arc<AtomicBool>) {
        let dropped = Arc::new(AtomicBool::new(false));
        (
            Self {
                tag,
                bytes,
                dropped: dropped.clone(),
            },
            dropped,
        )
    }
}

impl Drop for OwnedMemory {
    fn drop(&mut self) {
        self.dropped.store(true, Ordering::Release);
    }
}

// SAFETY: `self.bytes` is a heap-allocated `Vec<u8>` whose data address stays fixed on move
// and is initialized for `len()` bytes.
unsafe impl IoMemory for OwnedMemory {
    fn as_mut_ptr(&mut self) -> *mut u8 {
        self.bytes.as_mut_ptr()
    }

    fn len(&self) -> usize {
        self.bytes.len()
    }
}

/// Frame produced when a caller invokes a recovered continuation with the refusal error.
struct RecoveredFrame {
    guard_id: u64,
    error_kind: io::ErrorKind,
    error_message: String,
}

impl Frame for RecoveredFrame {}

fn tracked_io_then(id: u64) -> (Continuation<IoDone>, Arc<AtomicBool>) {
    let (guard, dropped) = DropGuard::new(id);
    let then: Continuation<IoDone> = Box::new(move |done| {
        let guard = guard;
        let guard_id = guard.id;
        let err = done.result.expect_err("recovered error");
        FrameBox::new(
            FrameHeader::new(guard_id),
            RecoveredFrame {
                guard_id,
                error_kind: err.kind(),
                error_message: err.to_string(),
            },
        )
    });
    (then, dropped)
}

fn tracked_res_then<T: 'static>(id: u64) -> (Continuation<io::Result<T>>, Arc<AtomicBool>) {
    let (guard, dropped) = DropGuard::new(id);
    let then: Continuation<io::Result<T>> = Box::new(move |res| {
        let guard = guard;
        let guard_id = guard.id;
        let err = match res {
            Ok(_) => panic!("expected recovered error"),
            Err(err) => err,
        };
        FrameBox::new(
            FrameHeader::new(guard_id),
            RecoveredFrame {
                guard_id,
                error_kind: err.kind(),
                error_message: err.to_string(),
            },
        )
    });
    (then, dropped)
}

fn tracked_owned_then(id: u64) -> (Continuation<IoDoneOwned<OwnedMemory>>, Arc<AtomicBool>) {
    let (guard, dropped) = DropGuard::new(id);
    let then: Continuation<IoDoneOwned<OwnedMemory>> = Box::new(move |done| {
        let guard = guard;
        let guard_id = guard.id;
        let err = done.result.expect_err("recovered error");
        FrameBox::new(
            FrameHeader::new(guard_id),
            RecoveredFrame {
                guard_id,
                error_kind: err.kind(),
                error_message: err.to_string(),
            },
        )
    });
    (then, dropped)
}

fn downcast_recovered(frame: FrameBox) -> RecoveredFrame {
    frame
        .downcast::<RecoveredFrame>()
        .expect("RecoveredFrame")
        .into_inner()
        .1
}

fn all_backends() -> Vec<Arc<AsyncIo>> {
    #[cfg(any(target_os = "linux", target_os = "android"))]
    {
        vec![
            AsyncIo::open_with_options(AsyncIoOptions {
                positional_io: false,
                ..AsyncIoOptions::default()
            })
            .unwrap(),
            AsyncIo::open_with_options(AsyncIoOptions {
                positional_io: true,
                ..AsyncIoOptions::default()
            })
            .unwrap(),
        ]
    }
    #[cfg(windows)]
    {
        vec![
            AsyncIo::open_with_options(AsyncIoOptions {
                windows_ioring: true,
                ..AsyncIoOptions::default()
            })
            .unwrap(),
            AsyncIo::open_with_options(AsyncIoOptions {
                windows_ioring: false,
                ..AsyncIoOptions::default()
            })
            .unwrap(),
        ]
    }
}

#[test]
fn refused_error_conversions_and_formatting_preserve_error() {
    let (then, dropped) = tracked_io_then(77);
    let refused = Refused {
        error: io::Error::new(io::ErrorKind::InvalidInput, "bad piece size"),
        then,
        buf: IoBuf {
            bytes: vec![1, 2, 3],
            filled: 2,
        },
    };
    assert_eq!(refused.error().kind(), io::ErrorKind::InvalidInput);
    assert_eq!(refused.to_string(), "bad piece size");
    assert!(format!("{refused:?}").contains("Refused"));
    assert!(format!("{refused:?}").contains("bad piece size"));
    assert_eq!(
        refused.source().expect("source").to_string(),
        "bad piece size"
    );
    assert!(!dropped.load(Ordering::Acquire));

    let (error, then, buf) = refused.into_parts();
    assert!(!dropped.load(Ordering::Acquire));
    assert_eq!(buf.bytes, vec![1, 2, 3]);
    assert_eq!(buf.filled, 2);
    let recovered = downcast_recovered(then(IoDone {
        buf,
        result: Err(error),
    }));
    assert_eq!(recovered.guard_id, 77);
    assert_eq!(recovered.error_kind, io::ErrorKind::InvalidInput);
    assert_eq!(recovered.error_message, "bad piece size");
    assert!(dropped.load(Ordering::Acquire));

    // `From<Refused<T, B>> for io::Error` preserves kind and message.
    let (then2, dropped2) = tracked_res_then::<()>(88);
    let refused2 = Refused {
        error: io::Error::new(io::ErrorKind::PermissionDenied, "denied"),
        then: then2,
        buf: (),
    };
    let converted: io::Error = refused2.into();
    assert!(dropped2.load(Ordering::Acquire));
    assert_eq!(converted.kind(), io::ErrorKind::PermissionDenied);
    assert_eq!(converted.to_string(), "denied");

    // `into_error` preserves kind and message.
    let (then3, dropped3) = tracked_res_then::<()>(99);
    let refused3 = Refused {
        error: io::Error::other("other refusal"),
        then: then3,
        buf: (),
    };
    let converted3 = refused3.into_error();
    assert!(dropped3.load(Ordering::Acquire));
    assert_eq!(converted3.kind(), io::ErrorKind::Other);
    assert_eq!(converted3.to_string(), "other refusal");
}

#[test]
fn transport_refusal_hands_back_continuation_and_buffer_without_dropping() {
    struct RefusingTransport {
        timeline: Arc<IoTimeline>,
    }

    impl Transport for RefusingTransport {
        fn backend(&self) -> IoBackend {
            IoBackend::IoUring
        }

        fn timelines(&self) -> Vec<Arc<dyn Timeline>> {
            vec![self.timeline.clone()]
        }

        fn try_submit_primitive<'a>(
            &self,
            op: PrimitiveOp,
            buf: Buf,
            _limit: Option<Duration>,
            _binder: Option<CancelBinder>,
            target: CompletionTarget<'a>,
        ) -> Result<OpId, SubmitPrimitiveError<'a>> {
            Err(SubmitPrimitiveError::Io {
                error: io::Error::other("fake transport refused submission"),
                op,
                buf,
                target,
            })
        }

        fn cancel(&self, _id: OpId) {}

        fn poll_partition(
            &self,
            _partition: usize,
            _limit: u64,
            _sink: &mut dyn PollEmit,
        ) -> usize {
            0
        }

        fn execute_blocking_step(
            &self,
            _op: &PrimitiveOp,
            _buf: Option<&mut Buf>,
        ) -> BlockingStepResult {
            BlockingStepResult::Error(io::Error::other("unsupported"))
        }
    }

    let transport = Arc::new(RefusingTransport {
        timeline: Arc::new(IoTimeline::new("refusing")),
    });
    let engine = IoStageEngine::unattached(transport, &AsyncIoOptions::default())
        .expect("unattached refusing engine");

    // `Then::Io` + `IoBuf`.
    let (then, dropped) = tracked_io_then(11);
    let refused = engine
        .submit_direct(
            PrimitiveOp::Recv { sock: 0 },
            IoBuf {
                bytes: vec![9, 8, 7],
                filled: 0,
            }
            .into(),
            DirectKind::SingleFills,
            Then::Io(then),
            None,
            None,
        )
        .unwrap_err();
    assert_eq!(engine.pending(), 0);
    assert_eq!(engine.unreaped_count(), 0);
    assert!(!dropped.load(Ordering::Acquire));
    let refused = super::refused_io(refused);
    assert!(!dropped.load(Ordering::Acquire));
    assert_eq!(refused.buf.bytes, vec![9, 8, 7]);
    assert_eq!(refused.error.kind(), io::ErrorKind::Other);
    let frame = downcast_recovered((refused.then)(IoDone {
        buf: refused.buf,
        result: Err(refused.error),
    }));
    assert_eq!(frame.guard_id, 11);
    assert!(frame.error_message.contains("fake transport refused"));

    // `Then::Owned` + `OwnedMemory`.
    let (mut mem, mem_dropped) = OwnedMemory::new(55, vec![4, 5, 6]);
    let region = super::Region::of(&mut mem);
    let (then, then_dropped) = tracked_owned_then(12);
    let refused = engine
        .submit_direct(
            PrimitiveOp::ReadPiece {
                file: 0,
                offset: 0,
                buf_offset: 0,
                len: 3,
            },
            Buf::Region(region),
            DirectKind::SingleFills,
            Then::owned(mem, then),
            None,
            None,
        )
        .unwrap_err();
    assert_eq!(engine.pending(), 0);
    assert_eq!(engine.unreaped_count(), 0);
    assert!(!mem_dropped.load(Ordering::Acquire));
    assert!(!then_dropped.load(Ordering::Acquire));
    let refused = super::refused_owned::<OwnedMemory>(refused);
    assert!(!mem_dropped.load(Ordering::Acquire));
    assert!(!then_dropped.load(Ordering::Acquire));
    assert_eq!(refused.buf.tag, 55);
    assert_eq!(refused.buf.bytes, vec![4, 5, 6]);
    drop(refused);
    assert!(mem_dropped.load(Ordering::Acquire));
    assert!(then_dropped.load(Ordering::Acquire));
}

#[test]
fn completed_async_io_refuses_every_submission_and_returns_continuation_and_buffer() {
    for io in all_backends() {
        io.complete();

        // `read`
        let (then, dropped) = tracked_io_then(1);
        let refused = io
            .read(
                dummy_file(),
                0,
                IoBuf {
                    bytes: vec![1, 2, 3, 4],
                    filled: 0,
                },
                then,
            )
            .unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        assert_eq!(refused.buf.bytes, vec![1, 2, 3, 4]);
        assert_eq!(refused.error.kind(), io::ErrorKind::Other);
        assert!(refused.error.to_string().contains("complete"));
        assert_eq!(io.pending(), 0);
        assert_eq!(io.unreaped_count(), 0);
        let frame = downcast_recovered((refused.then)(IoDone {
            buf: refused.buf,
            result: Err(refused.error),
        }));
        assert_eq!(frame.guard_id, 1);

        // `read_with`
        let (then, dropped) = tracked_io_then(2);
        let refused = io
            .read_with(
                dummy_file(),
                0,
                IoBuf {
                    bytes: vec![5; 8],
                    filled: 0,
                },
                ReadOptions::with_piece(4096),
                then,
            )
            .unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        assert_eq!(refused.buf.bytes, vec![5; 8]);
        assert_eq!(io.pending(), 0);
        assert_eq!(io.unreaped_count(), 0);
        drop(refused);
        assert!(dropped.load(Ordering::Acquire));

        // `read_into`
        let (mem, mem_dropped) = OwnedMemory::new(201, vec![7; 16]);
        let (then, then_dropped) = tracked_owned_then(3);
        let refused = io.read_into(dummy_file(), 0, mem, then).unwrap_err();
        assert!(!mem_dropped.load(Ordering::Acquire));
        assert!(!then_dropped.load(Ordering::Acquire));
        assert_eq!(refused.buf.tag, 201);
        assert_eq!(refused.buf.bytes, vec![7; 16]);
        assert_eq!(io.pending(), 0);
        assert_eq!(io.unreaped_count(), 0);
        drop(refused);
        assert!(mem_dropped.load(Ordering::Acquire));
        assert!(then_dropped.load(Ordering::Acquire));

        // `write`
        let (then, dropped) = tracked_io_then(4);
        let refused = io
            .write(
                dummy_file(),
                0,
                IoBuf {
                    bytes: vec![1, 2],
                    filled: 2,
                },
                then,
            )
            .unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        assert_eq!(refused.buf.bytes, vec![1, 2]);
        assert_eq!(io.pending(), 0);
        drop(refused);

        // `write_from`
        let (mem, mem_dropped) = OwnedMemory::new(202, vec![9; 16]);
        let (then, then_dropped) = tracked_owned_then(40);
        let refused = io.write_from(dummy_file(), 0, mem, then).unwrap_err();
        assert!(!mem_dropped.load(Ordering::Acquire));
        assert!(!then_dropped.load(Ordering::Acquire));
        assert_eq!(refused.buf.tag, 202);
        assert_eq!(refused.buf.bytes, vec![9; 16]);
        assert_eq!(io.pending(), 0);
        assert_eq!(io.unreaped_count(), 0);
        drop(refused);
        assert!(mem_dropped.load(Ordering::Acquire));
        assert!(then_dropped.load(Ordering::Acquire));

        // `send`, `send_with`, `recv`, `recv_with`, `send_to`
        let (then, dropped) = tracked_io_then(5);
        let refused = io
            .send(
                dummy_sock(),
                IoBuf {
                    bytes: vec![9],
                    filled: 1,
                },
                then,
            )
            .unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        assert_eq!(refused.buf.bytes, vec![9]);
        drop(refused);

        let (then, dropped) = tracked_io_then(6);
        let refused = io
            .send_with(
                dummy_sock(),
                IoBuf {
                    bytes: vec![8],
                    filled: 1,
                },
                OpOptions::default(),
                then,
            )
            .unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        assert_eq!(refused.buf.bytes, vec![8]);
        drop(refused);

        let (then, dropped) = tracked_io_then(7);
        let refused = io
            .recv(
                dummy_sock(),
                IoBuf {
                    bytes: vec![0; 4],
                    filled: 0,
                },
                then,
            )
            .unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        assert_eq!(refused.buf.bytes.len(), 4);
        drop(refused);

        let (then, dropped) = tracked_io_then(8);
        let refused = io
            .recv_with(
                dummy_sock(),
                IoBuf {
                    bytes: vec![0; 4],
                    filled: 0,
                },
                OpOptions::default(),
                then,
            )
            .unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        assert_eq!(refused.buf.bytes.len(), 4);
        drop(refused);

        let (then, dropped) = tracked_io_then(9);
        let refused = io
            .send_to(
                dummy_sock(),
                loopback(),
                IoBuf {
                    bytes: vec![3],
                    filled: 1,
                },
                then,
            )
            .unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        assert_eq!(refused.buf.bytes, vec![3]);
        drop(refused);

        // `accept`, `accept_with`, `connect`, `connect_with`, `open_path`, `open_file`, `rename`, `file_len`
        let (then, dropped) = tracked_res_then(10);
        let refused = io.accept(dummy_sock(), then).unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        let frame = downcast_recovered((refused.then)(Err(refused.error)));
        assert_eq!(frame.guard_id, 10);

        let (then, dropped) = tracked_res_then(11);
        let refused = io
            .accept_with(dummy_sock(), OpOptions::default(), then)
            .unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        drop(refused);

        let (then, dropped) = tracked_res_then(12);
        let refused = io.connect(dummy_sock(), loopback(), then).unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        drop(refused);

        let (then, dropped) = tracked_res_then(13);
        let refused = io
            .connect_with(dummy_sock(), loopback(), OpOptions::default(), then)
            .unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        let frame = downcast_recovered((refused.then)(Err(refused.error)));
        assert_eq!(frame.guard_id, 13);

        let (then, dropped) = tracked_res_then(14);
        let refused = io
            .open_path(Path::new("x"), OpenSpec::default(), then)
            .unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        drop(refused);

        #[cfg(any(target_os = "linux", target_os = "android"))]
        {
            let (then, dropped) = tracked_res_then(15);
            let refused = io
                .open_file(Path::new("x"), libc::O_RDONLY, 0, then)
                .unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            drop(refused);
        }

        let (then, dropped) = tracked_res_then(16);
        let refused = io.rename(Path::new("a"), Path::new("b"), then).unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        drop(refused);

        let (then, dropped) = tracked_res_then(18);
        let refused = io
            .rename_durable(Path::new("a"), Path::new("b"), then)
            .unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        let frame = downcast_recovered((refused.then)(Err(refused.error)));
        assert_eq!(frame.guard_id, 18);

        let (then, dropped) = tracked_res_then(17);
        let refused = io.file_len(dummy_file(), then).unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        let frame = downcast_recovered((refused.then)(Err(refused.error)));
        assert_eq!(frame.guard_id, 17);

        let (then, dropped) = tracked_res_then(18);
        let refused = io.sync_data(dummy_file(), then).unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        assert!(refused.error.to_string().contains("complete"));
        let frame = downcast_recovered((refused.then)(Err(refused.error)));
        assert_eq!(frame.guard_id, 18);

        let (then, dropped) = tracked_res_then(19);
        let refused = io.sync_all(dummy_file(), then).unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        assert!(refused.error.to_string().contains("complete"));
        let frame = downcast_recovered((refused.then)(Err(refused.error)));
        assert_eq!(frame.guard_id, 19);

        let (then, dropped) = tracked_res_then(20);
        let refused = io.truncate(dummy_file(), 0, then).unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        assert!(refused.error.to_string().contains("complete"));
        let frame = downcast_recovered((refused.then)(Err(refused.error)));
        assert_eq!(frame.guard_id, 20);

        let (then, dropped) = tracked_res_then(21);
        let refused = io.unlink(Path::new("x"), then).unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        assert!(refused.error.to_string().contains("complete"));
        let frame = downcast_recovered((refused.then)(Err(refused.error)));
        assert_eq!(frame.guard_id, 21);

        assert_eq!(io.pending(), 0);
        assert_eq!(io.unreaped_count(), 0);
    }
}

#[test]
fn validation_refusals_return_continuation_and_buffer_without_dropping() {
    let io = AsyncIo::open().unwrap();

    // Empty read buffer.
    let (then, dropped) = tracked_io_then(30);
    let refused = io
        .read(dummy_file(), 0, IoBuf::default(), then)
        .unwrap_err();
    assert!(!dropped.load(Ordering::Acquire));
    assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
    assert!(refused.buf.bytes.is_empty());
    drop(refused);
    assert!(dropped.load(Ordering::Acquire));

    // Bad `ReadOptions::piece` on `read_with`.
    for bad in [0, MAX_PIECE + 1] {
        let (then, dropped) = tracked_io_then(31);
        let refused = io
            .read_with(
                dummy_file(),
                0,
                IoBuf {
                    bytes: vec![1, 2, 3],
                    filled: 0,
                },
                ReadOptions::with_piece(bad),
                then,
            )
            .unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        assert_eq!(refused.buf.bytes, vec![1, 2, 3]);
        drop(refused);
    }

    // Empty region on `read_into` and bad piece on `read_into_with`.
    let (mem, mem_dropped) = OwnedMemory::new(32, Vec::new());
    let (then, then_dropped) = tracked_owned_then(32);
    let refused = io.read_into(dummy_file(), 0, mem, then).unwrap_err();
    assert!(!mem_dropped.load(Ordering::Acquire));
    assert!(!then_dropped.load(Ordering::Acquire));
    assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
    assert_eq!(refused.buf.tag, 32);
    drop(refused);
    assert!(mem_dropped.load(Ordering::Acquire));
    assert!(then_dropped.load(Ordering::Acquire));

    let (mem, mem_dropped) = OwnedMemory::new(33, vec![42; 8]);
    let (then, then_dropped) = tracked_owned_then(33);
    let refused = io
        .read_into_with(dummy_file(), 0, mem, ReadOptions::with_piece(0), then)
        .unwrap_err();
    assert!(!mem_dropped.load(Ordering::Acquire));
    assert!(!then_dropped.load(Ordering::Acquire));
    assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
    assert_eq!(refused.buf.tag, 33);
    assert_eq!(refused.buf.bytes, vec![42; 8]);
    drop(refused);

    // Zero-filled and over-filled `write`.
    for filled in [0, 5] {
        let (then, dropped) = tracked_io_then(34);
        let refused = io
            .write(
                dummy_file(),
                0,
                IoBuf {
                    bytes: vec![1, 2, 3],
                    filled,
                },
                then,
            )
            .unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        assert_eq!(refused.buf.bytes, vec![1, 2, 3]);
        assert_eq!(refused.buf.filled, filled);
        drop(refused);
    }

    // Empty region and overflowing `offset + len` on `write_from`.
    let (mem, mem_dropped) = OwnedMemory::new(340, Vec::new());
    let (then, then_dropped) = tracked_owned_then(340);
    let refused = io.write_from(dummy_file(), 0, mem, then).unwrap_err();
    assert!(!mem_dropped.load(Ordering::Acquire));
    assert!(!then_dropped.load(Ordering::Acquire));
    assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
    assert_eq!(refused.buf.tag, 340);
    drop(refused);
    assert!(mem_dropped.load(Ordering::Acquire));
    assert!(then_dropped.load(Ordering::Acquire));

    for (offset, len) in [(u64::MAX - 10, 32usize), (u64::MAX, 1usize)] {
        let (mem, mem_dropped) = OwnedMemory::new(341, vec![0x5A; len]);
        let (then, then_dropped) = tracked_owned_then(341);
        let refused = io.write_from(dummy_file(), offset, mem, then).unwrap_err();
        assert!(!mem_dropped.load(Ordering::Acquire));
        assert!(!then_dropped.load(Ordering::Acquire));
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        let msg = refused.error.to_string();
        assert!(msg.contains(&offset.to_string()), "{msg}");
        assert!(msg.contains(&len.to_string()), "{msg}");
        assert_eq!(refused.buf.tag, 341);
        assert_eq!(refused.buf.bytes, vec![0x5A; len]);
        drop(refused);
        assert!(mem_dropped.load(Ordering::Acquire));
        assert!(then_dropped.load(Ordering::Acquire));
    }

    // Over-filled `send`, `send_with`, `send_to`.
    let (then, dropped) = tracked_io_then(35);
    let refused = io
        .send(
            dummy_sock(),
            IoBuf {
                bytes: vec![1],
                filled: 2,
            },
            then,
        )
        .unwrap_err();
    assert!(!dropped.load(Ordering::Acquire));
    assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
    drop(refused);

    let (then, dropped) = tracked_io_then(36);
    let refused = io
        .send_with(
            dummy_sock(),
            IoBuf {
                bytes: vec![1],
                filled: 2,
            },
            OpOptions::default(),
            then,
        )
        .unwrap_err();
    assert!(!dropped.load(Ordering::Acquire));
    assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
    drop(refused);

    let (then, dropped) = tracked_io_then(37);
    let refused = io
        .send_to(
            dummy_sock(),
            loopback(),
            IoBuf {
                bytes: vec![1],
                filled: 2,
            },
            then,
        )
        .unwrap_err();
    assert!(!dropped.load(Ordering::Acquire));
    assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
    drop(refused);

    // `open_path` with neither read nor write.
    let (then, dropped) = tracked_res_then(38);
    let refused = io
        .open_path(
            Path::new("x"),
            OpenSpec {
                read: false,
                write: false,
                ..OpenSpec::default()
            },
            then,
        )
        .unwrap_err();
    assert!(!dropped.load(Ordering::Acquire));
    assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
    drop(refused);

    // `truncate` with `len > i64::MAX as u64` refuses at entry and names the rejected value.
    for bad_len in [i64::MAX as u64 + 1, u64::MAX] {
        let (then, dropped) = tracked_res_then(39);
        let refused = io.truncate(dummy_file(), bad_len, then).unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        assert!(
            refused.error.to_string().contains(&bad_len.to_string()),
            "error should name rejected value {bad_len}, got: {}",
            refused.error
        );
        let frame = downcast_recovered((refused.then)(Err(refused.error)));
        assert_eq!(frame.guard_id, 39);
        assert_eq!(frame.error_kind, io::ErrorKind::InvalidInput);
    }

    // `unlink` with an interior NUL byte refuses at entry without dropping `then`.
    let (then, dropped) = tracked_res_then(40);
    let refused = io.unlink(Path::new("bad\0path"), then).unwrap_err();
    assert!(!dropped.load(Ordering::Acquire));
    assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
    let frame = downcast_recovered((refused.then)(Err(refused.error)));
    assert_eq!(frame.guard_id, 40);
    assert_eq!(frame.error_kind, io::ErrorKind::InvalidInput);

    // `rename_durable` with an interior NUL byte in `from` or `to`.
    for (id, from, to, expected_fragment) in [
        (41, Path::new("bad\0from"), Path::new("ok_to"), "bad\\0from"),
        (42, Path::new("ok_from"), Path::new("bad\0to"), "bad\\0to"),
    ] {
        let (then, dropped) = tracked_res_then(id);
        let refused = io.rename_durable(from, to, then).unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        assert!(
            refused.error.to_string().contains(expected_fragment),
            "refusal message must name the rejected path, got: {}",
            refused.error
        );
        let frame = downcast_recovered((refused.then)(Err(refused.error)));
        assert_eq!(frame.guard_id, id);
        assert_eq!(frame.error_kind, io::ErrorKind::InvalidInput);
        assert!(dropped.load(Ordering::Acquire));
    }
    assert_eq!(io.pending(), 0);
    assert_eq!(io.unreaped_count(), 0);
}

#[cfg(any(target_os = "linux", target_os = "android"))]
#[test]
fn engine_refusals_on_uring_and_positional_return_continuation_without_dropping() {
    for io in all_backends() {
        // Engine-level NUL byte rejection in `Uring::kind` / `positional::kind`.
        let (then, dropped) = tracked_res_then(50);
        let refused = io
            .open_path(Path::new("bad\0path"), OpenSpec::default(), then)
            .unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        assert_eq!(io.pending(), 0);
        assert_eq!(io.unreaped_count(), 0);
        let frame = downcast_recovered((refused.then)(Err(refused.error)));
        assert_eq!(frame.guard_id, 50);
        assert_eq!(frame.error_kind, io::ErrorKind::InvalidInput);

        let (then, dropped) = tracked_res_then(51);
        let refused = io
            .open_file(Path::new("bad\0path"), libc::O_RDONLY, 0, then)
            .unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        assert_eq!(io.pending(), 0);
        assert_eq!(io.unreaped_count(), 0);
        drop(refused);

        let (then, dropped) = tracked_res_then(52);
        let refused = io
            .rename(Path::new("a"), Path::new("b\0c"), then)
            .unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        assert_eq!(io.pending(), 0);
        assert_eq!(io.unreaped_count(), 0);
        drop(refused);

        let (then, dropped) = tracked_res_then(53);
        let refused = io.unlink(Path::new("bad\0path"), then).unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        assert_eq!(io.pending(), 0);
        assert_eq!(io.unreaped_count(), 0);
        drop(refused);
    }
}

#[test]
fn question_mark_converts_refused_into_io_error() {
    fn try_read(io: &AsyncIo) -> io::Result<()> {
        let (then, _) = tracked_io_then(60);
        io.read(dummy_file(), 0, IoBuf::default(), then)?;
        Ok(())
    }
    fn try_connect(io: &AsyncIo) -> io::Result<OpId> {
        let (then, _) = tracked_res_then(61);
        let id = io.connect_with(dummy_sock(), loopback(), OpOptions::default(), then)?;
        Ok(id)
    }
    let io = AsyncIo::open().unwrap();
    let err = try_read(&io).unwrap_err();
    assert_eq!(err.kind(), io::ErrorKind::InvalidInput);
    io.complete();
    let err = try_connect(&io).unwrap_err();
    assert_eq!(err.kind(), io::ErrorKind::Other);
    assert!(err.to_string().contains("complete"));
    assert_eq!(io.pending(), 0);
}

#[test]
fn offset_overflow_refuses_reads_and_writes_at_entry_and_allows_u64_max_boundary() {
    let overflow_cases = [(u64::MAX - 10, 32usize), (u64::MAX, 1usize)];

    for io in all_backends() {
        for (offset, len) in overflow_cases {
            // `read`
            let (then, dropped) = tracked_io_then(100);
            let refused = io
                .read(
                    dummy_file(),
                    offset,
                    IoBuf {
                        bytes: vec![0x5A; len],
                        filled: 0,
                    },
                    then,
                )
                .unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
            let msg = refused.error.to_string();
            assert!(msg.contains(&offset.to_string()), "msg={msg}");
            assert!(msg.contains(&len.to_string()), "msg={msg}");
            assert_eq!(refused.buf.bytes, vec![0x5A; len]);
            assert_eq!(io.pending(), 0);
            assert_eq!(io.unreaped_count(), 0);
            let frame = downcast_recovered((refused.then)(IoDone {
                buf: refused.buf,
                result: Err(refused.error),
            }));
            assert_eq!(frame.guard_id, 100);
            assert!(dropped.load(Ordering::Acquire));

            // `read_with`
            let (then, dropped) = tracked_io_then(101);
            let refused = io
                .read_with(
                    dummy_file(),
                    offset,
                    IoBuf {
                        bytes: vec![0x6B; len],
                        filled: 0,
                    },
                    ReadOptions::with_piece(16),
                    then,
                )
                .unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
            let msg = refused.error.to_string();
            assert!(msg.contains(&offset.to_string()), "msg={msg}");
            assert!(msg.contains(&len.to_string()), "msg={msg}");
            assert_eq!(refused.buf.bytes, vec![0x6B; len]);
            assert_eq!(io.pending(), 0);
            assert_eq!(io.unreaped_count(), 0);
            drop(refused);
            assert!(dropped.load(Ordering::Acquire));

            // `read_into`
            let (mem, mem_dropped) = OwnedMemory::new(102, vec![0x7C; len]);
            let (then, then_dropped) = tracked_owned_then(102);
            let refused = io.read_into(dummy_file(), offset, mem, then).unwrap_err();
            assert!(!mem_dropped.load(Ordering::Acquire));
            assert!(!then_dropped.load(Ordering::Acquire));
            assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
            let msg = refused.error.to_string();
            assert!(msg.contains(&offset.to_string()), "msg={msg}");
            assert!(msg.contains(&len.to_string()), "msg={msg}");
            assert_eq!(refused.buf.tag, 102);
            assert_eq!(refused.buf.bytes, vec![0x7C; len]);
            assert_eq!(io.pending(), 0);
            assert_eq!(io.unreaped_count(), 0);
            drop(refused);
            assert!(mem_dropped.load(Ordering::Acquire));
            assert!(then_dropped.load(Ordering::Acquire));

            // `read_into_with`
            let (mem, mem_dropped) = OwnedMemory::new(103, vec![0x8D; len]);
            let (then, then_dropped) = tracked_owned_then(103);
            let refused = io
                .read_into_with(dummy_file(), offset, mem, ReadOptions::with_piece(16), then)
                .unwrap_err();
            assert!(!mem_dropped.load(Ordering::Acquire));
            assert!(!then_dropped.load(Ordering::Acquire));
            assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
            let msg = refused.error.to_string();
            assert!(msg.contains(&offset.to_string()), "msg={msg}");
            assert!(msg.contains(&len.to_string()), "msg={msg}");
            assert_eq!(refused.buf.tag, 103);
            assert_eq!(refused.buf.bytes, vec![0x8D; len]);
            assert_eq!(io.pending(), 0);
            assert_eq!(io.unreaped_count(), 0);
            drop(refused);
            assert!(mem_dropped.load(Ordering::Acquire));
            assert!(then_dropped.load(Ordering::Acquire));

            // `write`
            let (then, dropped) = tracked_io_then(104);
            let refused = io
                .write(
                    dummy_file(),
                    offset,
                    IoBuf {
                        bytes: vec![0x9E; len],
                        filled: len,
                    },
                    then,
                )
                .unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
            let msg = refused.error.to_string();
            assert!(msg.contains(&offset.to_string()), "msg={msg}");
            assert!(msg.contains(&len.to_string()), "msg={msg}");
            assert_eq!(refused.buf.bytes, vec![0x9E; len]);
            assert_eq!(refused.buf.filled, len);
            assert_eq!(io.pending(), 0);
            assert_eq!(io.unreaped_count(), 0);
            drop(refused);
            assert!(dropped.load(Ordering::Acquire));
        }

        // On a completed source, overflowing (offset, len) is still refused at entry with
        // `InvalidInput`, while the exact boundary `offset + len == u64::MAX` passes entry
        // validation and reaches `submit` (refused as complete with `ErrorKind::Other`).
        io.complete();

        for len in [1usize, 32usize] {
            let boundary = u64::MAX - len as u64;

            let (then, dropped) = tracked_io_then(110);
            let refused = io
                .read(
                    dummy_file(),
                    boundary,
                    IoBuf {
                        bytes: vec![1; len],
                        filled: 0,
                    },
                    then,
                )
                .unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            assert_eq!(refused.error.kind(), io::ErrorKind::Other);
            drop(refused);

            let (then, dropped) = tracked_io_then(111);
            let refused = io
                .read_with(
                    dummy_file(),
                    boundary,
                    IoBuf {
                        bytes: vec![2; len],
                        filled: 0,
                    },
                    ReadOptions::with_piece(16),
                    then,
                )
                .unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            assert_eq!(refused.error.kind(), io::ErrorKind::Other);
            drop(refused);

            let (mem, mem_dropped) = OwnedMemory::new(112, vec![3; len]);
            let (then, then_dropped) = tracked_owned_then(112);
            let refused = io.read_into(dummy_file(), boundary, mem, then).unwrap_err();
            assert!(!mem_dropped.load(Ordering::Acquire));
            assert!(!then_dropped.load(Ordering::Acquire));
            assert_eq!(refused.error.kind(), io::ErrorKind::Other);
            drop(refused);

            let (mem, mem_dropped) = OwnedMemory::new(113, vec![4; len]);
            let (then, then_dropped) = tracked_owned_then(113);
            let refused = io
                .read_into_with(
                    dummy_file(),
                    boundary,
                    mem,
                    ReadOptions::with_piece(16),
                    then,
                )
                .unwrap_err();
            assert!(!mem_dropped.load(Ordering::Acquire));
            assert!(!then_dropped.load(Ordering::Acquire));
            assert_eq!(refused.error.kind(), io::ErrorKind::Other);
            drop(refused);

            let (then, dropped) = tracked_io_then(114);
            let refused = io
                .write(
                    dummy_file(),
                    boundary,
                    IoBuf {
                        bytes: vec![5; len],
                        filled: len,
                    },
                    then,
                )
                .unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            assert_eq!(refused.error.kind(), io::ErrorKind::Other);
            drop(refused);
        }

        // `write` checks `buf.filled`, not `buf.bytes.len()`: `offset + filled == u64::MAX`
        // passes entry validation even if `offset + bytes.len()` would wrap.
        let (then, dropped) = tracked_io_then(115);
        let refused = io
            .write(
                dummy_file(),
                u64::MAX - 10,
                IoBuf {
                    bytes: vec![6; 32],
                    filled: 10,
                },
                then,
            )
            .unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        assert_eq!(refused.error.kind(), io::ErrorKind::Other);
        drop(refused);
    }
}

#[test]
fn dir_ops_refuse_interior_nul_and_completed_source_with_then_untouched() {
    let nul_path = Path::new("dir\0entry");
    let expected_path = format!("{nul_path:?}");
    for io in all_backends() {
        // Interior NUL is refused at entry for directory methods.
        let (then, dropped) = tracked_res_then::<Vec<DirEntry>>(70);
        let refused = io.list(nul_path, then).unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        assert!(
            refused.error.to_string().contains(&expected_path),
            "expected error to name rejected path {expected_path}, got: {}",
            refused.error
        );
        let frame = downcast_recovered((refused.then)(Err(refused.error)));
        assert_eq!(frame.guard_id, 70);
        assert_eq!(frame.error_kind, io::ErrorKind::InvalidInput);

        let (then, dropped) = tracked_res_then::<()>(71);
        let refused = io.create_dir(nul_path, then).unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        assert!(
            refused.error.to_string().contains(&expected_path),
            "expected error to name rejected path {expected_path}, got: {}",
            refused.error
        );
        let frame = downcast_recovered((refused.then)(Err(refused.error)));
        assert_eq!(frame.guard_id, 71);
        assert_eq!(frame.error_kind, io::ErrorKind::InvalidInput);

        let (then, dropped) = tracked_res_then::<()>(78);
        let refused = io.remove_dir(nul_path, then).unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        assert!(
            refused.error.to_string().contains(&expected_path),
            "expected error to name rejected path {expected_path}, got: {}",
            refused.error
        );
        let frame = downcast_recovered((refused.then)(Err(refused.error)));
        assert_eq!(frame.guard_id, 78);
        assert_eq!(frame.error_kind, io::ErrorKind::InvalidInput);

        let (then, dropped) = tracked_res_then::<()>(76);
        let refused = io.create_dir_mode(nul_path, 0o700, then).unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        assert!(
            refused.error.to_string().contains(&expected_path),
            "expected error to name rejected path {expected_path}, got: {}",
            refused.error
        );
        let frame = downcast_recovered((refused.then)(Err(refused.error)));
        assert_eq!(frame.guard_id, 76);
        assert_eq!(frame.error_kind, io::ErrorKind::InvalidInput);

        let (then, dropped) = tracked_res_then::<()>(72);
        let refused = io.create_dir_all(nul_path, then).unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        assert!(
            refused.error.to_string().contains(&expected_path),
            "expected error to name rejected path {expected_path}, got: {}",
            refused.error
        );
        let frame = downcast_recovered((refused.then)(Err(refused.error)));
        assert_eq!(frame.guard_id, 72);
        assert_eq!(frame.error_kind, io::ErrorKind::InvalidInput);

        assert_eq!(io.pending(), 0);
        assert_eq!(io.unreaped_count(), 0);

        // A completed AsyncIo refuses directory methods with `then` untouched.
        io.complete();

        let (then, dropped) = tracked_res_then::<Vec<DirEntry>>(73);
        let refused = io.list(Path::new("."), then).unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        let frame = downcast_recovered((refused.then)(Err(refused.error)));
        assert_eq!(frame.guard_id, 73);

        let (then, dropped) = tracked_res_then::<()>(74);
        let refused = io.create_dir(Path::new("some_dir"), then).unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        let frame = downcast_recovered((refused.then)(Err(refused.error)));
        assert_eq!(frame.guard_id, 74);

        let (then, dropped) = tracked_res_then::<()>(79);
        let refused = io.remove_dir(Path::new("some_dir"), then).unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        let frame = downcast_recovered((refused.then)(Err(refused.error)));
        assert_eq!(frame.guard_id, 79);

        let (then, dropped) = tracked_res_then::<()>(77);
        let refused = io
            .create_dir_mode(Path::new("some_dir"), 0o700, then)
            .unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        let frame = downcast_recovered((refused.then)(Err(refused.error)));
        assert_eq!(frame.guard_id, 77);

        let (then, dropped) = tracked_res_then::<()>(75);
        let refused = io.create_dir_all(Path::new("some/dir"), then).unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        let frame = downcast_recovered((refused.then)(Err(refused.error)));
        assert_eq!(frame.guard_id, 75);

        assert_eq!(io.pending(), 0);
        assert_eq!(io.unreaped_count(), 0);
    }
}

#[test]
fn dir_list_continuation_panic_is_contained_and_counted() {
    for io in all_backends() {
        io.list(
            Path::new("."),
            Box::new(|_res| panic!("list continuation panic")),
        )
        .unwrap();
        let deadline = std::time::Instant::now() + Duration::from_secs(10);
        while io.pending() > 0 {
            assert!(
                std::time::Instant::now() < deadline,
                "list did not complete"
            );
            io.reap();
            io.pull(
                &mut |_| panic!("lost frame must not be handed out"),
                &mut |_| false,
                u64::MAX,
            );
        }
        assert_eq!(io.panicked(), 1);
        assert_eq!(io.pending(), 0);
    }
}

#[test]
fn io_frame_conclude_delivers_all_outcome_kinds_and_contains_panics() {
    use super::{
        IoDoneVectored, IoFrame, OwnedSlice, OwnedSock, VectoredBuf, conclude, is_lost, take_lost,
    };
    use bytes::Bytes;

    struct CaptureFrame<O> {
        tag: u64,
        outcome: Option<O>,
    }
    impl<O: Send + 'static> Frame for CaptureFrame<O> {}
    impl<O: Send + 'static> IoFrame<O> for CaptureFrame<O> {
        fn complete_io(&mut self, header: &mut FrameHeader, outcome: O) {
            assert_eq!(header.id_hash(), self.tag);
            self.outcome = Some(outcome);
        }
    }

    // IoDone with fills = true (recv path).
    let frame = TypedFrame::new(
        FrameHeader::new(11),
        CaptureFrame::<IoDone> {
            tag: 11,
            outcome: None,
        },
    );
    let out = conclude(
        IoBuf {
            bytes: vec![0xAA; 8],
            filled: 0,
        }
        .into(),
        Then::io_frame(frame),
        true,
        Ok(5),
    );
    let typed = out
        .downcast::<CaptureFrame<IoDone>>()
        .expect("IoDone frame");
    let done = typed.into_inner().1.outcome.expect("outcome stored");
    assert_eq!(done.result.unwrap(), 5);
    assert_eq!(done.buf.filled, 5);
    assert_eq!(done.buf.bytes.len(), 8);

    // IoDoneVectored.
    let mut vbuf = VectoredBuf::new();
    vbuf.push(OwnedSlice::from_bytes(Bytes::from_static(b"abc")))
        .unwrap();
    vbuf.push(OwnedSlice::from_bytes(Bytes::from_static(b"defg")))
        .unwrap();
    let frame = TypedFrame::new(
        FrameHeader::new(22),
        CaptureFrame::<IoDoneVectored> {
            tag: 22,
            outcome: None,
        },
    );
    let out = conclude(vbuf.into(), Then::vectored_frame(frame), false, Ok(7));
    let typed = out
        .downcast::<CaptureFrame<IoDoneVectored>>()
        .expect("IoDoneVectored frame");
    let done = typed.into_inner().1.outcome.expect("outcome stored");
    assert_eq!(done.result.unwrap(), 7);
    assert_eq!(done.buf.len(), 2);
    assert_eq!(done.buf.total_bytes(), 7);

    // io::Result<OwnedSock> (error path, no fake fd closed).
    let frame = TypedFrame::new(
        FrameHeader::new(33),
        CaptureFrame::<io::Result<OwnedSock>> {
            tag: 33,
            outcome: None,
        },
    );
    let out = conclude(
        IoBuf::default().into(),
        Then::sock_frame(frame),
        false,
        Err(io::Error::from(io::ErrorKind::ConnectionAborted)),
    );
    let typed = out
        .downcast::<CaptureFrame<io::Result<OwnedSock>>>()
        .expect("sock frame");
    let err = typed
        .into_inner()
        .1
        .outcome
        .expect("outcome stored")
        .unwrap_err();
    assert_eq!(err.kind(), io::ErrorKind::ConnectionAborted);

    // io::Result<()>.
    let frame = TypedFrame::new(
        FrameHeader::new(44),
        CaptureFrame::<io::Result<()>> {
            tag: 44,
            outcome: None,
        },
    );
    let out = conclude(
        IoBuf::default().into(),
        Then::unit_frame(frame),
        false,
        Ok(0),
    );
    let typed = out
        .downcast::<CaptureFrame<io::Result<()>>>()
        .expect("unit frame");
    assert!(
        typed
            .into_inner()
            .1
            .outcome
            .expect("outcome stored")
            .is_ok()
    );

    // Panicking complete_io is contained as a Lost frame.
    struct PanicIoFrame;
    impl Frame for PanicIoFrame {}
    impl IoFrame<io::Result<()>> for PanicIoFrame {
        fn complete_io(&mut self, _header: &mut FrameHeader, _outcome: io::Result<()>) {
            panic!("boom inside complete_io");
        }
    }
    take_lost();
    let out = conclude(
        IoBuf::default().into(),
        Then::unit_frame(TypedFrame::new(FrameHeader::new(55), PanicIoFrame)),
        false,
        Ok(0),
    );
    assert!(is_lost(&out));
    assert_eq!(take_lost(), 1);
}

#[test]
fn io_frame_and_vectored_refusals_return_exact_frame_and_buf_untouched() {
    use super::{IoDoneVectored, IoFrame, OwnedSlice, OwnedSock, VectoredBuf};
    use bytes::Bytes;

    struct TagIoFrame<O> {
        token: u64,
        called: Arc<AtomicBool>,
        _marker: std::marker::PhantomData<O>,
    }
    impl<O: Send + 'static> Frame for TagIoFrame<O> {}
    impl<O: Send + 'static> IoFrame<O> for TagIoFrame<O> {
        fn complete_io(&mut self, _header: &mut FrameHeader, _outcome: O) {
            self.called.store(true, Ordering::Release);
        }
    }
    fn mk_frame<O: Send + 'static>(token: u64) -> (TypedFrame<TagIoFrame<O>>, Arc<AtomicBool>) {
        let called = Arc::new(AtomicBool::new(false));
        let frame = TypedFrame::new(
            FrameHeader::new(token),
            TagIoFrame {
                token,
                called: called.clone(),
                _marker: std::marker::PhantomData,
            },
        );
        (frame, called)
    }

    let addr = SocketAddr::V4(SocketAddrV4::new(Ipv4Addr::LOCALHOST, 9));

    for io in all_backends() {
        // Empty VectoredBuf refused at entry for both closure and frame variants.
        let called = Arc::new(AtomicBool::new(false));
        let c = called.clone();
        let refused = io
            .send_vectored_with(
                dummy_sock(),
                VectoredBuf::new(),
                OpOptions::default(),
                Box::new(move |_| {
                    c.store(true, Ordering::Release);
                    unreachable!()
                }),
            )
            .unwrap_err();
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        assert!(refused.buf.is_empty());
        assert!(!called.load(Ordering::Acquire));

        let (frame, fcalled) = mk_frame::<IoDoneVectored>(101);
        let refused = io
            .send_vectored_frame_with(
                dummy_sock(),
                VectoredBuf::new(),
                OpOptions::default(),
                frame,
            )
            .unwrap_err();
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        assert!(refused.buf.is_empty());
        assert_eq!(refused.then.header().id_hash(), 101);
        assert_eq!(refused.then.into_inner().1.token, 101);
        assert!(!fcalled.load(Ordering::Acquire));

        // Total length > MAX_PIECE refused at entry using 64 clones of one 34 MiB Bytes.
        let chunk = Bytes::from(vec![0x5A; 34 * 1024 * 1024]);
        let mut oversized = VectoredBuf::new();
        for _ in 0..super::MAX_IO_SLICES {
            oversized
                .push(OwnedSlice::from_bytes(chunk.clone()))
                .unwrap();
        }
        assert!(oversized.total_bytes() > MAX_PIECE);
        let (frame, fcalled) = mk_frame::<IoDoneVectored>(102);
        let refused = io
            .send_vectored_frame_with(dummy_sock(), oversized, OpOptions::default(), frame)
            .unwrap_err();
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        assert!(refused.error.to_string().contains(&MAX_PIECE.to_string()));
        assert_eq!(refused.buf.len(), super::MAX_IO_SLICES);
        assert_eq!(refused.then.into_inner().1.token, 102);
        assert!(!fcalled.load(Ordering::Acquire));

        // send_frame_with refuses filled > bytes.len() at entry.
        let (frame, fcalled) = mk_frame::<IoDone>(103);
        let refused = io
            .send_frame_with(
                dummy_sock(),
                IoBuf {
                    bytes: vec![1, 2, 3],
                    filled: 4,
                },
                OpOptions::default(),
                frame,
            )
            .unwrap_err();
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        assert_eq!(refused.buf.bytes, vec![1, 2, 3]);
        assert_eq!(refused.buf.filled, 4);
        assert_eq!(refused.then.into_inner().1.token, 103);
        assert!(!fcalled.load(Ordering::Acquire));

        // Completed source refuses every *_frame_with and send_vectored_with untouched.
        io.complete();

        let (frame, fcalled) = mk_frame::<IoDone>(201);
        let refused = io
            .recv_frame_with(
                dummy_sock(),
                IoBuf {
                    bytes: vec![0; 16],
                    filled: 0,
                },
                OpOptions::default(),
                frame,
            )
            .unwrap_err();
        assert_eq!(refused.error.kind(), io::ErrorKind::Other);
        assert_eq!(refused.buf.bytes.len(), 16);
        assert_eq!(refused.then.into_inner().1.token, 201);
        assert!(!fcalled.load(Ordering::Acquire));

        let (frame, fcalled) = mk_frame::<IoDone>(202);
        let refused = io
            .send_frame_with(
                dummy_sock(),
                IoBuf {
                    bytes: vec![9; 4],
                    filled: 4,
                },
                OpOptions::default(),
                frame,
            )
            .unwrap_err();
        assert_eq!(refused.error.kind(), io::ErrorKind::Other);
        assert_eq!(refused.buf.bytes, vec![9; 4]);
        assert_eq!(refused.then.into_inner().1.token, 202);
        assert!(!fcalled.load(Ordering::Acquire));

        let mut small = VectoredBuf::new();
        small
            .push(OwnedSlice::from_bytes(Bytes::from_static(b"hi")))
            .unwrap();
        let (frame, fcalled) = mk_frame::<IoDoneVectored>(203);
        let refused = io
            .send_vectored_frame_with(dummy_sock(), small, OpOptions::default(), frame)
            .unwrap_err();
        assert_eq!(refused.error.kind(), io::ErrorKind::Other);
        assert_eq!(refused.buf.get(0), Some(b"hi".as_slice()));
        assert_eq!(refused.then.into_inner().1.token, 203);
        assert!(!fcalled.load(Ordering::Acquire));

        let (frame, fcalled) = mk_frame::<io::Result<OwnedSock>>(204);
        let refused = io
            .accept_frame_with(dummy_sock(), OpOptions::default(), frame)
            .unwrap_err();
        assert_eq!(refused.error.kind(), io::ErrorKind::Other);
        assert_eq!(refused.then.into_inner().1.token, 204);
        assert!(!fcalled.load(Ordering::Acquire));

        let (frame, fcalled) = mk_frame::<io::Result<()>>(205);
        let refused = io
            .connect_frame_with(dummy_sock(), addr, OpOptions::default(), frame)
            .unwrap_err();
        assert_eq!(refused.error.kind(), io::ErrorKind::Other);
        assert_eq!(refused.then.into_inner().1.token, 205);
        assert!(!fcalled.load(Ordering::Acquire));

        assert_eq!(io.pending(), 0);
        assert_eq!(io.unreaped_count(), 0);
    }
}

#[test]
fn poll_pacing_options_wire_into_key_pacing_deterministically() {
    use euhedral_core::generics::KeyPacing;

    let default_io = AsyncIo::open().expect("open default AsyncIo");
    let default_pacing = default_io
        .first_pacing()
        .expect("default AsyncIo uses KeyPacing");
    assert_eq!(default_pacing.base_window(), KeyPacing::BASE_WINDOW);
    assert_eq!(default_pacing.max_window(), KeyPacing::MAX_WINDOW);

    let unpaced_io = AsyncIo::open_with_options(AsyncIoOptions {
        poll_pacing_base: Duration::ZERO,
        poll_pacing_max: Duration::ZERO,
        ..AsyncIoOptions::default()
    })
    .expect("open unpaced AsyncIo");
    assert!(unpaced_io.first_pacing().is_none());

    let custom_base = Duration::from_micros(7);
    let custom_max = Duration::from_micros(77);
    let custom_io = AsyncIo::open_with_options(AsyncIoOptions {
        poll_pacing_base: custom_base,
        poll_pacing_max: custom_max,
        ..AsyncIoOptions::default()
    })
    .expect("open custom-paced AsyncIo");
    let custom_pacing = custom_io
        .first_pacing()
        .expect("custom non-zero windows enable KeyPacing");
    assert_eq!(custom_pacing.base_window(), custom_base);
    assert_eq!(custom_pacing.max_window(), custom_max);

    let equal = Duration::from_micros(25);
    let equal_io = AsyncIo::open_with_options(AsyncIoOptions {
        poll_pacing_base: equal,
        poll_pacing_max: equal,
        ..AsyncIoOptions::default()
    })
    .expect("open equal-window AsyncIo");
    let equal_pacing = equal_io
        .first_pacing()
        .expect("equal non-zero windows enable KeyPacing");
    assert_eq!(equal_pacing.base_window(), equal);
    assert_eq!(equal_pacing.max_window(), equal);
}
