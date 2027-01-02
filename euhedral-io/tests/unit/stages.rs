use std::collections::VecDeque;
use std::ffi::OsString;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, mpsc};
use std::time::Duration;

use bytes::Bytes;
use euhedral_core::config::{FragmentConfig, IdlePolicy, LatticeConfig};
use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::frames::{Failure, Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use euhedral_core::generics::{
    AbstractExecutor, KeyPacing, LatticeReceiver, LatticeSource, LatticeTerminal,
};
use euhedral_core::impls::{BaseCloneableObject, DefaultExecutor};
use euhedral_core::ingest::{DeadLetterHandle, DeadLetterReason, IngestSink, QueueIngestSink};
use euhedral_data_structures::sync::Callback;
use euhedral_graph::testing::StepClock;
use euhedral_graph::{Clock, Gate, HostFire, Timeline};

use super::{BlockingOpKind, DirectSubmitResult, FollowUpOp, IoQuantum, IoStageEngine};
use crate::transport::{
    BlockingStepResult, CancelBinder, CancelTable, CompletionTarget, DirectCompletion, DirectKind,
    IoTimeline, MultiPieceKind, PollEmit, PrimitiveOp, StepCompletion, StepOutcome, StepResultCell,
    SubmitPrimitiveError, Transport, WinPoolOpKind,
};
use crate::{
    AsyncIoOptions, Buf, Cancelled, DirEntry, DirEntryKind, IoBackend, IoBuf, IoDone,
    IoDoneVectored, LimitPassed, OpId, OpenSpec, OwnedSlice, Then, VectoredBuf,
};

impl<T: Transport> IoStageEngine<T> {
    /// First partition's readiness pacing state, if pacing is enabled (test introspection).
    pub(crate) fn first_pacing(&self) -> Option<&KeyPacing> {
        self.shared
            .pacing
            .as_deref()
            .and_then(|slots| slots.first())
    }
}

struct ResultFrame<T> {
    value: Option<T>,
}

impl<T: Send + 'static> Frame for ResultFrame<T> {}

fn result_frame<T: Send + 'static>(id: u64, value: T) -> FrameBox {
    FrameBox::new(FrameHeader::new(id), ResultFrame { value: Some(value) })
}

fn take_result<T: Send + 'static>(frame: FrameBox) -> T {
    frame
        .downcast::<ResultFrame<T>>()
        .expect("ResultFrame")
        .into_inner()
        .1
        .value
        .expect("result present")
}

#[derive(Default)]
struct Receiver {
    frames: Mutex<VecDeque<FrameBox>>,
    completed: AtomicBool,
    on_complete_count: AtomicUsize,
}

impl Receiver {
    fn pop(&self) -> Option<FrameBox> {
        self.frames.lock().unwrap().pop_front()
    }

    fn take_all(&self) -> Vec<FrameBox> {
        self.frames.lock().unwrap().drain(..).collect()
    }

    fn len(&self) -> usize {
        self.frames.lock().unwrap().len()
    }

    fn is_completed(&self) -> bool {
        self.completed.load(Ordering::Acquire)
    }

    fn complete_calls(&self) -> usize {
        self.on_complete_count.load(Ordering::Acquire)
    }
}

impl LatticeTerminal for Receiver {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for Receiver {
    fn push(&self, frame: FrameBox) {
        self.frames.lock().unwrap().push_back(frame);
    }

    fn on_complete(&self) {
        self.completed.store(true, Ordering::Release);
        self.on_complete_count.fetch_add(1, Ordering::AcqRel);
    }

    fn on_error(&self, _error: Failure) {}
}

enum InFlight {
    Direct {
        op: PrimitiveOp,
        buf: Buf,
        direct: DirectCompletion,
    },
    Stepped {
        op: PrimitiveOp,
        buf: Buf,
        slot: Arc<StepResultCell>,
        gate: Gate,
    },
    Host {
        op: PrimitiveOp,
        buf: Buf,
        slot: Arc<StepResultCell>,
        fire: HostFire,
    },
}

struct FakeTransport {
    timeline: Arc<IoTimeline>,
    next_id: AtomicU64,
    /// Number of upcoming `try_submit_primitive` calls that must answer `Busy`.
    busy_count: AtomicUsize,
    /// Pending submissions accepted by `try_submit_primitive` waiting for scripted completion.
    in_flight: Mutex<VecDeque<InFlight>>,
    /// Direct completions already queued for `poll_partition`.
    ready_direct: Mutex<VecDeque<(Buf, DirectCompletion, io::Result<StepOutcome>)>>,
    /// Stepped completions queued for `poll_partition` to deliver via `slot` + `gate.release()`.
    ready_stepped: Mutex<VecDeque<(Arc<StepResultCell>, Gate, StepCompletion)>>,
    /// Scripted responses for `execute_blocking_step`.
    blocking_results: Mutex<VecDeque<BlockingStepResult>>,
    /// Recorded log of primitive operations submitted or run synchronously.
    log: Mutex<Vec<String>>,
    /// Limits passed to each accepted `try_submit_primitive` call.
    submitted_limits: Mutex<Vec<Option<Duration>>>,
    /// Transport `OpId`s assigned to each accepted `try_submit_primitive` call.
    submitted_ids: Mutex<Vec<OpId>>,
    /// Optional one-shot hook invoked right before `binder.bind(id)` to test concurrent cancel races.
    on_before_bind: Mutex<Option<Box<dyn FnOnce() + Send>>>,
    /// Transport `OpId`s passed to `Transport::cancel`.
    cancelled: Mutex<Vec<OpId>>,
    /// Fds closed (either through `CloseFd` primitive or synchronous `execute_blocking_step`).
    closed_fds: Mutex<Vec<usize>>,
    /// Number of `poll_partition` invocations.
    poll_calls: AtomicUsize,
    /// Whether this fake uses `execute_blocking_step` for multi-step filesystem workflows.
    blocking_fs: AtomicBool,
    /// Whether `Transport::needs_host_deadlines` returns true.
    host_deadlines: AtomicBool,
    /// When true, a raced `binder.bind(id)` returning `true` answers `CompletedError(Cancelled)`.
    fail_on_raced_bind: AtomicBool,
    /// Optional per-call direct completion batch cap in `poll_partition` (simulates IOCP/epoll batches).
    poll_batch_cap: AtomicU64,
    /// When true, `cancel(id)` immediately finishes the matching in-flight op with `Cancelled`.
    complete_on_cancel: AtomicBool,
}

impl FakeTransport {
    fn new() -> Arc<Self> {
        Arc::new(Self {
            timeline: Arc::new(IoTimeline::new("fake-ring-0")),
            next_id: AtomicU64::new(1),
            busy_count: AtomicUsize::new(0),
            in_flight: Mutex::new(VecDeque::new()),
            ready_direct: Mutex::new(VecDeque::new()),
            ready_stepped: Mutex::new(VecDeque::new()),
            blocking_results: Mutex::new(VecDeque::new()),
            log: Mutex::new(Vec::new()),
            submitted_limits: Mutex::new(Vec::new()),
            submitted_ids: Mutex::new(Vec::new()),
            on_before_bind: Mutex::new(None),
            cancelled: Mutex::new(Vec::new()),
            closed_fds: Mutex::new(Vec::new()),
            poll_calls: AtomicUsize::new(0),
            blocking_fs: AtomicBool::new(false),
            host_deadlines: AtomicBool::new(false),
            fail_on_raced_bind: AtomicBool::new(false),
            poll_batch_cap: AtomicU64::new(u64::MAX),
            complete_on_cancel: AtomicBool::new(false),
        })
    }

    fn set_poll_batch_cap(&self, cap: u64) {
        self.poll_batch_cap.store(cap, Ordering::Release);
    }

    fn set_complete_on_cancel(&self, enabled: bool) {
        self.complete_on_cancel.store(enabled, Ordering::Release);
    }

    fn set_host_deadlines(&self, enabled: bool) {
        self.host_deadlines.store(enabled, Ordering::Release);
    }

    fn set_fail_on_raced_bind(&self, enabled: bool) {
        self.fail_on_raced_bind.store(enabled, Ordering::Release);
    }

    fn submitted_limits(&self) -> Vec<Option<Duration>> {
        self.submitted_limits.lock().unwrap().clone()
    }

    fn submitted_ids(&self) -> Vec<OpId> {
        self.submitted_ids.lock().unwrap().clone()
    }

    fn set_on_before_bind(&self, hook: impl FnOnce() + Send + 'static) {
        *self.on_before_bind.lock().unwrap() = Some(Box::new(hook));
    }

    fn cancelled_ids(&self) -> Vec<OpId> {
        self.cancelled.lock().unwrap().clone()
    }

    fn set_busy(&self, count: usize) {
        self.busy_count.store(count, Ordering::Release);
    }

    fn advance_timeline(&self, delta: u64) {
        self.timeline.advance(delta);
    }

    fn in_flight_len(&self) -> usize {
        self.in_flight.lock().unwrap().len()
    }

    fn log(&self) -> Vec<String> {
        self.log.lock().unwrap().clone()
    }

    fn closed_fds(&self) -> Vec<usize> {
        self.closed_fds.lock().unwrap().clone()
    }

    fn push_blocking(&self, result: BlockingStepResult) {
        self.blocking_results.lock().unwrap().push_back(result);
    }

    /// Moves the oldest in-flight direct op into `ready_direct` with `result`.
    fn complete_next_direct(&self, result: io::Result<StepOutcome>) {
        let item = self
            .in_flight
            .lock()
            .unwrap()
            .pop_front()
            .expect("expected in-flight direct op");
        let InFlight::Direct { buf, direct, .. } = item else {
            panic!("expected InFlight::Direct");
        };
        self.ready_direct
            .lock()
            .unwrap()
            .push_back((buf, direct, result));
    }

    /// Moves the oldest in-flight direct op into `ready_direct`, mutating its buffer first.
    fn complete_next_direct_with(
        &self,
        fill: impl FnOnce(&mut Buf),
        result: io::Result<StepOutcome>,
    ) {
        let item = self
            .in_flight
            .lock()
            .unwrap()
            .pop_front()
            .expect("expected in-flight direct op");
        let InFlight::Direct {
            mut buf, direct, ..
        } = item
        else {
            panic!("expected InFlight::Direct");
        };
        fill(&mut buf);
        self.ready_direct
            .lock()
            .unwrap()
            .push_back((buf, direct, result));
    }

    /// Moves the oldest in-flight stepped op into `ready_stepped` so `poll_partition` releases its
    /// gate and advances the timeline.
    fn complete_next_stepped(&self, result: io::Result<StepOutcome>) {
        self.complete_next_stepped_with(|_| {}, result);
    }

    fn complete_next_stepped_with(
        &self,
        fill: impl FnOnce(&mut Buf),
        result: io::Result<StepOutcome>,
    ) {
        let item = self
            .in_flight
            .lock()
            .unwrap()
            .pop_front()
            .expect("expected in-flight stepped op");
        let InFlight::Stepped {
            op,
            mut buf,
            slot,
            gate,
        } = item
        else {
            panic!("expected InFlight::Stepped");
        };
        if let PrimitiveOp::CloseFd { fd } = op
            && result.is_ok()
        {
            self.closed_fds.lock().unwrap().push(fd);
        }
        fill(&mut buf);
        self.ready_stepped.lock().unwrap().push_back((
            slot,
            gate,
            StepCompletion {
                buf: Some(buf),
                result,
            },
        ));
    }

    /// Fires the oldest in-flight `Host` op from outside the poller (simulating an OS thread-pool
    /// callback).
    fn fire_next_host(&self, result: io::Result<StepOutcome>) {
        let item = self
            .in_flight
            .lock()
            .unwrap()
            .pop_front()
            .expect("expected in-flight host op");
        let InFlight::Host {
            buf, slot, fire, ..
        } = item
        else {
            panic!("expected InFlight::Host");
        };
        slot.write(StepCompletion {
            buf: Some(buf),
            result,
        });
        fire.fire();
    }

    /// Drops the oldest in-flight `HostFire` without firing (simulating a panicking pool worker).
    fn drop_next_host_unfired(&self) {
        let item = self
            .in_flight
            .lock()
            .unwrap()
            .pop_front()
            .expect("expected in-flight host op");
        let InFlight::Host { fire, .. } = item else {
            panic!("expected InFlight::Host");
        };
        drop(fire);
    }

    /// Writes `result` into `slot` (including its `buf`) and then drops `HostFire` unfired.
    fn write_slot_and_drop_next_host_unfired(&self, result: io::Result<StepOutcome>) {
        let item = self
            .in_flight
            .lock()
            .unwrap()
            .pop_front()
            .expect("expected in-flight host op");
        let InFlight::Host {
            buf, slot, fire, ..
        } = item
        else {
            panic!("expected InFlight::Host");
        };
        slot.write(StepCompletion {
            buf: Some(buf),
            result,
        });
        drop(fire);
    }
}

fn display_path(path: &Path) -> String {
    path.to_string_lossy().replace('\\', "/")
}

fn op_label(op: &PrimitiveOp) -> String {
    match op {
        PrimitiveOp::ReadPiece {
            offset,
            buf_offset,
            len,
            ..
        } => format!("ReadPiece({offset},{buf_offset},{len})"),
        PrimitiveOp::WritePiece {
            offset,
            buf_offset,
            len,
            ..
        } => format!("WritePiece({offset},{buf_offset},{len})"),
        PrimitiveOp::SendPiece {
            buf_offset, len, ..
        } => format!("SendPiece({buf_offset},{len})"),
        PrimitiveOp::SendVectoredPiece {
            buf_offset, len, ..
        } => format!("SendVectoredPiece({buf_offset},{len})"),
        PrimitiveOp::OpenParentDir { path } => format!("OpenParentDir({})", display_path(path)),
        PrimitiveOp::Rename { from, to } => {
            format!("Rename({}->{})", display_path(from), display_path(to))
        }
        PrimitiveOp::SyncDir { dir_fd } => format!("SyncDir({dir_fd})"),
        PrimitiveOp::CloseFd { fd } => format!("CloseFd({fd})"),
        PrimitiveOp::Mkdir { path, .. } => format!("Mkdir({})", display_path(path)),
        PrimitiveOp::OpenDir { path } => format!("OpenDir({})", display_path(path)),
        PrimitiveOp::ReadDirChunk { dir_fd } => format!("ReadDirChunk({dir_fd})"),
        PrimitiveOp::JoinHandle { handle } => format!("JoinHandle({handle})"),
        PrimitiveOp::WinPoolOp { .. } => "WinPoolOp".to_owned(),
        PrimitiveOp::Open { path, .. } => format!("Open({})", display_path(path)),
        PrimitiveOp::Ftruncate { file, len } => format!("Ftruncate({file},{len})"),
        other => format!("{other:?}"),
    }
}

impl Transport for FakeTransport {
    fn backend(&self) -> IoBackend {
        IoBackend::IoUring
    }

    fn timelines(&self) -> Vec<Arc<dyn Timeline>> {
        vec![self.timeline.clone()]
    }

    fn uses_blocking_fs(&self) -> bool {
        self.blocking_fs.load(Ordering::Acquire)
    }

    fn needs_host_deadlines(&self) -> bool {
        self.host_deadlines.load(Ordering::Acquire)
    }

    fn try_submit_primitive<'a>(
        &self,
        op: PrimitiveOp,
        buf: Buf,
        limit: Option<Duration>,
        binder: Option<CancelBinder>,
        target: CompletionTarget<'a>,
    ) -> Result<OpId, SubmitPrimitiveError<'a>> {
        let busy = self.busy_count.load(Ordering::Acquire);
        if busy > 0 {
            self.busy_count.fetch_sub(1, Ordering::AcqRel);
            return Err(SubmitPrimitiveError::Busy { op, buf, target });
        }
        self.log.lock().unwrap().push(op_label(&op));
        self.submitted_limits.lock().unwrap().push(limit);
        let token = self.next_id.fetch_add(1, Ordering::Relaxed);
        let id = OpId::new(1, 0, token);
        self.submitted_ids.lock().unwrap().push(id);
        if let Some(hook) = self.on_before_bind.lock().unwrap().take() {
            hook();
        }
        let raced_cancel = binder.is_some_and(|b| b.bind(id));
        if raced_cancel && self.fail_on_raced_bind.load(Ordering::Acquire) {
            return Err(SubmitPrimitiveError::CompletedError {
                error: Cancelled::error(0),
                buf,
                target,
            });
        }
        let entry = match target {
            CompletionTarget::Direct(direct) => InFlight::Direct { op, buf, direct },
            CompletionTarget::Stepped { slot, gate } => InFlight::Stepped {
                op,
                buf,
                slot,
                gate: gate.take(),
            },
            CompletionTarget::Host { slot, fire } => InFlight::Host {
                op,
                buf,
                slot,
                fire,
            },
        };
        self.in_flight.lock().unwrap().push_back(entry);
        if raced_cancel {
            self.cancel(id);
        }
        Ok(id)
    }

    fn cancel(&self, id: OpId) {
        self.cancelled.lock().unwrap().push(id);
        if self.complete_on_cancel.load(Ordering::Acquire)
            && let Some(item) = self.in_flight.lock().unwrap().pop_front()
        {
            match item {
                InFlight::Direct { buf, direct, .. } => {
                    self.ready_direct.lock().unwrap().push_back((
                        buf,
                        direct,
                        Err(Cancelled::error(0)),
                    ));
                }
                InFlight::Stepped {
                    buf, slot, gate, ..
                } => {
                    self.ready_stepped.lock().unwrap().push_back((
                        slot,
                        gate,
                        StepCompletion {
                            buf: Some(buf),
                            result: Err(Cancelled::error(0)),
                        },
                    ));
                }
                InFlight::Host {
                    buf, slot, fire, ..
                } => {
                    slot.write(StepCompletion {
                        buf: Some(buf),
                        result: Err(Cancelled::error(0)),
                    });
                    fire.fire();
                }
            }
        }
    }

    fn poll_partition(&self, _partition: usize, limit: u64, sink: &mut dyn PollEmit) -> usize {
        self.poll_calls.fetch_add(1, Ordering::Relaxed);
        let mut reaped = 0usize;

        // Release all ready stepped gates first (these do not emit user frames directly).
        let stepped: Vec<_> = self.ready_stepped.lock().unwrap().drain(..).collect();
        for (slot, gate, completion) in stepped {
            reaped += 1;
            slot.write(completion);
            gate.release();
        }

        // Emit ready direct completions up to `min(limit, poll_batch_cap)`.
        let effective_limit = limit.min(self.poll_batch_cap.load(Ordering::Acquire));
        let mut emitted = 0u64;
        while emitted < effective_limit {
            let next = self.ready_direct.lock().unwrap().pop_front();
            let Some((buf, direct, result)) = next else {
                break;
            };
            reaped += 1;
            emitted += 1;
            direct.finish(buf, result, sink);
        }

        if reaped > 0 {
            self.timeline.advance(reaped as u64);
        }
        reaped
    }

    fn execute_blocking_step(&self, op: &PrimitiveOp, buf: Option<&mut Buf>) -> BlockingStepResult {
        self.log
            .lock()
            .unwrap()
            .push(format!("sync:{}", op_label(op)));
        if let PrimitiveOp::CloseFd { fd } = op {
            self.closed_fds.lock().unwrap().push(*fd);
            return BlockingStepResult::Done(StepOutcome::Unit);
        }
        let next = self
            .blocking_results
            .lock()
            .unwrap()
            .pop_front()
            .expect("scripted blocking result");
        if let (
            PrimitiveOp::ReadPiece {
                buf_offset, len, ..
            },
            Some(buf),
            BlockingStepResult::Done(StepOutcome::Bytes(n)),
        ) = (op, buf, &next)
        {
            let slice = &mut buf.bytes_mut()[*buf_offset..*buf_offset + (*n).min(*len)];
            for (i, byte) in slice.iter_mut().enumerate() {
                *byte = ((*buf_offset + i) & 0xff) as u8;
            }
        }
        next
    }
}

/// Drives all frames currently emitted by `source` through `DefaultExecutor` until quiescent,
/// returning user `ResultFrame`s separately from internal `StageGraph` step frames.
fn drive_unattached(
    source: &Arc<dyn LatticeSource>,
    rx: &Arc<Receiver>,
    user_ids: &[u64],
) -> Vec<FrameBox> {
    let mut user_frames = Vec::new();
    for _ in 0..64 {
        source.request(64);
        let batch = rx.take_all();
        if batch.is_empty() {
            break;
        }
        for frame in batch {
            if user_ids.contains(&frame.header().id_hash()) {
                user_frames.push(frame);
            } else {
                DefaultExecutor::new().run(frame);
            }
        }
    }
    user_frames
}

fn unpaced_options(clock: Clock) -> AsyncIoOptions {
    AsyncIoOptions {
        poll_pacing_base: Duration::ZERO,
        poll_pacing_max: Duration::ZERO,
        clock,
        ..AsyncIoOptions::default()
    }
}

#[test]
fn direct_fast_path_emits_in_one_hop_and_respects_limit() {
    let transport = FakeTransport::new();
    let engine =
        IoStageEngine::unattached(transport.clone(), &unpaced_options(Clock::wall())).unwrap();
    let source = engine.source().expect("unattached source");
    let rx = Arc::new(Receiver::default());
    source.clone().add_downstream(rx.clone());

    for id in [10_u64, 20] {
        let res = engine
            .submit_direct(
                PrimitiveOp::Recv { sock: 7 },
                IoBuf {
                    bytes: vec![0; 16],
                    filled: 0,
                }
                .into(),
                DirectKind::SingleFills,
                Then::Io(Box::new(move |done| result_frame(id, done))),
                None,
                None,
            )
            .unwrap();
        assert!(matches!(res, DirectSubmitResult::Direct(_)));
    }
    assert_eq!(
        engine.live(),
        0,
        "direct fast path starts zero stage quanta"
    );
    assert_eq!(engine.pending(), 2);

    transport.complete_next_direct_with(
        |buf| buf.bytes_mut()[..4].copy_from_slice(b"ping"),
        Ok(StepOutcome::Bytes(4)),
    );
    transport.complete_next_direct_with(
        |buf| buf.bytes_mut()[..4].copy_from_slice(b"pong"),
        Ok(StepOutcome::Bytes(4)),
    );

    // `request(1)` emits exactly 1 user frame directly in 1 hop.
    source.request(1);
    assert_eq!(rx.len(), 1);
    let first = rx.pop().unwrap();
    assert_eq!(first.header().id_hash(), 10);
    let done = take_result::<IoDone>(first);
    assert_eq!(done.result.unwrap(), 4);
    assert_eq!(&done.buf.bytes[..done.buf.filled], b"ping");
    assert_eq!(engine.pending(), 1);

    source.request(1);
    let second = rx.pop().unwrap();
    assert_eq!(second.header().id_hash(), 20);
    let done = take_result::<IoDone>(second);
    assert_eq!(&done.buf.bytes[..done.buf.filled], b"pong");
    assert_eq!(engine.pending(), 0);
}

#[test]
fn direct_busy_promotes_to_stage_graph_and_wakes_on_timeline_progress() {
    let clock = StepClock::new();
    let transport = FakeTransport::new();
    // Reject the initial `submit_direct` AND the first stage retry with `Busy`.
    transport.set_busy(2);
    let engine = IoStageEngine::unattached(
        transport.clone(),
        &unpaced_options(Clock::stepped(clock.clone())),
    )
    .unwrap();
    let source = engine.source().expect("unattached source");
    let rx = Arc::new(Receiver::default());
    source.clone().add_downstream(rx.clone());

    let res = engine
        .submit_direct(
            PrimitiveOp::Recv { sock: 5 },
            IoBuf {
                bytes: vec![0; 8],
                filled: 0,
            }
            .into(),
            DirectKind::SingleFills,
            Then::Io(Box::new(|done| result_frame(77, done))),
            None,
            None,
        )
        .unwrap();
    assert!(matches!(res, DirectSubmitResult::Promoted(_)));
    assert_eq!(engine.live(), 1);
    assert_eq!(engine.pending(), 1);

    // First stage run hits Busy #2 and parks on `StageError::Retry` (no op in flight yet).
    let frames = drive_unattached(&source, &rx, &[77]);
    assert!(frames.is_empty());
    assert_eq!(transport.in_flight_len(), 0);

    // Before timeline progress (and before retry_backstop), driving does not retry.
    let frames = drive_unattached(&source, &rx, &[77]);
    assert!(frames.is_empty());
    assert_eq!(transport.in_flight_len(), 0);

    // Advancing the fake ring timeline wakes the parked `StageError::Retry` deterministically!
    transport.advance_timeline(1);
    let frames = drive_unattached(&source, &rx, &[77]);
    assert!(frames.is_empty());
    assert_eq!(
        transport.in_flight_len(),
        1,
        "retry submitted after timeline progress"
    );

    // Complete the stepped op and drive to retirement.
    transport.complete_next_stepped_with(
        |buf| buf.bytes_mut()[..3].copy_from_slice(b"abc"),
        Ok(StepOutcome::Bytes(3)),
    );
    let frames = drive_unattached(&source, &rx, &[77]);
    assert_eq!(frames.len(), 1);
    let done = take_result::<IoDone>(frames.into_iter().next().unwrap());
    assert_eq!(done.result.unwrap(), 3);
    assert_eq!(&done.buf.bytes[..done.buf.filled], b"abc");
    assert_eq!(engine.live(), 0);
    assert_eq!(engine.pending(), 0);
}

#[test]
fn short_direct_transfer_promotes_into_multi_piece_and_completes_all_bytes() {
    let transport = FakeTransport::new();
    let engine =
        IoStageEngine::unattached(transport.clone(), &unpaced_options(Clock::wall())).unwrap();
    let source = engine.source().expect("unattached source");
    let rx = Arc::new(Receiver::default());
    source.clone().add_downstream(rx.clone());

    // Submit a 10-byte read with piece size 4; direct first piece returns 4 bytes (short!).
    let res = engine
        .submit_direct(
            PrimitiveOp::ReadPiece {
                file: 3,
                offset: 100,
                buf_offset: 0,
                len: 4,
            },
            IoBuf {
                bytes: vec![0; 10],
                filled: 0,
            }
            .into(),
            DirectKind::Transfer {
                kind: MultiPieceKind::Read {
                    file: 3,
                    offset: 100,
                },
                total: 10,
                piece_size: 4,
            },
            Then::Io(Box::new(|done| result_frame(88, done))),
            None,
            None,
        )
        .unwrap();
    assert!(matches!(res, DirectSubmitResult::Direct(_)));

    // Piece 1 returns 4 bytes -> promotes transparently into MultiPiece StageGraph.
    transport.complete_next_direct_with(
        |buf| buf.bytes_mut()[0..4].copy_from_slice(b"ABCD"),
        Ok(StepOutcome::Bytes(4)),
    );
    let frames = drive_unattached(&source, &rx, &[88]);
    assert!(frames.is_empty());
    assert_eq!(engine.live(), 1);
    assert_eq!(engine.pending(), 1);
    assert_eq!(transport.in_flight_len(), 1);

    // Piece 2 returns 4 bytes.
    transport.complete_next_stepped_with(
        |buf| buf.bytes_mut()[4..8].copy_from_slice(b"EFGH"),
        Ok(StepOutcome::Bytes(4)),
    );
    let frames = drive_unattached(&source, &rx, &[88]);
    assert!(frames.is_empty());
    assert_eq!(transport.in_flight_len(), 1);

    // Piece 3 returns final 2 bytes -> retires and emits user frame.
    transport.complete_next_stepped_with(
        |buf| buf.bytes_mut()[8..10].copy_from_slice(b"IJ"),
        Ok(StepOutcome::Bytes(2)),
    );
    let frames = drive_unattached(&source, &rx, &[88]);
    assert_eq!(frames.len(), 1);
    let done = take_result::<IoDone>(frames.into_iter().next().unwrap());
    assert_eq!(done.result.unwrap(), 10);
    assert_eq!(&done.buf.bytes[..done.buf.filled], b"ABCDEFGHIJ");
    assert_eq!(engine.live(), 0);
    assert_eq!(engine.pending(), 0);
    assert_eq!(
        transport.log(),
        vec![
            "ReadPiece(100,0,4)",
            "ReadPiece(104,4,4)",
            "ReadPiece(108,8,2)",
        ]
    );

    // Vectored send short transfer promotion also completes across multiple pieces.
    let mut vbuf = VectoredBuf::new();
    vbuf.push(OwnedSlice::from_bytes(Bytes::from_static(b"hello ")))
        .unwrap();
    vbuf.push(OwnedSlice::from_bytes(Bytes::from_static(b"world")))
        .unwrap();
    engine
        .submit_direct(
            PrimitiveOp::SendVectoredPiece {
                sock: 9,
                buf_offset: 0,
                len: 11,
            },
            vbuf.into(),
            DirectKind::Transfer {
                kind: MultiPieceKind::SendVectored { sock: 9 },
                total: 11,
                piece_size: 6,
            },
            Then::Vectored(Box::new(|done| result_frame(89, done))),
            None,
            None,
        )
        .unwrap();
    transport.complete_next_direct(Ok(StepOutcome::Bytes(5)));
    assert!(drive_unattached(&source, &rx, &[89]).is_empty());
    transport.complete_next_stepped(Ok(StepOutcome::Bytes(6)));
    let frames = drive_unattached(&source, &rx, &[89]);
    assert_eq!(frames.len(), 1);
    let vdone = take_result::<IoDoneVectored>(frames.into_iter().next().unwrap());
    assert_eq!(vdone.result.unwrap(), 11);
    assert_eq!(engine.pending(), 0);
}

struct DropTracker(Arc<AtomicBool>);

impl Drop for DropTracker {
    fn drop(&mut self) {
        self.0.store(true, Ordering::Release);
    }
}

#[test]
fn multi_piece_kill_holds_dma_buffer_until_kernel_releases_gate() {
    let transport = FakeTransport::new();
    let engine =
        IoStageEngine::unattached(transport.clone(), &unpaced_options(Clock::wall())).unwrap();
    let source = engine.source().expect("unattached source");
    let rx = Arc::new(Receiver::default());
    source.clone().add_downstream(rx.clone());

    let dropped = Arc::new(AtomicBool::new(false));
    let tracker = DropTracker(dropped.clone());
    let then = Then::Io(Box::new(move |done| {
        let _keep = tracker;
        result_frame(99, done)
    }));
    let quantum = IoQuantum::multi_piece(
        MultiPieceKind::Read { file: 4, offset: 0 },
        IoBuf {
            bytes: vec![0u8; 16],
            filled: 0,
        }
        .into(),
        0,
        16,
        8,
        None,
        then,
    );
    engine.start_quantum(quantum, None).unwrap();

    // Drive stage 0 so piece 1 is submitted to the fake kernel and holds a `Gate`.
    assert!(drive_unattached(&source, &rx, &[99]).is_empty());
    assert_eq!(transport.in_flight_len(), 1);
    assert_eq!(engine.live(), 1);

    // Cancel-and-complete while the fake kernel still holds the DMA buffer and `Gate`.
    engine.kill_all_and_complete();
    assert!(drive_unattached(&source, &rx, &[99]).is_empty());
    assert_eq!(
        engine.live(),
        1,
        "cancelled quantum must stay live while gate is held"
    );
    assert!(
        !dropped.load(Ordering::Acquire),
        "DMA buffer must NOT drop while kernel holds gate"
    );

    // Fake kernel finishes piece 1 and releases the gate -> stage observes cancel and delivers Cancelled(8).
    transport.complete_next_stepped(Ok(StepOutcome::Bytes(8)));
    let user_frames = drive_unattached(&source, &rx, &[99]);
    assert_eq!(
        user_frames.len(),
        1,
        "cancelled quantum must deliver its continuation once"
    );
    let done = take_result::<IoDone>(user_frames.into_iter().next().unwrap());
    let err = done.result.unwrap_err();
    assert!(Cancelled::is(&err));
    assert_eq!(Cancelled::moved_of(&err), Some(8));
    assert_eq!(engine.live(), 0);
    assert_eq!(engine.pending(), 0);
    assert!(engine.is_complete());
    assert!(
        dropped.load(Ordering::Acquire),
        "DMA buffer drops only after kernel releases gate and continuation runs"
    );
}

#[test]
fn rename_durable_runs_four_stage_dag_and_closes_parent_on_failure_and_kill() {
    // 1. Happy path: OpenParent -> Rename -> SyncParent -> CloseParent.
    {
        let transport = FakeTransport::new();
        let engine =
            IoStageEngine::unattached(transport.clone(), &unpaced_options(Clock::wall())).unwrap();
        let source = engine.source().expect("unattached source");
        let rx = Arc::new(Receiver::default());
        source.clone().add_downstream(rx.clone());

        let quantum = IoQuantum::rename_durable(
            PathBuf::from("dir/a.tmp"),
            PathBuf::from("dir/a.final"),
            Then::Unit(Box::new(|res| result_frame(101, res))),
        );
        engine.start_quantum(quantum, None).unwrap();

        assert!(drive_unattached(&source, &rx, &[101]).is_empty());
        transport.complete_next_stepped(Ok(StepOutcome::Handle(42)));
        assert!(drive_unattached(&source, &rx, &[101]).is_empty());
        transport.complete_next_stepped(Ok(StepOutcome::Unit));
        assert!(drive_unattached(&source, &rx, &[101]).is_empty());
        transport.complete_next_stepped(Ok(StepOutcome::Unit));
        assert!(drive_unattached(&source, &rx, &[101]).is_empty());
        transport.complete_next_stepped(Ok(StepOutcome::Unit));

        let frames = drive_unattached(&source, &rx, &[101]);
        assert_eq!(frames.len(), 1);
        take_result::<io::Result<()>>(frames.into_iter().next().unwrap()).unwrap();
        assert_eq!(
            transport.log(),
            vec![
                "OpenParentDir(dir)",
                "Rename(dir/a.tmp->dir/a.final)",
                "SyncDir(42)",
                "CloseFd(42)",
            ]
        );
        assert_eq!(transport.closed_fds(), vec![42]);
        assert_eq!(engine.pending(), 0);
    }

    // 2. Rename fails -> CloseParent::abandoned closes parent_fd exactly once.
    {
        let transport = FakeTransport::new();
        let engine =
            IoStageEngine::unattached(transport.clone(), &unpaced_options(Clock::wall())).unwrap();
        let source = engine.source().expect("unattached source");
        let rx = Arc::new(Receiver::default());
        source.clone().add_downstream(rx.clone());

        let quantum = IoQuantum::rename_durable(
            PathBuf::from("dir/missing"),
            PathBuf::from("dir/dst"),
            Then::Unit(Box::new(|res| result_frame(102, res))),
        );
        engine.start_quantum(quantum, None).unwrap();

        assert!(drive_unattached(&source, &rx, &[102]).is_empty());
        transport.complete_next_stepped(Ok(StepOutcome::Handle(55)));
        assert!(drive_unattached(&source, &rx, &[102]).is_empty());
        transport.complete_next_stepped(Err(io::Error::from(io::ErrorKind::NotFound)));

        let frames = drive_unattached(&source, &rx, &[102]);
        assert_eq!(frames.len(), 1);
        let err = take_result::<io::Result<()>>(frames.into_iter().next().unwrap()).unwrap_err();
        assert_eq!(err.kind(), io::ErrorKind::NotFound);
        assert_eq!(transport.closed_fds(), vec![55]);
        assert_eq!(engine.pending(), 0);
    }

    // 3. SyncParent fails -> CloseParent::abandoned closes parent_fd exactly once.
    {
        let transport = FakeTransport::new();
        let engine =
            IoStageEngine::unattached(transport.clone(), &unpaced_options(Clock::wall())).unwrap();
        let source = engine.source().expect("unattached source");
        let rx = Arc::new(Receiver::default());
        source.clone().add_downstream(rx.clone());

        let quantum = IoQuantum::rename_durable(
            PathBuf::from("dir/src"),
            PathBuf::from("dir/dst"),
            Then::Unit(Box::new(|res| result_frame(103, res))),
        );
        engine.start_quantum(quantum, None).unwrap();

        assert!(drive_unattached(&source, &rx, &[103]).is_empty());
        transport.complete_next_stepped(Ok(StepOutcome::Handle(66)));
        assert!(drive_unattached(&source, &rx, &[103]).is_empty());
        transport.complete_next_stepped(Ok(StepOutcome::Unit));
        assert!(drive_unattached(&source, &rx, &[103]).is_empty());
        transport.complete_next_stepped(Err(io::Error::other("disk sync failed")));

        let frames = drive_unattached(&source, &rx, &[103]);
        assert_eq!(frames.len(), 1);
        let err = take_result::<io::Result<()>>(frames.into_iter().next().unwrap()).unwrap_err();
        assert!(err.to_string().contains("disk sync failed"));
        assert_eq!(transport.closed_fds(), vec![66]);
        assert_eq!(engine.pending(), 0);
    }

    // 4. Kill while OpenParent is in flight -> OpenParent completes with fd 77 -> abandoned closes 77.
    {
        let transport = FakeTransport::new();
        let engine =
            IoStageEngine::unattached(transport.clone(), &unpaced_options(Clock::wall())).unwrap();
        let source = engine.source().expect("unattached source");
        let rx = Arc::new(Receiver::default());
        source.clone().add_downstream(rx.clone());

        let quantum = IoQuantum::rename_durable(
            PathBuf::from("dir/src"),
            PathBuf::from("dir/dst"),
            Then::Unit(Box::new(|res| result_frame(104, res))),
        );
        engine.start_quantum(quantum, None).unwrap();
        assert!(drive_unattached(&source, &rx, &[104]).is_empty());

        engine.kill_all_and_complete();
        transport.complete_next_stepped(Ok(StepOutcome::Handle(77)));
        let frames = drive_unattached(&source, &rx, &[104]);
        assert_eq!(frames.len(), 1);
        let err = take_result::<io::Result<()>>(frames.into_iter().next().unwrap()).unwrap_err();
        assert!(Cancelled::is(&err));
        assert_eq!(engine.live(), 0);
        assert_eq!(engine.pending(), 0);
        assert!(engine.is_complete());
        assert_eq!(transport.closed_fds(), vec![77]);
    }
}

#[test]
fn create_dir_all_and_list_dir_step_through_gates_and_clean_up_fds() {
    // CreateDirAll: missing parents a/b -> pushes a/b -> AlreadyExists -> verifies dir -> closes -> creates a/b/c.
    {
        let transport = FakeTransport::new();
        let engine =
            IoStageEngine::unattached(transport.clone(), &unpaced_options(Clock::wall())).unwrap();
        let source = engine.source().expect("unattached source");
        let rx = Arc::new(Receiver::default());
        source.clone().add_downstream(rx.clone());

        let quantum = IoQuantum::create_dir_all(
            PathBuf::from("a/b/c"),
            Then::Unit(Box::new(|res| result_frame(201, res))),
        );
        engine.start_quantum(quantum, None).unwrap();

        // Mkdir("a/b/c") -> NotFound (pushes "a/b").
        assert!(drive_unattached(&source, &rx, &[201]).is_empty());
        transport.complete_next_stepped(Err(io::Error::from(io::ErrorKind::NotFound)));
        // Mkdir("a/b") -> AlreadyExists -> OpenDir("a/b") -> Handle(91) -> CloseFd(91) -> Mkdir("a/b/c") -> Ok.
        assert!(drive_unattached(&source, &rx, &[201]).is_empty());
        transport.complete_next_stepped(Err(io::Error::from(io::ErrorKind::AlreadyExists)));
        assert!(drive_unattached(&source, &rx, &[201]).is_empty());
        transport.complete_next_stepped(Ok(StepOutcome::Handle(91)));
        assert!(drive_unattached(&source, &rx, &[201]).is_empty());
        transport.complete_next_stepped(Ok(StepOutcome::Unit));
        assert!(drive_unattached(&source, &rx, &[201]).is_empty());
        transport.complete_next_stepped(Ok(StepOutcome::Unit));

        let frames = drive_unattached(&source, &rx, &[201]);
        assert_eq!(frames.len(), 1);
        take_result::<io::Result<()>>(frames.into_iter().next().unwrap()).unwrap();
        assert_eq!(
            transport.log(),
            vec![
                "Mkdir(a/b/c)",
                "Mkdir(a/b)",
                "OpenDir(a/b)",
                "CloseFd(91)",
                "Mkdir(a/b/c)",
            ]
        );
        assert_eq!(transport.closed_fds(), vec![91]);
    }

    // ListDir across two chunks + CloseFd.
    {
        let transport = FakeTransport::new();
        let engine =
            IoStageEngine::unattached(transport.clone(), &unpaced_options(Clock::wall())).unwrap();
        let source = engine.source().expect("unattached source");
        let rx = Arc::new(Receiver::default());
        source.clone().add_downstream(rx.clone());

        let quantum = IoQuantum::list_dir(
            PathBuf::from("data"),
            Then::DirList(Box::new(|res| result_frame(202, res))),
        );
        engine.start_quantum(quantum, None).unwrap();

        assert!(drive_unattached(&source, &rx, &[202]).is_empty());
        transport.complete_next_stepped(Ok(StepOutcome::Handle(33)));
        assert!(drive_unattached(&source, &rx, &[202]).is_empty());
        transport.complete_next_stepped(Ok(StepOutcome::DirChunk {
            entries: vec![DirEntry {
                name: OsString::from("one.txt"),
                kind: DirEntryKind::File,
            }],
            done: false,
        }));
        assert!(drive_unattached(&source, &rx, &[202]).is_empty());
        transport.complete_next_stepped(Ok(StepOutcome::DirChunk {
            entries: vec![DirEntry {
                name: OsString::from("sub"),
                kind: DirEntryKind::Dir,
            }],
            done: true,
        }));
        assert!(drive_unattached(&source, &rx, &[202]).is_empty());
        transport.complete_next_stepped(Ok(StepOutcome::Unit));

        let frames = drive_unattached(&source, &rx, &[202]);
        assert_eq!(frames.len(), 1);
        let entries = take_result::<io::Result<Vec<DirEntry>>>(frames.into_iter().next().unwrap())
            .expect("list ok");
        assert_eq!(entries.len(), 2);
        assert_eq!(entries[0].name, OsString::from("one.txt"));
        assert_eq!(entries[1].name, OsString::from("sub"));
        assert_eq!(transport.closed_fds(), vec![33]);
    }

    // Kill ListDir mid-ReadChunk -> dir_fd is closed cleanly in abandoned.
    {
        let transport = FakeTransport::new();
        let engine =
            IoStageEngine::unattached(transport.clone(), &unpaced_options(Clock::wall())).unwrap();
        let source = engine.source().expect("unattached source");
        let rx = Arc::new(Receiver::default());
        source.clone().add_downstream(rx.clone());

        let quantum = IoQuantum::list_dir(
            PathBuf::from("data"),
            Then::DirList(Box::new(|res| result_frame(203, res))),
        );
        engine.start_quantum(quantum, None).unwrap();
        assert!(drive_unattached(&source, &rx, &[203]).is_empty());
        transport.complete_next_stepped(Ok(StepOutcome::Handle(44)));
        assert!(drive_unattached(&source, &rx, &[203]).is_empty());

        engine.kill_all_and_complete();
        transport.complete_next_stepped(Ok(StepOutcome::DirChunk {
            entries: Vec::new(),
            done: false,
        }));
        assert!(drive_unattached(&source, &rx, &[203]).is_empty());
        // CloseDir closes fd 44 before delivering the Cancelled result.
        transport.complete_next_stepped(Ok(StepOutcome::Unit));
        let frames = drive_unattached(&source, &rx, &[203]);
        assert_eq!(frames.len(), 1);
        let err = take_result::<io::Result<Vec<DirEntry>>>(frames.into_iter().next().unwrap())
            .unwrap_err();
        assert!(Cancelled::is(&err));
        assert_eq!(transport.closed_fds(), vec![44]);
        assert_eq!(engine.pending(), 0);
        assert!(engine.is_complete());
    }
}

#[test]
fn blocking_op_yields_between_pieces_and_retries_contended_open_with_stepped_backoff() {
    let clock = StepClock::new();
    let transport = FakeTransport::new();
    let options = AsyncIoOptions {
        poll_pacing_base: Duration::ZERO,
        poll_pacing_max: Duration::ZERO,
        open_backoff_base: Duration::from_micros(10),
        open_backoff_max: Duration::from_micros(30),
        clock: Clock::stepped(clock.clone()),
        ..AsyncIoOptions::default()
    };
    let engine = IoStageEngine::unattached(transport.clone(), &options).unwrap();
    let source = engine.source().expect("unattached source");
    let rx = Arc::new(Receiver::default());
    source.clone().add_downstream(rx.clone());

    // 1. Multi-piece BlockingOp::Read yields between pieces (piece_size = 4, total = 10).
    transport.push_blocking(BlockingStepResult::Done(StepOutcome::Bytes(4)));
    transport.push_blocking(BlockingStepResult::Done(StepOutcome::Bytes(4)));
    transport.push_blocking(BlockingStepResult::Done(StepOutcome::Bytes(2)));
    let quantum = IoQuantum::blocking(
        BlockingOpKind::Read {
            file: 8,
            offset: 0,
            piece_size: 4,
            total: 10,
            moved: 0,
            deadline: None,
        },
        Some(
            IoBuf {
                bytes: vec![0; 10],
                filled: 0,
            }
            .into(),
        ),
        Then::Io(Box::new(|done| result_frame(301, done))),
    );
    engine.start_quantum(quantum, None).unwrap();

    // Each request(1) + run executes one piece and yields cleanly.
    let mut step_runs = 0usize;
    let mut result = None;
    while result.is_none() {
        source.request(1);
        let frame = rx.pop().expect("yielded stage or completed user frame");
        if frame.header().id_hash() == 301 {
            result = Some(take_result::<IoDone>(frame));
        } else {
            step_runs += 1;
            DefaultExecutor::new().run(frame);
        }
    }
    assert!(
        step_runs >= 3,
        "blocking read should yield across at least 3 piece dispatches, got {step_runs}"
    );
    let done = result.unwrap();
    assert_eq!(done.result.unwrap(), 10);
    assert_eq!(&done.buf.bytes[..10], &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9]);

    // 2. Contended FIFO/lease open backs off exponentially: 10 us -> 20 us -> 30 us (clamped).
    transport.push_blocking(BlockingStepResult::WouldBlock);
    transport.push_blocking(BlockingStepResult::WouldBlock);
    transport.push_blocking(BlockingStepResult::WouldBlock);
    transport.push_blocking(BlockingStepResult::Done(StepOutcome::Handle(123)));
    let quantum = IoQuantum::blocking(
        BlockingOpKind::Open {
            path: PathBuf::from("fifo"),
            spec: OpenSpec::default(),
            attempt: 0,
            deadline: None,
        },
        None,
        Then::Raw(Box::new(|res| result_frame(302, res))),
    );
    engine.start_quantum(quantum, None).unwrap();

    // Attempt 0: WouldBlock -> RetryAt(+10 us).
    assert!(drive_unattached(&source, &rx, &[302]).is_empty());
    let count_open = || {
        transport
            .log()
            .iter()
            .filter(|entry| entry.as_str() == "sync:Open(fifo)")
            .count()
    };
    assert_eq!(count_open(), 1);

    // At +9 us, not yet due.
    clock.advance_by(Duration::from_micros(9));
    assert!(drive_unattached(&source, &rx, &[302]).is_empty());
    assert_eq!(count_open(), 1);

    // At +10 us, attempt 1 runs -> WouldBlock -> RetryAt(+20 us).
    clock.advance_by(Duration::from_micros(1));
    assert!(drive_unattached(&source, &rx, &[302]).is_empty());
    assert_eq!(count_open(), 2);

    // At +19 us later, not yet due.
    clock.advance_by(Duration::from_micros(19));
    assert!(drive_unattached(&source, &rx, &[302]).is_empty());
    assert_eq!(count_open(), 2);

    // At +20 us, attempt 2 runs -> WouldBlock -> RetryAt(+30 us, clamped from 40 us).
    clock.advance_by(Duration::from_micros(1));
    assert!(drive_unattached(&source, &rx, &[302]).is_empty());
    assert_eq!(count_open(), 3);

    // At +29 us later, not yet due.
    clock.advance_by(Duration::from_micros(29));
    assert!(drive_unattached(&source, &rx, &[302]).is_empty());
    assert_eq!(count_open(), 3);

    // At +30 us, attempt 3 runs -> Done(Handle(123)).
    clock.advance_by(Duration::from_micros(1));
    let frames = drive_unattached(&source, &rx, &[302]);
    assert_eq!(frames.len(), 1);
    assert_eq!(
        take_result::<io::Result<usize>>(frames.into_iter().next().unwrap()).unwrap(),
        123
    );
    assert_eq!(engine.pending(), 0);
}

#[test]
fn handle_join_wait_and_win_pool_host_completion_work_deterministically() {
    let transport = FakeTransport::new();
    let engine =
        IoStageEngine::unattached(transport.clone(), &unpaced_options(Clock::wall())).unwrap();
    let source = engine.source().expect("unattached source");
    let rx = Arc::new(Receiver::default());
    source.clone().add_downstream(rx.clone());

    // 1. HandleJoinWait holds Gate, then seamlessly runs its follow-up op once joined.
    let quantum = IoQuantum::handle_join_wait(
        777,
        Some(FollowUpOp {
            op: PrimitiveOp::Recv { sock: 777 },
            buf: IoBuf {
                bytes: vec![0; 8],
                filled: 0,
            }
            .into(),
            kind: DirectKind::SingleFills,
            deadline: None,
        }),
        Then::Io(Box::new(|done| result_frame(401, done))),
    );
    engine.start_quantum(quantum, None).unwrap();
    assert!(drive_unattached(&source, &rx, &[401]).is_empty());
    assert_eq!(transport.log(), vec!["JoinHandle(777)"]);

    // Join succeeds -> follow-up Recv is submitted automatically.
    transport.complete_next_stepped(Ok(StepOutcome::Unit));
    assert!(drive_unattached(&source, &rx, &[401]).is_empty());
    assert_eq!(transport.in_flight_len(), 1);

    transport.complete_next_stepped_with(
        |buf| buf.bytes_mut()[..2].copy_from_slice(b"ok"),
        Ok(StepOutcome::Bytes(2)),
    );
    let frames = drive_unattached(&source, &rx, &[401]);
    assert_eq!(frames.len(), 1);
    let done = take_result::<IoDone>(frames.into_iter().next().unwrap());
    assert_eq!(&done.buf.bytes[..done.buf.filled], b"ok");

    // 2. WinPool uses HostCompletion + HostFire::fire().
    let quantum = IoQuantum::win_pool(
        WinPoolOpKind::FileLen { file: 9 },
        IoBuf::default().into(),
        None,
        Then::Len(Box::new(|res| result_frame(402, res))),
    );
    engine.start_quantum(quantum, None).unwrap();
    assert!(drive_unattached(&source, &rx, &[402]).is_empty());
    assert_eq!(engine.live(), 1);
    assert_eq!(transport.in_flight_len(), 1);

    // Fire HostFire from OS thread pool -> quantum completes and delivers length.
    transport.fire_next_host(Ok(StepOutcome::Len(8192)));
    let frames = drive_unattached(&source, &rx, &[402]);
    assert_eq!(frames.len(), 1);
    assert_eq!(
        take_result::<io::Result<u64>>(frames.into_iter().next().unwrap()).unwrap(),
        8192
    );
    assert_eq!(engine.live(), 0);
    assert_eq!(engine.pending(), 0);

    // 3. Dropped unfired HostFire fails the quantum cleanly and delivers an error.
    let quantum = IoQuantum::win_pool(
        WinPoolOpKind::Unlink {
            path: PathBuf::from("gone"),
        },
        IoBuf::default().into(),
        None,
        Then::Unit(Box::new(|res| result_frame(403, res))),
    );
    engine.start_quantum(quantum, None).unwrap();
    assert!(drive_unattached(&source, &rx, &[403]).is_empty());
    transport.drop_next_host_unfired();
    let frames = drive_unattached(&source, &rx, &[403]);
    assert_eq!(frames.len(), 1);
    assert!(take_result::<io::Result<()>>(frames.into_iter().next().unwrap()).is_err());
    assert_eq!(engine.live(), 0);
    assert_eq!(engine.pending(), 0);
}

#[test]
fn complete_gracefully_waits_for_direct_and_staged_ops_before_closing_source() {
    let transport = FakeTransport::new();
    let engine =
        IoStageEngine::unattached(transport.clone(), &unpaced_options(Clock::wall())).unwrap();
    let source = engine.source().expect("unattached source");
    let rx = Arc::new(Receiver::default());
    source.clone().add_downstream(rx.clone());

    // Start 1 Direct op and 1 WinPool staged op.
    engine
        .submit_direct(
            PrimitiveOp::SyncFile {
                file: 1,
                data_only: true,
            },
            IoBuf::default().into(),
            DirectKind::Single,
            Then::Unit(Box::new(|res| result_frame(501, res))),
            None,
            None,
        )
        .unwrap();
    engine
        .start_quantum(
            IoQuantum::win_pool(
                WinPoolOpKind::FileLen { file: 2 },
                IoBuf::default().into(),
                None,
                Then::Len(Box::new(|res| result_frame(502, res))),
            ),
            None,
        )
        .unwrap();
    assert!(drive_unattached(&source, &rx, &[501, 502]).is_empty());
    assert_eq!(engine.pending(), 2);

    // Begin graceful shutdown: refuses new work immediately, keeps WorkSource open.
    engine.complete_gracefully();
    assert!(!engine.is_complete());
    assert!(!rx.is_completed());
    let refused = engine.submit_direct(
        PrimitiveOp::SyncFile {
            file: 3,
            data_only: true,
        },
        IoBuf::default().into(),
        DirectKind::Single,
        Then::Unit(Box::new(|_| unreachable!("refused"))),
        None,
        None,
    );
    assert!(refused.is_err());

    // Complete Direct op: pending drops 2 -> 1, WorkSource stays open!
    transport.complete_next_direct(Ok(StepOutcome::Unit));
    let frames = drive_unattached(&source, &rx, &[501, 502]);
    assert_eq!(frames.len(), 1);
    assert_eq!(frames[0].header().id_hash(), 501);
    assert_eq!(engine.pending(), 1);
    assert!(!engine.is_complete());
    assert!(!rx.is_completed());

    // Fire WinPool op: quantum retires and pushes user frame 502 into `completed`.
    // WorkSource MUST stay open until user frame 502 is emitted!
    transport.fire_next_host(Ok(StepOutcome::Len(4096)));
    let frames = drive_unattached(&source, &rx, &[501, 502]);
    assert_eq!(frames.len(), 1);
    assert_eq!(frames[0].header().id_hash(), 502);
    assert_eq!(
        take_result::<io::Result<u64>>(frames.into_iter().next().unwrap()).unwrap(),
        4096
    );
    assert_eq!(engine.pending(), 0);
    assert!(engine.is_complete());
    assert!(rx.is_completed());
    assert_eq!(rx.complete_calls(), 1);
}

#[test]
fn forced_complete_routes_stranded_alive_frames_to_dead_letters_without_do_finally() {
    struct NoFinalize {
        finalized: Arc<AtomicBool>,
    }
    impl Frame for NoFinalize {
        fn do_finally(frame: TypedFrame<Self>) {
            frame.finalized.store(true, Ordering::Release);
        }
        fn do_finally_with_error(frame: TypedFrame<Self>, _error: FrameError) {
            frame.finalized.store(true, Ordering::Release);
        }
    }

    let seen = Arc::new(Mutex::new(Vec::new()));
    let seen_clone = seen.clone();
    let dl_queue = Arc::new(QueueIngestSink::new());
    let handle = DeadLetterHandle::new(dl_queue.clone(), move |frame, reason| {
        seen_clone
            .lock()
            .unwrap()
            .push((frame.header().id_hash(), reason));
    });
    struct Inline;
    impl LatticeTerminal for Inline {
        fn add_upstream(&self, _: Arc<dyn LatticeSource>) {}
    }
    impl LatticeReceiver for Inline {
        fn push(&self, frame: FrameBox) {
            DefaultExecutor::new().run(frame);
        }
        fn on_complete(&self) {}
        fn on_error(&self, _: Failure) {}
    }
    dl_queue.delegate().add_downstream(Arc::new(Inline));

    let transport = FakeTransport::new();
    let mut options = unpaced_options(Clock::wall());
    options.dead_letters = Some(handle);
    let engine = IoStageEngine::unattached(transport.clone(), &options).unwrap();
    let source = engine.source().expect("unattached source");

    let finalized = Arc::new(AtomicBool::new(false));
    let f = finalized.clone();
    transport.push_blocking(BlockingStepResult::Done(StepOutcome::Unit));
    engine
        .start_quantum(
            IoQuantum::blocking(
                BlockingOpKind::Single {
                    op: PrimitiveOp::SyncFile {
                        file: 1,
                        data_only: true,
                    },
                    fills: false,
                },
                None,
                Then::Unit(Box::new(move |_| {
                    FrameBox::new(FrameHeader::new(601), NoFinalize { finalized: f })
                })),
            ),
            None,
        )
        .unwrap();

    // Run stage frame via pull so user frame 601 retires into `completed` without being handed out.
    while engine.live() > 0 {
        let mut step_frames = Vec::new();
        source.pull(&mut |fr| step_frames.push(fr), &mut |_| false, u64::MAX);
        for fr in step_frames {
            DefaultExecutor::new().run(fr);
        }
    }
    assert_eq!(engine.pending(), 1);

    // Forced complete strands frame 601 to DeadLetterHandle without calling do_finally.
    engine.complete();
    assert!(!finalized.load(Ordering::Acquire));
    dl_queue.delegate().request(u64::MAX);
    assert_eq!(
        *seen.lock().unwrap(),
        vec![(601, DeadLetterReason::SourceDropped)]
    );
    assert!(!finalized.load(Ordering::Acquire));
}

#[test]
fn cancel_works_across_direct_busy_promoted_and_multi_piece_ops() {
    // 1. Direct in-flight op forwards cancel to transport.
    {
        let transport = FakeTransport::new();
        let engine =
            IoStageEngine::unattached(transport.clone(), &unpaced_options(Clock::wall())).unwrap();
        let source = engine.source().expect("unattached source");
        let rx = Arc::new(Receiver::default());
        source.clone().add_downstream(rx.clone());

        let op_id = engine
            .submit_direct(
                PrimitiveOp::Recv { sock: 11 },
                IoBuf {
                    bytes: vec![0; 8],
                    filled: 0,
                }
                .into(),
                DirectKind::SingleFills,
                Then::Io(Box::new(|done| result_frame(701, done))),
                None,
                None,
            )
            .unwrap()
            .op_id();
        engine.cancel(op_id);
        assert_eq!(
            transport.cancelled_ids().len(),
            1,
            "direct cancel must forward to transport"
        );
        transport.complete_next_direct(Err(Cancelled::error(0)));
        let frames = drive_unattached(&source, &rx, &[701]);
        assert_eq!(frames.len(), 1);
        let done = take_result::<IoDone>(frames.into_iter().next().unwrap());
        let err = done.result.unwrap_err();
        assert!(Cancelled::is(&err));
        assert_eq!(Cancelled::moved_of(&err), Some(0));
    }

    // 2. Busy-promoted op cancelled before retry submits concludes Cancelled without hitting transport.
    {
        let transport = FakeTransport::new();
        transport.set_busy(1);
        let engine =
            IoStageEngine::unattached(transport.clone(), &unpaced_options(Clock::wall())).unwrap();
        let source = engine.source().expect("unattached source");
        let rx = Arc::new(Receiver::default());
        source.clone().add_downstream(rx.clone());

        let submitted = engine
            .submit_direct(
                PrimitiveOp::Recv { sock: 12 },
                IoBuf {
                    bytes: vec![0; 8],
                    filled: 0,
                }
                .into(),
                DirectKind::SingleFills,
                Then::Io(Box::new(|done| result_frame(702, done))),
                None,
                None,
            )
            .unwrap();
        assert!(matches!(submitted, DirectSubmitResult::Promoted(_)));
        let op_id = submitted.op_id();

        engine.cancel(op_id);
        let frames = drive_unattached(&source, &rx, &[702]);
        assert_eq!(frames.len(), 1);
        let done = take_result::<IoDone>(frames.into_iter().next().unwrap());
        let err = done.result.unwrap_err();
        assert!(Cancelled::is(&err));
        assert_eq!(Cancelled::moved_of(&err), Some(0));
        assert!(
            transport.log().is_empty(),
            "cancelled promoted op must not submit to transport"
        );
        assert_eq!(engine.pending(), 0);
    }

    // 3. Short-transfer-promoted MultiPiece preserves original OpId and reports bytes moved on cancel.
    {
        let transport = FakeTransport::new();
        let engine =
            IoStageEngine::unattached(transport.clone(), &unpaced_options(Clock::wall())).unwrap();
        let source = engine.source().expect("unattached source");
        let rx = Arc::new(Receiver::default());
        source.clone().add_downstream(rx.clone());

        let op_id = engine
            .submit_direct(
                PrimitiveOp::WritePiece {
                    file: 13,
                    offset: 0,
                    buf_offset: 0,
                    len: 4,
                },
                IoBuf {
                    bytes: vec![b'x'; 10],
                    filled: 10,
                }
                .into(),
                DirectKind::Transfer {
                    kind: MultiPieceKind::Write {
                        file: 13,
                        offset: 0,
                    },
                    total: 10,
                    piece_size: 4,
                },
                Then::Io(Box::new(|done| result_frame(703, done))),
                None,
                None,
            )
            .unwrap()
            .op_id();

        // Direct piece 1 moves 4 bytes and promotes to MultiPiece; piece 2 is now in flight.
        transport.complete_next_direct(Ok(StepOutcome::Bytes(4)));
        assert!(drive_unattached(&source, &rx, &[703]).is_empty());
        assert_eq!(transport.in_flight_len(), 1);

        // Cancel using the original direct OpId: forwards to transport's piece 2 op!
        engine.cancel(op_id);
        assert_eq!(
            transport.cancelled_ids().len(),
            1,
            "MultiPiece cancel via original OpId must forward to transport"
        );

        // Even if piece 2 raced and moved 2 more bytes before noticing cancel, piece 3 never starts
        // and the operation concludes Cancelled with moved = 6.
        transport.complete_next_stepped(Ok(StepOutcome::Bytes(2)));
        let frames = drive_unattached(&source, &rx, &[703]);
        assert_eq!(frames.len(), 1);
        let done = take_result::<IoDone>(frames.into_iter().next().unwrap());
        let err = done.result.unwrap_err();
        assert!(Cancelled::is(&err));
        assert_eq!(Cancelled::moved_of(&err), Some(6));
        assert_eq!(transport.in_flight_len(), 0);
        assert_eq!(engine.pending(), 0);
    }
}

#[test]
fn absolute_deadline_shrinks_and_expires_across_retries_and_multi_piece() {
    let clock = StepClock::new();
    let transport = FakeTransport::new();
    let engine = IoStageEngine::unattached(
        transport.clone(),
        &unpaced_options(Clock::stepped(clock.clone())),
    )
    .unwrap();
    let source = engine.source().expect("unattached source");
    let rx = Arc::new(Receiver::default());
    source.clone().add_downstream(rx.clone());

    // 1. MultiPiece deadline: 100 ms total across pieces; piece 2 sees 60 ms; expires before piece 3.
    engine
        .submit_direct(
            PrimitiveOp::SendPiece {
                sock: 21,
                buf_offset: 0,
                len: 4,
            },
            IoBuf {
                bytes: vec![1; 12],
                filled: 12,
            }
            .into(),
            DirectKind::Transfer {
                kind: MultiPieceKind::Send { sock: 21 },
                total: 12,
                piece_size: 4,
            },
            Then::Io(Box::new(|done| result_frame(711, done))),
            Some(Duration::from_millis(100)),
            None,
        )
        .unwrap();

    // Advance 40 ms before piece 1 finishes and promotes to MultiPiece.
    clock.advance_by(Duration::from_millis(40));
    transport.complete_next_direct(Ok(StepOutcome::Bytes(4)));
    assert!(drive_unattached(&source, &rx, &[711]).is_empty());
    assert_eq!(
        transport.submitted_limits(),
        vec![
            Some(Duration::from_millis(100)),
            Some(Duration::from_millis(60)),
        ],
        "piece 2 must receive remaining duration, not reset to 100 ms"
    );

    // Advance 60 ms (reaching absolute deadline) before piece 2 completes -> piece 3 never starts.
    clock.advance_by(Duration::from_millis(60));
    transport.complete_next_stepped(Ok(StepOutcome::Bytes(4)));
    let frames = drive_unattached(&source, &rx, &[711]);
    assert_eq!(frames.len(), 1);
    let done = take_result::<IoDone>(frames.into_iter().next().unwrap());
    let err = done.result.unwrap_err();
    assert!(LimitPassed::is(&err));
    assert_eq!(LimitPassed::moved_of(&err), Some(8));
    assert_eq!(transport.in_flight_len(), 0);
    assert_eq!(engine.pending(), 0);

    // 2. Busy-promoted DirectRetry whose deadline passes before timeline wakes expires without submitting.
    transport.set_busy(2);
    let submitted = engine
        .submit_direct(
            PrimitiveOp::Recv { sock: 22 },
            IoBuf {
                bytes: vec![0; 8],
                filled: 0,
            }
            .into(),
            DirectKind::SingleFills,
            Then::Io(Box::new(|done| result_frame(712, done))),
            Some(Duration::from_millis(50)),
            None,
        )
        .unwrap();
    assert!(matches!(submitted, DirectSubmitResult::Promoted(_)));
    // First stage run hits Busy #2 and parks on StageError::Retry.
    assert!(drive_unattached(&source, &rx, &[712]).is_empty());
    // Expire deadline and wake timeline.
    clock.advance_by(Duration::from_millis(50));
    transport.advance_timeline(1);
    let frames = drive_unattached(&source, &rx, &[712]);
    assert_eq!(frames.len(), 1);
    let done = take_result::<IoDone>(frames.into_iter().next().unwrap());
    let err = done.result.unwrap_err();
    assert!(LimitPassed::is(&err));
    assert_eq!(LimitPassed::moved_of(&err), Some(0));
    assert_eq!(transport.in_flight_len(), 0);
    assert_eq!(engine.pending(), 0);
}

#[test]
fn kill_all_and_complete_with_in_flight_direct_op_drains_and_marks_complete() {
    let transport = FakeTransport::new();
    let engine =
        IoStageEngine::unattached(transport.clone(), &unpaced_options(Clock::wall())).unwrap();
    let source = engine.source().expect("unattached source");
    let rx = Arc::new(Receiver::default());
    source.clone().add_downstream(rx.clone());

    let dropped = Arc::new(AtomicBool::new(false));
    let tracker = DropTracker(dropped.clone());
    engine
        .submit_direct(
            PrimitiveOp::Recv { sock: 31 },
            IoBuf {
                bytes: vec![0; 8],
                filled: 0,
            }
            .into(),
            DirectKind::SingleFills,
            Then::Io(Box::new(move |done| {
                let _keep = tracker;
                result_frame(31, done)
            })),
            None,
            None,
        )
        .unwrap();
    assert_eq!(engine.pending(), 1);

    // Cancel-and-complete while direct op is still in flight: cancels direct op, keeps WorkSource open.
    engine.kill_all_and_complete();
    assert_eq!(transport.cancelled_ids().len(), 1);
    assert!(
        !engine.is_complete(),
        "WorkSource must remain open while direct op is in flight"
    );
    assert!(!rx.is_completed());
    assert!(!dropped.load(Ordering::Acquire));

    // Reap the cancelled direct op via request(): continuation runs once with Cancelled, WorkSource closes.
    transport.complete_next_direct(Err(Cancelled::error(0)));
    source.request(1);
    let mut frames = rx.take_all();
    assert_eq!(frames.len(), 1);
    let done = take_result::<IoDone>(frames.pop().unwrap());
    assert!(Cancelled::is(&done.result.unwrap_err()));
    assert!(dropped.load(Ordering::Acquire));
    assert_eq!(engine.pending(), 0);
    assert!(engine.is_complete());
    assert!(rx.is_completed());
    assert_eq!(rx.complete_calls(), 1);

    // Empty unattached and attached engines both report is_complete() immediately on kill_all_and_complete.
    let transport2 = FakeTransport::new();
    let engine2 = IoStageEngine::unattached(transport2, &unpaced_options(Clock::wall())).unwrap();
    assert!(!engine2.is_complete());
    engine2.kill_all_and_complete();
    assert!(engine2.is_complete());

    let park = Duration::from_micros(100);
    let idle = IdlePolicy::fixed(park, IdlePolicy::DEFAULT_CONTENTION_HALF_LIFE)
        .unwrap()
        .with_unproductive_park(park);
    let fragment = FragmentConfig::default().with_idle_policy(idle);
    let mut cfg = LatticeConfig::new(Arc::new(BaseCloneableObject::new(
        fragment,
        DefaultExecutor::new(),
    )));
    cfg.name = "io-stage-kill-test".into();
    cfg.shard_name = "io-stage-kill-test".into();
    cfg.shutdown_timeout = Duration::from_secs(5);
    cfg.startup_timeout = Duration::from_secs(10);
    let lattice = ControlPlaneLattice::new(cfg).unwrap();
    lattice.start().unwrap();
    let transport3 = FakeTransport::new();
    let mut attached_opts = unpaced_options(Clock::wall());
    attached_opts.partitions = Some(2);
    let engine3 = IoStageEngine::attached(transport3, &lattice, &attached_opts).unwrap();
    assert!(engine3.source().is_none());
    assert!(!engine3.is_complete());
    engine3.kill_all_and_complete();
    assert!(engine3.is_complete());
    lattice.close().wait();
}

#[test]
fn zero_byte_direct_retry_and_blocking_reads_and_writes_succeed() {
    let transport = FakeTransport::new();
    let engine =
        IoStageEngine::unattached(transport.clone(), &unpaced_options(Clock::wall())).unwrap();
    let source = engine.source().expect("unattached source");
    let rx = Arc::new(Receiver::default());
    source.clone().add_downstream(rx.clone());

    // 1. Direct 0-byte read returns Ok(0), not UnexpectedEof.
    engine
        .submit_direct(
            PrimitiveOp::ReadPiece {
                file: 41,
                offset: 0,
                buf_offset: 0,
                len: 0,
            },
            IoBuf::default().into(),
            DirectKind::Transfer {
                kind: MultiPieceKind::Read {
                    file: 41,
                    offset: 0,
                },
                total: 0,
                piece_size: 4096,
            },
            Then::Io(Box::new(|done| result_frame(721, done))),
            None,
            None,
        )
        .unwrap();
    transport.complete_next_direct(Ok(StepOutcome::Bytes(0)));
    let frames = drive_unattached(&source, &rx, &[721]);
    assert_eq!(frames.len(), 1);
    let done = take_result::<IoDone>(frames.into_iter().next().unwrap());
    assert_eq!(done.result.unwrap(), 0);

    // 2. Busy-promoted DirectRetry 0-byte read returns Ok(0).
    transport.set_busy(1);
    engine
        .submit_direct(
            PrimitiveOp::ReadPiece {
                file: 42,
                offset: 0,
                buf_offset: 0,
                len: 0,
            },
            IoBuf::default().into(),
            DirectKind::Transfer {
                kind: MultiPieceKind::Read {
                    file: 42,
                    offset: 0,
                },
                total: 0,
                piece_size: 4096,
            },
            Then::Io(Box::new(|done| result_frame(722, done))),
            None,
            None,
        )
        .unwrap();
    assert!(drive_unattached(&source, &rx, &[722]).is_empty());
    transport.complete_next_stepped(Ok(StepOutcome::Bytes(0)));
    let frames = drive_unattached(&source, &rx, &[722]);
    assert_eq!(frames.len(), 1);
    let done = take_result::<IoDone>(frames.into_iter().next().unwrap());
    assert_eq!(done.result.unwrap(), 0);

    // 3. BlockingOp::Read and BlockingOp::Write with total == 0 short-circuit to Ok(0).
    engine
        .start_quantum(
            IoQuantum::blocking(
                BlockingOpKind::Read {
                    file: 43,
                    offset: 0,
                    piece_size: 4096,
                    total: 0,
                    moved: 0,
                    deadline: None,
                },
                Some(IoBuf::default().into()),
                Then::Io(Box::new(|done| result_frame(723, done))),
            ),
            None,
        )
        .unwrap();
    engine
        .start_quantum(
            IoQuantum::blocking(
                BlockingOpKind::Write {
                    file: 44,
                    offset: 0,
                    piece_size: 4096,
                    total: 0,
                    moved: 0,
                    deadline: None,
                },
                Some(IoBuf::default().into()),
                Then::Io(Box::new(|done| result_frame(724, done))),
            ),
            None,
        )
        .unwrap();
    let frames = drive_unattached(&source, &rx, &[723, 724]);
    assert_eq!(frames.len(), 2);
    for frame in frames {
        let done = take_result::<IoDone>(frame);
        assert_eq!(done.result.unwrap(), 0);
    }
    assert_eq!(engine.pending(), 0);
}

#[test]
fn win_pool_unfired_host_fails_even_when_slot_was_written() {
    let transport = FakeTransport::new();
    let engine =
        IoStageEngine::unattached(transport.clone(), &unpaced_options(Clock::wall())).unwrap();
    let source = engine.source().expect("unattached source");
    let rx = Arc::new(Receiver::default());
    source.clone().add_downstream(rx.clone());

    let quantum = IoQuantum::win_pool(
        WinPoolOpKind::FileLen { file: 51 },
        IoBuf {
            bytes: b"keep".to_vec(),
            filled: 4,
        }
        .into(),
        None,
        Then::Io(Box::new(|done| result_frame(731, done))),
    );
    engine.start_quantum(quantum, None).unwrap();
    assert!(drive_unattached(&source, &rx, &[731]).is_empty());

    // Simulate a pool worker that wrote Ok(...) to the slot and then panicked before firing HostFire.
    transport.write_slot_and_drop_next_host_unfired(Ok(StepOutcome::Bytes(4)));
    let frames = drive_unattached(&source, &rx, &[731]);
    assert_eq!(frames.len(), 1);
    let done = take_result::<IoDone>(frames.into_iter().next().unwrap());
    assert!(
        done.result.is_err(),
        "WinPool must honor QuantumOutcome::Failed when HostFire drops unfired"
    );
    assert_eq!(
        done.buf.bytes, b"keep",
        "caller buffer must still be recovered from slot on failure"
    );
    assert_eq!(engine.pending(), 0);
}

#[test]
fn cancel_racing_before_and_during_bind_forwards_transport_cancel() {
    // 1. End-to-end race: cancel arrives right before `binder.bind(tid)` inside `try_submit_primitive`.
    let transport = FakeTransport::new();
    transport.set_busy(1);
    let engine =
        IoStageEngine::unattached(transport.clone(), &unpaced_options(Clock::wall())).unwrap();
    let source = engine.source().expect("unattached source");
    let rx = Arc::new(Receiver::default());
    source.clone().add_downstream(rx.clone());

    let op_id = engine
        .submit_direct(
            PrimitiveOp::Recv { sock: 61 },
            IoBuf {
                bytes: vec![0; 8],
                filled: 0,
            }
            .into(),
            DirectKind::SingleFills,
            Then::Io(Box::new(|done| result_frame(741, done))),
            None,
            None,
        )
        .unwrap()
        .op_id();

    let engine_for_hook = engine.clone();
    transport.set_on_before_bind(move || {
        engine_for_hook.cancel(op_id);
    });

    // Stage 0 runs `submit_stepped`: hook triggers `engine.cancel(op_id)` strictly before `bind`,
    // so `binder.bind(tid)` returns `true` and `FakeTransport` immediately calls `self.cancel(tid)`.
    assert!(drive_unattached(&source, &rx, &[741]).is_empty());
    let submitted = transport.submitted_ids();
    assert_eq!(submitted.len(), 1);
    assert_eq!(
        transport.cancelled_ids(),
        submitted,
        "cancel racing before bind must forward transport.cancel(tid)"
    );

    transport.complete_next_stepped(Err(Cancelled::error(0)));
    let frames = drive_unattached(&source, &rx, &[741]);
    assert_eq!(frames.len(), 1);
    let done = take_result::<IoDone>(frames.into_iter().next().unwrap());
    assert!(Cancelled::is(&done.result.unwrap_err()));
    assert_eq!(engine.pending(), 0);

    // 2. Direct CancelTable check: cancel before bind makes `binder.bind(tid)` return `true`.
    let table = CancelTable::new(16);
    let (id, mut handle) = table.alloc().expect("alloc cancel slot");
    let binder = handle.begin_bind();
    table.cancel(id, &*transport);
    assert!(
        binder.bind(OpId::new(9, 0, 99)),
        "binder.bind must report true when cancellation already raced"
    );
    drop(handle);
}

#[test]
fn step_promotion_cancel_forwards_exact_second_step_transport_id() {
    let transport = FakeTransport::new();
    let engine =
        IoStageEngine::unattached(transport.clone(), &unpaced_options(Clock::wall())).unwrap();
    let source = engine.source().expect("unattached source");
    let rx = Arc::new(Receiver::default());
    source.clone().add_downstream(rx.clone());

    let op_id = engine
        .submit_direct(
            PrimitiveOp::ReadPiece {
                file: 62,
                offset: 0,
                buf_offset: 0,
                len: 4,
            },
            IoBuf {
                bytes: vec![0; 10],
                filled: 0,
            }
            .into(),
            DirectKind::Transfer {
                kind: MultiPieceKind::Read {
                    file: 62,
                    offset: 0,
                },
                total: 10,
                piece_size: 4,
            },
            Then::Io(Box::new(|done| result_frame(742, done))),
            None,
            None,
        )
        .unwrap()
        .op_id();

    // Step 1 finishes short (4 bytes) and promotes to MultiPiece step 2.
    transport.complete_next_direct(Ok(StepOutcome::Bytes(4)));
    assert!(drive_unattached(&source, &rx, &[742]).is_empty());
    let submitted = transport.submitted_ids();
    assert_eq!(submitted.len(), 2, "step 1 and step 2 both submitted");
    let tid1 = submitted[0];
    let tid2 = submitted[1];
    assert_ne!(tid1, tid2);

    // Cancelling the stable op_id must forward specifically `tid2`, never stale `tid1`.
    engine.cancel(op_id);
    assert_eq!(transport.cancelled_ids(), vec![tid2]);

    transport.complete_next_stepped(Err(Cancelled::error(4)));
    let frames = drive_unattached(&source, &rx, &[742]);
    assert_eq!(frames.len(), 1);
    let done = take_result::<IoDone>(frames.into_iter().next().unwrap());
    let err = done.result.unwrap_err();
    assert!(Cancelled::is(&err));
    assert_eq!(Cancelled::moved_of(&err), Some(4));
    assert_eq!(engine.pending(), 0);
}

#[test]
fn kill_all_and_complete_delivers_already_retired_frames_before_completing() {
    struct NoFinalize {
        finalized: Arc<AtomicBool>,
    }
    impl Frame for NoFinalize {
        fn do_finally(frame: TypedFrame<Self>) {
            frame.finalized.store(true, Ordering::Release);
        }
        fn do_finally_with_error(frame: TypedFrame<Self>, _error: FrameError) {
            frame.finalized.store(true, Ordering::Release);
        }
    }

    let seen = Arc::new(Mutex::new(Vec::new()));
    let seen_clone = seen.clone();
    let dl_queue = Arc::new(QueueIngestSink::new());
    let handle = DeadLetterHandle::new(dl_queue.clone(), move |frame, reason| {
        seen_clone
            .lock()
            .unwrap()
            .push((frame.header().id_hash(), reason));
    });
    struct Inline;
    impl LatticeTerminal for Inline {
        fn add_upstream(&self, _: Arc<dyn LatticeSource>) {}
    }
    impl LatticeReceiver for Inline {
        fn push(&self, frame: FrameBox) {
            DefaultExecutor::new().run(frame);
        }
        fn on_complete(&self) {}
        fn on_error(&self, _: Failure) {}
    }
    dl_queue.delegate().add_downstream(Arc::new(Inline));

    let transport = FakeTransport::new();
    let mut options = unpaced_options(Clock::wall());
    options.dead_letters = Some(handle);
    let engine = IoStageEngine::unattached(transport.clone(), &options).unwrap();
    let source = engine.source().expect("unattached source");

    let finalized = Arc::new(AtomicBool::new(false));
    let f = finalized.clone();
    transport.push_blocking(BlockingStepResult::Done(StepOutcome::Unit));
    engine
        .start_quantum(
            IoQuantum::blocking(
                BlockingOpKind::Single {
                    op: PrimitiveOp::SyncFile {
                        file: 63,
                        data_only: true,
                    },
                    fills: false,
                },
                None,
                Then::Unit(Box::new(move |_| {
                    FrameBox::new(FrameHeader::new(743), NoFinalize { finalized: f })
                })),
            ),
            None,
        )
        .unwrap();

    // Retire the quantum into `completed` without handing the user frame out.
    while engine.live() > 0 {
        let mut step_frames = Vec::new();
        source.pull(&mut |fr| step_frames.push(fr), &mut |_| false, u64::MAX);
        for fr in step_frames {
            DefaultExecutor::new().run(fr);
        }
    }
    assert_eq!(engine.live(), 0);
    assert_eq!(engine.pending(), 1);

    // `kill_all_and_complete()` preserves already-retired frames for delivery rather than dead-lettering them.
    engine.kill_all_and_complete();
    assert_eq!(engine.pending(), 1);
    assert!(!engine.is_complete());

    let mut pulled = Vec::new();
    assert_eq!(
        engine.pull(
            &mut |frame| {
                pulled.push(frame.header().id_hash());
                DefaultExecutor::new().run(frame);
            },
            &mut |_| false,
            4,
        ),
        1
    );
    assert_eq!(pulled, vec![743]);
    assert!(finalized.load(Ordering::Acquire));
    assert_eq!(engine.pending(), 0);
    assert!(engine.is_complete());

    dl_queue.delegate().request(u64::MAX);
    assert!(seen.lock().unwrap().is_empty());
}

#[test]
fn eintr_retries_write_rename_durable_list_dir_and_create_dir_all_without_retrying_close() {
    let transport = FakeTransport::new();
    let engine =
        IoStageEngine::unattached(transport.clone(), &unpaced_options(Clock::wall())).unwrap();
    let source = engine.source().expect("unattached source");
    let rx = Arc::new(Receiver::default());
    source.clone().add_downstream(rx.clone());

    let eintr = || io::Error::from(io::ErrorKind::Interrupted);

    // 1. Direct Write returning EINTR promotes at moved = 0, handles short write (3), retries
    //    EINTR at moved = 3 preserving moved, and finishes the remaining 5 bytes.
    let write_buf = IoBuf {
        bytes: vec![0x5Au8; 8],
        filled: 8,
    };
    engine
        .submit_direct(
            PrimitiveOp::WritePiece {
                file: 11,
                offset: 100,
                buf_offset: 0,
                len: 8,
            },
            write_buf.into(),
            DirectKind::Transfer {
                kind: MultiPieceKind::Write {
                    file: 11,
                    offset: 100,
                },
                total: 8,
                piece_size: 8,
            },
            Then::Io(Box::new(|done| result_frame(801, done))),
            None,
            None,
        )
        .unwrap();
    transport.complete_next_direct(Err(eintr()));
    assert!(drive_unattached(&source, &rx, &[801]).is_empty());
    // Retry at offset 100 -> short write of 3 bytes.
    transport.complete_next_stepped(Ok(StepOutcome::Bytes(3)));
    assert!(drive_unattached(&source, &rx, &[801]).is_empty());
    // Piece at offset 103 hits EINTR -> retries at offset 103 without losing moved = 3.
    transport.complete_next_stepped(Err(eintr()));
    assert!(drive_unattached(&source, &rx, &[801]).is_empty());
    transport.complete_next_stepped(Ok(StepOutcome::Bytes(5)));
    let frames = drive_unattached(&source, &rx, &[801]);
    assert_eq!(frames.len(), 1);
    let done = take_result::<IoDone>(frames.into_iter().next().unwrap());
    assert_eq!(done.result.unwrap(), 8);

    // 2. RenameDurable retries EINTR on OpenParentDir, Rename, and SyncDir, and never retries
    //    EINTR on CloseFd.
    engine
        .start_quantum(
            IoQuantum::rename_durable(
                PathBuf::from("/tmp/a"),
                PathBuf::from("/tmp/b"),
                Then::Unit(Box::new(|res| result_frame(802, res))),
            ),
            None,
        )
        .unwrap();
    assert!(drive_unattached(&source, &rx, &[802]).is_empty());
    // OpenParentDir: EINTR -> Handle(55)
    transport.complete_next_stepped(Err(eintr()));
    assert!(drive_unattached(&source, &rx, &[802]).is_empty());
    transport.complete_next_stepped(Ok(StepOutcome::Handle(55)));
    assert!(drive_unattached(&source, &rx, &[802]).is_empty());
    // Rename: EINTR -> Unit
    transport.complete_next_stepped(Err(eintr()));
    assert!(drive_unattached(&source, &rx, &[802]).is_empty());
    transport.complete_next_stepped(Ok(StepOutcome::Unit));
    assert!(drive_unattached(&source, &rx, &[802]).is_empty());
    // SyncDir: EINTR -> Unit
    transport.complete_next_stepped(Err(eintr()));
    assert!(drive_unattached(&source, &rx, &[802]).is_empty());
    transport.complete_next_stepped(Ok(StepOutcome::Unit));
    assert!(drive_unattached(&source, &rx, &[802]).is_empty());
    // CloseFd: EINTR must finish immediately without retrying.
    transport.complete_next_stepped(Err(eintr()));
    let frames = drive_unattached(&source, &rx, &[802]);
    assert_eq!(frames.len(), 1);
    take_result::<io::Result<()>>(frames.into_iter().next().unwrap()).unwrap();

    // 3. ListDir retries EINTR on OpenDir and completes.
    engine
        .start_quantum(
            IoQuantum::list_dir(
                PathBuf::from("/tmp/dir"),
                Then::DirList(Box::new(|res| result_frame(803, res))),
            ),
            None,
        )
        .unwrap();
    assert!(drive_unattached(&source, &rx, &[803]).is_empty());
    transport.complete_next_stepped(Err(eintr()));
    assert!(drive_unattached(&source, &rx, &[803]).is_empty());
    transport.complete_next_stepped(Ok(StepOutcome::Handle(66)));
    assert!(drive_unattached(&source, &rx, &[803]).is_empty());
    transport.complete_next_stepped(Ok(StepOutcome::DirChunk {
        entries: vec![DirEntry {
            name: OsString::from("file.txt"),
            kind: DirEntryKind::File,
        }],
        done: true,
    }));
    assert!(drive_unattached(&source, &rx, &[803]).is_empty());
    transport.complete_next_stepped(Ok(StepOutcome::Unit));
    let frames = drive_unattached(&source, &rx, &[803]);
    assert_eq!(frames.len(), 1);
    let listed =
        take_result::<io::Result<Vec<DirEntry>>>(frames.into_iter().next().unwrap()).unwrap();
    assert_eq!(listed.len(), 1);

    // 4. CreateDirAll retries EINTR on Mkdir and VerifyDir, and cancellation during leaf VerifyDir
    //    reports Cancelled rather than AlreadyExists.
    engine
        .start_quantum(
            IoQuantum::create_dir_all(
                PathBuf::from("/tmp/leaf"),
                Then::Unit(Box::new(|res| result_frame(804, res))),
            ),
            None,
        )
        .unwrap();
    assert!(drive_unattached(&source, &rx, &[804]).is_empty());
    // Mkdir: EINTR -> AlreadyExists (enters VerifyDir).
    transport.complete_next_stepped(Err(eintr()));
    assert!(drive_unattached(&source, &rx, &[804]).is_empty());
    transport.complete_next_stepped(Err(io::Error::from(io::ErrorKind::AlreadyExists)));
    assert!(drive_unattached(&source, &rx, &[804]).is_empty());
    // VerifyDir: EINTR -> Handle(77) -> CloseVerify.
    transport.complete_next_stepped(Err(eintr()));
    assert!(drive_unattached(&source, &rx, &[804]).is_empty());
    transport.complete_next_stepped(Ok(StepOutcome::Handle(77)));
    assert!(drive_unattached(&source, &rx, &[804]).is_empty());
    transport.complete_next_stepped(Ok(StepOutcome::Unit));
    let frames = drive_unattached(&source, &rx, &[804]);
    assert_eq!(frames.len(), 1);
    take_result::<io::Result<()>>(frames.into_iter().next().unwrap()).unwrap();

    // Leaf VerifyDir cancellation reports Cancelled, never AlreadyExists.
    let cancel_id = engine
        .start_quantum(
            IoQuantum::create_dir_all(
                PathBuf::from("/tmp/cancel-leaf"),
                Then::Unit(Box::new(|res| result_frame(805, res))),
            ),
            None,
        )
        .unwrap();
    assert!(drive_unattached(&source, &rx, &[805]).is_empty());
    transport.complete_next_stepped(Err(io::Error::from(io::ErrorKind::AlreadyExists)));
    assert!(drive_unattached(&source, &rx, &[805]).is_empty());
    engine.cancel(cancel_id);
    transport.complete_next_stepped(Err(Cancelled::error(0)));
    let frames = drive_unattached(&source, &rx, &[805]);
    assert_eq!(frames.len(), 1);
    let err = take_result::<io::Result<()>>(frames.into_iter().next().unwrap()).unwrap_err();
    assert!(Cancelled::is(&err), "expected Cancelled, got {err:?}");
    assert_eq!(engine.pending(), 0);
}

#[test]
fn reap_gate_returns_zero_when_contended_and_counts_only_local_retirements() {
    let transport = FakeTransport::new();
    let engine =
        IoStageEngine::unattached(transport.clone(), &unpaced_options(Clock::wall())).unwrap();

    transport.push_blocking(BlockingStepResult::Done(StepOutcome::Unit));
    engine
        .start_quantum(
            IoQuantum::blocking(
                BlockingOpKind::Single {
                    op: PrimitiveOp::SyncFile {
                        file: 91,
                        data_only: false,
                    },
                    fills: false,
                },
                None,
                Then::Unit(Box::new(|res| result_frame(810, res))),
            ),
            None,
        )
        .unwrap();

    // While `reap_gate` is held, a concurrent `reap()` returns 0 immediately without stepping.
    {
        let _held = engine.shared.reap_gate.try_enter().expect("reap_gate free");
        assert_eq!(engine.reap(), 0);
        assert_eq!(engine.live(), 1);
    }

    // Releasing `reap_gate` lets `reap()` drive the quantum to retirement and report exact local
    // retirement count (1 across the graph's stages, never double-counted).
    let mut total_reaped = 0usize;
    while engine.live() > 0 {
        total_reaped += engine.reap();
    }
    assert_eq!(total_reaped, 1);
    assert_eq!(engine.live(), 0);
    let mut pulled = Vec::new();
    engine.pull(&mut |fr| pulled.push(fr), &mut |_| false, u64::MAX);
    assert_eq!(pulled.len(), 1);
    assert_eq!(engine.pending(), 0);
}

#[test]
fn blocking_fs_eintr_retries_blocking_ops_and_workflows_without_retrying_close() {
    let transport = FakeTransport::new();
    transport.blocking_fs.store(true, Ordering::Release);
    let engine =
        IoStageEngine::unattached(transport.clone(), &unpaced_options(Clock::wall())).unwrap();
    let source = engine.source().expect("unattached source");
    let rx = Arc::new(Receiver::default());
    source.clone().add_downstream(rx.clone());

    let eintr = || io::Error::from(io::ErrorKind::Interrupted);

    // 1. BlockingOp::Read retries EINTR without losing moved bytes.
    transport.push_blocking(BlockingStepResult::Error(eintr()));
    transport.push_blocking(BlockingStepResult::Done(StepOutcome::Bytes(3)));
    transport.push_blocking(BlockingStepResult::Error(eintr()));
    transport.push_blocking(BlockingStepResult::Done(StepOutcome::Bytes(5)));
    engine
        .start_quantum(
            IoQuantum::blocking(
                BlockingOpKind::Read {
                    file: 10,
                    offset: 0,
                    piece_size: 4,
                    total: 8,
                    moved: 0,
                    deadline: None,
                },
                Some(
                    IoBuf {
                        bytes: vec![0; 8],
                        filled: 0,
                    }
                    .into(),
                ),
                Then::Io(Box::new(|done| result_frame(820, done))),
            ),
            None,
        )
        .unwrap();
    let mut frames = drive_unattached(&source, &rx, &[820]);
    let done = frames
        .pop()
        .unwrap()
        .downcast::<ResultFrame<IoDone>>()
        .unwrap()
        .into_inner()
        .1
        .value
        .unwrap();
    assert_eq!(done.result.unwrap(), 8);

    // 2. RenameDurable in blocking-fs mode retries EINTR on open/rename/fsync, never on close.
    transport.push_blocking(BlockingStepResult::Error(eintr()));
    transport.push_blocking(BlockingStepResult::Done(StepOutcome::Handle(55)));
    transport.push_blocking(BlockingStepResult::Error(eintr()));
    transport.push_blocking(BlockingStepResult::Done(StepOutcome::Unit));
    transport.push_blocking(BlockingStepResult::Error(eintr()));
    transport.push_blocking(BlockingStepResult::Done(StepOutcome::Unit));
    transport.push_blocking(BlockingStepResult::Error(eintr()));
    engine
        .start_quantum(
            IoQuantum::rename_durable(
                PathBuf::from("/tmp/a"),
                PathBuf::from("/tmp/b"),
                Then::Unit(Box::new(|res| result_frame(821, res))),
            ),
            None,
        )
        .unwrap();
    let mut frames = drive_unattached(&source, &rx, &[821]);
    frames
        .pop()
        .unwrap()
        .downcast::<ResultFrame<io::Result<()>>>()
        .unwrap()
        .into_inner()
        .1
        .value
        .unwrap()
        .unwrap();
    assert_eq!(transport.closed_fds(), vec![55]);

    // 3. ListDir in blocking-fs mode retries EINTR on open/chunk, never on close.
    transport.push_blocking(BlockingStepResult::Error(eintr()));
    transport.push_blocking(BlockingStepResult::Done(StepOutcome::Handle(66)));
    transport.push_blocking(BlockingStepResult::Error(eintr()));
    transport.push_blocking(BlockingStepResult::Done(StepOutcome::DirChunk {
        entries: Vec::new(),
        done: true,
    }));
    transport.push_blocking(BlockingStepResult::Error(eintr()));
    engine
        .start_quantum(
            IoQuantum::list_dir(
                PathBuf::from("/tmp/dir"),
                Then::DirList(Box::new(|res| result_frame(822, res))),
            ),
            None,
        )
        .unwrap();
    let mut frames = drive_unattached(&source, &rx, &[822]);
    let entries = frames
        .pop()
        .unwrap()
        .downcast::<ResultFrame<io::Result<Vec<DirEntry>>>>()
        .unwrap()
        .into_inner()
        .1
        .value
        .unwrap()
        .unwrap();
    assert!(entries.is_empty());
    assert_eq!(transport.closed_fds(), vec![55, 66]);
}

#[test]
fn graceful_shutdown_completes_immediately_with_long_deadline_op_finished_early() {
    let clock = StepClock::new();
    let transport = FakeTransport::new();
    transport.set_host_deadlines(true);
    let options = unpaced_options(Clock::stepped(clock));
    let engine = IoStageEngine::unattached(transport.clone(), &options).unwrap();
    let source = engine.source().expect("unattached source");
    let rx = Arc::new(Receiver::default());
    source.clone().add_downstream(rx.clone());

    // Submit a direct op with a 10-second host deadline and complete it immediately without
    // advancing the clock, leaving an orphaned DeadlineTimer parked at +10s.
    let submitted = engine
        .submit_direct(
            PrimitiveOp::Recv { sock: 77 },
            IoBuf {
                bytes: vec![0; 4],
                filled: 0,
            }
            .into(),
            DirectKind::SingleFills,
            Then::Io(Box::new(|done| result_frame(801, done))),
            Some(Duration::from_secs(10)),
            None,
        )
        .unwrap();
    assert!(matches!(submitted, DirectSubmitResult::Direct(_)));

    // Step once so the DeadlineTimer parks itself on RetryAt(+10s).
    let mut step_frames = Vec::new();
    source.pull(&mut |f| step_frames.push(f), &mut |_| false, 64);
    for frame in step_frames {
        DefaultExecutor::new().run(frame);
    }

    let raw_live = Arc::new(AtomicUsize::new(usize::MAX));
    let fired = Arc::new(AtomicUsize::new(0));
    let (probe, record, runs) = (Arc::downgrade(&engine), raw_live.clone(), fired.clone());
    assert!(
        engine
            .on_complete(Box::new(move || {
                record.store(probe.upgrade().unwrap().graph.live(), Ordering::SeqCst);
                runs.fetch_add(1, Ordering::SeqCst);
            }))
            .is_ok()
    );

    // Begin graceful shutdown while the op is in flight, then complete it early.
    engine.complete_gracefully();
    assert!(!engine.is_complete());
    transport.complete_next_direct(Ok(StepOutcome::Bytes(4)));
    let frames = drive_unattached(&source, &rx, &[801]);
    assert_eq!(frames.len(), 1);
    assert_eq!(
        take_result::<IoDone>(frames.into_iter().next().unwrap())
            .result
            .unwrap(),
        4
    );

    // Graceful shutdown must complete immediately without advancing the clock to +10s.
    assert_eq!(engine.pending(), 0);
    assert!(engine.is_complete());
    assert!(rx.is_completed());
    assert_eq!(fired.load(Ordering::SeqCst), 1, "the callback ran once");
    // The orphaned deadline timer retired cleanly before the graph completed.
    assert_eq!(engine.live(), 0);
    assert_eq!(engine.graph.live(), 0);
    assert_eq!(raw_live.load(Ordering::SeqCst), 0);
    assert_eq!(engine.shared.deadline_timers.load(Ordering::SeqCst), 0);
}

#[test]
fn raced_timeout_during_multi_piece_bind_preserves_limit_passed_and_moved() {
    let clock = StepClock::new();
    let transport = FakeTransport::new();
    transport.set_host_deadlines(true);
    transport.set_fail_on_raced_bind(true);
    let options = unpaced_options(Clock::stepped(clock));
    let engine = IoStageEngine::unattached(transport.clone(), &options).unwrap();
    let source = engine.source().expect("unattached source");
    let rx = Arc::new(Receiver::default());
    source.clone().add_downstream(rx.clone());

    let DirectSubmitResult::Direct(op_id) = engine
        .submit_direct(
            PrimitiveOp::ReadPiece {
                file: 88,
                offset: 0,
                buf_offset: 0,
                len: 4,
            },
            IoBuf {
                bytes: vec![0; 10],
                filled: 0,
            }
            .into(),
            DirectKind::Transfer {
                kind: MultiPieceKind::Read {
                    file: 88,
                    offset: 0,
                },
                piece_size: 4,
                total: 10,
            },
            Then::Io(Box::new(|done| result_frame(802, done))),
            Some(Duration::from_millis(50)),
            None,
        )
        .unwrap()
    else {
        panic!("expected direct submit");
    };

    // First piece moves 4 bytes and promotes into MultiPiece with moved = 4.
    transport.complete_next_direct_with(
        |buf| buf.bytes_mut()[..4].copy_from_slice(b"abcd"),
        Ok(StepOutcome::Bytes(4)),
    );

    // Race timeout right before `binder.bind` on piece 2 so `try_submit_primitive` returns
    // `CompletedError(Cancelled::error(0))` while `CancelHandle::end_reason()` is `TimedOut`.
    let cancel_table = engine.shared.cancel_table.clone();
    let t_hook = transport.clone();
    transport.set_on_before_bind(move || {
        cancel_table.timeout(op_id, &*t_hook);
    });

    let frames = drive_unattached(&source, &rx, &[802]);
    assert_eq!(frames.len(), 1);
    let done = take_result::<IoDone>(frames.into_iter().next().unwrap());
    let err = done.result.unwrap_err();
    assert!(LimitPassed::is(&err), "expected LimitPassed, got {err:?}");
    assert_eq!(LimitPassed::moved_of(&err), Some(4));
    assert_eq!(engine.pending(), 0);
}

#[test]
fn reap_drains_bounded_batches_without_redundant_idle_polls_and_wakes_on_deadline_timeout() {
    let clock = StepClock::new();
    let transport = FakeTransport::new();
    transport.set_host_deadlines(true);
    transport.set_complete_on_cancel(true);
    transport.set_poll_batch_cap(2);

    let options = unpaced_options(Clock::stepped(clock.clone()));
    let engine = IoStageEngine::unattached(transport.clone(), &options).unwrap();

    // 1. Five ready direct completions with a batch cap of 2 must all drain in a single `reap()`.
    for id in 901u64..=905 {
        engine
            .submit_direct(
                PrimitiveOp::Recv { sock: id as usize },
                IoBuf {
                    bytes: vec![0; 4],
                    filled: 0,
                }
                .into(),
                DirectKind::SingleFills,
                Then::Io(Box::new(move |done| result_frame(id, done))),
                None,
                None,
            )
            .unwrap();
        transport.complete_next_direct(Ok(StepOutcome::Bytes(4)));
    }

    assert_eq!(engine.reap(), 5);
    let mut pulled = Vec::new();
    engine.pull(&mut |f| pulled.push(f), &mut |_| false, u64::MAX);
    assert_eq!(pulled.len(), 5);
    assert_eq!(engine.pending(), 0);
    assert_eq!(transport.poll_calls.load(Ordering::Relaxed), 3);

    // 2. An idle direct op alongside a multi-piece yielding BlockingOp must poll the transport
    //    only once during the `reap()` that drives all yielding pieces to completion.
    let idle_id = engine
        .submit_direct(
            PrimitiveOp::Recv { sock: 99 },
            IoBuf {
                bytes: vec![0; 4],
                filled: 0,
            }
            .into(),
            DirectKind::SingleFills,
            Then::Io(Box::new(|done| result_frame(910, done))),
            Some(Duration::from_millis(50)),
            None,
        )
        .unwrap()
        .op_id();

    transport.push_blocking(BlockingStepResult::Done(StepOutcome::Bytes(4)));
    transport.push_blocking(BlockingStepResult::Done(StepOutcome::Bytes(4)));
    transport.push_blocking(BlockingStepResult::Done(StepOutcome::Bytes(4)));
    engine
        .start_quantum(
            IoQuantum::blocking(
                BlockingOpKind::Read {
                    file: 12,
                    offset: 0,
                    piece_size: 4,
                    total: 12,
                    moved: 0,
                    deadline: None,
                },
                Some(
                    IoBuf {
                        bytes: vec![0; 12],
                        filled: 0,
                    }
                    .into(),
                ),
                Then::Io(Box::new(|done| result_frame(911, done))),
            ),
            None,
        )
        .unwrap();

    let polls_before = transport.poll_calls.load(Ordering::Relaxed);
    assert_eq!(engine.reap(), 1);
    assert_eq!(
        transport.poll_calls.load(Ordering::Relaxed) - polls_before,
        1,
        "yielding BlockingOp rounds must not trigger redundant idle transport polls"
    );
    let mut read_frames = Vec::new();
    engine.pull(&mut |f| read_frames.push(f), &mut |_| false, u64::MAX);
    assert_eq!(read_frames.len(), 1);
    assert_eq!(
        take_result::<IoDone>(read_frames.pop().unwrap())
            .result
            .unwrap(),
        12
    );

    // 3. Advancing the stepped clock past the idle op's deadline makes `DeadlineTimer` fire
    //    `timeout()` and bump `events`, so a single `reap()` cancels and reaps `LimitPassed`.
    clock.advance_by(Duration::from_millis(50));
    assert_eq!(engine.reap(), 1);
    assert_eq!(transport.cancelled_ids().len(), 1);
    assert!(!engine.shared.cancel_table.is_live(idle_id));
    let mut timed_out = Vec::new();
    engine.pull(&mut |f| timed_out.push(f), &mut |_| false, u64::MAX);
    assert_eq!(timed_out.len(), 1);
    let err = take_result::<IoDone>(timed_out.pop().unwrap())
        .result
        .unwrap_err();
    assert!(LimitPassed::is(&err), "expected LimitPassed, got {err:?}");
    assert_eq!(engine.pending(), 0);
}

/// What a completion callback saw of the engine and of the frames it owned when it ran.
#[derive(Default)]
struct Seen {
    runs: AtomicUsize,
    live: AtomicUsize,
    pending: AtomicUsize,
    released: AtomicBool,
}

/// A callback that records the engine's live quanta and pending operations, and whether `released` was set.
fn probing(
    engine: &Arc<IoStageEngine<FakeTransport>>,
    seen: &Arc<Seen>,
    released: impl Fn() -> bool + Send + 'static,
) -> Callback {
    let (engine, seen) = (Arc::downgrade(engine), seen.clone());
    Box::new(move || {
        let engine = engine.upgrade().expect("the engine outlives its callback");
        seen.live.store(engine.live(), Ordering::SeqCst);
        seen.pending.store(engine.pending(), Ordering::SeqCst);
        seen.released.store(released(), Ordering::SeqCst);
        seen.runs.fetch_add(1, Ordering::SeqCst);
    })
}

fn blocking_unit_quantum(id: u64, then_drop: DropTracker) -> IoQuantum {
    IoQuantum::blocking(
        BlockingOpKind::Single {
            op: PrimitiveOp::SyncFile {
                file: id as usize,
                data_only: true,
            },
            fills: false,
        },
        None,
        Then::Unit(Box::new(move |_| result_frame(id, then_drop))),
    )
}

#[test]
fn a_graceful_close_fires_the_callback_with_nothing_pending_and_no_quantum_live() {
    let transport = FakeTransport::new();
    let engine =
        IoStageEngine::unattached(transport.clone(), &unpaced_options(Clock::wall())).unwrap();
    let source = engine.source().expect("unattached source");
    let rx = Arc::new(Receiver::default());
    source.clone().add_downstream(rx.clone());
    transport.push_blocking(BlockingStepResult::Done(StepOutcome::Unit));
    engine
        .start_quantum(blocking_unit_quantum(7, DropTracker(Arc::default())), None)
        .unwrap();
    let seen = Arc::new(Seen::default());
    assert!(engine.on_complete(probing(&engine, &seen, || true)).is_ok());
    engine.complete_gracefully();
    assert_eq!(seen.runs.load(Ordering::SeqCst), 0, "an operation is open");
    let frames = drive_unattached(&source, &rx, &[7]);
    assert_eq!(frames.len(), 1);
    assert_eq!(seen.runs.load(Ordering::SeqCst), 1, "once, at the end");
    assert_eq!(seen.live.load(Ordering::SeqCst), 0, "no quantum was live");
    assert_eq!(seen.pending.load(Ordering::SeqCst), 0);
    assert!(rx.is_completed());
    engine.complete_gracefully();
    assert_eq!(seen.runs.load(Ordering::SeqCst), 1, "never twice");
}

/// A receiver that panics when told the source completed.
struct PanickingReceiver;

impl LatticeTerminal for PanickingReceiver {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for PanickingReceiver {
    fn push(&self, _frame: FrameBox) {}

    fn on_complete(&self) {
        panic!("receiver failed");
    }

    fn on_error(&self, _error: Failure) {}
}

#[test]
fn a_forced_close_with_a_panicking_receiver_returns_and_fires_once() {
    let transport = FakeTransport::new();
    let engine =
        IoStageEngine::unattached(transport.clone(), &unpaced_options(Clock::wall())).unwrap();
    let source = engine.source().expect("unattached source");
    source.clone().add_downstream(Arc::new(PanickingReceiver));
    let seen = Arc::new(Seen::default());
    assert!(engine.on_complete(probing(&engine, &seen, || true)).is_ok());
    engine.complete();
    assert_eq!(seen.runs.load(Ordering::SeqCst), 1);
    assert_eq!(seen.pending.load(Ordering::SeqCst), 0);
    engine.complete();
    assert_eq!(seen.runs.load(Ordering::SeqCst), 1, "never twice");
}

#[test]
fn the_graph_completing_by_itself_reaches_the_completion_callback() {
    let transport = FakeTransport::new();
    let engine =
        IoStageEngine::unattached(transport.clone(), &unpaced_options(Clock::wall())).unwrap();
    let source = engine.source().expect("unattached source");
    let seen = Arc::new(Seen::default());
    assert!(engine.on_complete(probing(&engine, &seen, || true)).is_ok());
    assert!(!engine.shared.graph_completed.load(Ordering::SeqCst));
    // The third way `is_complete` reports: only the graph's own source completed.
    engine.graph.complete_gracefully();
    source.pull(&mut |_| {}, &mut |_| false, 1);
    assert!(engine.is_complete());
    assert!(!engine.shared.graph_completed.load(Ordering::SeqCst));
    assert_eq!(seen.runs.load(Ordering::SeqCst), 1);
    assert_eq!(seen.live.load(Ordering::SeqCst), 0);
}

#[test]
fn a_forced_close_that_loses_the_give_up_claim_fires_when_the_holder_has_given_up() {
    let transport = FakeTransport::new();
    let engine =
        IoStageEngine::unattached(transport.clone(), &unpaced_options(Clock::wall())).unwrap();
    let source = engine.source().expect("unattached source");
    let rx = Arc::new(Receiver::default());
    source.clone().add_downstream(rx.clone());
    let seen = Arc::new(Seen::default());
    let released = [
        Arc::new(AtomicBool::new(false)),
        Arc::new(AtomicBool::new(false)),
    ];
    for (id, flag) in [7, 8].into_iter().zip(&released) {
        transport.push_blocking(BlockingStepResult::Done(StepOutcome::Unit));
        engine
            .start_quantum(blocking_unit_quantum(id, DropTracker(flag.clone())), None)
            .unwrap();
    }
    let all_released = released.clone();
    assert!(
        engine
            .on_complete(probing(&engine, &seen, move || {
                all_released.iter().all(|flag| flag.load(Ordering::SeqCst))
            }))
            .is_ok()
    );
    // Retire both into `completed`, handing neither out.
    while engine.live() > 0 {
        let mut step_frames = Vec::new();
        source.pull(&mut |fr| step_frames.push(fr), &mut |_| false, u64::MAX);
        for fr in step_frames {
            DefaultExecutor::new().run(fr);
        }
    }
    assert_eq!(engine.pending(), 2);
    // The consumer closes the engine while the pull holds the ready queue, so the give-up drain cannot enter.
    let mut seen_inside = None;
    let handed = engine.pull(
        &mut |frame| {
            engine.complete();
            seen_inside = Some(seen.runs.load(Ordering::SeqCst));
            drop(frame);
        },
        &mut |_| false,
        1,
    );
    assert_eq!(handed, 1);
    assert_eq!(seen_inside, Some(0), "the holder's drain had not run yet");
    assert_eq!(seen.runs.load(Ordering::SeqCst), 1, "fired once, after it");
    assert_eq!(seen.pending.load(Ordering::SeqCst), 0, "nothing left");
    assert_eq!(seen.live.load(Ordering::SeqCst), 0);
    assert!(
        seen.released.load(Ordering::SeqCst),
        "the given-up frames were gone"
    );
}

#[test]
fn a_kill_while_pull_holds_ready_queue_waits_until_remaining_frames_are_pulled() {
    let transport = FakeTransport::new();
    let engine =
        IoStageEngine::unattached(transport.clone(), &unpaced_options(Clock::wall())).unwrap();
    let source = engine.source().expect("unattached source");
    let rx = Arc::new(Receiver::default());
    source.clone().add_downstream(rx.clone());
    let seen = Arc::new(Seen::default());
    let released = [
        Arc::new(AtomicBool::new(false)),
        Arc::new(AtomicBool::new(false)),
    ];
    for (id, flag) in [7, 8].into_iter().zip(&released) {
        transport.push_blocking(BlockingStepResult::Done(StepOutcome::Unit));
        engine
            .start_quantum(blocking_unit_quantum(id, DropTracker(flag.clone())), None)
            .unwrap();
    }
    let all_released = released.clone();
    assert!(
        engine
            .on_complete(probing(&engine, &seen, move || {
                all_released.iter().all(|flag| flag.load(Ordering::SeqCst))
            }))
            .is_ok()
    );
    // Retire both into `completed`, handing neither out.
    while engine.live() > 0 {
        let mut step_frames = Vec::new();
        source.pull(&mut |fr| step_frames.push(fr), &mut |_| false, u64::MAX);
        for fr in step_frames {
            DefaultExecutor::new().run(fr);
        }
    }
    assert_eq!(engine.pending(), 2);
    // The consumer calls kill_all_and_complete while pulling frame 1; frame 2 remains deliverable.
    let mut seen_inside = None;
    let handed = engine.pull(
        &mut |frame| {
            engine.kill_all_and_complete();
            seen_inside = Some(seen.runs.load(Ordering::SeqCst));
            drop(frame);
        },
        &mut |_| false,
        1,
    );
    assert_eq!(handed, 1);
    assert_eq!(seen_inside, Some(0), "second ready frame is still pending");
    assert_eq!(seen.runs.load(Ordering::SeqCst), 0);
    assert_eq!(engine.pending(), 1);
    let second = engine.pull(&mut drop, &mut |_| false, 1);
    assert_eq!(second, 1);
    assert_eq!(seen.runs.load(Ordering::SeqCst), 1, "fired once, after it");
    assert_eq!(seen.pending.load(Ordering::SeqCst), 0, "nothing left");
    assert_eq!(seen.live.load(Ordering::SeqCst), 0);
    assert!(
        seen.released.load(Ordering::SeqCst),
        "both delivered frames were released"
    );
}

#[test]
fn a_kill_fires_the_callback_only_after_the_cancelled_operation_ended() {
    let transport = FakeTransport::new();
    let engine =
        IoStageEngine::unattached(transport.clone(), &unpaced_options(Clock::wall())).unwrap();
    let source = engine.source().expect("unattached source");
    let rx = Arc::new(Receiver::default());
    source.clone().add_downstream(rx.clone());
    let dropped = Arc::new(AtomicBool::new(false));
    let tracker = DropTracker(dropped.clone());
    engine
        .submit_direct(
            PrimitiveOp::Recv { sock: 31 },
            IoBuf {
                bytes: vec![0; 8],
                filled: 0,
            }
            .into(),
            DirectKind::SingleFills,
            Then::Io(Box::new(move |done| {
                let _keep = tracker;
                result_frame(31, done)
            })),
            None,
            None,
        )
        .unwrap();
    let seen = Arc::new(Seen::default());
    assert!(
        engine
            .on_complete(probing(&engine, &seen, {
                let dropped = dropped.clone();
                move || dropped.load(Ordering::SeqCst)
            }))
            .is_ok()
    );
    engine.kill_all_and_complete();
    assert_eq!(seen.runs.load(Ordering::SeqCst), 0, "the operation is open");
    transport.complete_next_direct(Err(Cancelled::error(0)));
    source.request(1);
    let mut frames = rx.take_all();
    assert_eq!(frames.len(), 1);
    let done = take_result::<IoDone>(frames.pop().unwrap());
    assert!(Cancelled::is(&done.result.unwrap_err()));
    assert_eq!(seen.runs.load(Ordering::SeqCst), 1);
    assert_eq!(seen.pending.load(Ordering::SeqCst), 0);
    assert_eq!(seen.live.load(Ordering::SeqCst), 0);
    assert!(seen.released.load(Ordering::SeqCst), "its buffer was freed");
}

#[test]
fn hand_driven_reap_completes_graceful_close_and_staged_kill_without_source_handle() {
    // 1. Hand-driven graceful close with an in-flight staged op, without source() or add_downstream.
    let transport = FakeTransport::new();
    let engine =
        IoStageEngine::unattached(transport.clone(), &unpaced_options(Clock::wall())).unwrap();
    let seen = Arc::new(Seen::default());
    assert!(engine.on_complete(probing(&engine, &seen, || true)).is_ok());
    engine
        .start_quantum(
            IoQuantum::win_pool(
                WinPoolOpKind::FileLen { file: 9 },
                IoBuf::default().into(),
                None,
                Then::Len(Box::new(|res| result_frame(901, res))),
            ),
            None,
        )
        .unwrap();
    assert_eq!(engine.reap(), 0);
    engine.complete_gracefully();
    assert!(!engine.is_complete());
    assert_eq!(seen.runs.load(Ordering::SeqCst), 0);

    transport.fire_next_host(Ok(StepOutcome::Len(128)));
    assert_eq!(engine.reap(), 1);
    let mut pulled = Vec::new();
    assert_eq!(
        engine.pull(
            &mut |frame| pulled.push(frame.header().id_hash()),
            &mut |_| false,
            4,
        ),
        1
    );
    assert_eq!(pulled, [901]);
    assert_eq!(engine.pending(), 0);
    assert_eq!(engine.reap(), 0);
    assert!(engine.is_complete());
    assert_eq!(seen.runs.load(Ordering::SeqCst), 1);
    assert_eq!(seen.live.load(Ordering::SeqCst), 0);
    assert_eq!(seen.pending.load(Ordering::SeqCst), 0);

    // 2. Hand-driven kill_all_and_complete with an in-flight staged op, without source() or add_downstream.
    let transport = FakeTransport::new();
    let engine =
        IoStageEngine::unattached(transport.clone(), &unpaced_options(Clock::wall())).unwrap();
    let seen = Arc::new(Seen::default());
    assert!(engine.on_complete(probing(&engine, &seen, || true)).is_ok());
    engine
        .start_quantum(
            IoQuantum::win_pool(
                WinPoolOpKind::FileLen { file: 10 },
                IoBuf::default().into(),
                None,
                Then::Len(Box::new(|res| result_frame(902, res))),
            ),
            None,
        )
        .unwrap();
    assert_eq!(engine.reap(), 0);
    engine.kill_all_and_complete();
    assert!(!engine.is_complete());
    assert_eq!(seen.runs.load(Ordering::SeqCst), 0);

    transport.fire_next_host(Ok(StepOutcome::Len(256)));
    assert_eq!(engine.reap(), 1);
    assert!(!engine.is_complete());
    let mut pulled = Vec::new();
    assert_eq!(
        engine.pull(
            &mut |frame| pulled.push(frame.header().id_hash()),
            &mut |_| false,
            4,
        ),
        1
    );
    assert_eq!(pulled, [902]);
    assert!(engine.is_complete());
    assert_eq!(seen.runs.load(Ordering::SeqCst), 1);
    assert_eq!(seen.live.load(Ordering::SeqCst), 0);
    assert_eq!(seen.pending.load(Ordering::SeqCst), 0);
}

#[test]
fn hand_driven_graceful_close_retires_orphaned_long_deadline_timer() {
    let clock = StepClock::new();
    let transport = FakeTransport::new();
    transport.set_host_deadlines(true);
    let options = unpaced_options(Clock::stepped(clock));
    let engine = IoStageEngine::unattached(transport.clone(), &options).unwrap();

    let submitted = engine
        .submit_direct(
            PrimitiveOp::Recv { sock: 78 },
            IoBuf {
                bytes: vec![0; 4],
                filled: 0,
            }
            .into(),
            DirectKind::SingleFills,
            Then::Io(Box::new(|done| result_frame(951, done))),
            Some(Duration::from_secs(10)),
            None,
        )
        .unwrap();
    assert!(matches!(submitted, DirectSubmitResult::Direct(_)));

    // Park the DeadlineTimer on RetryAt(+10s) without advancing the stepped clock.
    assert_eq!(engine.reap(), 0);
    assert_eq!(engine.graph.live(), 1);
    assert_eq!(engine.shared.deadline_timers.load(Ordering::SeqCst), 1);

    let raw_live = Arc::new(AtomicUsize::new(usize::MAX));
    let fired = Arc::new(AtomicUsize::new(0));
    let (probe, record, runs) = (Arc::downgrade(&engine), raw_live.clone(), fired.clone());
    assert!(
        engine
            .on_complete(Box::new(move || {
                record.store(probe.upgrade().unwrap().graph.live(), Ordering::SeqCst);
                runs.fetch_add(1, Ordering::SeqCst);
            }))
            .is_ok()
    );

    engine.complete_gracefully();
    assert!(!engine.is_complete());
    assert_eq!(fired.load(Ordering::SeqCst), 0);

    transport.complete_next_direct(Ok(StepOutcome::Bytes(4)));
    assert_eq!(engine.reap(), 1);
    let mut pulled = Vec::new();
    assert_eq!(
        engine.pull(&mut |frame| pulled.push(frame), &mut |_| false, 4),
        1
    );
    assert_eq!(
        take_result::<IoDone>(pulled.pop().unwrap()).result.unwrap(),
        4
    );
    assert_eq!(engine.pending(), 0);

    // One more reap retires the killed timer and completes the engine without advancing the clock.
    assert_eq!(engine.reap(), 0);
    assert!(engine.is_complete());
    assert_eq!(engine.live(), 0);
    assert_eq!(engine.graph.live(), 0);
    assert_eq!(engine.shared.deadline_timers.load(Ordering::SeqCst), 0);
    assert_eq!(fired.load(Ordering::SeqCst), 1);
    assert_eq!(raw_live.load(Ordering::SeqCst), 0);
}

#[test]
fn kill_all_and_complete_retires_parked_long_deadline_timer() {
    // 1. Unattached source with pending == 0 and a parked +10s DeadlineTimer.
    let clock = StepClock::new();
    let transport = FakeTransport::new();
    transport.set_host_deadlines(true);
    let options = unpaced_options(Clock::stepped(clock));
    let engine = IoStageEngine::unattached(transport.clone(), &options).unwrap();
    let source = engine.source().expect("unattached source");
    let rx = Arc::new(Receiver::default());
    source.clone().add_downstream(rx.clone());

    let submitted = engine
        .submit_direct(
            PrimitiveOp::Recv { sock: 79 },
            IoBuf {
                bytes: vec![0; 4],
                filled: 0,
            }
            .into(),
            DirectKind::SingleFills,
            Then::Io(Box::new(|done| result_frame(952, done))),
            Some(Duration::from_secs(10)),
            None,
        )
        .unwrap();
    assert!(matches!(submitted, DirectSubmitResult::Direct(_)));

    // Park the timer on RetryAt(+10s), then complete the op early so only the timer stays live.
    for _ in 0..2 {
        let mut step_frames = Vec::new();
        source.pull(&mut |f| step_frames.push(f), &mut |_| false, 64);
        for frame in step_frames {
            DefaultExecutor::new().run(frame);
        }
    }
    transport.complete_next_direct(Ok(StepOutcome::Bytes(4)));
    let frames = drive_unattached(&source, &rx, &[952]);
    assert_eq!(frames.len(), 1);
    assert_eq!(engine.pending(), 0);
    assert_eq!(engine.graph.live(), 1);
    assert_eq!(engine.shared.deadline_timers.load(Ordering::SeqCst), 1);

    let raw_live = Arc::new(AtomicUsize::new(usize::MAX));
    let fired = Arc::new(AtomicUsize::new(0));
    let (probe, record, runs) = (Arc::downgrade(&engine), raw_live.clone(), fired.clone());
    assert!(
        engine
            .on_complete(Box::new(move || {
                record.store(probe.upgrade().unwrap().graph.live(), Ordering::SeqCst);
                runs.fetch_add(1, Ordering::SeqCst);
            }))
            .is_ok()
    );

    engine.kill_all_and_complete();
    assert!(!engine.is_complete());
    let extra = drive_unattached(&source, &rx, &[]);
    assert!(extra.is_empty());
    assert!(engine.is_complete());
    assert!(rx.is_completed());
    assert_eq!(engine.live(), 0);
    assert_eq!(engine.graph.live(), 0);
    assert_eq!(engine.shared.deadline_timers.load(Ordering::SeqCst), 0);
    assert_eq!(fired.load(Ordering::SeqCst), 1);
    assert_eq!(raw_live.load(Ordering::SeqCst), 0);

    // 2. Hand-driven reap() with an in-flight direct op and its parked +10s DeadlineTimer.
    let clock = StepClock::new();
    let transport = FakeTransport::new();
    transport.set_host_deadlines(true);
    transport.set_complete_on_cancel(true);
    let options = unpaced_options(Clock::stepped(clock));
    let engine = IoStageEngine::unattached(transport.clone(), &options).unwrap();

    let submitted = engine
        .submit_direct(
            PrimitiveOp::Recv { sock: 80 },
            IoBuf {
                bytes: vec![0; 4],
                filled: 0,
            }
            .into(),
            DirectKind::SingleFills,
            Then::Io(Box::new(|done| result_frame(953, done))),
            Some(Duration::from_secs(10)),
            None,
        )
        .unwrap();
    assert!(matches!(submitted, DirectSubmitResult::Direct(_)));
    assert_eq!(engine.reap(), 0);
    assert_eq!(engine.graph.live(), 1);
    assert_eq!(engine.shared.deadline_timers.load(Ordering::SeqCst), 1);

    let raw_live = Arc::new(AtomicUsize::new(usize::MAX));
    let fired = Arc::new(AtomicUsize::new(0));
    let (probe, record, runs) = (Arc::downgrade(&engine), raw_live.clone(), fired.clone());
    assert!(
        engine
            .on_complete(Box::new(move || {
                record.store(probe.upgrade().unwrap().graph.live(), Ordering::SeqCst);
                runs.fetch_add(1, Ordering::SeqCst);
            }))
            .is_ok()
    );

    engine.kill_all_and_complete();
    assert!(!engine.is_complete());
    assert_eq!(engine.reap(), 1);
    let mut pulled = Vec::new();
    assert_eq!(
        engine.pull(&mut |frame| pulled.push(frame), &mut |_| false, 4),
        1
    );
    let done = take_result::<IoDone>(pulled.pop().unwrap());
    assert!(Cancelled::is(&done.result.unwrap_err()));
    assert_eq!(engine.pending(), 0);
    // One more reap retires the killed timer and completes the engine without advancing the clock.
    let _ = engine.reap();
    assert!(engine.is_complete());
    assert_eq!(engine.pending(), 0);
    assert_eq!(engine.live(), 0);
    assert_eq!(engine.graph.live(), 0);
    assert_eq!(engine.shared.deadline_timers.load(Ordering::SeqCst), 0);
    assert_eq!(fired.load(Ordering::SeqCst), 1);
    assert_eq!(raw_live.load(Ordering::SeqCst), 0);
}

#[test]
fn attached_graceful_close_retires_orphaned_long_deadline_timer() {
    struct NotifyFrame<T> {
        value: Option<T>,
        tx: Option<mpsc::Sender<T>>,
    }

    impl<T: Send + 'static> Frame for NotifyFrame<T> {
        fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
            if let (Some(tx), Some(value)) = (self.tx.take(), self.value.take()) {
                let _ = tx.send(value);
            }
            Ok(())
        }
    }

    let park = Duration::from_micros(100);
    let idle = IdlePolicy::fixed(park, IdlePolicy::DEFAULT_CONTENTION_HALF_LIFE)
        .unwrap()
        .with_unproductive_park(park);
    let fragment = FragmentConfig::default().with_idle_policy(idle);
    let mut cfg = LatticeConfig::new(Arc::new(BaseCloneableObject::new(
        fragment,
        DefaultExecutor::new(),
    )));
    cfg.name = "io-stage-graceful-timer-test".into();
    cfg.shard_name = "io-stage-graceful-timer-test".into();
    cfg.shutdown_timeout = Duration::from_secs(5);
    cfg.startup_timeout = Duration::from_secs(10);
    let lattice = ControlPlaneLattice::new(cfg).unwrap();
    lattice.start().unwrap();

    struct LatticeGuard(Option<Arc<ControlPlaneLattice>>);
    impl Drop for LatticeGuard {
        fn drop(&mut self) {
            if let Some(lattice) = self.0.take() {
                lattice.close().wait();
            }
        }
    }
    let lattice = LatticeGuard(Some(lattice));
    let lattice_ref = lattice.0.as_deref().unwrap();

    let clock = StepClock::new();
    let transport = FakeTransport::new();
    transport.set_host_deadlines(true);
    let mut attached_opts = unpaced_options(Clock::stepped(clock));
    attached_opts.partitions = Some(2);
    let engine = IoStageEngine::attached(transport.clone(), lattice_ref, &attached_opts).unwrap();

    let (op_tx, op_rx) = mpsc::channel();
    let submitted = engine
        .submit_direct(
            PrimitiveOp::Recv { sock: 81 },
            IoBuf {
                bytes: vec![0; 4],
                filled: 0,
            }
            .into(),
            DirectKind::SingleFills,
            Then::Io(Box::new(move |done| {
                FrameBox::new(
                    FrameHeader::new(953),
                    NotifyFrame {
                        value: Some(done.result.unwrap()),
                        tx: Some(op_tx),
                    },
                )
            })),
            Some(Duration::from_secs(10)),
            None,
        )
        .unwrap();
    assert!(matches!(submitted, DirectSubmitResult::Direct(_)));

    // Run one blocking op so workers have visited the graph and parked the DeadlineTimer.
    let (warm_tx, warm_rx) = mpsc::channel();
    transport.push_blocking(BlockingStepResult::Done(StepOutcome::Unit));
    engine
        .start_quantum(
            IoQuantum::blocking(
                BlockingOpKind::Single {
                    op: PrimitiveOp::SyncFile {
                        file: 81,
                        data_only: true,
                    },
                    fills: false,
                },
                None,
                Then::Unit(Box::new(move |_| {
                    FrameBox::new(
                        FrameHeader::new(954),
                        NotifyFrame {
                            value: Some(()),
                            tx: Some(warm_tx),
                        },
                    )
                })),
            ),
            None,
        )
        .unwrap();
    warm_rx
        .recv_timeout(Duration::from_secs(10))
        .expect("attached warmup blocking op never finished");

    let raw_live = Arc::new(AtomicUsize::new(usize::MAX));
    let fired = Arc::new(AtomicUsize::new(0));
    let (done_tx, done_rx) = mpsc::channel();
    let (probe, record, runs) = (Arc::downgrade(&engine), raw_live.clone(), fired.clone());
    assert!(
        engine
            .on_complete(Box::new(move || {
                record.store(probe.upgrade().unwrap().graph.live(), Ordering::SeqCst);
                runs.fetch_add(1, Ordering::SeqCst);
                let _ = done_tx.send(());
            }))
            .is_ok()
    );

    engine.complete_gracefully();
    assert!(!engine.is_complete());
    transport.complete_next_direct(Ok(StepOutcome::Bytes(4)));

    assert_eq!(
        op_rx
            .recv_timeout(Duration::from_secs(10))
            .expect("attached direct op completion never ran"),
        4
    );
    done_rx
        .recv_timeout(Duration::from_secs(10))
        .expect("attached graceful completion callback never fired");

    assert_eq!(engine.pending(), 0);
    assert!(engine.is_complete());
    assert_eq!(engine.live(), 0);
    assert_eq!(engine.graph.live(), 0);
    assert_eq!(engine.shared.deadline_timers.load(Ordering::SeqCst), 0);
    assert_eq!(fired.load(Ordering::SeqCst), 1);
    assert_eq!(raw_live.load(Ordering::SeqCst), 0);
}

#[cfg(any(target_os = "linux", target_os = "android"))]
#[test]
fn epoll_readiness_preserves_remaining_completions_after_unwind() {
    use std::io::Write;
    use std::os::fd::AsRawFd;
    use std::os::unix::net::UnixStream;
    use std::panic::{AssertUnwindSafe, catch_unwind, panic_any};

    use crate::positional::EpollTransport;

    struct PanicOnDrop(Arc<AtomicUsize>);

    impl Drop for PanicOnDrop {
        fn drop(&mut self) {
            self.0.fetch_add(1, Ordering::Relaxed);
            panic!("panic payload destructor");
        }
    }

    let opts = unpaced_options(Clock::wall());
    let transport = Arc::new(EpollTransport::new(&opts).unwrap());
    let engine = IoStageEngine::unattached(transport, &opts).unwrap();
    let (recv, mut send) = UnixStream::pair().unwrap();
    let drops = Arc::new(AtomicUsize::new(0));
    for id in [1, 2, 3] {
        let drops = drops.clone();
        assert!(matches!(
            engine
                .submit_direct(
                    PrimitiveOp::Recv {
                        sock: recv.as_raw_fd() as usize
                    },
                    IoBuf {
                        bytes: vec![0],
                        filled: 0
                    }
                    .into(),
                    DirectKind::SingleFills,
                    Then::Io(Box::new(move |done| {
                        if id == 2 {
                            panic_any(PanicOnDrop(drops));
                        }
                        result_frame(id, done)
                    })),
                    None,
                    None,
                )
                .unwrap(),
            DirectSubmitResult::Direct(_)
        ));
    }
    engine
        .start_quantum(
            IoQuantum::direct_retry(
                PrimitiveOp::Recv {
                    sock: recv.as_raw_fd() as usize,
                },
                IoBuf {
                    bytes: vec![0],
                    filled: 0,
                }
                .into(),
                DirectKind::SingleFills,
                None,
                Then::Io(Box::new(|done| result_frame(4, done))),
                None,
            ),
            None,
        )
        .unwrap();
    assert_eq!(engine.step_graph_once(), 1);
    assert_eq!(engine.unreaped_count(), 4);
    engine.complete_gracefully();
    send.write_all(&[1, 2, 3, 4]).unwrap();

    let marker = Arc::new(());
    let mut first = Vec::new();
    let panic = catch_unwind(AssertUnwindSafe(|| {
        engine.shared.run_readiness(0, 4, &mut |frame| {
            let id = frame.header().id_hash();
            first.push((id, take_result::<IoDone>(frame).buf.bytes[0]));
            engine.shared.run_readiness(0, 4, &mut |_| {
                panic!("a nested poll must not replay detached frames");
            });
            panic_any(marker.clone());
        });
    }))
    .expect_err("the emitter panic must propagate");
    assert!(Arc::ptr_eq(
        panic.downcast_ref::<Arc<()>>().unwrap(),
        &marker
    ));
    assert_eq!(first, [(1, 1)]);
    assert_eq!(drops.load(Ordering::Relaxed), 1);
    assert_eq!(engine.panicked(), 1);
    assert_eq!(engine.unreaped_count(), 0);
    assert_eq!(engine.pending(), 2);
    assert!(!engine.is_complete());

    engine.reap();
    let mut delivered = Vec::new();
    engine.shared.run_readiness(0, 4, &mut |frame| {
        let id = frame.header().id_hash();
        let done = take_result::<IoDone>(frame);
        assert_eq!(done.result.unwrap(), 1);
        delivered.push((id, done.buf.bytes[0]));
    });
    assert_eq!(delivered, [(3, 3), (4, 4)]);
    assert_eq!(engine.pending(), 0);
    engine.reap();
    assert!(engine.is_complete());
}

#[test]
fn reentrant_forced_close_drains_queued_completions_even_when_delivery_unwinds() {
    use std::panic::{AssertUnwindSafe, catch_unwind, panic_any};

    struct DiagnosticReceiver {
        emit: Box<dyn Fn(FrameBox) + Send + Sync>,
        completes: Arc<AtomicUsize>,
    }

    impl LatticeTerminal for DiagnosticReceiver {
        fn add_upstream(&self, _: Arc<dyn LatticeSource>) {}
    }

    impl LatticeReceiver for DiagnosticReceiver {
        fn push(&self, frame: FrameBox) {
            (self.emit)(frame);
        }

        fn on_complete(&self) {
            self.completes.fetch_add(1, Ordering::SeqCst);
        }

        fn on_error(&self, error: Failure) {
            panic!("unexpected downstream error: {error:?}");
        }
    }

    for readiness in [false, true] {
        for unwind in [false, true] {
            let transport = FakeTransport::new();
            let engine =
                IoStageEngine::unattached(transport.clone(), &unpaced_options(Clock::wall()))
                    .unwrap();
            let source = engine.source().unwrap();
            let drops = [
                Arc::new(AtomicBool::new(false)),
                Arc::new(AtomicBool::new(false)),
            ];
            for (id, dropped) in [7, 8].into_iter().zip(&drops) {
                transport.push_blocking(BlockingStepResult::Done(StepOutcome::Unit));
                engine
                    .start_quantum(
                        blocking_unit_quantum(id, DropTracker(dropped.clone())),
                        None,
                    )
                    .unwrap();
            }
            engine.reap();
            assert_eq!(
                (engine.live(), engine.pending(), engine.unreaped_count()),
                (0, 2, 0)
            );

            let seen = Arc::new(Seen::default());
            let all_dropped = drops.clone();
            assert!(
                engine
                    .on_complete(Box::new({
                        let seen = seen.clone();
                        move || {
                            seen.released.store(
                                all_dropped.iter().all(|flag| flag.load(Ordering::SeqCst)),
                                Ordering::SeqCst,
                            );
                            seen.runs.fetch_add(1, Ordering::SeqCst);
                        }
                    }))
                    .is_ok()
            );

            let completed_returned = Arc::new(AtomicBool::new(false));
            let delivered = Arc::new(Mutex::new(Vec::new()));
            let weak = Arc::downgrade(&engine);
            let downstream_completed = Arc::new(AtomicUsize::new(0));
            let receiver = Arc::new(DiagnosticReceiver {
                emit: Box::new({
                    let completed_returned = completed_returned.clone();
                    let delivered = delivered.clone();
                    let seen = seen.clone();
                    let downstream_completed = downstream_completed.clone();
                    move |frame| {
                        let id = frame.header().id_hash();
                        delivered
                            .lock()
                            .unwrap()
                            .push((id, downstream_completed.load(Ordering::SeqCst)));
                        if id == 7 {
                            weak.upgrade().unwrap().complete();
                            completed_returned.store(true, Ordering::SeqCst);
                        }
                        assert_eq!(seen.runs.load(Ordering::SeqCst), 0);
                        drop(frame);
                        if unwind {
                            panic_any(73u32);
                        }
                    }
                }),
                completes: downstream_completed,
            });
            engine.add_compat_downstream(source, receiver.clone());

            let result = catch_unwind(AssertUnwindSafe(|| {
                if readiness {
                    engine.request(2);
                } else {
                    assert_eq!(
                        engine.pull(&mut |frame| receiver.push(frame), &mut |_| false, 2),
                        2
                    );
                }
            }));
            match result {
                Err(panic) if unwind => assert_eq!(panic.downcast_ref::<u32>(), Some(&73)),
                Ok(()) if !unwind => {}
                _ => panic!("queued delivery must propagate only the receiver's panic"),
            }
            assert!(completed_returned.load(Ordering::SeqCst));
            let expected: &[(u64, usize)] = if unwind { &[(7, 0)] } else { &[(7, 0), (8, 1)] };
            assert_eq!(*delivered.lock().unwrap(), expected);

            assert_eq!(engine.pending(), 0, "queued suffix must retire");
            assert_eq!(engine.unreaped_count(), 0);
            assert!(engine.is_complete());
            assert_eq!(seen.runs.load(Ordering::SeqCst), 1);
            assert_eq!(receiver.completes.load(Ordering::SeqCst), 1);
            assert!(seen.released.load(Ordering::SeqCst));
            assert_eq!(
                drops.each_ref().map(|flag| flag.load(Ordering::SeqCst)),
                [true; 2]
            );

            assert_eq!(engine.reap(), 0);
            engine.request(16);
            assert_eq!(
                engine.pull(&mut |frame| receiver.push(frame), &mut |_| false, 16),
                0
            );
            engine.complete();
            assert_eq!(*delivered.lock().unwrap(), expected);
            assert_eq!(seen.runs.load(Ordering::SeqCst), 1);
            assert_eq!(receiver.completes.load(Ordering::SeqCst), 1);
        }
    }
}
