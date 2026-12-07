use std::collections::VecDeque;
use std::ffi::OsString;
use std::io;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use bytes::Bytes;
use euhedral_core::frames::{Failure, Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use euhedral_core::generics::{AbstractExecutor, LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_core::impls::DefaultExecutor;
use euhedral_core::ingest::{DeadLetterHandle, DeadLetterReason, IngestSink, QueueIngestSink};
use euhedral_graph::testing::StepClock;
use euhedral_graph::{Clock, Gate, HostFire, Timeline};

use super::{BlockingOpKind, DirectSubmitResult, FollowUpOp, IoQuantum, IoStageEngine};
use crate::transport::{
    BlockingStepResult, CompletionTarget, DirectCompletion, DirectKind, IoTimeline, MultiPieceKind,
    PollEmit, PrimitiveOp, StepCompletion, StepOutcome, StepResultCell, SubmitPrimitiveError,
    Transport, WinPoolOpKind,
};
use crate::{
    AsyncIoOptions, Buf, DirEntry, DirEntryKind, IoBackend, IoBuf, IoDone, IoDoneVectored, OpId,
    OpenSpec, OwnedSlice, Then, VectoredBuf,
};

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
    /// Fds closed (either through `CloseFd` primitive or synchronous `execute_blocking_step`).
    closed_fds: Mutex<Vec<usize>>,
    /// Number of `poll_partition` invocations.
    poll_calls: AtomicUsize,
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
            closed_fds: Mutex::new(Vec::new()),
            poll_calls: AtomicUsize::new(0),
        })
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
        PrimitiveOp::OpenParentDir { path } => format!("OpenParentDir({})", path.display()),
        PrimitiveOp::Rename { from, to } => format!("Rename({}->{})", from.display(), to.display()),
        PrimitiveOp::SyncDir { dir_fd } => format!("SyncDir({dir_fd})"),
        PrimitiveOp::CloseFd { fd } => format!("CloseFd({fd})"),
        PrimitiveOp::Mkdir { path } => format!("Mkdir({})", path.display()),
        PrimitiveOp::OpenDir { path } => format!("OpenDir({})", path.display()),
        PrimitiveOp::ReadDirChunk { dir_fd } => format!("ReadDirChunk({dir_fd})"),
        PrimitiveOp::JoinHandle { handle } => format!("JoinHandle({handle})"),
        PrimitiveOp::WinPoolOp { .. } => "WinPoolOp".to_owned(),
        PrimitiveOp::Open { path, .. } => format!("Open({})", path.display()),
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

    fn try_submit_primitive<'a>(
        &self,
        op: PrimitiveOp,
        buf: Buf,
        _limit: Option<Duration>,
        target: CompletionTarget<'a>,
    ) -> Result<OpId, SubmitPrimitiveError<'a>> {
        let busy = self.busy_count.load(Ordering::Acquire);
        if busy > 0 {
            self.busy_count.fetch_sub(1, Ordering::AcqRel);
            return Err(SubmitPrimitiveError::Busy { op, buf, target });
        }
        self.log.lock().unwrap().push(op_label(&op));
        let token = self.next_id.fetch_add(1, Ordering::Relaxed);
        let id = OpId::new(1, 0, token);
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
        Ok(id)
    }

    fn cancel(&self, _id: OpId) {}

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

        // Emit ready direct completions up to `limit`.
        let mut emitted = 0u64;
        while emitted < limit {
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
    assert_eq!(res, DirectSubmitResult::Promoted);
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
    let then = Then::Io(Box::new(move |_| {
        let _keep = tracker;
        result_frame(99, ())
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

    // Kill the graph while the fake kernel still holds the DMA buffer and `Gate`.
    engine.kill_all_and_complete();
    assert!(drive_unattached(&source, &rx, &[99]).is_empty());
    assert_eq!(
        engine.live(),
        1,
        "killed quantum must stay live while gate is held"
    );
    assert!(
        !dropped.load(Ordering::Acquire),
        "DMA buffer must NOT drop while kernel holds gate"
    );

    // Fake kernel finishes DMA and releases the gate -> quantum retires Killed and drops buffer.
    transport.complete_next_stepped(Ok(StepOutcome::Bytes(8)));
    let user_frames = drive_unattached(&source, &rx, &[99]);
    assert!(
        user_frames.is_empty(),
        "killed quantum must not invoke user continuation"
    );
    assert_eq!(engine.live(), 0);
    assert_eq!(engine.pending(), 0);
    assert!(
        dropped.load(Ordering::Acquire),
        "DMA buffer drops only after kernel releases gate"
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
        assert!(drive_unattached(&source, &rx, &[104]).is_empty());
        assert_eq!(engine.live(), 0);
        assert_eq!(engine.pending(), 0);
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
        assert_eq!(transport.closed_fds(), vec![44]);
        assert_eq!(engine.pending(), 0);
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
            limit: None,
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
        id: u64,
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
                    FrameBox::new(
                        FrameHeader::new(601),
                        NoFinalize {
                            id: 601,
                            finalized: f,
                        },
                    )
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
