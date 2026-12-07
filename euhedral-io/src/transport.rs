//! Platform-independent I/O transport seam consumed by [`crate::stages`].
//!
//! Layers strictly below `stages` and `AsyncIo`: carries only primitive OS/kernel operations,
//! completion targets, and timeline progress counters.

#![allow(
    dead_code,
    reason = "portable transport seam consumed by OS transport backends and stage tests"
)]

use std::fmt;
use std::io;
use std::net::SocketAddr;
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

use euhedral_core::frames::FrameBox;
use euhedral_data_structures::sync::ClaimCell;
use euhedral_graph::{Gate, HostFire, QueueId, Timeline};

use crate::{
    Buf, DirEntry, IoBackend, OpId, OpenSpec, Then, TlsRecordType, UdpRecvMeta, UdpSendMeta,
    conclude, conclude_dir_list, conclude_tls_recv, conclude_udp_recv, is_lost,
};

/// Monotonic completion counter implementing [`Timeline`] for an I/O ring or partition.
///
/// Thread safe: any poller may advance the counter while stages query it without blocking.
#[derive(Debug)]
pub(crate) struct IoTimeline {
    id: QueueId,
    name: String,
    completed: AtomicU64,
}

impl IoTimeline {
    /// Creates a new timeline counter starting at 0.
    pub(crate) fn new(name: impl Into<String>) -> Self {
        Self {
            id: QueueId::next(),
            name: name.into(),
            completed: AtomicU64::new(0),
        }
    }

    /// Advances the completion counter by `delta`, waking stages parked on [`StageError::Retry`].
    pub(crate) fn advance(&self, delta: u64) {
        if delta > 0 {
            self.completed.fetch_add(delta, Ordering::AcqRel);
        }
    }
}

impl Timeline for IoTimeline {
    fn id(&self) -> QueueId {
        self.id
    }

    fn completed(&self) -> u64 {
        self.completed.load(Ordering::Acquire)
    }

    fn name(&self) -> &str {
        &self.name
    }
}

/// Kind of operation executed on an OS thread pool (Windows `Route::Pool`).
#[derive(Clone, Debug)]
pub(crate) enum WinPoolOpKind {
    Open { path: PathBuf, spec: OpenSpec },
    Rename { from: PathBuf, to: PathBuf },
    RenameDurable { from: PathBuf, to: PathBuf },
    FileLen { file: usize },
    SyncFile { file: usize, data_only: bool },
    Truncate { file: usize, len: u64 },
    Unlink { path: PathBuf },
    ListDir { path: PathBuf },
    CreateDir { path: PathBuf },
    CreateDirAll { path: PathBuf },
}

/// One kernel or OS primitive step executed by a [`Transport`].
#[derive(Clone, Debug)]
pub(crate) enum PrimitiveOp {
    ReadPiece {
        file: usize,
        offset: u64,
        buf_offset: usize,
        len: usize,
    },
    WritePiece {
        file: usize,
        offset: u64,
        buf_offset: usize,
        len: usize,
    },
    SendPiece {
        sock: usize,
        buf_offset: usize,
        len: usize,
    },
    SendVectoredPiece {
        sock: usize,
        buf_offset: usize,
        len: usize,
    },
    Recv {
        sock: usize,
    },
    Accept {
        listener: usize,
    },
    Connect {
        sock: usize,
        to: SocketAddr,
    },
    SendTo {
        sock: usize,
        to: SocketAddr,
    },
    SendUdp {
        sock: usize,
        meta: UdpSendMeta,
    },
    RecvUdp {
        sock: usize,
    },
    RecvTls {
        sock: usize,
    },
    SendTlsControl {
        sock: usize,
        record_type: TlsRecordType,
    },
    Open {
        path: PathBuf,
        spec: OpenSpec,
    },
    OpenParentDir {
        path: PathBuf,
    },
    Rename {
        from: PathBuf,
        to: PathBuf,
    },
    SyncDir {
        dir_fd: usize,
    },
    CloseFd {
        fd: usize,
    },
    Mkdir {
        path: PathBuf,
    },
    OpenDir {
        path: PathBuf,
    },
    ReadDirChunk {
        dir_fd: usize,
    },
    Ftruncate {
        file: usize,
        len: u64,
    },
    FileLen {
        file: usize,
    },
    SyncFile {
        file: usize,
        data_only: bool,
    },
    Unlink {
        path: PathBuf,
    },
    JoinHandle {
        handle: usize,
    },
    WinPoolOp {
        kind: WinPoolOpKind,
    },
}

/// Result value produced by a completed primitive step.
#[derive(Debug)]
pub(crate) enum StepOutcome {
    /// Bytes moved by a read, write, send, or receive.
    Bytes(usize),
    /// Newly opened raw handle (descriptor or Windows `HANDLE`/`SOCKET`).
    Handle(usize),
    /// File length in bytes.
    Len(u64),
    /// Unit completion with no payload.
    Unit,
    /// One chunk of directory entries (`done == true` at end of directory).
    DirChunk { entries: Vec<DirEntry>, done: bool },
    /// Complete directory listing from a single host or blocking step.
    DirEntries(Vec<DirEntry>),
    /// UDP receive metadata.
    UdpRecv(UdpRecvMeta),
    /// Kernel TLS receive byte count and record type.
    TlsRecv(usize, TlsRecordType),
}

/// Result of a synchronous blocking step run directly on a lattice worker.
#[derive(Debug)]
pub(crate) enum BlockingStepResult {
    /// Step finished with `outcome`.
    Done(StepOutcome),
    /// Non-blocking condition (`EWOULDBLOCK` / `EAGAIN`) that should be retried later.
    WouldBlock,
    /// Terminal OS error.
    Error(io::Error),
}

/// Buffer and outcome handed back from a transport to a staged workflow through [`StepResultCell`].
pub(crate) struct StepCompletion {
    pub(crate) buf: Option<Buf>,
    pub(crate) result: io::Result<StepOutcome>,
}

/// Single-slot lock-free handoff between a transport poller/callback and a staged workflow.
///
/// Thread safe: the transport writes once before releasing a [`Gate`] or firing a [`HostFire`],
/// and the resumed stage reads once after waking.
pub(crate) struct StepResultCell {
    inner: ClaimCell<Option<StepCompletion>>,
}

impl StepResultCell {
    /// Creates an empty result cell.
    pub(crate) fn new() -> Arc<Self> {
        Arc::new(Self {
            inner: ClaimCell::new(None),
        })
    }

    /// Stores a completed step result before waking the waiting stage.
    pub(crate) fn write(&self, completion: StepCompletion) {
        let mut guard = self
            .inner
            .try_claim()
            .expect("StepResultCell has one writer before gate release or host fire");
        *guard = Some(completion);
    }

    /// Takes the stored completion after the stage wakes.
    pub(crate) fn take(&self) -> Option<StepCompletion> {
        let mut guard = self
            .inner
            .try_claim()
            .expect("StepResultCell has one reader after gate release or host fire");
        guard.take()
    }
}

impl fmt::Debug for StepResultCell {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StepResultCell").finish_non_exhaustive()
    }
}

/// Lazily mints a [`Gate`] once a [`Transport`] accepts a stepped submission.
///
/// Must not be called if `try_submit_primitive` returns `Err(Busy)` or `Err(Io)`, preserving
/// `StageCx::hold`'s contract that a gate is only taken when `Stage::run` returns `Held`.
pub(crate) struct GateFactory<'a> {
    make: &'a mut dyn FnMut() -> Gate,
}

impl<'a> GateFactory<'a> {
    pub(crate) fn new(make: &'a mut dyn FnMut() -> Gate) -> Self {
        Self { make }
    }

    /// Mints the stage's [`Gate`] after the transport commits to accepting the step.
    pub(crate) fn take(self) -> Gate {
        (self.make)()
    }
}

impl fmt::Debug for GateFactory<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("GateFactory")
    }
}

/// Transfer kind for a multi-piece read, write, send, or vectored send.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum MultiPieceKind {
    Read { file: usize, offset: u64 },
    Write { file: usize, offset: u64 },
    Send { sock: usize },
    SendVectored { sock: usize },
}

/// Describes a single-shot direct operation for short-transfer promotion and conclusion.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DirectKind {
    /// Transfer that promotes short completions (`0 < n < total`) into a `MultiPiece` quantum.
    Transfer {
        kind: MultiPieceKind,
        total: usize,
        piece_size: usize,
    },
    /// Single-shot receive or read that fills `buf` without short-transfer resubmission.
    SingleFills,
    /// Single-shot operation that does not fill `buf` (accept, connect, send_to, open, etc.).
    Single,
}

/// State carried by a direct single-shot submission so [`Transport::poll_partition`] can emit
/// the user's frame directly in one hop or promote a short transfer into [`crate::stages`].
pub(crate) struct DirectCompletion {
    pub(crate) then: Then,
    pub(crate) kind: DirectKind,
    pub(crate) limit: Option<Duration>,
    pub(crate) hash: Option<u64>,
}

/// Remaining transfer handed from [`Transport::poll_partition`] to [`PollEmit::promote_short`]
/// when a single-shot transfer moves `0 < moved < total` bytes.
pub(crate) struct ShortTransfer {
    pub(crate) kind: MultiPieceKind,
    pub(crate) moved: usize,
    pub(crate) total: usize,
    pub(crate) piece_size: usize,
    pub(crate) buf: Buf,
    pub(crate) then: Then,
    pub(crate) limit: Option<Duration>,
    pub(crate) hash: Option<u64>,
}

/// Sink passed into [`Transport::poll_partition`] to emit direct completions without allocation.
pub(crate) trait PollEmit {
    /// Emits a ready user frame directly downstream (one hop, zero intermediate queue).
    fn emit(&mut self, frame: FrameBox);

    /// Promotes a short direct transfer into a multi-piece stage workflow.
    fn promote_short(&mut self, short: ShortTransfer);

    /// Records that a direct operation's continuation panicked and its lost frame was dropped.
    fn note_lost(&mut self);
}

impl DirectCompletion {
    /// Finishes a direct operation: emits its user frame directly to `sink`, notes a panicking
    /// continuation via `sink.note_lost()`, or promotes a short transfer via `sink.promote_short`.
    pub(crate) fn finish(
        self,
        mut buf: Buf,
        result: io::Result<StepOutcome>,
        sink: &mut dyn PollEmit,
    ) {
        let Self {
            then,
            kind,
            limit,
            hash,
        } = self;

        match kind {
            DirectKind::Transfer {
                kind: mp_kind,
                total,
                piece_size,
            } => {
                let fills = matches!(mp_kind, MultiPieceKind::Read { .. });
                let byte_result = match result {
                    Ok(StepOutcome::Bytes(0)) => {
                        if fills {
                            Err(io::Error::new(io::ErrorKind::UnexpectedEof, "end of file"))
                        } else if total == 0 {
                            Ok(0)
                        } else {
                            Err(io::Error::new(
                                io::ErrorKind::WriteZero,
                                "write returned 0 bytes",
                            ))
                        }
                    }
                    Ok(StepOutcome::Bytes(n)) if n < total => {
                        sink.promote_short(ShortTransfer {
                            kind: mp_kind,
                            moved: n,
                            total,
                            piece_size,
                            buf,
                            then,
                            limit,
                            hash,
                        });
                        return;
                    }
                    Ok(StepOutcome::Bytes(n)) => {
                        if matches!(mp_kind, MultiPieceKind::Write { .. }) {
                            buf.set_owned_filled(n);
                        }
                        Ok(n)
                    }
                    Ok(_) => Err(io::Error::other("unexpected outcome for transfer")),
                    Err(err) => Err(err),
                };
                emit_or_lose(conclude(buf, then, fills, byte_result), sink);
            }
            DirectKind::SingleFills => {
                let frame = conclude_step(buf, then, true, result);
                emit_or_lose(frame, sink);
            }
            DirectKind::Single => {
                let frame = conclude_step(buf, then, false, result);
                emit_or_lose(frame, sink);
            }
        }
    }
}

/// Emits `frame` through `sink`, or drops it and calls `sink.note_lost()` if its continuation panicked.
pub(crate) fn emit_or_lose(frame: FrameBox, sink: &mut dyn PollEmit) {
    if is_lost(&frame) {
        sink.note_lost();
    } else {
        sink.emit(frame);
    }
}

/// Converts a `StepOutcome` result into the user's continuation frame.
pub(crate) fn conclude_step(
    buf: Buf,
    then: Then,
    fills: bool,
    result: io::Result<StepOutcome>,
) -> FrameBox {
    match result {
        Ok(StepOutcome::Bytes(n)) => conclude(buf, then, fills, Ok(n)),
        Ok(StepOutcome::Handle(h)) => conclude(buf, then, false, Ok(h)),
        Ok(StepOutcome::Len(len)) => match usize::try_from(len) {
            Ok(n) => conclude(buf, then, false, Ok(n)),
            Err(_) => conclude(
                buf,
                then,
                false,
                Err(io::Error::other("file length overflows usize")),
            ),
        },
        Ok(StepOutcome::Unit) => conclude(buf, then, false, Ok(0)),
        Ok(StepOutcome::DirEntries(entries)) => conclude_dir_list(then, Ok(entries)),
        Ok(StepOutcome::DirChunk { entries, .. }) => conclude_dir_list(then, Ok(entries)),
        Ok(StepOutcome::UdpRecv(meta)) => conclude_udp_recv(buf, then, Ok(meta)),
        Ok(StepOutcome::TlsRecv(n, rec_type)) => conclude_tls_recv(buf, then, Ok((n, rec_type))),
        Err(err) => conclude(buf, then, fills, Err(err)),
    }
}

/// Where a [`Transport`] delivers the completion of a primitive operation.
pub(crate) enum CompletionTarget<'a> {
    /// Single-shot completion emitted directly from `poll_partition` in one hop.
    Direct(DirectCompletion),
    /// Multi-step completion that writes to `slot` and releases the [`Gate`] minted from `gate`.
    Stepped {
        slot: Arc<StepResultCell>,
        gate: GateFactory<'a>,
    },
    /// OS thread-pool completion that writes to `slot` and fires `fire`.
    Host {
        slot: Arc<StepResultCell>,
        fire: HostFire,
    },
}

/// Refusal from [`Transport::try_submit_primitive`], returning all owned inputs untouched.
#[allow(
    clippy::large_enum_variant,
    reason = "returns Buf inline to avoid allocation on Busy or refused submissions"
)]
pub(crate) enum SubmitPrimitiveError<'a> {
    /// Kernel submission or completion queue is momentarily full or contended.
    Busy {
        op: PrimitiveOp,
        buf: Buf,
        target: CompletionTarget<'a>,
    },
    /// Terminal refusal or OS error; nothing was submitted.
    Io {
        error: io::Error,
        op: PrimitiveOp,
        buf: Buf,
        target: CompletionTarget<'a>,
    },
}

/// Thin OS/kernel transport seam implemented by platform backends and test fakes.
///
/// Thread safe: submissions and cancellations may arrive from any worker thread while
/// `poll_partition` runs from `WorkSource::readiness`.
pub(crate) trait Transport: Send + Sync + 'static {
    /// Backend identity reported to callers.
    fn backend(&self) -> IoBackend;

    /// Per-ring or per-partition monotonic completion counters used for `StageError::Retry` wakeups.
    fn timelines(&self) -> Vec<Arc<dyn Timeline>>;

    /// Attempts to submit one primitive operation without blocking.
    ///
    /// On `Err(Busy)` or `Err(Io)`, nothing was started, `GateFactory::take` was not called, and
    /// all owned inputs come back untouched.
    #[allow(
        clippy::result_large_err,
        reason = "SubmitPrimitiveError returns Buf inline to avoid heap allocation on hot paths"
    )]
    fn try_submit_primitive<'a>(
        &self,
        op: PrimitiveOp,
        buf: Buf,
        limit: Option<Duration>,
        target: CompletionTarget<'a>,
    ) -> Result<OpId, SubmitPrimitiveError<'a>>;

    /// Requests cancellation of an in-flight primitive operation. Never blocks.
    fn cancel(&self, id: OpId);

    /// Polls completions for `partition`, emitting at most `limit` ready direct frames through
    /// `sink` and releasing gates for completed stepped operations. Returns total completions reaped.
    fn poll_partition(&self, partition: usize, limit: u64, sink: &mut dyn PollEmit) -> usize;

    /// Executes one synchronous blocking step directly on the calling worker (positional file
    /// pieces, fallback `ftruncate`, contended opens, or synchronous cleanup closes).
    fn execute_blocking_step(&self, op: &PrimitiveOp, buf: Option<&mut Buf>) -> BlockingStepResult;
}
