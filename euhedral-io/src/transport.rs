//! Platform-independent I/O transport seam consumed by [`crate::stages`].
//!
//! Layers strictly below `stages` and `AsyncIo`: carries only primitive OS/kernel operations,
//! completion targets, lock-free cancellation slots, and timeline progress counters.

#![allow(
    dead_code,
    reason = "portable transport seam consumed by OS transport backends and stage tests"
)]

use std::fmt;
use std::io;
use std::net::SocketAddr;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU32, AtomicU64, AtomicUsize, Ordering, fence};
use std::sync::{Arc, OnceLock};
use std::time::{Duration, Instant};

use euhedral_core::frames::FrameBox;
use euhedral_data_structures::queues::{Consumer, MpmcQueue, Multi, Producer};
use euhedral_data_structures::sync::ClaimCell;
use euhedral_graph::{Gate, HostFire, QueueId, Timeline};

use crate::{
    Buf, Cancelled, DirEntry, IoBackend, LimitPassed, OpId, OpenSpec, Then, TlsRecordType,
    UdpRecvMeta, UdpSendMeta, conclude, conclude_dir_list, conclude_tls_recv, conclude_udp_recv,
    is_lost,
};

static NEXT_ENGINE_ID: AtomicU64 = AtomicU64::new(1);

const CANCEL_CHUNK_LEN: usize = 256;
const CANCELLED_BIT: u64 = 1;
const TIMED_OUT_BIT: u64 = 2;
const END_BITS_MASK: u64 = CANCELLED_BIT | TIMED_OUT_BIT;

/// Why a tracked operation was asked to end early.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub(crate) enum EndReason {
    Cancelled = 1,
    TimedOut = 2,
}

impl EndReason {
    /// Builds the caller-visible error reporting `moved` bytes moved before ending.
    pub(crate) fn error(self, moved: usize) -> io::Error {
        match self {
            Self::Cancelled => Cancelled::error(moved),
            Self::TimedOut => LimitPassed::error(moved),
        }
    }
}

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

    /// Advances the completion counter by `delta`, waking stages parked on `StageError::Retry`.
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

/// Lock-free cancellation slot tracking one logical I/O operation across direct submission and
/// stage-graph promotions.
struct CancelSlot {
    /// Active reference count (`CancelHandle` + transient `CancelBinder` / `cancel()` pins).
    /// When this reaches 0 the slot returns to the free list.
    refs: AtomicU32,
    /// `0` when unused; multiple-of-4 non-zero generation token while live; bit 0 cancelled, bit 1 timed out.
    state: AtomicU64,
    /// Highest step number already finished (`u32::MAX` once the handle drops).
    completed_step: AtomicU32,
    /// Currently bound `(step, transport_op_id)` for forwarding cancellation to the transport.
    bound: ClaimCell<Option<(u32, OpId)>>,
}

impl CancelSlot {
    fn new() -> Self {
        Self {
            refs: AtomicU32::new(0),
            state: AtomicU64::new(0),
            completed_step: AtomicU32::new(0),
            bound: ClaimCell::new(None),
        }
    }

    fn release_ref(&self, table: &CancelTable, idx: u32) {
        if self.refs.fetch_sub(1, Ordering::AcqRel) == 1 {
            fence(Ordering::Acquire);
            self.state.store(0, Ordering::Release);
            if let Some(mut guard) = self.bound.try_claim() {
                *guard = None;
            }
            let _ = table.free_producer.offer(idx);
        }
    }
}

/// Drops a transient pin on a [`CancelSlot`] held during `cancel` or `cancel_all_active`.
struct SlotPin<'a> {
    table: &'a CancelTable,
    slot: &'a CancelSlot,
    idx: u32,
}

impl Drop for SlotPin<'_> {
    fn drop(&mut self) {
        self.slot.release_ref(self.table, self.idx);
    }
}

/// Chunked lock-free cancellation registry mapping stable engine [`OpId`]s to in-flight
/// operations. Thread safe; never blocks.
pub(crate) struct CancelTable {
    engine_id: u64,
    max_slots: usize,
    next_new: AtomicUsize,
    next_token: AtomicU64,
    chunks: Box<[OnceLock<Box<[CancelSlot]>>]>,
    free_producer: Producer<u32, Multi>,
    free_consumer: Consumer<u32, Multi>,
}

impl fmt::Debug for CancelTable {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CancelTable")
            .field("engine_id", &self.engine_id)
            .field("max_slots", &self.max_slots)
            .finish_non_exhaustive()
    }
}

impl CancelTable {
    /// Creates a new cancellation table holding up to `max_slots` concurrent operations.
    pub(crate) fn new(max_slots: usize) -> Arc<Self> {
        let max_slots = max_slots.max(1);
        let num_chunks = max_slots.div_ceil(CANCEL_CHUNK_LEN);
        let chunks = (0..num_chunks)
            .map(|_| OnceLock::new())
            .collect::<Vec<_>>()
            .into_boxed_slice();
        let (_, queue_producer, queue_consumer) =
            MpmcQueue::with_pool_and_handles(CANCEL_CHUNK_LEN, 2);
        Arc::new(Self {
            engine_id: NEXT_ENGINE_ID.fetch_add(1, Ordering::Relaxed),
            max_slots,
            next_new: AtomicUsize::new(0),
            next_token: AtomicU64::new(1),
            chunks,
            free_producer: queue_producer,
            free_consumer: queue_consumer,
        })
    }

    fn slot(&self, idx: u32) -> Option<&CancelSlot> {
        let idx = idx as usize;
        if idx >= self.max_slots {
            return None;
        }
        let chunk = self.chunks.get(idx / CANCEL_CHUNK_LEN)?.get()?;
        chunk.get(idx % CANCEL_CHUNK_LEN)
    }

    fn slot_or_init(&self, idx: u32) -> &CancelSlot {
        let idx = idx as usize;
        let chunk = self.chunks[idx / CANCEL_CHUNK_LEN].get_or_init(|| {
            (0..CANCEL_CHUNK_LEN)
                .map(|_| CancelSlot::new())
                .collect::<Vec<_>>()
                .into_boxed_slice()
        });
        &chunk[idx % CANCEL_CHUNK_LEN]
    }

    fn try_pin(&self, idx: u32) -> Option<SlotPin<'_>> {
        let slot = self.slot(idx)?;
        slot.refs
            .try_update(Ordering::SeqCst, Ordering::SeqCst, |refs| {
                (refs > 0).then_some(refs + 1)
            })
            .ok()?;
        Some(SlotPin {
            table: self,
            slot,
            idx,
        })
    }

    /// Allocates a stable [`OpId`] and its owning [`CancelHandle`], or `None` if the table is full.
    pub(crate) fn alloc(self: &Arc<Self>) -> Option<(OpId, CancelHandle)> {
        let idx = match self.free_consumer.poll() {
            Some(reused) => reused,
            None => {
                let fresh = self.next_new.fetch_add(1, Ordering::SeqCst);
                if fresh >= self.max_slots {
                    self.next_new.fetch_sub(1, Ordering::Relaxed);
                    return None;
                }
                fresh as u32
            }
        };
        let mut token = self
            .next_token
            .fetch_add(1, Ordering::Relaxed)
            .wrapping_mul(4);
        if token == 0 {
            token = self
                .next_token
                .fetch_add(1, Ordering::Relaxed)
                .wrapping_mul(4);
        }
        let slot = self.slot_or_init(idx);
        // Pair with `cancel_all_active`'s fence so chunk init orders ahead of `refs = 1`.
        fence(Ordering::SeqCst);
        slot.completed_step.store(0, Ordering::Relaxed);
        if let Some(mut guard) = slot.bound.try_claim() {
            *guard = None;
        }
        slot.state.store(token, Ordering::Relaxed);
        slot.refs.store(1, Ordering::SeqCst);
        let id = OpId::new(self.engine_id, idx, token);
        Some((
            id,
            CancelHandle {
                table: self.clone(),
                idx,
                token,
                current_step: 0,
            },
        ))
    }

    fn end_op<T: Transport>(&self, id: OpId, bit: u64, transport: &T) {
        if id.engine() != self.engine_id || id.token() == 0 || (id.token() & END_BITS_MASK) != 0 {
            return;
        }
        let Some(pin) = self.try_pin(id.lane()) else {
            return;
        };
        let expected = id.token();
        if pin
            .slot
            .state
            .compare_exchange(
                expected,
                expected | bit,
                Ordering::SeqCst,
                Ordering::Acquire,
            )
            .is_err()
        {
            return;
        }
        if let Some(guard) = pin.slot.bound.try_claim() {
            let hit = *guard;
            drop(guard);
            if let Some((step, tid)) = hit
                && pin.slot.completed_step.load(Ordering::Acquire) < step
            {
                transport.cancel(tid);
            }
        }
    }

    /// Requests cancellation of `id`. Never blocks; ignores stale or foreign ids.
    pub(crate) fn cancel<T: Transport>(&self, id: OpId, transport: &T) {
        self.end_op(id, CANCELLED_BIT, transport);
    }

    /// Marks `id` timed out and cancels any in-flight transport step. Never blocks; ignores
    /// operations that already ended or were already cancelled.
    pub(crate) fn timeout<T: Transport>(&self, id: OpId, transport: &T) {
        self.end_op(id, TIMED_OUT_BIT, transport);
    }

    /// Whether `id` is still live and has neither been cancelled nor timed out.
    pub(crate) fn is_live(&self, id: OpId) -> bool {
        if id.engine() != self.engine_id || id.token() == 0 || (id.token() & END_BITS_MASK) != 0 {
            return false;
        }
        let Some(pin) = self.try_pin(id.lane()) else {
            return false;
        };
        pin.slot.state.load(Ordering::Acquire) == id.token()
    }

    /// Cancels every currently live operation in this table (used by `kill_all_and_complete`).
    pub(crate) fn cancel_all_active<T: Transport>(&self, transport: &T) {
        let count = self.next_new.load(Ordering::SeqCst).min(self.max_slots);
        // Pair with `alloc`'s fence so a published chunk is visible to `try_pin`.
        fence(Ordering::SeqCst);
        for idx in 0..count {
            let Some(pin) = self.try_pin(idx as u32) else {
                continue;
            };
            let state = pin.slot.state.load(Ordering::Acquire);
            if state == 0 || (state & END_BITS_MASK) != 0 {
                continue;
            }
            if pin
                .slot
                .state
                .compare_exchange(
                    state,
                    state | CANCELLED_BIT,
                    Ordering::SeqCst,
                    Ordering::Acquire,
                )
                .is_err()
            {
                continue;
            }
            if let Some(guard) = pin.slot.bound.try_claim() {
                let hit = *guard;
                drop(guard);
                if let Some((step, tid)) = hit
                    && pin.slot.completed_step.load(Ordering::Acquire) < step
                {
                    transport.cancel(tid);
                }
            }
        }
    }
}

/// Owned handle to one slot in a [`CancelTable`]. Moves with the operation across direct
/// submission and stage-graph promotions; releases its slot on `Drop`.
pub(crate) struct CancelHandle {
    table: Arc<CancelTable>,
    idx: u32,
    token: u64,
    current_step: u32,
}

impl fmt::Debug for CancelHandle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CancelHandle")
            .field("idx", &self.idx)
            .field("token", &self.token)
            .field("current_step", &self.current_step)
            .finish()
    }
}

impl CancelHandle {
    fn slot(&self) -> &CancelSlot {
        self.table
            .slot(self.idx)
            .expect("live CancelHandle slot is always initialized")
    }

    /// Why this operation was asked to end early, if it was cancelled or timed out.
    pub(crate) fn end_reason(&self) -> Option<EndReason> {
        match self.slot().state.load(Ordering::Acquire) & END_BITS_MASK {
            CANCELLED_BIT => Some(EndReason::Cancelled),
            TIMED_OUT_BIT => Some(EndReason::TimedOut),
            _ => None,
        }
    }

    /// Whether cancellation or timeout was requested for this operation.
    pub(crate) fn is_cancelled(&self) -> bool {
        self.end_reason().is_some()
    }

    /// Pins this slot for a single primitive submission so the caller can bind the transport
    /// [`OpId`] after `try_submit_primitive` returns `Ok`, even if `CancelHandle` moved into
    /// `DirectCompletion` and finished concurrently.
    pub(crate) fn begin_bind(&mut self) -> CancelBinder {
        self.current_step = self.current_step.saturating_add(1);
        self.slot().refs.fetch_add(1, Ordering::AcqRel);
        CancelBinder {
            table: self.table.clone(),
            idx: self.idx,
            step: self.current_step,
        }
    }

    /// Marks the currently submitted primitive step as finished so stale binds or cancels skip it.
    pub(crate) fn finish_current_step(&self) {
        if self.current_step > 0 {
            self.slot()
                .completed_step
                .fetch_max(self.current_step, Ordering::Release);
        }
    }
}

impl Drop for CancelHandle {
    fn drop(&mut self) {
        let slot = self.slot();
        slot.completed_step.store(u32::MAX, Ordering::Release);
        slot.release_ref(&self.table, self.idx);
    }
}

/// Pin passed into [`Transport::try_submit_primitive`] to bind a transport [`OpId`] strictly
/// before the transport publishes the step to the kernel or poller.
pub(crate) struct CancelBinder {
    table: Arc<CancelTable>,
    idx: u32,
    step: u32,
}

impl CancelBinder {
    /// Binds `transport_id` for this step before the step becomes visible to the kernel or poller.
    ///
    /// Returns `true` if cancellation raced before or during the bind, in which case the transport
    /// must cancel `transport_id` (or mark it cancelled). Wait-free: step `k + 1` cannot start
    /// until step `k`'s `bind` returns, so only `cancel` / `cancel_all_active` (which set bit 0
    /// first) can ever contend on `bound`.
    pub(crate) fn bind(self, transport_id: OpId) -> bool {
        let slot = self
            .table
            .slot(self.idx)
            .expect("pinned CancelBinder slot is always initialized");
        if (slot.state.load(Ordering::SeqCst) & END_BITS_MASK) != 0 {
            return true;
        }
        if let Some(mut guard) = slot.bound.try_claim() {
            *guard = Some((self.step, transport_id));
            drop(guard);
            fence(Ordering::SeqCst);
            (slot.state.load(Ordering::SeqCst) & END_BITS_MASK) != 0
        } else {
            // The only possible contender is `cancel` / `timeout` / `cancel_all_active`, which set an end bit first.
            true
        }
    }
}

impl Drop for CancelBinder {
    fn drop(&mut self) {
        if let Some(slot) = self.table.slot(self.idx) {
            slot.release_ref(&self.table, self.idx);
        }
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
    RemoveDir { path: PathBuf },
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
    #[cfg(any(target_os = "linux", target_os = "android"))]
    OpenRaw {
        path: PathBuf,
        flags: i32,
        mode: u32,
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
        unix_mode: u32,
    },
    Rmdir {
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
    pub(crate) deadline: Option<Instant>,
    pub(crate) hash: Option<u64>,
    pub(crate) cancel: Option<CancelHandle>,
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
    pub(crate) deadline: Option<Instant>,
    pub(crate) hash: Option<u64>,
    pub(crate) cancel: Option<CancelHandle>,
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

/// Translates a transport-synthesized `Cancelled` error into `Cancelled` or `LimitPassed` with
/// `moved` bytes when `cancel` recorded why the operation ended early.
pub(crate) fn map_cancel_error(
    err: io::Error,
    cancel: Option<&CancelHandle>,
    moved: usize,
) -> io::Error {
    if Cancelled::is(&err)
        && let Some(reason) = cancel.and_then(CancelHandle::end_reason)
    {
        return reason.error(moved);
    }
    err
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
            deadline,
            hash,
            cancel,
        } = self;

        if let Some(handle) = &cancel {
            handle.finish_current_step();
        }
        let result = result.map_err(|err| map_cancel_error(err, cancel.as_ref(), 0));

        match kind {
            DirectKind::Transfer {
                kind: mp_kind,
                total,
                piece_size,
            } => {
                let fills = matches!(mp_kind, MultiPieceKind::Read { .. });
                let byte_result = match result {
                    Ok(StepOutcome::Bytes(0)) => {
                        if total == 0 {
                            Ok(0)
                        } else if fills {
                            Err(io::Error::new(io::ErrorKind::UnexpectedEof, "end of file"))
                        } else {
                            Err(io::Error::new(
                                io::ErrorKind::WriteZero,
                                "write returned 0 bytes",
                            ))
                        }
                    }
                    Ok(StepOutcome::Bytes(n)) if n < total => {
                        if let Some(reason) = cancel.as_ref().and_then(CancelHandle::end_reason) {
                            if matches!(mp_kind, MultiPieceKind::Write { .. }) {
                                buf.set_owned_filled(n);
                            }
                            Err(reason.error(n))
                        } else {
                            sink.promote_short(ShortTransfer {
                                kind: mp_kind,
                                moved: n,
                                total,
                                piece_size,
                                buf,
                                then,
                                deadline,
                                hash,
                                cancel,
                            });
                            return;
                        }
                    }
                    Ok(StepOutcome::Bytes(n)) => {
                        if matches!(mp_kind, MultiPieceKind::Write { .. }) {
                            buf.set_owned_filled(n);
                        }
                        Ok(n)
                    }
                    Ok(_) => Err(io::Error::other("unexpected outcome for transfer")),
                    Err(err)
                        if matches!(mp_kind, MultiPieceKind::Write { .. })
                            && err.kind() == io::ErrorKind::Interrupted
                            && !Cancelled::is(&err)
                            && !LimitPassed::is(&err) =>
                    {
                        if let Some(reason) = cancel.as_ref().and_then(CancelHandle::end_reason) {
                            buf.set_owned_filled(0);
                            Err(reason.error(0))
                        } else {
                            sink.promote_short(ShortTransfer {
                                kind: mp_kind,
                                moved: 0,
                                total,
                                piece_size,
                                buf,
                                then,
                                deadline,
                                hash,
                                cancel,
                            });
                            return;
                        }
                    }
                    Err(err) => Err(err),
                };
                drop(cancel);
                emit_or_lose(conclude(buf, then, fills, byte_result), sink);
            }
            DirectKind::SingleFills => {
                drop(cancel);
                let frame = conclude_step(buf, then, true, result);
                emit_or_lose(frame, sink);
            }
            DirectKind::Single => {
                drop(cancel);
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

/// Refusal or promotion signal from [`Transport::try_submit_primitive`], returning all owned inputs
/// untouched.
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
    /// Handle is being joined to the completion port by another thread; promote to `HandleJoinWait`.
    PendingJoin {
        handle: usize,
        op: PrimitiveOp,
        buf: Buf,
        target: CompletionTarget<'a>,
    },
    /// Post-acceptance handle or OS error that must settle in completion rather than refuse submit.
    CompletedError {
        error: io::Error,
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

    /// Whether the transport relies on `StageGraph` `Wait::Until` deadlines rather than kernel
    /// linked timeouts (`true` on Windows).
    fn needs_host_deadlines(&self) -> bool {
        false
    }

    /// Whether `PrimitiveOp::JoinHandle` releases its gate directly outside `poll_partition`
    /// (`true` on Windows, where `HandleStates` wakes waiters on join completion).
    fn join_completes_outside_poll(&self) -> bool {
        false
    }

    /// Attempts to submit one primitive operation without blocking.
    ///
    /// When `binder` is `Some`, the transport must call `binder.bind(id)` strictly before
    /// publishing the operation to the kernel or poller; if `bind` returns `true`, the transport
    /// cancels `id` immediately. On any `Err`, nothing was started in the kernel,
    /// `GateFactory::take` was not called, `binder` is dropped unbound, and all owned inputs come
    /// back untouched.
    #[allow(
        clippy::result_large_err,
        reason = "SubmitPrimitiveError returns Buf inline to avoid heap allocation on hot paths"
    )]
    fn try_submit_primitive<'a>(
        &self,
        op: PrimitiveOp,
        buf: Buf,
        limit: Option<Duration>,
        binder: Option<CancelBinder>,
        target: CompletionTarget<'a>,
    ) -> Result<OpId, SubmitPrimitiveError<'a>>;

    /// Requests cancellation of an in-flight primitive operation. Never blocks.
    fn cancel(&self, id: OpId);

    /// Polls completions for `partition`, emitting at most `limit` ready direct frames through
    /// `sink` and releasing gates for completed stepped operations. Returns total completions reaped.
    fn poll_partition(&self, partition: usize, limit: u64, sink: &mut dyn PollEmit) -> usize;

    /// Whether auxiliary transport entries (such as linked timeouts, async cancels, or
    /// unsubmitted ring entries) are still pending even when no user operation is unreaped.
    fn has_aux_pending(&self) -> bool {
        false
    }

    /// Whether a `poll_partition` call that returned `reaped` may still have more ready
    /// completions waiting in a bounded kernel batch (for example IOCP or `epoll_wait`).
    ///
    /// Defaults to `reaped > 0` so bounded-batch transports drain completely in one `reap()`;
    /// transports that observe a partial kernel batch may return `false` to skip a redundant
    /// empty poll.
    fn poll_has_more(&self, reaped: usize) -> bool {
        reaped > 0
    }

    /// Whether this transport executes filesystem operations synchronously via
    /// [`execute_blocking_step`](Self::execute_blocking_step) rather than through
    /// [`try_submit_primitive`](Self::try_submit_primitive).
    fn uses_blocking_fs(&self) -> bool {
        false
    }

    /// Executes one synchronous blocking step directly on the calling worker (positional file
    /// pieces, fallback `ftruncate`, contended opens, or synchronous cleanup closes).
    fn execute_blocking_step(&self, op: &PrimitiveOp, buf: Option<&mut Buf>) -> BlockingStepResult;

    /// Releases userspace waiters and caller buffers held by this transport on forced shutdown
    /// (`IoStageEngine::complete` / `Drop`) without running user continuations.
    ///
    /// Transports that hold parked `Gate` handles in userspace readiness tables clear them here
    /// so no `Gate -> StageGraph -> Transport` cycle retains buffers after drop. Kernel-DMA
    /// transports leave in-flight kernel buffers pinned until reaped or ring teardown.
    fn abandon_all(&self) {}
}

#[cfg(test)]
#[path = "../tests/unit/transport.rs"]
mod tests;
