//! Portable `StageGraph` workflows over [`crate::transport::Transport`].
//!
//! Zero `unsafe` code: all multi-step, compound, retried, and blocking-fallback I/O operations
//! run as stages inside a single `StageGraph<IoQuantum, dyn Timeline>`, while single-shot fast
//! paths complete in one hop through `WorkSource::readiness`.

#![allow(
    dead_code,
    reason = "portable stage engine consumed by OS transport backends and unit tests"
)]

use std::fmt;
use std::io;
use std::mem;
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering, fence};
use std::sync::{Arc, OnceLock, Weak};
use std::time::{Duration, Instant};

use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::frames::FrameBox;
use euhedral_core::generics::{
    AbstractExecutor, DownstreamSlot, KeyPacing, LatticeReceiver, LatticeSource, SourceCell,
    contain_completion_panic,
};
use euhedral_core::impls::DefaultExecutor;
use euhedral_core::ingest::{DeadLetterHandle, DeadLetterReason, give_up};
use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single};
use euhedral_data_structures::sync::{Callback, ClaimCell, CompletionHook};
use euhedral_graph::{
    Clock, EdgeKind, GraphRuntime, HostCompletion, LanePool, QuantumOutcome, RetryCounts, Stage,
    StageCx, StageError, StageGraph, StageGraphSpec, StageId, StageSpec, Submitted, Timeline,
};

use crate::transport::{
    BlockingStepResult, CancelHandle, CancelTable, CompletionTarget, DirectCompletion, DirectKind,
    GateFactory, IoTimeline, MultiPieceKind, PollEmit, PrimitiveOp, ShortTransfer, StepCompletion,
    StepOutcome, StepResultCell, SubmitPrimitiveError, Transport, WinPoolOpKind, conclude_step,
    map_cancel_error,
};
use crate::{
    AsyncIoOptions, Buf, Cancelled, DirEntry, IoBuf, LimitPassed, OpId, OpenSpec, SubmitRefused,
    Then, conclude, conclude_dir_list, is_lost, map_graph_error, take_lost,
};
#[cfg(debug_assertions)]
use crate::{replace_stray, take_stray};

const STAGE_PRIMARY: StageId = StageId(0);
const STAGE_RENAME: StageId = StageId(1);
const STAGE_SYNC_PARENT: StageId = StageId(2);
const STAGE_CLOSE_PARENT: StageId = StageId(3);

/// Outcome of [`IoStageEngine::submit_direct`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DirectSubmitResult {
    /// Accepted directly by the transport for one-hop completion.
    Direct(OpId),
    /// Transport was momentarily busy; operation was transparently promoted into the stage graph.
    Promoted(OpId),
}

impl DirectSubmitResult {
    /// Stable operation id valid across direct submission and stage-graph promotions.
    pub(crate) fn op_id(self) -> OpId {
        match self {
            Self::Direct(id) | Self::Promoted(id) => id,
        }
    }
}

/// Kind of blocking step run directly on a lattice worker.
#[derive(Debug)]
pub(crate) enum BlockingOpKind {
    Read {
        file: usize,
        offset: u64,
        piece_size: usize,
        total: usize,
        moved: usize,
        deadline: Option<Instant>,
    },
    Write {
        file: usize,
        offset: u64,
        piece_size: usize,
        total: usize,
        moved: usize,
        deadline: Option<Instant>,
    },
    Open {
        path: PathBuf,
        spec: OpenSpec,
        attempt: u32,
        deadline: Option<Instant>,
    },
    #[cfg(any(target_os = "linux", target_os = "android"))]
    OpenRaw {
        path: PathBuf,
        flags: i32,
        mode: u32,
        attempt: u32,
        deadline: Option<Instant>,
    },
    Ftruncate {
        file: usize,
        len: u64,
    },
    Single {
        op: PrimitiveOp,
        fills: bool,
    },
}

enum CreateDirPhase {
    Mkdir,
    VerifyDir,
    CloseVerify(usize),
}

enum ListDirPhase {
    OpenDir,
    ReadChunk,
    CloseDir,
}

/// Follow-up operation executed after a [`HandleJoinWait`] gate releases.
pub(crate) struct FollowUpOp {
    pub(crate) op: PrimitiveOp,
    pub(crate) buf: Buf,
    pub(crate) kind: DirectKind,
    pub(crate) deadline: Option<Instant>,
}

enum Workflow {
    /// Promoted single-shot direct op that hit `Busy` at initial submission.
    DirectRetry {
        op: Option<PrimitiveOp>,
        buf: Option<Buf>,
        kind: DirectKind,
        deadline: Option<Instant>,
        slot: Arc<StepResultCell>,
        in_flight: bool,
        final_result: Option<io::Result<StepOutcome>>,
    },
    /// Multi-piece `Read`, `Write`, `Send`, or `SendVectored` driven by `StageCx::hold`.
    MultiPiece {
        kind: MultiPieceKind,
        buf: Option<Buf>,
        piece_size: usize,
        total: usize,
        moved: usize,
        deadline: Option<Instant>,
        slot: Arc<StepResultCell>,
        in_flight: bool,
        joining: bool,
        final_result: Option<io::Result<usize>>,
    },
    /// 4-stage `OpenParent -> Rename -> SyncParent -> CloseParent` DAG.
    RenameDurable {
        from: PathBuf,
        to: PathBuf,
        parent: PathBuf,
        parent_fd: Option<usize>,
        slot: Arc<StepResultCell>,
        in_flight: bool,
        open_parent_in_flight: bool,
        error: Option<io::Error>,
    },
    /// Iterative `create_dir_all` stepping through missing parents via `StageCx::hold`.
    CreateDirAll {
        stack: Vec<PathBuf>,
        parent_pushes_left: usize,
        phase: CreateDirPhase,
        verify_fd: Option<usize>,
        verify_open_in_flight: bool,
        pending_exists_err: Option<io::Error>,
        slot: Arc<StepResultCell>,
        in_flight: bool,
        final_result: Option<io::Result<()>>,
    },
    /// Multi-step `list` (`OpenDir -> ReadDirChunk* -> CloseFd`) via `StageCx::hold`.
    ListDir {
        path: PathBuf,
        dir_fd: Option<usize>,
        entries: Vec<DirEntry>,
        phase: ListDirPhase,
        open_dir_in_flight: bool,
        slot: Arc<StepResultCell>,
        in_flight: bool,
        final_result: Option<io::Result<Vec<DirEntry>>>,
    },
    /// Worker-executed blocking pieces (`Yield`) and contended open retries (`RetryAt`).
    BlockingOp {
        kind: BlockingOpKind,
        buf: Option<Buf>,
        final_result: Option<io::Result<StepOutcome>>,
    },
    /// Waits on a handle-join `Gate` and optionally executes a follow-up primitive op.
    HandleJoinWait {
        handle: usize,
        follow_up: Option<FollowUpOp>,
        slot: Arc<StepResultCell>,
        in_flight: bool,
        final_result: Option<io::Result<StepOutcome>>,
    },
    /// OS thread-pool operation using [`HostCompletion`] + [`HostFire`].
    WinPool {
        kind: Option<WinPoolOpKind>,
        buf: Option<Buf>,
        deadline: Option<Instant>,
        slot: Arc<StepResultCell>,
        submitted: bool,
        final_result: Option<io::Result<StepOutcome>>,
    },
    /// Post-acceptance immediate error delivered through normal completion retirement.
    ImmediateError {
        buf: Option<Buf>,
        fills: bool,
        error: Option<io::Error>,
    },
    /// Host-side deadline watcher parked via `StageError::RetryAt` (`Wait::Until`).
    DeadlineTimer { deadline: Instant, op_id: OpId },
}

struct QuantumState {
    workflow: Workflow,
    then: Option<Then>,
    cancel: Option<CancelHandle>,
}

/// Unit of staged I/O work executed by [`IoStageEngine`].
///
/// Thread safe: stages in a quantum run sequentially and serialize state handoff through a
/// lock-free [`ClaimCell`].
pub(crate) struct IoQuantum {
    state: ClaimCell<QuantumState>,
}

impl fmt::Debug for IoQuantum {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("IoQuantum").finish_non_exhaustive()
    }
}

impl IoQuantum {
    fn new(workflow: Workflow, then: Then) -> Self {
        Self::with_cancel(workflow, then, None)
    }

    fn with_cancel(workflow: Workflow, then: Then, cancel: Option<CancelHandle>) -> Self {
        Self {
            state: ClaimCell::new(QuantumState {
                workflow,
                then: Some(then),
                cancel,
            }),
        }
    }

    fn set_cancel(&mut self, cancel: CancelHandle) {
        self.state.get_mut().cancel = Some(cancel);
    }

    fn clear_cancel(&mut self) {
        self.state.get_mut().cancel = None;
    }

    fn deadline(&mut self) -> Option<Instant> {
        match &self.state.get_mut().workflow {
            Workflow::DirectRetry { deadline, .. }
            | Workflow::MultiPiece { deadline, .. }
            | Workflow::WinPool { deadline, .. } => *deadline,
            Workflow::HandleJoinWait { follow_up, .. } => {
                follow_up.as_ref().and_then(|f| f.deadline)
            }
            Workflow::BlockingOp {
                kind:
                    BlockingOpKind::Read { deadline, .. }
                    | BlockingOpKind::Write { deadline, .. }
                    | BlockingOpKind::Open { deadline, .. },
                ..
            } => *deadline,
            #[cfg(any(target_os = "linux", target_os = "android"))]
            Workflow::BlockingOp {
                kind: BlockingOpKind::OpenRaw { deadline, .. },
                ..
            } => *deadline,
            Workflow::RenameDurable { .. }
            | Workflow::CreateDirAll { .. }
            | Workflow::ListDir { .. }
            | Workflow::BlockingOp { .. }
            | Workflow::ImmediateError { .. }
            | Workflow::DeadlineTimer { .. } => None,
        }
    }

    /// Creates a promoted single-shot retry quantum.
    pub(crate) fn direct_retry(
        op: PrimitiveOp,
        buf: Buf,
        kind: DirectKind,
        deadline: Option<Instant>,
        then: Then,
        cancel: Option<CancelHandle>,
    ) -> Self {
        Self::with_cancel(
            Workflow::DirectRetry {
                op: Some(op),
                buf: Some(buf),
                kind,
                deadline,
                slot: StepResultCell::new(),
                in_flight: false,
                final_result: None,
            },
            then,
            cancel,
        )
    }

    /// Creates a multi-piece transfer quantum (`moved` bytes already moved).
    #[allow(
        clippy::too_many_arguments,
        reason = "constructor carries all fields of a promoted or fresh MultiPiece transfer"
    )]
    pub(crate) fn multi_piece(
        kind: MultiPieceKind,
        buf: Buf,
        moved: usize,
        total: usize,
        piece_size: usize,
        deadline: Option<Instant>,
        then: Then,
    ) -> Self {
        Self::multi_piece_with_cancel(kind, buf, moved, total, piece_size, deadline, then, None)
    }

    #[allow(
        clippy::too_many_arguments,
        reason = "constructor carries all fields of a promoted or fresh MultiPiece transfer"
    )]
    fn multi_piece_with_cancel(
        kind: MultiPieceKind,
        buf: Buf,
        moved: usize,
        total: usize,
        piece_size: usize,
        deadline: Option<Instant>,
        then: Then,
        cancel: Option<CancelHandle>,
    ) -> Self {
        Self::with_cancel(
            Workflow::MultiPiece {
                kind,
                buf: Some(buf),
                piece_size,
                total,
                moved,
                deadline,
                slot: StepResultCell::new(),
                in_flight: false,
                joining: false,
                final_result: None,
            },
            then,
            cancel,
        )
    }

    /// Creates a 4-stage `RenameDurable` quantum (`OpenParent -> Rename -> SyncParent -> CloseParent`).
    pub(crate) fn rename_durable(from: PathBuf, to: PathBuf, then: Then) -> Self {
        let parent = parent_dir_of(&to);
        Self::new(
            Workflow::RenameDurable {
                from,
                to,
                parent,
                parent_fd: None,
                slot: StepResultCell::new(),
                in_flight: false,
                open_parent_in_flight: false,
                error: None,
            },
            then,
        )
    }

    /// Creates an iterative `CreateDirAll` quantum.
    pub(crate) fn create_dir_all(path: PathBuf, then: Then) -> Self {
        let (stack, parent_pushes_left) = if path.as_os_str().is_empty() {
            (vec![PathBuf::new()], 0)
        } else {
            let normalized: PathBuf = path.components().collect();
            let depth = normalized.components().count();
            (vec![normalized], depth.saturating_add(16))
        };
        Self::new(
            Workflow::CreateDirAll {
                stack,
                parent_pushes_left,
                phase: CreateDirPhase::Mkdir,
                verify_fd: None,
                verify_open_in_flight: false,
                pending_exists_err: None,
                slot: StepResultCell::new(),
                in_flight: false,
                final_result: None,
            },
            then,
        )
    }

    /// Creates a multi-step `ListDir` quantum.
    pub(crate) fn list_dir(path: PathBuf, then: Then) -> Self {
        Self::new(
            Workflow::ListDir {
                path,
                dir_fd: None,
                entries: Vec::new(),
                phase: ListDirPhase::OpenDir,
                open_dir_in_flight: false,
                slot: StepResultCell::new(),
                in_flight: false,
                final_result: None,
            },
            then,
        )
    }

    /// Creates a worker-executed blocking workflow (`Yield` per piece, `RetryAt` on contended open).
    pub(crate) fn blocking(kind: BlockingOpKind, buf: Option<Buf>, then: Then) -> Self {
        Self::new(
            Workflow::BlockingOp {
                kind,
                buf,
                final_result: None,
            },
            then,
        )
    }

    /// Creates a handle-join wait quantum that optionally continues with `follow_up` once joined.
    pub(crate) fn handle_join_wait(
        handle: usize,
        follow_up: Option<FollowUpOp>,
        then: Then,
    ) -> Self {
        Self::handle_join_wait_with_cancel(handle, follow_up, then, None)
    }

    fn handle_join_wait_with_cancel(
        handle: usize,
        follow_up: Option<FollowUpOp>,
        then: Then,
        cancel: Option<CancelHandle>,
    ) -> Self {
        Self::with_cancel(
            Workflow::HandleJoinWait {
                handle,
                follow_up,
                slot: StepResultCell::new(),
                in_flight: false,
                final_result: None,
            },
            then,
            cancel,
        )
    }

    /// Creates a Windows OS thread-pool quantum backed by [`HostCompletion`].
    pub(crate) fn win_pool(
        kind: WinPoolOpKind,
        buf: Buf,
        deadline: Option<Instant>,
        then: Then,
    ) -> Self {
        Self::new(
            Workflow::WinPool {
                kind: Some(kind),
                buf: Some(buf),
                deadline,
                slot: StepResultCell::new(),
                submitted: false,
                final_result: None,
            },
            then,
        )
    }

    /// Creates a quantum that immediately delivers an accepted operation's error in completion.
    pub(crate) fn immediate_error(
        buf: Buf,
        fills: bool,
        error: io::Error,
        then: Then,
        cancel: Option<CancelHandle>,
    ) -> Self {
        Self::with_cancel(
            Workflow::ImmediateError {
                buf: Some(buf),
                fills,
                error: Some(error),
            },
            then,
            cancel,
        )
    }

    fn deadline_timer(deadline: Instant, op_id: OpId) -> Self {
        Self {
            state: ClaimCell::new(QuantumState {
                workflow: Workflow::DeadlineTimer { deadline, op_id },
                then: None,
                cancel: None,
            }),
        }
    }

    /// Extracts `(buf, then)` untouched from a refused quantum so `SubmitRefused` returns them.
    pub(crate) fn into_refused_parts(self) -> (Buf, Then) {
        let QuantumState { workflow, then, .. } = self.state.into_inner();
        let buf = match workflow {
            Workflow::DirectRetry { buf, .. }
            | Workflow::MultiPiece { buf, .. }
            | Workflow::BlockingOp { buf, .. }
            | Workflow::WinPool { buf, .. }
            | Workflow::ImmediateError { buf, .. } => {
                buf.unwrap_or_else(|| IoBuf::default().into())
            }
            Workflow::HandleJoinWait { follow_up, .. } => follow_up
                .map(|f| f.buf)
                .unwrap_or_else(|| IoBuf::default().into()),
            Workflow::RenameDurable { .. }
            | Workflow::CreateDirAll { .. }
            | Workflow::ListDir { .. }
            | Workflow::DeadlineTimer { .. } => IoBuf::default().into(),
        };
        (
            buf,
            then.expect("refused user quantum retains its continuation"),
        )
    }
}

fn parent_dir_of(path: &Path) -> PathBuf {
    match path.parent() {
        Some(parent) if !parent.as_os_str().is_empty() => parent.to_path_buf(),
        _ => PathBuf::from("."),
    }
}

fn next_piece_op(kind: MultiPieceKind, moved: usize, len: usize) -> PrimitiveOp {
    match kind {
        MultiPieceKind::Read { file, offset } => PrimitiveOp::ReadPiece {
            file,
            offset: offset + moved as u64,
            buf_offset: moved,
            len,
        },
        MultiPieceKind::Write { file, offset } => PrimitiveOp::WritePiece {
            file,
            offset: offset + moved as u64,
            buf_offset: moved,
            len,
        },
        MultiPieceKind::Send { sock } => PrimitiveOp::SendPiece {
            sock,
            buf_offset: moved,
            len,
        },
        MultiPieceKind::SendVectored { sock } => PrimitiveOp::SendVectoredPiece {
            sock,
            buf_offset: moved,
            len,
        },
    }
}

fn is_retryable_eintr(err: &io::Error) -> bool {
    err.kind() == io::ErrorKind::Interrupted && !Cancelled::is(err) && !LimitPassed::is(err)
}

fn is_espipe(err: &io::Error) -> bool {
    #[cfg(unix)]
    {
        err.raw_os_error() == Some(libc::ESPIPE)
    }
    #[cfg(not(unix))]
    {
        let _ = err;
        false
    }
}

enum SteppedSubmitErr {
    Busy(PrimitiveOp, Buf),
    PendingJoin {
        handle: usize,
        op: PrimitiveOp,
        buf: Buf,
    },
    Io(io::Error, Buf),
}

struct ReapPollResult {
    reaped: usize,
    direct_ended: usize,
}

/// Shared state referenced by [`IoStageEngine`], stages, `retire`, and `WorkSource::readiness`.
struct StageEngineShared<T: Transport> {
    transport: Arc<T>,
    clock: Clock,
    open_backoff_base: Duration,
    open_backoff_max: Duration,
    cancel_table: Arc<CancelTable>,
    pending: AtomicUsize,
    direct_in_flight: AtomicUsize,
    unreaped: AtomicUsize,
    deadline_timers: AtomicUsize,
    retired_ops: AtomicUsize,
    events: AtomicU64,
    panicked: AtomicUsize,
    closing: AtomicBool,
    killing: AtomicBool,
    kill_dispatched: AtomicBool,
    forced_closed: AtomicBool,
    give_up_needed: AtomicBool,
    graph_completed: AtomicBool,
    pacing: Option<Box<[KeyPacing]>>,
    completed_producer: Producer<FrameBox, Multi>,
    completed_consumer: SourceCell<Consumer<FrameBox, Single>>,
    reap_gate: SourceCell<()>,
    compat_downstream: DownstreamSlot,
    /// Fires when the graph has completed and, after a forced close, the ready frames are given up.
    completion: CompletionHook,
    /// The graph has reported its completion.
    graph_reported: AtomicBool,
    /// A give-up drain that began after the forced close has finished.
    given_up: AtomicBool,
    dead_letters: Option<DeadLetterHandle>,
    graph: OnceLock<Weak<StageGraph<IoQuantum, dyn Timeline>>>,
}

impl<T: Transport> Drop for StageEngineShared<T> {
    fn drop(&mut self) {
        let ready = self.completed_consumer.get_mut();
        let dead_letters = self.dead_letters.as_ref();
        ready.drain_all(|frame| give_up(frame, dead_letters, DeadLetterReason::SourceDropped));
    }
}

impl<T: Transport> StageEngineShared<T> {
    /// Returns remaining duration before `deadline`, or `Err(LimitPassed::error(moved))` if expired.
    fn remaining_limit(
        &self,
        deadline: Option<Instant>,
        moved: usize,
    ) -> Result<Option<Duration>, io::Error> {
        let Some(dl) = deadline else {
            return Ok(None);
        };
        let now = self.clock.now();
        if now >= dl {
            return Err(LimitPassed::error(moved));
        }
        Ok(Some(dl.saturating_duration_since(now)))
    }

    fn try_finish_kill(&self) {
        if !self.killing.load(Ordering::SeqCst) || self.direct_in_flight.load(Ordering::SeqCst) != 0
        {
            return;
        }
        if let Some(graph) = self.graph.get().and_then(Weak::upgrade) {
            if !self.kill_dispatched.swap(true, Ordering::AcqRel) {
                graph.kill_all_and_complete();
            }
            if graph.live() == 0 {
                let first_close = !self.forced_closed.swap(true, Ordering::SeqCst);
                self.graph_completed.store(true, Ordering::Release);
                graph.complete();
                self.compat_downstream.complete();
                if first_close {
                    self.drain_completed_give_up();
                }
            }
        }
    }

    fn try_finish_graceful(&self) {
        if self.killing.load(Ordering::SeqCst) {
            self.try_finish_kill();
            return;
        }
        if !self.closing.load(Ordering::SeqCst) || self.pending.load(Ordering::SeqCst) != 0 {
            return;
        }
        if !self.graph_completed.swap(true, Ordering::SeqCst)
            && let Some(graph) = self.graph.get().and_then(Weak::upgrade)
        {
            graph.kill_all_and_complete();
        }
    }

    /// Fires the completion once the graph has completed, and after a forced close or a kill once a give-up drain
    /// that began after it has finished. Graceful and kill completions wait for every live quantum (including
    /// deadline timers) to retire before the graph completes.
    fn try_fire_completion(&self) {
        let hard = self.forced_closed.load(Ordering::SeqCst) || self.killing.load(Ordering::SeqCst);
        if self.graph_reported.load(Ordering::SeqCst)
            && (!hard || self.given_up.load(Ordering::SeqCst))
        {
            contain_completion_panic(|| {
                self.completion.fire();
            });
        }
    }

    fn graph_completed_event(&self) {
        self.graph_reported.store(true, Ordering::SeqCst);
        self.compat_downstream.complete();
        self.try_fire_completion();
    }

    fn spawn_deadline_timer(&self, deadline: Instant, op_id: OpId) {
        let Some(graph) = self.graph.get().and_then(Weak::upgrade) else {
            return;
        };
        self.deadline_timers.fetch_add(1, Ordering::SeqCst);
        if graph
            .start(IoQuantum::deadline_timer(deadline, op_id), [], None)
            .is_err()
        {
            self.deadline_timers.fetch_sub(1, Ordering::SeqCst);
            return;
        }
        if self.graph_completed.load(Ordering::SeqCst) {
            if self.forced_closed.load(Ordering::SeqCst) {
                graph.complete();
            } else {
                graph.kill_all_and_complete();
            }
        }
    }

    fn finish_direct_in_flight(&self, count: usize) {
        if count == 0 {
            return;
        }
        let prev = self.direct_in_flight.fetch_sub(count, Ordering::SeqCst);
        if prev == count && self.killing.load(Ordering::SeqCst) {
            self.try_finish_kill();
        }
    }

    fn finish_pending(&self, count: usize) {
        if count == 0 {
            return;
        }
        let prev = self.pending.fetch_sub(count, Ordering::SeqCst);
        if prev == count && self.closing.load(Ordering::SeqCst) {
            self.try_finish_graceful();
        }
    }

    fn drain_completed_give_up(&self) {
        self.give_up_needed.store(true, Ordering::SeqCst);
        loop {
            // A holder of the consumer sees `give_up_needed` when it lets go and drains again.
            let Some(mut ready) = self.completed_consumer.try_enter() else {
                return;
            };
            self.give_up_needed.store(false, Ordering::SeqCst);
            // Read once inside the claim: a drain that began after the forced close or the kill has given up
            // every frame offered before it.
            let forced =
                self.forced_closed.load(Ordering::SeqCst) || self.killing.load(Ordering::SeqCst);
            let dead_letters = self.dead_letters.as_ref();
            let mut drained = 0usize;
            ready.drain_all(|frame| {
                drained += 1;
                give_up(frame, dead_letters, DeadLetterReason::SourceDropped);
            });
            ready.release_seq_cst();
            if drained > 0 {
                self.pending.fetch_sub(drained, Ordering::SeqCst);
            }
            if !self.give_up_needed.load(Ordering::SeqCst) {
                if forced {
                    self.given_up.store(true, Ordering::SeqCst);
                    self.try_fire_completion();
                }
                return;
            }
        }
    }

    fn close_fd_sync(&self, fd: usize) {
        let _ = self
            .transport
            .execute_blocking_step(&PrimitiveOp::CloseFd { fd }, None);
    }

    #[allow(
        clippy::result_large_err,
        clippy::too_many_arguments,
        reason = "returns PrimitiveOp and Buf inline on Busy or refusal with zero heap allocation"
    )]
    fn submit_stepped(
        &self,
        op: PrimitiveOp,
        buf: Buf,
        limit: Option<Duration>,
        slot: &Arc<StepResultCell>,
        cancel: Option<&mut CancelHandle>,
        cx: &StageCx<'_, dyn Timeline>,
        count_unreaped: bool,
    ) -> Result<(), SteppedSubmitErr> {
        let binder = cancel.map(CancelHandle::begin_bind);
        let mut make_gate = || cx.hold();
        let target = CompletionTarget::Stepped {
            slot: slot.clone(),
            gate: GateFactory::new(&mut make_gate),
        };
        // Increment before submission so an unwind after the transport accepts the SQE never
        // strands the ring unpolled; undone below on any refusal.
        if count_unreaped {
            self.unreaped.fetch_add(1, Ordering::AcqRel);
        }
        match self
            .transport
            .try_submit_primitive(op, buf, limit, binder, target)
        {
            Ok(_transport_id) => {
                self.events.fetch_add(1, Ordering::Release);
                Ok(())
            }
            Err(err) => {
                if count_unreaped {
                    self.unreaped.fetch_sub(1, Ordering::AcqRel);
                }
                match err {
                    SubmitPrimitiveError::Busy { op, buf, .. } => {
                        Err(SteppedSubmitErr::Busy(op, buf))
                    }
                    SubmitPrimitiveError::PendingJoin {
                        handle, op, buf, ..
                    } => Err(SteppedSubmitErr::PendingJoin { handle, op, buf }),
                    SubmitPrimitiveError::Io { error, buf, .. }
                    | SubmitPrimitiveError::CompletedError { error, buf, .. } => {
                        Err(SteppedSubmitErr::Io(error, buf))
                    }
                }
            }
        }
    }

    fn push_completed(&self, frame: FrameBox) {
        if is_lost(&frame) {
            self.panicked.fetch_add(1, Ordering::Relaxed);
            self.finish_pending(1);
            return;
        }
        if self.forced_closed.load(Ordering::Acquire) || self.killing.load(Ordering::Acquire) {
            give_up(
                frame,
                self.dead_letters.as_ref(),
                DeadLetterReason::SourceDropped,
            );
            self.finish_pending(1);
            return;
        }
        let _ = self.completed_producer.offer(frame);
        fence(Ordering::SeqCst);
        if self.forced_closed.load(Ordering::SeqCst)
            || self.killing.load(Ordering::SeqCst)
            || self.give_up_needed.load(Ordering::SeqCst)
        {
            self.drain_completed_give_up();
        }
    }

    fn run_readiness(&self, partition: usize, limit: u64, emit: &mut dyn FnMut(FrameBox)) {
        if limit == 0 || self.forced_closed.load(Ordering::Acquire) {
            return;
        }
        let mut emitted = 0u64;
        // Always drain completed frames produced by StageGraph::retire before checking pacing.
        if let Some(mut ready) = self.completed_consumer.try_enter() {
            let mut finished = 0usize;
            if self.killing.load(Ordering::Acquire) {
                let dead_letters = self.dead_letters.as_ref();
                ready.drain_all(|frame| {
                    finished += 1;
                    give_up(frame, dead_letters, DeadLetterReason::SourceDropped);
                });
            } else {
                emitted = ready.drain(
                    |frame| {
                        finished += 1;
                        emit(frame);
                    },
                    limit,
                );
            }
            let forced = self.forced_closed.load(Ordering::SeqCst);
            if forced || self.killing.load(Ordering::SeqCst) {
                let dead_letters = self.dead_letters.as_ref();
                ready.drain_all(|frame| {
                    finished += 1;
                    give_up(frame, dead_letters, DeadLetterReason::SourceDropped);
                });
            }
            ready.release_seq_cst();
            if finished > 0 {
                self.finish_pending(finished);
            }
            if forced || self.forced_closed.load(Ordering::SeqCst) {
                self.drain_completed_give_up();
                return;
            }
            if self.give_up_needed.load(Ordering::SeqCst) {
                self.drain_completed_give_up();
            }
        }
        let remaining = limit - emitted;
        if remaining == 0
            || (self.unreaped.load(Ordering::Acquire) == 0 && !self.transport.has_aux_pending())
        {
            return;
        }
        let pacing = self
            .pacing
            .as_deref()
            .and_then(|slots| slots.get(partition).or_else(|| slots.first()));
        let events = self.events.load(Ordering::Acquire);
        if !self.killing.load(Ordering::Acquire)
            && let Some(pacing) = pacing
            && !pacing.due(events)
        {
            return;
        }
        if let Some(pacing) = pacing {
            pacing.polling(self.events.load(Ordering::Acquire));
        }
        take_lost();
        #[cfg(debug_assertions)]
        let enclosing = take_stray();
        let mut sink = DirectReadinessSink {
            shared: self,
            emit,
            emitted: 0,
            finished_direct: 0,
            finished_pending: 0,
            lost: 0,
        };
        let reaped = self
            .transport
            .poll_partition(partition, remaining, &mut sink);
        let finished_direct = sink.finished_direct;
        let finished_pending = sink.finished_pending;
        let lost = sink.lost.max(take_lost());
        if lost > 0 {
            self.panicked.fetch_add(lost, Ordering::Relaxed);
        }
        if reaped > 0 {
            self.unreaped.fetch_sub(reaped, Ordering::AcqRel);
        }
        if finished_direct > 0 {
            self.finish_direct_in_flight(finished_direct);
        }
        if finished_pending > 0 {
            self.finish_pending(finished_pending);
        }
        if let Some(pacing) = pacing {
            if reaped > 0 {
                pacing.found();
            } else {
                pacing.empty(self.events.load(Ordering::Acquire));
            }
        }
        #[cfg(debug_assertions)]
        let stray = replace_stray(enclosing);
        #[cfg(debug_assertions)]
        if let Some((what, user_data)) = stray {
            debug_assert!(false, "{what} ({user_data:#x}) of no operation");
        }
    }

    fn poll_for_reap(&self) -> ReapPollResult {
        if self.forced_closed.load(Ordering::Acquire)
            || (self.unreaped.load(Ordering::Acquire) == 0 && !self.transport.has_aux_pending())
        {
            return ReapPollResult {
                reaped: 0,
                direct_ended: 0,
            };
        }
        take_lost();
        #[cfg(debug_assertions)]
        let enclosing = take_stray();
        let mut sink = ReapSink {
            shared: self,
            finished_direct: 0,
            finished_pending: 0,
            direct_ended: 0,
            lost: 0,
        };
        let reaped = self.transport.poll_partition(0, u64::MAX, &mut sink);
        let finished_direct = sink.finished_direct;
        let finished_pending = sink.finished_pending;
        let direct_ended = sink.direct_ended;
        let lost = sink.lost.max(take_lost());
        if lost > 0 {
            self.panicked.fetch_add(lost, Ordering::Relaxed);
        }
        if reaped > 0 {
            self.unreaped.fetch_sub(reaped, Ordering::AcqRel);
        }
        if finished_direct > 0 {
            self.finish_direct_in_flight(finished_direct);
        }
        if finished_pending > 0 {
            self.finish_pending(finished_pending);
        }
        #[cfg(debug_assertions)]
        let stray = replace_stray(enclosing);
        #[cfg(debug_assertions)]
        if let Some((what, user_data)) = stray {
            debug_assert!(false, "{what} ({user_data:#x}) of no operation");
        }
        ReapPollResult {
            reaped,
            direct_ended,
        }
    }
}

struct ReapSink<'a, T: Transport> {
    shared: &'a StageEngineShared<T>,
    finished_direct: usize,
    finished_pending: usize,
    direct_ended: usize,
    lost: usize,
}

impl<T: Transport> PollEmit for ReapSink<'_, T> {
    fn emit(&mut self, frame: FrameBox) {
        self.finished_direct += 1;
        self.direct_ended += 1;
        self.shared.push_completed(frame);
    }

    fn promote_short(&mut self, short: ShortTransfer) {
        let ShortTransfer {
            kind,
            moved,
            total,
            piece_size,
            buf,
            then,
            deadline,
            hash,
            cancel,
        } = short;
        let quantum = IoQuantum::multi_piece_with_cancel(
            kind, buf, moved, total, piece_size, deadline, then, cancel,
        );
        let started = self
            .shared
            .graph
            .get()
            .and_then(Weak::upgrade)
            .is_some_and(|graph| graph.start(quantum, [], hash).is_ok());
        self.finished_direct += 1;
        if !started {
            self.finished_pending += 1;
        }
    }

    fn note_lost(&mut self) {
        self.lost += 1;
        self.finished_direct += 1;
        self.finished_pending += 1;
        self.direct_ended += 1;
    }

    fn is_killing(&self) -> bool {
        self.shared.killing.load(Ordering::Acquire)
    }

    fn note_killed(&mut self) {
        self.finished_direct += 1;
        self.finished_pending += 1;
        self.direct_ended += 1;
    }
}

struct DirectReadinessSink<'a, T: Transport> {
    shared: &'a StageEngineShared<T>,
    emit: &'a mut dyn FnMut(FrameBox),
    emitted: u64,
    finished_direct: usize,
    finished_pending: usize,
    lost: usize,
}

impl<T: Transport> PollEmit for DirectReadinessSink<'_, T> {
    fn emit(&mut self, frame: FrameBox) {
        self.finished_direct += 1;
        self.finished_pending += 1;
        if self.shared.forced_closed.load(Ordering::Acquire) {
            give_up(
                frame,
                self.shared.dead_letters.as_ref(),
                DeadLetterReason::SourceDropped,
            );
            return;
        }
        self.emitted += 1;
        (self.emit)(frame);
    }

    fn promote_short(&mut self, short: ShortTransfer) {
        let ShortTransfer {
            kind,
            moved,
            total,
            piece_size,
            buf,
            then,
            deadline,
            hash,
            cancel,
        } = short;
        let quantum = IoQuantum::multi_piece_with_cancel(
            kind, buf, moved, total, piece_size, deadline, then, cancel,
        );
        let started = self
            .shared
            .graph
            .get()
            .and_then(Weak::upgrade)
            .is_some_and(|graph| graph.start(quantum, [], hash).is_ok());
        self.finished_direct += 1;
        if !started {
            // Graph was forced-closed before promotion; drop this operation's pending count.
            self.finished_pending += 1;
        }
    }

    fn note_lost(&mut self) {
        self.lost += 1;
        self.finished_direct += 1;
        self.finished_pending += 1;
    }

    fn is_killing(&self) -> bool {
        self.shared.killing.load(Ordering::Acquire)
    }

    fn note_killed(&mut self) {
        self.finished_direct += 1;
        self.finished_pending += 1;
    }
}

struct PrimaryStage<T: Transport> {
    shared: Arc<StageEngineShared<T>>,
}

impl<T: Transport> Stage<IoQuantum, dyn Timeline> for PrimaryStage<T> {
    fn run(
        &self,
        quantum: &IoQuantum,
        cx: &StageCx<'_, dyn Timeline>,
    ) -> Result<Submitted, StageError> {
        let mut state = quantum
            .state
            .try_claim()
            .expect("stage runs are serialized per quantum");
        let QuantumState {
            workflow, cancel, ..
        } = &mut *state;
        match workflow {
            Workflow::DirectRetry { .. } => self.run_direct_retry(workflow, cancel, cx),
            Workflow::MultiPiece { .. } => self.run_multi_piece(workflow, cancel, cx),
            Workflow::RenameDurable { .. } => self.run_open_parent(workflow, cancel, cx),
            Workflow::CreateDirAll { .. } => self.run_create_dir_all(workflow, cancel, cx),
            Workflow::ListDir { .. } => self.run_list_dir(workflow, cancel, cx),
            Workflow::BlockingOp { .. } => self.run_blocking(workflow, cancel, cx),
            Workflow::HandleJoinWait { .. } => self.run_handle_join(workflow, cancel, cx),
            Workflow::WinPool { .. } => self.run_win_pool(workflow, cancel),
            Workflow::ImmediateError { .. } => Ok(Submitted::done()),
            Workflow::DeadlineTimer { .. } => self.run_deadline_timer(workflow),
        }
    }

    fn abandoned(&self, quantum: &IoQuantum, _home: Option<&dyn Timeline>) {
        let mut state = quantum
            .state
            .try_claim()
            .expect("abandoned runs after all stages and gates finish");
        match &mut state.workflow {
            Workflow::RenameDurable {
                parent_fd,
                slot,
                open_parent_in_flight,
                ..
            } => {
                if *open_parent_in_flight {
                    *open_parent_in_flight = false;
                    if let Some(StepCompletion {
                        result: Ok(StepOutcome::Handle(fd)),
                        ..
                    }) = slot.take()
                        && parent_fd.is_none()
                    {
                        *parent_fd = Some(fd);
                    }
                }
            }
            Workflow::ListDir {
                dir_fd,
                slot,
                open_dir_in_flight,
                ..
            } => {
                if *open_dir_in_flight {
                    *open_dir_in_flight = false;
                    if let Some(StepCompletion {
                        result: Ok(StepOutcome::Handle(fd)),
                        ..
                    }) = slot.take()
                    {
                        self.shared.close_fd_sync(fd);
                    }
                }
                if let Some(fd) = dir_fd.take() {
                    self.shared.close_fd_sync(fd);
                }
            }
            Workflow::CreateDirAll {
                verify_fd,
                verify_open_in_flight,
                slot,
                ..
            } => {
                if *verify_open_in_flight {
                    *verify_open_in_flight = false;
                    if let Some(StepCompletion {
                        result: Ok(StepOutcome::Handle(fd)),
                        ..
                    }) = slot.take()
                    {
                        self.shared.close_fd_sync(fd);
                    }
                }
                if let Some(fd) = verify_fd.take() {
                    self.shared.close_fd_sync(fd);
                }
            }
            _ => {}
        }
    }
}

impl<T: Transport> PrimaryStage<T> {
    fn run_direct_retry(
        &self,
        workflow: &mut Workflow,
        cancel: &mut Option<CancelHandle>,
        cx: &StageCx<'_, dyn Timeline>,
    ) -> Result<Submitted, StageError> {
        let Workflow::DirectRetry {
            op,
            buf,
            kind,
            deadline,
            slot,
            in_flight,
            final_result,
        } = workflow
        else {
            unreachable!();
        };
        if *in_flight {
            *in_flight = false;
            if let Some(handle) = cancel.as_ref() {
                handle.finish_current_step();
            }
            let StepCompletion {
                buf: returned_buf,
                result,
            } = slot
                .take()
                .expect("gate release follows StepResultCell::write");
            let result = result.map_err(|err| map_cancel_error(err, cancel.as_ref(), 0));
            if let Some(returned) = returned_buf {
                *buf = Some(returned);
            }
            if let DirectKind::Transfer {
                kind: mp_kind,
                total,
                piece_size,
            } = *kind
            {
                let fills = matches!(mp_kind, MultiPieceKind::Read { .. });
                match result {
                    Ok(StepOutcome::Bytes(0)) => {
                        let outcome = if total == 0 {
                            Ok(StepOutcome::Bytes(0))
                        } else if fills {
                            Err(io::Error::new(io::ErrorKind::UnexpectedEof, "end of file"))
                        } else {
                            Err(io::Error::new(
                                io::ErrorKind::WriteZero,
                                "write returned 0 bytes",
                            ))
                        };
                        *final_result = Some(outcome);
                        return Ok(Submitted::done());
                    }
                    Ok(StepOutcome::Bytes(n)) if n < total => {
                        let remaining_buf = buf.take().expect("transfer buffer returned");
                        let mp_deadline = *deadline;
                        *workflow = Workflow::MultiPiece {
                            kind: mp_kind,
                            buf: Some(remaining_buf),
                            piece_size,
                            total,
                            moved: n,
                            deadline: mp_deadline,
                            slot: StepResultCell::new(),
                            in_flight: false,
                            joining: false,
                            final_result: None,
                        };
                        return self.run_multi_piece(workflow, cancel, cx);
                    }
                    Ok(StepOutcome::Bytes(n)) => {
                        if matches!(mp_kind, MultiPieceKind::Write { .. })
                            && let Some(b) = buf.as_mut()
                        {
                            b.set_owned_filled(n);
                        }
                        *final_result = Some(Ok(StepOutcome::Bytes(n)));
                        return Ok(Submitted::done());
                    }
                    Err(err)
                        if matches!(mp_kind, MultiPieceKind::Write { .. })
                            && is_retryable_eintr(&err) =>
                    {
                        let remaining_buf = buf.take().expect("transfer buffer returned");
                        let mp_deadline = *deadline;
                        *workflow = Workflow::MultiPiece {
                            kind: mp_kind,
                            buf: Some(remaining_buf),
                            piece_size,
                            total,
                            moved: 0,
                            deadline: mp_deadline,
                            slot: StepResultCell::new(),
                            in_flight: false,
                            joining: false,
                            final_result: None,
                        };
                        return self.run_multi_piece(workflow, cancel, cx);
                    }
                    other => {
                        *final_result = Some(other);
                        return Ok(Submitted::done());
                    }
                }
            }
            *final_result = Some(result);
            return Ok(Submitted::done());
        }

        if self.shared.killing.load(Ordering::Acquire) {
            return Err(StageError::Fatal("operation killed".into()));
        }
        if let Some(reason) = cancel.as_ref().and_then(CancelHandle::end_reason) {
            *final_result = Some(Err(reason.error(0)));
            return Ok(Submitted::done());
        }
        let limit = match self.shared.remaining_limit(*deadline, 0) {
            Ok(limit) => limit,
            Err(err) => {
                *final_result = Some(Err(err));
                return Ok(Submitted::done());
            }
        };

        let taken_op = op.take().expect("DirectRetry op present before submit");
        let taken_buf = buf.take().expect("DirectRetry buf present before submit");
        match self.shared.submit_stepped(
            taken_op,
            taken_buf,
            limit,
            slot,
            cancel.as_mut(),
            cx,
            true,
        ) {
            Ok(()) => {
                *in_flight = true;
                Err(StageError::Held)
            }
            Err(SteppedSubmitErr::Busy(back_op, back_buf)) => {
                *op = Some(back_op);
                *buf = Some(back_buf);
                Err(StageError::Retry)
            }
            Err(SteppedSubmitErr::PendingJoin {
                handle,
                op: back_op,
                buf: back_buf,
            }) => {
                let follow_up = FollowUpOp {
                    op: back_op,
                    buf: back_buf,
                    kind: *kind,
                    deadline: *deadline,
                };
                *workflow = Workflow::HandleJoinWait {
                    handle,
                    follow_up: Some(follow_up),
                    slot: StepResultCell::new(),
                    in_flight: false,
                    final_result: None,
                };
                self.run_handle_join(workflow, cancel, cx)
            }
            Err(SteppedSubmitErr::Io(error, back_buf)) => {
                *buf = Some(back_buf);
                *final_result = Some(Err(map_cancel_error(error, cancel.as_ref(), 0)));
                Ok(Submitted::done())
            }
        }
    }

    fn run_multi_piece(
        &self,
        workflow: &mut Workflow,
        cancel: &mut Option<CancelHandle>,
        cx: &StageCx<'_, dyn Timeline>,
    ) -> Result<Submitted, StageError> {
        let Workflow::MultiPiece {
            kind,
            buf,
            piece_size,
            total,
            moved,
            deadline,
            slot,
            in_flight,
            joining,
            final_result,
        } = workflow
        else {
            unreachable!();
        };

        if *in_flight {
            *in_flight = false;
            let was_joining = *joining;
            *joining = false;
            if let Some(handle) = cancel.as_ref() {
                handle.finish_current_step();
            }
            let StepCompletion {
                buf: returned_buf,
                result,
            } = slot
                .take()
                .expect("gate release follows StepResultCell::write");
            let result = result.map_err(|err| map_cancel_error(err, cancel.as_ref(), *moved));
            let is_read = matches!(kind, MultiPieceKind::Read { .. });
            let is_write = matches!(kind, MultiPieceKind::Write { .. });
            if was_joining {
                if let Err(err) = result {
                    if is_write && let Some(b) = buf.as_mut() {
                        b.set_owned_filled(*moved);
                    }
                    *final_result = Some(Err(err));
                    return Ok(Submitted::done());
                }
            } else {
                if let Some(returned) = returned_buf {
                    *buf = Some(returned);
                }
                match result {
                    Ok(StepOutcome::Bytes(0)) => {
                        if is_read {
                            *final_result = Some(if *moved == 0 {
                                Err(io::Error::new(io::ErrorKind::UnexpectedEof, "end of file"))
                            } else {
                                Ok(*moved)
                            });
                        } else {
                            if is_write && let Some(b) = buf.as_mut() {
                                b.set_owned_filled(*moved);
                            }
                            *final_result = Some(Err(io::Error::new(
                                io::ErrorKind::WriteZero,
                                "write returned 0 bytes",
                            )));
                        }
                        return Ok(Submitted::done());
                    }
                    Ok(StepOutcome::Bytes(n)) => {
                        *moved = moved.saturating_add(n);
                        if *moved >= *total {
                            if is_write && let Some(b) = buf.as_mut() {
                                b.set_owned_filled(*moved);
                            }
                            *final_result = Some(Ok(*moved));
                            return Ok(Submitted::done());
                        }
                    }
                    Ok(_) => {
                        return Err(StageError::Fatal(
                            "unexpected StepOutcome for MultiPiece".into(),
                        ));
                    }
                    Err(err) if is_write && is_retryable_eintr(&err) => {
                        // Retry interrupted writes from the same `moved` offset after kill/cancel/limit checks.
                    }
                    Err(err) => {
                        if is_write && let Some(b) = buf.as_mut() {
                            b.set_owned_filled(*moved);
                        }
                        *final_result = Some(Err(err));
                        return Ok(Submitted::done());
                    }
                }
            }
        }

        if *moved >= *total {
            if matches!(kind, MultiPieceKind::Write { .. })
                && let Some(b) = buf.as_mut()
            {
                b.set_owned_filled(*moved);
            }
            *final_result = Some(Ok(*moved));
            return Ok(Submitted::done());
        }
        if self.shared.killing.load(Ordering::Acquire) {
            return Err(StageError::Fatal("operation killed".into()));
        }
        if let Some(reason) = cancel.as_ref().and_then(CancelHandle::end_reason) {
            if matches!(kind, MultiPieceKind::Write { .. })
                && let Some(b) = buf.as_mut()
            {
                b.set_owned_filled(*moved);
            }
            *final_result = Some(Err(reason.error(*moved)));
            return Ok(Submitted::done());
        }
        let limit = match self.shared.remaining_limit(*deadline, *moved) {
            Ok(limit) => limit,
            Err(err) => {
                if matches!(kind, MultiPieceKind::Write { .. })
                    && let Some(b) = buf.as_mut()
                {
                    b.set_owned_filled(*moved);
                }
                *final_result = Some(Err(err));
                return Ok(Submitted::done());
            }
        };

        let len = (*total - *moved).min(*piece_size);
        let op = next_piece_op(*kind, *moved, len);
        let taken_buf = buf.take().expect("MultiPiece buffer present before submit");
        match self
            .shared
            .submit_stepped(op, taken_buf, limit, slot, cancel.as_mut(), cx, true)
        {
            Ok(()) => {
                *in_flight = true;
                Err(StageError::Held)
            }
            Err(SteppedSubmitErr::Busy(_, back_buf)) => {
                *buf = Some(back_buf);
                Err(StageError::Retry)
            }
            Err(SteppedSubmitErr::PendingJoin {
                handle,
                buf: back_buf,
                ..
            }) => {
                *buf = Some(back_buf);
                let count_unreaped = !self.shared.transport.join_completes_outside_poll();
                match self.shared.submit_stepped(
                    PrimitiveOp::JoinHandle { handle },
                    IoBuf::default().into(),
                    None,
                    slot,
                    cancel.as_mut(),
                    cx,
                    count_unreaped,
                ) {
                    Ok(()) => {
                        *in_flight = true;
                        *joining = true;
                        Err(StageError::Held)
                    }
                    Err(SteppedSubmitErr::Busy(..) | SteppedSubmitErr::PendingJoin { .. }) => {
                        Err(StageError::Retry)
                    }
                    Err(SteppedSubmitErr::Io(error, _)) => {
                        if matches!(kind, MultiPieceKind::Write { .. })
                            && let Some(b) = buf.as_mut()
                        {
                            b.set_owned_filled(*moved);
                        }
                        *final_result = Some(Err(map_cancel_error(error, cancel.as_ref(), *moved)));
                        Ok(Submitted::done())
                    }
                }
            }
            Err(SteppedSubmitErr::Io(error, mut back_buf)) => {
                if matches!(kind, MultiPieceKind::Write { .. }) {
                    back_buf.set_owned_filled(*moved);
                }
                *buf = Some(back_buf);
                *final_result = Some(Err(map_cancel_error(error, cancel.as_ref(), *moved)));
                Ok(Submitted::done())
            }
        }
    }

    fn run_open_parent(
        &self,
        workflow: &mut Workflow,
        cancel: &mut Option<CancelHandle>,
        cx: &StageCx<'_, dyn Timeline>,
    ) -> Result<Submitted, StageError> {
        let Workflow::RenameDurable {
            parent,
            parent_fd,
            slot,
            in_flight,
            open_parent_in_flight,
            error,
            ..
        } = workflow
        else {
            unreachable!();
        };

        if *in_flight {
            *in_flight = false;
            *open_parent_in_flight = false;
            if let Some(handle) = cancel.as_ref() {
                handle.finish_current_step();
            }
            let StepCompletion { result, .. } = slot
                .take()
                .expect("gate release follows StepResultCell::write");
            match result {
                Ok(StepOutcome::Handle(fd)) => {
                    *parent_fd = Some(fd);
                    return Ok(Submitted::done());
                }
                Ok(_) => {
                    return Err(StageError::Fatal(
                        "OpenParentDir returned unexpected outcome".into(),
                    ));
                }
                Err(err) if is_retryable_eintr(&err) => {}
                Err(err) => {
                    let msg = err.to_string();
                    *error = Some(err);
                    return Err(StageError::Fatal(msg));
                }
            }
        }

        if self.shared.killing.load(Ordering::Acquire) {
            return Err(StageError::Fatal("operation killed".into()));
        }
        if let Some(reason) = cancel.as_ref().and_then(CancelHandle::end_reason) {
            *error = Some(reason.error(0));
            return Err(StageError::Fatal("operation cancelled".into()));
        }

        let op = PrimitiveOp::OpenParentDir {
            path: parent.clone(),
        };
        if self.shared.transport.uses_blocking_fs() {
            return match self.shared.transport.execute_blocking_step(&op, None) {
                BlockingStepResult::Done(StepOutcome::Handle(fd)) => {
                    *parent_fd = Some(fd);
                    Ok(Submitted::done())
                }
                BlockingStepResult::Done(_) => Err(StageError::Fatal(
                    "OpenParentDir returned unexpected outcome".into(),
                )),
                BlockingStepResult::WouldBlock => Err(StageError::Yield),
                BlockingStepResult::Error(err) if is_retryable_eintr(&err) => {
                    Err(StageError::Yield)
                }
                BlockingStepResult::Error(err) => {
                    let msg = err.to_string();
                    *error = Some(err);
                    Err(StageError::Fatal(msg))
                }
            };
        }
        match self.shared.submit_stepped(
            op,
            IoBuf::default().into(),
            None,
            slot,
            cancel.as_mut(),
            cx,
            true,
        ) {
            Ok(()) => {
                *in_flight = true;
                *open_parent_in_flight = true;
                Err(StageError::Held)
            }
            Err(SteppedSubmitErr::Busy(..) | SteppedSubmitErr::PendingJoin { .. }) => {
                Err(StageError::Retry)
            }
            Err(SteppedSubmitErr::Io(err, _)) => {
                let msg = err.to_string();
                *error = Some(err);
                Err(StageError::Fatal(msg))
            }
        }
    }

    #[allow(
        clippy::too_many_arguments,
        reason = "shared transition helper between async stepped and blocking fs CreateDirAll steps"
    )]
    fn apply_create_dir_all_result(
        result: io::Result<StepOutcome>,
        stack: &mut Vec<PathBuf>,
        parent_pushes_left: &mut usize,
        phase: &mut CreateDirPhase,
        verify_fd: &mut Option<usize>,
        pending_exists_err: &mut Option<io::Error>,
        final_result: &mut Option<io::Result<()>>,
    ) -> Result<Option<Submitted>, StageError> {
        match phase {
            CreateDirPhase::Mkdir => match result {
                Ok(StepOutcome::Unit) => {
                    stack.pop();
                    if stack.is_empty() {
                        *final_result = Some(Ok(()));
                        return Ok(Some(Submitted::done()));
                    }
                }
                Err(err) if err.kind() == io::ErrorKind::NotFound => {
                    let pushed = if *parent_pushes_left > 0 {
                        let current = stack.last().expect("non-empty stack");
                        match current.parent() {
                            Some(parent)
                                if !parent.as_os_str().is_empty()
                                    && parent != current.as_path() =>
                            {
                                *parent_pushes_left -= 1;
                                stack.push(parent.to_path_buf());
                                true
                            }
                            _ => false,
                        }
                    } else {
                        false
                    };
                    if !pushed {
                        *final_result = Some(Err(err));
                        return Ok(Some(Submitted::done()));
                    }
                }
                Err(err)
                    if matches!(
                        err.kind(),
                        io::ErrorKind::AlreadyExists | io::ErrorKind::IsADirectory
                    ) =>
                {
                    *pending_exists_err = Some(err);
                    *phase = CreateDirPhase::VerifyDir;
                }
                Err(err) if is_retryable_eintr(&err) => {}
                Err(err) => {
                    *final_result = Some(Err(err));
                    return Ok(Some(Submitted::done()));
                }
                Ok(_) => {
                    return Err(StageError::Fatal(
                        "Mkdir returned unexpected StepOutcome".into(),
                    ));
                }
            },
            CreateDirPhase::VerifyDir => match result {
                Ok(StepOutcome::Handle(fd)) => {
                    *pending_exists_err = None;
                    *verify_fd = Some(fd);
                    *phase = CreateDirPhase::CloseVerify(fd);
                }
                Err(open_err) if is_retryable_eintr(&open_err) => {}
                Err(open_err) => {
                    let err = if stack.len() > 1 || Cancelled::is(&open_err) {
                        open_err
                    } else {
                        pending_exists_err
                            .take()
                            .unwrap_or_else(|| io::Error::from(io::ErrorKind::AlreadyExists))
                    };
                    *final_result = Some(Err(err));
                    return Ok(Some(Submitted::done()));
                }
                Ok(_) => {
                    return Err(StageError::Fatal(
                        "OpenDir returned unexpected StepOutcome".into(),
                    ));
                }
            },
            CreateDirPhase::CloseVerify(_) => {
                *verify_fd = None;
                stack.pop();
                if stack.is_empty() {
                    *final_result = Some(Ok(()));
                    return Ok(Some(Submitted::done()));
                }
                *phase = CreateDirPhase::Mkdir;
            }
        }
        Ok(None)
    }

    fn run_create_dir_all(
        &self,
        workflow: &mut Workflow,
        cancel: &mut Option<CancelHandle>,
        cx: &StageCx<'_, dyn Timeline>,
    ) -> Result<Submitted, StageError> {
        let Workflow::CreateDirAll {
            stack,
            parent_pushes_left,
            phase,
            verify_fd,
            verify_open_in_flight,
            pending_exists_err,
            slot,
            in_flight,
            final_result,
        } = workflow
        else {
            unreachable!();
        };

        if *in_flight {
            *in_flight = false;
            *verify_open_in_flight = false;
            if let Some(handle) = cancel.as_ref() {
                handle.finish_current_step();
            }
            let StepCompletion { result, .. } = slot
                .take()
                .expect("gate release follows StepResultCell::write");
            if let Some(done) = Self::apply_create_dir_all_result(
                result,
                stack,
                parent_pushes_left,
                phase,
                verify_fd,
                pending_exists_err,
                final_result,
            )? {
                return Ok(done);
            }
        }

        if !matches!(phase, CreateDirPhase::CloseVerify(_)) {
            if self.shared.killing.load(Ordering::Acquire) {
                return Err(StageError::Fatal("operation killed".into()));
            }
            if let Some(reason) = cancel.as_ref().and_then(CancelHandle::end_reason) {
                if let Some(fd) = verify_fd.take() {
                    self.shared.close_fd_sync(fd);
                }
                *final_result = Some(Err(reason.error(0)));
                return Ok(Submitted::done());
            }
        }

        let mut closing_verify_fd = None;
        let op = match *phase {
            CreateDirPhase::Mkdir => {
                let Some(path) = stack.last() else {
                    *final_result = Some(Ok(()));
                    return Ok(Submitted::done());
                };
                PrimitiveOp::Mkdir { path: path.clone() }
            }
            CreateDirPhase::VerifyDir => {
                let path = stack.last().expect("stack non-empty during verify");
                PrimitiveOp::OpenDir { path: path.clone() }
            }
            CreateDirPhase::CloseVerify(fd) => {
                // Transfer ownership of `fd` to the in-flight CloseFd so `abandoned` never double-closes.
                let taken = verify_fd.take().unwrap_or(fd);
                closing_verify_fd = Some(taken);
                PrimitiveOp::CloseFd { fd: taken }
            }
        };
        if self.shared.transport.uses_blocking_fs() {
            let result = match self.shared.transport.execute_blocking_step(&op, None) {
                BlockingStepResult::Done(outcome) => Ok(outcome),
                BlockingStepResult::WouldBlock => {
                    if let Some(fd) = closing_verify_fd {
                        *verify_fd = Some(fd);
                    }
                    return Err(StageError::Yield);
                }
                BlockingStepResult::Error(err) => Err(err),
            };
            return match Self::apply_create_dir_all_result(
                result,
                stack,
                parent_pushes_left,
                phase,
                verify_fd,
                pending_exists_err,
                final_result,
            )? {
                Some(done) => Ok(done),
                None => Err(StageError::Yield),
            };
        }
        let is_verify_open = matches!(phase, CreateDirPhase::VerifyDir);
        let step_cancel = if matches!(phase, CreateDirPhase::CloseVerify(_)) {
            None
        } else {
            cancel.as_mut()
        };
        match self.shared.submit_stepped(
            op,
            IoBuf::default().into(),
            None,
            slot,
            step_cancel,
            cx,
            true,
        ) {
            Ok(()) => {
                *in_flight = true;
                *verify_open_in_flight = is_verify_open;
                Err(StageError::Held)
            }
            Err(SteppedSubmitErr::Busy(..) | SteppedSubmitErr::PendingJoin { .. }) => {
                if let Some(fd) = closing_verify_fd {
                    *verify_fd = Some(fd);
                }
                Err(StageError::Retry)
            }
            Err(SteppedSubmitErr::Io(err, _)) => {
                if let Some(fd) = closing_verify_fd.or_else(|| verify_fd.take()) {
                    self.shared.close_fd_sync(fd);
                }
                *final_result = Some(Err(err));
                Ok(Submitted::done())
            }
        }
    }

    fn apply_list_dir_result(
        result: io::Result<StepOutcome>,
        dir_fd: &mut Option<usize>,
        entries: &mut Vec<DirEntry>,
        phase: &mut ListDirPhase,
        final_result: &mut Option<io::Result<Vec<DirEntry>>>,
    ) -> Result<Option<Submitted>, StageError> {
        match phase {
            ListDirPhase::OpenDir => match result {
                Ok(StepOutcome::Handle(fd)) => {
                    *dir_fd = Some(fd);
                    *phase = ListDirPhase::ReadChunk;
                }
                Err(err) if is_retryable_eintr(&err) => {}
                Err(err) => {
                    *final_result = Some(Err(err));
                    return Ok(Some(Submitted::done()));
                }
                Ok(_) => {
                    return Err(StageError::Fatal(
                        "OpenDir returned unexpected StepOutcome".into(),
                    ));
                }
            },
            ListDirPhase::ReadChunk => match result {
                Ok(StepOutcome::DirChunk {
                    entries: mut chunk,
                    done,
                }) => {
                    entries.append(&mut chunk);
                    if done {
                        *phase = ListDirPhase::CloseDir;
                    }
                }
                Err(err) if is_retryable_eintr(&err) => {}
                Err(err) => {
                    *final_result = Some(Err(err));
                    *phase = ListDirPhase::CloseDir;
                }
                Ok(_) => {
                    return Err(StageError::Fatal(
                        "ReadDirChunk returned unexpected StepOutcome".into(),
                    ));
                }
            },
            ListDirPhase::CloseDir => {
                *dir_fd = None;
                if final_result.is_none() {
                    *final_result = Some(Ok(mem::take(entries)));
                }
                return Ok(Some(Submitted::done()));
            }
        }
        Ok(None)
    }

    fn run_list_dir(
        &self,
        workflow: &mut Workflow,
        cancel: &mut Option<CancelHandle>,
        cx: &StageCx<'_, dyn Timeline>,
    ) -> Result<Submitted, StageError> {
        let Workflow::ListDir {
            path,
            dir_fd,
            entries,
            phase,
            open_dir_in_flight,
            slot,
            in_flight,
            final_result,
        } = workflow
        else {
            unreachable!();
        };

        if *in_flight {
            *in_flight = false;
            *open_dir_in_flight = false;
            if let Some(handle) = cancel.as_ref() {
                handle.finish_current_step();
            }
            let StepCompletion { result, .. } = slot
                .take()
                .expect("gate release follows StepResultCell::write");
            if let Some(done) =
                Self::apply_list_dir_result(result, dir_fd, entries, phase, final_result)?
            {
                return Ok(done);
            }
        }

        if !matches!(phase, ListDirPhase::CloseDir) {
            if self.shared.killing.load(Ordering::Acquire) {
                return Err(StageError::Fatal("operation killed".into()));
            }
            if let Some(reason) = cancel.as_ref().and_then(CancelHandle::end_reason) {
                *final_result = Some(Err(reason.error(0)));
                if dir_fd.is_some() {
                    *phase = ListDirPhase::CloseDir;
                } else {
                    return Ok(Submitted::done());
                }
            }
        }

        let mut closing_dir_fd = None;
        let op = match phase {
            ListDirPhase::OpenDir => PrimitiveOp::OpenDir { path: path.clone() },
            ListDirPhase::ReadChunk => PrimitiveOp::ReadDirChunk {
                dir_fd: dir_fd.expect("dir_fd open in ReadChunk phase"),
            },
            ListDirPhase::CloseDir => {
                // Transfer ownership of `dir_fd` to the in-flight CloseFd so `abandoned` never double-closes.
                let fd = dir_fd.take().expect("dir_fd open in CloseDir phase");
                closing_dir_fd = Some(fd);
                PrimitiveOp::CloseFd { fd }
            }
        };
        if self.shared.transport.uses_blocking_fs() {
            let result = match self.shared.transport.execute_blocking_step(&op, None) {
                BlockingStepResult::Done(outcome) => Ok(outcome),
                BlockingStepResult::WouldBlock => {
                    if let Some(fd) = closing_dir_fd {
                        *dir_fd = Some(fd);
                    }
                    return Err(StageError::Yield);
                }
                BlockingStepResult::Error(err) => Err(err),
            };
            return match Self::apply_list_dir_result(result, dir_fd, entries, phase, final_result)?
            {
                Some(done) => Ok(done),
                None => Err(StageError::Yield),
            };
        }
        let is_open_dir = matches!(phase, ListDirPhase::OpenDir);
        let step_cancel = if matches!(phase, ListDirPhase::CloseDir) {
            None
        } else {
            cancel.as_mut()
        };
        match self.shared.submit_stepped(
            op,
            IoBuf::default().into(),
            None,
            slot,
            step_cancel,
            cx,
            true,
        ) {
            Ok(()) => {
                *in_flight = true;
                *open_dir_in_flight = is_open_dir;
                Err(StageError::Held)
            }
            Err(SteppedSubmitErr::Busy(..) | SteppedSubmitErr::PendingJoin { .. }) => {
                if let Some(fd) = closing_dir_fd {
                    *dir_fd = Some(fd);
                }
                Err(StageError::Retry)
            }
            Err(SteppedSubmitErr::Io(err, _)) => {
                if let Some(fd) = closing_dir_fd.or_else(|| dir_fd.take()) {
                    self.shared.close_fd_sync(fd);
                }
                if final_result.is_none() {
                    *final_result = Some(Err(err));
                }
                Ok(Submitted::done())
            }
        }
    }

    fn run_blocking_open(
        &self,
        op: &PrimitiveOp,
        attempt: &mut u32,
        deadline: Option<Instant>,
        final_result: &mut Option<io::Result<StepOutcome>>,
    ) -> Result<Submitted, StageError> {
        if let Err(err) = self.shared.remaining_limit(deadline, 0) {
            *final_result = Some(Err(err));
            return Ok(Submitted::done());
        }
        match self.shared.transport.execute_blocking_step(op, None) {
            BlockingStepResult::Done(outcome) => {
                *final_result = Some(Ok(outcome));
                Ok(Submitted::done())
            }
            BlockingStepResult::Error(err) if is_retryable_eintr(&err) => Err(StageError::Yield),
            BlockingStepResult::Error(err) => {
                *final_result = Some(Err(err));
                Ok(Submitted::done())
            }
            BlockingStepResult::WouldBlock => {
                let now = self.shared.clock.now();
                if let Some(dl) = deadline
                    && now >= dl
                {
                    *final_result = Some(Err(LimitPassed::error(0)));
                    return Ok(Submitted::done());
                }
                if self.shared.open_backoff_max.is_zero() {
                    return Err(StageError::Yield);
                }
                let shift = (*attempt).min(31);
                let mult = 1u32.checked_shl(shift).unwrap_or(u32::MAX);
                let delay = self
                    .shared
                    .open_backoff_base
                    .saturating_mul(mult)
                    .clamp(self.shared.open_backoff_base, self.shared.open_backoff_max);
                *attempt = attempt.saturating_add(1);
                let wake = now + delay;
                let wake = deadline.map_or(wake, |dl| wake.min(dl));
                Err(StageError::RetryAt(wake))
            }
        }
    }

    fn run_blocking(
        &self,
        workflow: &mut Workflow,
        cancel: &mut Option<CancelHandle>,
        cx: &StageCx<'_, dyn Timeline>,
    ) -> Result<Submitted, StageError> {
        let Workflow::BlockingOp {
            kind,
            buf,
            final_result,
        } = workflow
        else {
            unreachable!();
        };

        if self.shared.killing.load(Ordering::Acquire) {
            return Err(StageError::Fatal("operation killed".into()));
        }
        if let Some(reason) = cancel.as_ref().and_then(CancelHandle::end_reason) {
            let moved = match kind {
                BlockingOpKind::Read { moved, .. } => *moved,
                BlockingOpKind::Write { moved, .. } => {
                    if let Some(b) = buf.as_mut() {
                        b.set_owned_filled(*moved);
                    }
                    *moved
                }
                BlockingOpKind::Open { .. }
                | BlockingOpKind::Ftruncate { .. }
                | BlockingOpKind::Single { .. } => 0,
                #[cfg(any(target_os = "linux", target_os = "android"))]
                BlockingOpKind::OpenRaw { .. } => 0,
            };
            *final_result = Some(Err(reason.error(moved)));
            return Ok(Submitted::done());
        }

        match kind {
            BlockingOpKind::Read {
                file,
                offset,
                piece_size,
                total,
                moved,
                deadline,
            } => {
                if *moved >= *total {
                    *final_result = Some(Ok(StepOutcome::Bytes(*moved)));
                    return Ok(Submitted::done());
                }
                if let Err(err) = self.shared.remaining_limit(*deadline, *moved) {
                    *final_result = Some(Err(err));
                    return Ok(Submitted::done());
                }
                let len = (*total - *moved).min(*piece_size);
                let op = PrimitiveOp::ReadPiece {
                    file: *file,
                    offset: *offset + *moved as u64,
                    buf_offset: *moved,
                    len,
                };
                match self
                    .shared
                    .transport
                    .execute_blocking_step(&op, buf.as_mut())
                {
                    BlockingStepResult::Done(StepOutcome::Bytes(0)) => {
                        *final_result = Some(if *moved == 0 {
                            Err(io::Error::new(io::ErrorKind::UnexpectedEof, "end of file"))
                        } else {
                            Ok(StepOutcome::Bytes(*moved))
                        });
                        Ok(Submitted::done())
                    }
                    BlockingStepResult::Done(StepOutcome::Bytes(n)) => {
                        *moved = moved.saturating_add(n);
                        if *moved >= *total {
                            *final_result = Some(Ok(StepOutcome::Bytes(*moved)));
                            Ok(Submitted::done())
                        } else {
                            Err(StageError::Yield)
                        }
                    }
                    BlockingStepResult::WouldBlock => Err(StageError::Yield),
                    BlockingStepResult::Error(err) if is_retryable_eintr(&err) => {
                        Err(StageError::Yield)
                    }
                    BlockingStepResult::Error(err) if is_espipe(&err) => {
                        let stream_kind = MultiPieceKind::Read {
                            file: *file,
                            offset: *offset,
                        };
                        let stream_piece = *piece_size;
                        let stream_total = *total;
                        let stream_moved = *moved;
                        let stream_deadline = *deadline;
                        let stream_buf = buf.take();
                        *workflow = Workflow::MultiPiece {
                            kind: stream_kind,
                            buf: stream_buf,
                            piece_size: stream_piece,
                            total: stream_total,
                            moved: stream_moved,
                            deadline: stream_deadline,
                            slot: StepResultCell::new(),
                            in_flight: false,
                            joining: false,
                            final_result: None,
                        };
                        self.run_multi_piece(workflow, cancel, cx)
                    }
                    BlockingStepResult::Error(err) => {
                        *final_result = Some(Err(err));
                        Ok(Submitted::done())
                    }
                    BlockingStepResult::Done(_) => Err(StageError::Fatal(
                        "blocking read returned unexpected StepOutcome".into(),
                    )),
                }
            }
            BlockingOpKind::Write {
                file,
                offset,
                piece_size,
                total,
                moved,
                deadline,
            } => {
                if *moved >= *total {
                    if let Some(b) = buf.as_mut() {
                        b.set_owned_filled(*moved);
                    }
                    *final_result = Some(Ok(StepOutcome::Bytes(*moved)));
                    return Ok(Submitted::done());
                }
                if let Err(err) = self.shared.remaining_limit(*deadline, *moved) {
                    if let Some(b) = buf.as_mut() {
                        b.set_owned_filled(*moved);
                    }
                    *final_result = Some(Err(err));
                    return Ok(Submitted::done());
                }
                let len = (*total - *moved).min(*piece_size);
                let op = PrimitiveOp::WritePiece {
                    file: *file,
                    offset: *offset + *moved as u64,
                    buf_offset: *moved,
                    len,
                };
                match self
                    .shared
                    .transport
                    .execute_blocking_step(&op, buf.as_mut())
                {
                    BlockingStepResult::Done(StepOutcome::Bytes(0)) => {
                        if let Some(b) = buf.as_mut() {
                            b.set_owned_filled(*moved);
                        }
                        *final_result = Some(Err(io::Error::new(
                            io::ErrorKind::WriteZero,
                            "write returned 0 bytes",
                        )));
                        Ok(Submitted::done())
                    }
                    BlockingStepResult::Done(StepOutcome::Bytes(n)) => {
                        *moved = moved.saturating_add(n);
                        if *moved >= *total {
                            if let Some(b) = buf.as_mut() {
                                b.set_owned_filled(*moved);
                            }
                            *final_result = Some(Ok(StepOutcome::Bytes(*moved)));
                            Ok(Submitted::done())
                        } else {
                            Err(StageError::Yield)
                        }
                    }
                    BlockingStepResult::WouldBlock => Err(StageError::Yield),
                    BlockingStepResult::Error(err) if is_retryable_eintr(&err) => {
                        Err(StageError::Yield)
                    }
                    BlockingStepResult::Error(err) if is_espipe(&err) => {
                        let stream_kind = MultiPieceKind::Write {
                            file: *file,
                            offset: *offset,
                        };
                        let stream_piece = *piece_size;
                        let stream_total = *total;
                        let stream_moved = *moved;
                        let stream_deadline = *deadline;
                        let stream_buf = buf.take();
                        *workflow = Workflow::MultiPiece {
                            kind: stream_kind,
                            buf: stream_buf,
                            piece_size: stream_piece,
                            total: stream_total,
                            moved: stream_moved,
                            deadline: stream_deadline,
                            slot: StepResultCell::new(),
                            in_flight: false,
                            joining: false,
                            final_result: None,
                        };
                        self.run_multi_piece(workflow, cancel, cx)
                    }
                    BlockingStepResult::Error(err) => {
                        if let Some(b) = buf.as_mut() {
                            b.set_owned_filled(*moved);
                        }
                        *final_result = Some(Err(err));
                        Ok(Submitted::done())
                    }
                    BlockingStepResult::Done(_) => Err(StageError::Fatal(
                        "blocking write returned unexpected StepOutcome".into(),
                    )),
                }
            }
            BlockingOpKind::Open {
                path,
                spec,
                attempt,
                deadline,
            } => {
                let op = PrimitiveOp::Open {
                    path: path.clone(),
                    spec: *spec,
                };
                self.run_blocking_open(&op, attempt, *deadline, final_result)
            }
            #[cfg(any(target_os = "linux", target_os = "android"))]
            BlockingOpKind::OpenRaw {
                path,
                flags,
                mode,
                attempt,
                deadline,
            } => {
                let op = PrimitiveOp::OpenRaw {
                    path: path.clone(),
                    flags: *flags,
                    mode: *mode,
                };
                self.run_blocking_open(&op, attempt, *deadline, final_result)
            }
            BlockingOpKind::Ftruncate { file, len } => {
                let op = PrimitiveOp::Ftruncate {
                    file: *file,
                    len: *len,
                };
                match self.shared.transport.execute_blocking_step(&op, None) {
                    BlockingStepResult::Done(outcome) => {
                        *final_result = Some(Ok(outcome));
                        Ok(Submitted::done())
                    }
                    BlockingStepResult::WouldBlock => Err(StageError::Yield),
                    BlockingStepResult::Error(err) if is_retryable_eintr(&err) => {
                        Err(StageError::Yield)
                    }
                    BlockingStepResult::Error(err) => {
                        *final_result = Some(Err(err));
                        Ok(Submitted::done())
                    }
                }
            }
            BlockingOpKind::Single { op, .. } => {
                match self
                    .shared
                    .transport
                    .execute_blocking_step(op, buf.as_mut())
                {
                    BlockingStepResult::Done(outcome) => {
                        *final_result = Some(Ok(outcome));
                        Ok(Submitted::done())
                    }
                    BlockingStepResult::WouldBlock => Err(StageError::Yield),
                    BlockingStepResult::Error(err) if is_retryable_eintr(&err) => {
                        Err(StageError::Yield)
                    }
                    BlockingStepResult::Error(err) => {
                        *final_result = Some(Err(err));
                        Ok(Submitted::done())
                    }
                }
            }
        }
    }

    fn run_handle_join(
        &self,
        workflow: &mut Workflow,
        cancel: &mut Option<CancelHandle>,
        cx: &StageCx<'_, dyn Timeline>,
    ) -> Result<Submitted, StageError> {
        let Workflow::HandleJoinWait {
            handle,
            follow_up,
            slot,
            in_flight,
            final_result,
        } = workflow
        else {
            unreachable!();
        };

        if *in_flight {
            *in_flight = false;
            if let Some(cancel_handle) = cancel.as_ref() {
                cancel_handle.finish_current_step();
            }
            let StepCompletion { result, .. } = slot
                .take()
                .expect("gate release follows StepResultCell::write");
            match result {
                Ok(StepOutcome::Unit) => {
                    if let Some(next) = follow_up.take() {
                        *workflow = Workflow::DirectRetry {
                            op: Some(next.op),
                            buf: Some(next.buf),
                            kind: next.kind,
                            deadline: next.deadline,
                            slot: StepResultCell::new(),
                            in_flight: false,
                            final_result: None,
                        };
                        return self.run_direct_retry(workflow, cancel, cx);
                    }
                    *final_result = Some(Ok(StepOutcome::Unit));
                    return Ok(Submitted::done());
                }
                Err(err) => {
                    *final_result = Some(Err(err));
                    return Ok(Submitted::done());
                }
                Ok(other) => {
                    *final_result = Some(Ok(other));
                    return Ok(Submitted::done());
                }
            }
        }

        if self.shared.killing.load(Ordering::Acquire) {
            return Err(StageError::Fatal("operation killed".into()));
        }
        if let Some(reason) = cancel.as_ref().and_then(CancelHandle::end_reason) {
            *final_result = Some(Err(reason.error(0)));
            return Ok(Submitted::done());
        }

        let op = PrimitiveOp::JoinHandle { handle: *handle };
        let count_unreaped = !self.shared.transport.join_completes_outside_poll();
        match self.shared.submit_stepped(
            op,
            IoBuf::default().into(),
            None,
            slot,
            cancel.as_mut(),
            cx,
            count_unreaped,
        ) {
            Ok(()) => {
                *in_flight = true;
                Err(StageError::Held)
            }
            Err(SteppedSubmitErr::Busy(..) | SteppedSubmitErr::PendingJoin { .. }) => {
                Err(StageError::Retry)
            }
            Err(SteppedSubmitErr::Io(err, _)) => {
                *final_result = Some(Err(map_cancel_error(err, cancel.as_ref(), 0)));
                Ok(Submitted::done())
            }
        }
    }

    fn run_win_pool(
        &self,
        workflow: &mut Workflow,
        cancel: &mut Option<CancelHandle>,
    ) -> Result<Submitted, StageError> {
        let Workflow::WinPool {
            kind,
            buf,
            deadline,
            slot,
            submitted,
            final_result,
        } = workflow
        else {
            unreachable!();
        };

        if *submitted {
            return Ok(Submitted::done());
        }
        if self.shared.killing.load(Ordering::Acquire) {
            return Err(StageError::Fatal("operation killed".into()));
        }
        if let Some(reason) = cancel.as_ref().and_then(CancelHandle::end_reason) {
            *final_result = Some(Err(reason.error(0)));
            return Ok(Submitted::done());
        }
        let limit = match self.shared.remaining_limit(*deadline, 0) {
            Ok(limit) => limit,
            Err(err) => {
                *final_result = Some(Err(err));
                return Ok(Submitted::done());
            }
        };

        let taken_kind = kind.take().expect("WinPool kind present before submit");
        let taken_buf = buf.take().expect("WinPool buf present before submit");
        let binder = cancel.as_mut().map(CancelHandle::begin_bind);
        let (completion, fire) = HostCompletion::new();
        let target = CompletionTarget::Host {
            slot: slot.clone(),
            fire,
        };
        let op = PrimitiveOp::WinPoolOp { kind: taken_kind };
        match self
            .shared
            .transport
            .try_submit_primitive(op, taken_buf, limit, binder, target)
        {
            Ok(_transport_id) => {
                *submitted = true;
                Ok(Submitted {
                    marker: None,
                    completion: Some(completion),
                })
            }
            Err(SubmitPrimitiveError::Busy {
                op: PrimitiveOp::WinPoolOp { kind: back_kind },
                buf: back_buf,
                ..
            }) => {
                *kind = Some(back_kind);
                *buf = Some(back_buf);
                Err(StageError::Retry)
            }
            Err(SubmitPrimitiveError::Io {
                error,
                op: PrimitiveOp::WinPoolOp { kind: back_kind },
                buf: back_buf,
                ..
            }) => {
                *kind = Some(back_kind);
                *buf = Some(back_buf);
                *final_result = Some(Err(error));
                Ok(Submitted::done())
            }
            Err(SubmitPrimitiveError::CompletedError {
                error,
                buf: back_buf,
                ..
            }) => {
                *buf = Some(back_buf);
                *final_result = Some(Err(error));
                Ok(Submitted::done())
            }
            Err(_) => unreachable!("WinPool always submits PrimitiveOp::WinPoolOp"),
        }
    }

    fn run_deadline_timer(&self, workflow: &mut Workflow) -> Result<Submitted, StageError> {
        let Workflow::DeadlineTimer { deadline, op_id } = workflow else {
            unreachable!();
        };
        if self.shared.killing.load(Ordering::Acquire) || !self.shared.cancel_table.is_live(*op_id)
        {
            return Ok(Submitted::done());
        }
        if self.shared.clock.now() >= *deadline {
            self.shared
                .cancel_table
                .timeout(*op_id, &*self.shared.transport);
            self.shared.events.fetch_add(1, Ordering::Release);
            return Ok(Submitted::done());
        }
        Err(StageError::RetryAt(*deadline))
    }
}

struct RenameStage<T: Transport> {
    shared: Arc<StageEngineShared<T>>,
}

impl<T: Transport> Stage<IoQuantum, dyn Timeline> for RenameStage<T> {
    fn run(
        &self,
        quantum: &IoQuantum,
        cx: &StageCx<'_, dyn Timeline>,
    ) -> Result<Submitted, StageError> {
        let mut state = quantum
            .state
            .try_claim()
            .expect("stage runs are serialized per quantum");
        let QuantumState {
            workflow, cancel, ..
        } = &mut *state;
        let Workflow::RenameDurable {
            from,
            to,
            slot,
            in_flight,
            error,
            ..
        } = workflow
        else {
            return Ok(Submitted::done());
        };

        if *in_flight {
            *in_flight = false;
            if let Some(handle) = cancel.as_ref() {
                handle.finish_current_step();
            }
            let StepCompletion { result, .. } = slot
                .take()
                .expect("gate release follows StepResultCell::write");
            match result {
                Ok(StepOutcome::Unit) => return Ok(Submitted::done()),
                Ok(_) => {
                    return Err(StageError::Fatal(
                        "Rename returned unexpected StepOutcome".into(),
                    ));
                }
                Err(err) if is_retryable_eintr(&err) => {}
                Err(err) => {
                    let msg = err.to_string();
                    *error = Some(err);
                    return Err(StageError::Fatal(msg));
                }
            }
        }

        if self.shared.killing.load(Ordering::Acquire) {
            return Err(StageError::Fatal("operation killed".into()));
        }
        if let Some(reason) = cancel.as_ref().and_then(CancelHandle::end_reason) {
            *error = Some(reason.error(0));
            return Err(StageError::Fatal("operation cancelled".into()));
        }

        let op = PrimitiveOp::Rename {
            from: from.clone(),
            to: to.clone(),
        };
        if self.shared.transport.uses_blocking_fs() {
            return match self.shared.transport.execute_blocking_step(&op, None) {
                BlockingStepResult::Done(StepOutcome::Unit) => Ok(Submitted::done()),
                BlockingStepResult::Done(_) => Err(StageError::Fatal(
                    "Rename returned unexpected StepOutcome".into(),
                )),
                BlockingStepResult::WouldBlock => Err(StageError::Yield),
                BlockingStepResult::Error(err) if is_retryable_eintr(&err) => {
                    Err(StageError::Yield)
                }
                BlockingStepResult::Error(err) => {
                    let msg = err.to_string();
                    *error = Some(err);
                    Err(StageError::Fatal(msg))
                }
            };
        }
        match self.shared.submit_stepped(
            op,
            IoBuf::default().into(),
            None,
            slot,
            cancel.as_mut(),
            cx,
            true,
        ) {
            Ok(()) => {
                *in_flight = true;
                Err(StageError::Held)
            }
            Err(SteppedSubmitErr::Busy(..) | SteppedSubmitErr::PendingJoin { .. }) => {
                Err(StageError::Retry)
            }
            Err(SteppedSubmitErr::Io(err, _)) => {
                let msg = err.to_string();
                *error = Some(err);
                Err(StageError::Fatal(msg))
            }
        }
    }
}

struct SyncParentStage<T: Transport> {
    shared: Arc<StageEngineShared<T>>,
}

impl<T: Transport> Stage<IoQuantum, dyn Timeline> for SyncParentStage<T> {
    fn run(
        &self,
        quantum: &IoQuantum,
        cx: &StageCx<'_, dyn Timeline>,
    ) -> Result<Submitted, StageError> {
        let mut state = quantum
            .state
            .try_claim()
            .expect("stage runs are serialized per quantum");
        let QuantumState {
            workflow, cancel, ..
        } = &mut *state;
        let Workflow::RenameDurable {
            parent_fd,
            slot,
            in_flight,
            error,
            ..
        } = workflow
        else {
            return Ok(Submitted::done());
        };

        if *in_flight {
            *in_flight = false;
            if let Some(handle) = cancel.as_ref() {
                handle.finish_current_step();
            }
            let StepCompletion { result, .. } = slot
                .take()
                .expect("gate release follows StepResultCell::write");
            match result {
                Ok(StepOutcome::Unit) => return Ok(Submitted::done()),
                Ok(_) => {
                    return Err(StageError::Fatal(
                        "SyncDir returned unexpected StepOutcome".into(),
                    ));
                }
                Err(err) if is_retryable_eintr(&err) => {}
                Err(err) => {
                    let msg = err.to_string();
                    *error = Some(err);
                    return Err(StageError::Fatal(msg));
                }
            }
        }

        if self.shared.killing.load(Ordering::Acquire) {
            return Err(StageError::Fatal("operation killed".into()));
        }
        if let Some(reason) = cancel.as_ref().and_then(CancelHandle::end_reason) {
            *error = Some(reason.error(0));
            return Err(StageError::Fatal("operation cancelled".into()));
        }

        let dir_fd = parent_fd.expect("OpenParent succeeded before SyncParent");
        let op = PrimitiveOp::SyncDir { dir_fd };
        if self.shared.transport.uses_blocking_fs() {
            return match self.shared.transport.execute_blocking_step(&op, None) {
                BlockingStepResult::Done(StepOutcome::Unit) => Ok(Submitted::done()),
                BlockingStepResult::Done(_) => Err(StageError::Fatal(
                    "SyncDir returned unexpected StepOutcome".into(),
                )),
                BlockingStepResult::WouldBlock => Err(StageError::Yield),
                BlockingStepResult::Error(err) if is_retryable_eintr(&err) => {
                    Err(StageError::Yield)
                }
                BlockingStepResult::Error(err) => {
                    let msg = err.to_string();
                    *error = Some(err);
                    Err(StageError::Fatal(msg))
                }
            };
        }
        match self.shared.submit_stepped(
            op,
            IoBuf::default().into(),
            None,
            slot,
            cancel.as_mut(),
            cx,
            true,
        ) {
            Ok(()) => {
                *in_flight = true;
                Err(StageError::Held)
            }
            Err(SteppedSubmitErr::Busy(..) | SteppedSubmitErr::PendingJoin { .. }) => {
                Err(StageError::Retry)
            }
            Err(SteppedSubmitErr::Io(err, _)) => {
                let msg = err.to_string();
                *error = Some(err);
                Err(StageError::Fatal(msg))
            }
        }
    }
}

struct CloseParentStage<T: Transport> {
    shared: Arc<StageEngineShared<T>>,
}

impl<T: Transport> Stage<IoQuantum, dyn Timeline> for CloseParentStage<T> {
    fn run(
        &self,
        quantum: &IoQuantum,
        cx: &StageCx<'_, dyn Timeline>,
    ) -> Result<Submitted, StageError> {
        let mut state = quantum
            .state
            .try_claim()
            .expect("stage runs are serialized per quantum");
        let Workflow::RenameDurable {
            parent_fd,
            slot,
            in_flight,
            error,
            ..
        } = &mut state.workflow
        else {
            return Ok(Submitted::done());
        };

        if *in_flight {
            *in_flight = false;
            let StepCompletion { result, .. } = slot
                .take()
                .expect("gate release follows StepResultCell::write");
            return match result {
                Ok(StepOutcome::Unit) => Ok(Submitted::done()),
                // On POSIX/Linux, `close(2)` releases the descriptor even on `EINTR` and must not
                // be retried.
                Err(err) if err.kind() == io::ErrorKind::Interrupted => Ok(Submitted::done()),
                Ok(_) => Err(StageError::Fatal(
                    "CloseFd returned unexpected StepOutcome".into(),
                )),
                Err(err) => {
                    let msg = err.to_string();
                    *error = Some(err);
                    Err(StageError::Fatal(msg))
                }
            };
        }

        let Some(fd) = parent_fd.take() else {
            return Ok(Submitted::done());
        };
        let op = PrimitiveOp::CloseFd { fd };
        if self.shared.transport.uses_blocking_fs() {
            return match self.shared.transport.execute_blocking_step(&op, None) {
                BlockingStepResult::Done(StepOutcome::Unit) => Ok(Submitted::done()),
                BlockingStepResult::Error(err) if err.kind() == io::ErrorKind::Interrupted => {
                    Ok(Submitted::done())
                }
                BlockingStepResult::Done(_) => Err(StageError::Fatal(
                    "CloseFd returned unexpected StepOutcome".into(),
                )),
                BlockingStepResult::WouldBlock => Ok(Submitted::done()),
                BlockingStepResult::Error(err) => {
                    let msg = err.to_string();
                    *error = Some(err);
                    Err(StageError::Fatal(msg))
                }
            };
        }
        match self
            .shared
            .submit_stepped(op, IoBuf::default().into(), None, slot, None, cx, true)
        {
            Ok(()) => {
                *in_flight = true;
                Err(StageError::Held)
            }
            Err(SteppedSubmitErr::Busy(..) | SteppedSubmitErr::PendingJoin { .. }) => {
                *parent_fd = Some(fd);
                Err(StageError::Retry)
            }
            Err(SteppedSubmitErr::Io(err, _)) => {
                self.shared.close_fd_sync(fd);
                let msg = err.to_string();
                *error = Some(err);
                Err(StageError::Fatal(msg))
            }
        }
    }

    fn abandoned(&self, quantum: &IoQuantum, _home: Option<&dyn Timeline>) {
        let mut state = quantum
            .state
            .try_claim()
            .expect("abandoned runs after all stages and gates finish");
        if let Workflow::RenameDurable { parent_fd, .. } = &mut state.workflow
            && let Some(fd) = parent_fd.take()
        {
            self.shared.close_fd_sync(fd);
        }
    }
}

fn retire_quantum<T: Transport>(
    shared: &StageEngineShared<T>,
    quantum: IoQuantum,
    outcome: QuantumOutcome,
) {
    let QuantumState {
        workflow,
        then,
        cancel,
    } = quantum.state.into_inner();
    if matches!(workflow, Workflow::DeadlineTimer { .. }) {
        shared.deadline_timers.fetch_sub(1, Ordering::SeqCst);
        drop(cancel);
        return;
    }
    shared.retired_ops.fetch_add(1, Ordering::AcqRel);
    let Some(then) = then else {
        drop(cancel);
        shared.finish_pending(1);
        return;
    };

    // Always release any unclosed directory descriptor before concluding or dropping on kill.
    match &workflow {
        Workflow::RenameDurable {
            parent_fd: Some(fd),
            ..
        }
        | Workflow::ListDir {
            dir_fd: Some(fd), ..
        }
        | Workflow::CreateDirAll {
            verify_fd: Some(fd),
            ..
        } => shared.close_fd_sync(*fd),
        _ => {}
    }

    if matches!(outcome, QuantumOutcome::Killed)
        || shared.killing.load(Ordering::Acquire)
        || shared.forced_closed.load(Ordering::Acquire)
    {
        drop(cancel);
        drop(then);
        drop(workflow);
        shared.finish_pending(1);
        return;
    }

    let frame = match workflow {
        Workflow::DirectRetry {
            buf,
            kind,
            final_result,
            ..
        } => {
            let fills = matches!(
                kind,
                DirectKind::SingleFills
                    | DirectKind::Transfer {
                        kind: MultiPieceKind::Read { .. },
                        ..
                    }
            );
            let result = final_result.unwrap_or_else(|| Err(outcome_error(&outcome)));
            conclude_step(
                buf.unwrap_or_else(|| IoBuf::default().into()),
                then,
                fills,
                result,
            )
        }
        Workflow::MultiPiece {
            kind,
            buf,
            final_result,
            ..
        } => {
            let fills = matches!(kind, MultiPieceKind::Read { .. });
            let result = final_result.unwrap_or_else(|| Err(outcome_error(&outcome)));
            conclude(
                buf.unwrap_or_else(|| IoBuf::default().into()),
                then,
                fills,
                result,
            )
        }
        Workflow::RenameDurable { error, .. } => {
            let result = match (error, &outcome) {
                (Some(err), _) => Err(err),
                (None, QuantumOutcome::Completed) => Ok(0),
                (None, _) => Err(outcome_error(&outcome)),
            };
            conclude(IoBuf::default().into(), then, false, result)
        }
        Workflow::CreateDirAll { final_result, .. } => {
            let result = match final_result {
                Some(Ok(())) => Ok(0),
                Some(Err(err)) => Err(err),
                None => Err(outcome_error(&outcome)),
            };
            conclude(IoBuf::default().into(), then, false, result)
        }
        Workflow::ListDir { final_result, .. } => {
            let result = final_result.unwrap_or_else(|| Err(outcome_error(&outcome)));
            conclude_dir_list(then, result)
        }
        Workflow::BlockingOp {
            kind,
            buf,
            final_result,
        } => {
            let fills = matches!(
                kind,
                BlockingOpKind::Read { .. } | BlockingOpKind::Single { fills: true, .. }
            );
            let result = final_result.unwrap_or_else(|| Err(outcome_error(&outcome)));
            conclude_step(
                buf.unwrap_or_else(|| IoBuf::default().into()),
                then,
                fills,
                result,
            )
        }
        Workflow::HandleJoinWait {
            follow_up,
            final_result,
            ..
        } => {
            let buf = follow_up
                .map(|f| f.buf)
                .unwrap_or_else(|| IoBuf::default().into());
            let result = final_result.unwrap_or_else(|| Err(outcome_error(&outcome)));
            conclude_step(buf, then, false, result)
        }
        Workflow::WinPool {
            buf,
            slot,
            final_result,
            ..
        } => {
            let slot_completion = slot.take();
            let (returned_buf, result) = if let Some(res) = final_result {
                let recovered = slot_completion.and_then(|c| c.buf).or(buf);
                (recovered, res)
            } else if matches!(outcome, QuantumOutcome::Completed) {
                match slot_completion {
                    Some(StepCompletion { buf: b, result }) => (b.or(buf), result),
                    None => (buf, Err(outcome_error(&outcome))),
                }
            } else {
                let recovered = slot_completion.and_then(|c| c.buf).or(buf);
                (recovered, Err(outcome_error(&outcome)))
            };
            let result = result.map_err(|err| map_cancel_error(err, cancel.as_ref(), 0));
            conclude_step(
                returned_buf.unwrap_or_else(|| IoBuf::default().into()),
                then,
                false,
                result,
            )
        }
        Workflow::ImmediateError { buf, fills, error } => {
            let err = error.unwrap_or_else(|| outcome_error(&outcome));
            let err = map_cancel_error(err, cancel.as_ref(), 0);
            conclude_step(
                buf.unwrap_or_else(|| IoBuf::default().into()),
                then,
                fills,
                Err(err),
            )
        }
        Workflow::DeadlineTimer { .. } => unreachable!("handled above"),
    };
    drop(cancel);
    // Clear thread-local panic counter before push_completed records `is_lost(&frame)` once.
    let _ = take_lost();
    shared.push_completed(frame);
}

fn outcome_error(outcome: &QuantumOutcome) -> io::Error {
    match outcome {
        QuantumOutcome::Completed => io::Error::other("operation produced no result"),
        QuantumOutcome::Failed { error, .. } => io::Error::other(format!("{error:?}")),
        QuantumOutcome::TimelineFailed { cause } => io::Error::other(cause.clone()),
        QuantumOutcome::Killed => io::Error::other("operation killed"),
    }
}

/// Portable `StageGraph`-backed I/O engine over a [`Transport`].
///
/// Thread safe: submissions, cancellations, and shutdown calls may arrive from any thread.
pub(crate) struct IoStageEngine<T: Transport> {
    shared: Arc<StageEngineShared<T>>,
    graph: Arc<StageGraph<IoQuantum, dyn Timeline>>,
    attached: bool,
}

impl<T: Transport> fmt::Debug for IoStageEngine<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("IoStageEngine")
            .field("backend", &self.shared.transport.backend())
            .field("pending", &self.pending())
            .field("live", &self.live())
            .field("attached", &self.attached)
            .finish_non_exhaustive()
    }
}

impl<T: Transport> Drop for IoStageEngine<T> {
    fn drop(&mut self) {
        self.complete();
    }
}

impl<T: Transport> IoStageEngine<T> {
    /// Builds an engine whose `StageGraph` work pool partitions attach directly to `lattice`.
    pub(crate) fn attached(
        transport: Arc<T>,
        lattice: &ControlPlaneLattice,
        options: &AsyncIoOptions,
    ) -> io::Result<Arc<Self>> {
        let partitions = options
            .partitions
            .unwrap_or_else(|| lattice.active_workers().max(1).min(options.max_rings));
        let partitions = NonZeroUsize::new(partitions).ok_or_else(|| {
            io::Error::new(io::ErrorKind::InvalidInput, "partitions must be >= 1")
        })?;
        Self::build(transport, Some((lattice, partitions)), options)
    }

    /// Builds an unattached engine with one partition driven through [`source`](Self::source).
    pub(crate) fn unattached(transport: Arc<T>, options: &AsyncIoOptions) -> io::Result<Arc<Self>> {
        Self::build(transport, None, options)
    }

    fn build(
        transport: Arc<T>,
        attached: Option<(&ControlPlaneLattice, NonZeroUsize)>,
        options: &AsyncIoOptions,
    ) -> io::Result<Arc<Self>> {
        let mut timelines = transport.timelines();
        if timelines.is_empty() {
            timelines.push(Arc::new(IoTimeline::new("io-default")));
        }
        let lanes = Arc::new(
            LanePool::new(timelines)
                .map_err(|err| io::Error::new(io::ErrorKind::InvalidInput, err))?,
        );
        let partition_count = attached.map_or(1, |(_, partitions)| partitions.get());
        let pacing = if options.poll_pacing_base.is_zero() && options.poll_pacing_max.is_zero() {
            None
        } else {
            let mut slots = Vec::with_capacity(partition_count);
            for _ in 0..partition_count {
                slots.push(
                    KeyPacing::with_windows(options.poll_pacing_base, options.poll_pacing_max)
                        .map_err(|err| io::Error::new(io::ErrorKind::InvalidInput, err))?,
                );
            }
            Some(slots.into_boxed_slice())
        };
        let cancel_slots = (options.max_ops_per_slab as usize)
            .saturating_mul(options.max_rings.max(1))
            .clamp(1024, 1 << 20);
        let queue = MpscQueue::<FrameBox>::with_pool(options.work_pool_chunk_size, 2);
        let shared = Arc::new(StageEngineShared {
            transport,
            clock: options.clock.clone(),
            open_backoff_base: options.open_backoff_base,
            open_backoff_max: options.open_backoff_max,
            cancel_table: CancelTable::new(cancel_slots),
            pending: AtomicUsize::new(0),
            direct_in_flight: AtomicUsize::new(0),
            unreaped: AtomicUsize::new(0),
            deadline_timers: AtomicUsize::new(0),
            retired_ops: AtomicUsize::new(0),
            events: AtomicU64::new(0),
            panicked: AtomicUsize::new(0),
            closing: AtomicBool::new(false),
            killing: AtomicBool::new(false),
            kill_dispatched: AtomicBool::new(false),
            forced_closed: AtomicBool::new(false),
            give_up_needed: AtomicBool::new(false),
            graph_completed: AtomicBool::new(false),
            pacing,
            completed_producer: queue.producer(),
            completed_consumer: SourceCell::new(queue.consumer()),
            reap_gate: SourceCell::new(()),
            compat_downstream: DownstreamSlot::new(),
            completion: CompletionHook::new(),
            graph_reported: AtomicBool::new(false),
            given_up: AtomicBool::new(false),
            dead_letters: options.dead_letters.clone(),
            graph: OnceLock::new(),
        });

        let mut spec = StageGraphSpec::new();
        let s0 = spec.stage(StageSpec {
            name: "io_primary",
            lanes: Vec::new(),
        });
        let s1 = spec.stage(StageSpec {
            name: "io_rename",
            lanes: Vec::new(),
        });
        let s2 = spec.stage(StageSpec {
            name: "io_sync_parent",
            lanes: Vec::new(),
        });
        let s3 = spec.stage(StageSpec {
            name: "io_close_parent",
            lanes: Vec::new(),
        });
        debug_assert_eq!(
            (s0, s1, s2, s3),
            (
                STAGE_PRIMARY,
                STAGE_RENAME,
                STAGE_SYNC_PARENT,
                STAGE_CLOSE_PARENT
            )
        );
        spec.edge(s0, s1, EdgeKind::Completion)
            .and_then(|spec| spec.edge(s1, s2, EdgeKind::Completion))
            .and_then(|spec| spec.edge(s2, s3, EdgeKind::Completion))
            .map_err(|err| io::Error::new(io::ErrorKind::InvalidInput, err))?;
        spec.set_chunk_size(options.work_pool_chunk_size)
            .set_pooled_frames(options.frame_pool_capacity)
            .set_pooled_runs(options.frame_pool_capacity);

        let readiness_shared = shared.clone();
        spec.set_readiness(move |partition, limit, emit| {
            readiness_shared.run_readiness(partition, limit, emit);
        });

        let stages: Vec<Arc<dyn Stage<IoQuantum, dyn Timeline>>> = vec![
            Arc::new(PrimaryStage {
                shared: shared.clone(),
            }),
            Arc::new(RenameStage {
                shared: shared.clone(),
            }),
            Arc::new(SyncParentStage {
                shared: shared.clone(),
            }),
            Arc::new(CloseParentStage {
                shared: shared.clone(),
            }),
        ];

        let runtime = GraphRuntime {
            lanes,
            clock: options.clock.clone(),
            retries: Arc::new(RetryCounts::default()),
            retry_backstop: options.retry_backstop,
        };

        let retire_shared = shared.clone();
        let retire = move |quantum, outcome| retire_quantum(&retire_shared, quantum, outcome);

        let is_attached = attached.is_some();
        let graph = match attached {
            Some((lattice, partitions)) => {
                StageGraph::new(spec, stages, runtime, lattice, partitions, retire)
            }
            None => StageGraph::new_unattached(spec, stages, runtime, retire),
        }
        .map_err(map_graph_error)?;

        if let Some(handle) = options.dead_letters.clone() {
            let _ = graph.set_dead_letters(handle);
        }
        let _ = shared.graph.set(Arc::downgrade(&graph));
        let reporting = Arc::downgrade(&shared);
        let registered = graph.on_complete(Box::new(move || {
            if let Some(shared) = reporting.upgrade() {
                shared.graph_completed_event();
            }
        }));
        debug_assert!(registered.is_ok(), "a new graph has no callback");

        Ok(Arc::new(Self {
            shared,
            graph,
            attached: is_attached,
        }))
    }

    /// Underlying transport handle.
    pub(crate) fn transport(&self) -> &Arc<T> {
        &self.shared.transport
    }

    /// Engine clock (system or test step clock).
    pub(crate) fn clock(&self) -> &Clock {
        &self.shared.clock
    }

    /// Source for an unattached engine, or `None` when constructed with [`attached`](Self::attached).
    pub(crate) fn source(&self) -> Option<Arc<dyn LatticeSource>> {
        self.graph.source()
    }

    /// Starts a staged I/O quantum directly on the underlying `StageGraph`.
    ///
    /// Returns `Err((error, quantum))` untouched if the engine is closing, closed, or its
    /// operation table is full.
    #[allow(
        clippy::result_large_err,
        reason = "returns caller's IoQuantum untouched on refusal without heap allocation"
    )]
    pub(crate) fn start_quantum(
        &self,
        mut quantum: IoQuantum,
        hash: Option<u64>,
    ) -> Result<OpId, (io::Error, IoQuantum)> {
        if self.shared.closing.load(Ordering::Acquire) || self.is_complete() {
            return Err((io::Error::other("this AsyncIo is complete"), quantum));
        }
        let deadline = quantum.deadline();
        self.shared.pending.fetch_add(1, Ordering::SeqCst);
        let Some((op_id, cancel)) = self.shared.cancel_table.alloc() else {
            self.shared.finish_pending(1);
            return Err((io::Error::other("operation table is full"), quantum));
        };
        if self.shared.closing.load(Ordering::SeqCst) || self.is_complete() {
            drop(cancel);
            self.shared.finish_pending(1);
            return Err((io::Error::other("this AsyncIo is complete"), quantum));
        }
        quantum.set_cancel(cancel);
        match self.graph.start(quantum, [], hash) {
            Ok(_) => {
                if let Some(dl) = deadline
                    && self.shared.transport.needs_host_deadlines()
                {
                    self.shared.spawn_deadline_timer(dl, op_id);
                }
                Ok(op_id)
            }
            Err(mut start_err) => {
                start_err.quantum.clear_cancel();
                self.shared.finish_pending(1);
                Err((io::Error::other(start_err.error), start_err.quantum))
            }
        }
    }

    /// Submits a single-shot direct operation on the one-hop fast path, promoting transparently
    /// into the stage graph if the transport answers `Busy`, `PendingJoin`, or `CompletedError`.
    #[allow(
        clippy::result_large_err,
        reason = "SubmitRefused returns Buf inline to avoid heap allocation on refusal"
    )]
    pub(crate) fn submit_direct(
        &self,
        op: PrimitiveOp,
        buf: Buf,
        kind: DirectKind,
        then: Then,
        limit: Option<Duration>,
        hash: Option<u64>,
    ) -> Result<DirectSubmitResult, SubmitRefused> {
        if self.shared.closing.load(Ordering::Acquire) || self.is_complete() {
            return Err(SubmitRefused {
                error: io::Error::other("this AsyncIo is complete"),
                buf,
                then,
            });
        }
        self.shared.pending.fetch_add(1, Ordering::SeqCst);
        self.shared.direct_in_flight.fetch_add(1, Ordering::SeqCst);
        let Some((op_id, mut cancel)) = self.shared.cancel_table.alloc() else {
            self.shared.finish_direct_in_flight(1);
            self.shared.finish_pending(1);
            return Err(SubmitRefused {
                error: io::Error::other("operation table is full"),
                buf,
                then,
            });
        };
        if self.shared.closing.load(Ordering::SeqCst) || self.is_complete() {
            drop(cancel);
            self.shared.finish_direct_in_flight(1);
            self.shared.finish_pending(1);
            return Err(SubmitRefused {
                error: io::Error::other("this AsyncIo is complete"),
                buf,
                then,
            });
        }

        let deadline = limit.map(|d| self.shared.clock.now() + d);
        let binder = cancel.begin_bind();
        let target = CompletionTarget::Direct(DirectCompletion {
            then,
            kind,
            deadline,
            hash,
            cancel: Some(cancel),
        });
        // Increment before submission so an unwind after the transport accepts the SQE never
        // strands the ring unpolled; undone below on any refusal.
        self.shared.unreaped.fetch_add(1, Ordering::AcqRel);
        match self
            .shared
            .transport
            .try_submit_primitive(op, buf, limit, Some(binder), target)
        {
            Ok(_transport_id) => {
                self.shared.events.fetch_add(1, Ordering::Release);
                if let Some(dl) = deadline
                    && self.shared.transport.needs_host_deadlines()
                {
                    self.shared.spawn_deadline_timer(dl, op_id);
                }
                Ok(DirectSubmitResult::Direct(op_id))
            }
            Err(err) => {
                self.shared.unreaped.fetch_sub(1, Ordering::AcqRel);
                match err {
                    SubmitPrimitiveError::Busy {
                        op,
                        buf,
                        target: CompletionTarget::Direct(direct),
                    } => {
                        let dl = direct.deadline;
                        let quantum = IoQuantum::direct_retry(
                            op,
                            buf,
                            direct.kind,
                            dl,
                            direct.then,
                            direct.cancel,
                        );
                        let started = self.graph.start(quantum, [], direct.hash);
                        self.shared.finish_direct_in_flight(1);
                        match started {
                            Ok(_) => {
                                if let Some(dl) = dl
                                    && self.shared.transport.needs_host_deadlines()
                                {
                                    self.shared.spawn_deadline_timer(dl, op_id);
                                }
                                Ok(DirectSubmitResult::Promoted(op_id))
                            }
                            Err(start_err) => {
                                self.shared.finish_pending(1);
                                let QuantumState { workflow, then, .. } =
                                    start_err.quantum.state.into_inner();
                                let buf = match workflow {
                                    Workflow::DirectRetry { buf, .. } => {
                                        buf.unwrap_or_else(|| IoBuf::default().into())
                                    }
                                    _ => IoBuf::default().into(),
                                };
                                Err(SubmitRefused {
                                    error: io::Error::other(start_err.error),
                                    buf,
                                    then: then.expect("refused quantum retains its continuation"),
                                })
                            }
                        }
                    }
                    SubmitPrimitiveError::PendingJoin {
                        handle,
                        op,
                        buf,
                        target: CompletionTarget::Direct(direct),
                    } => {
                        let dl = direct.deadline;
                        let follow_up = FollowUpOp {
                            op,
                            buf,
                            kind: direct.kind,
                            deadline: dl,
                        };
                        let quantum = IoQuantum::handle_join_wait_with_cancel(
                            handle,
                            Some(follow_up),
                            direct.then,
                            direct.cancel,
                        );
                        let started = self.graph.start(quantum, [], direct.hash);
                        self.shared.finish_direct_in_flight(1);
                        match started {
                            Ok(_) => {
                                if let Some(dl) = dl
                                    && self.shared.transport.needs_host_deadlines()
                                {
                                    self.shared.spawn_deadline_timer(dl, op_id);
                                }
                                Ok(DirectSubmitResult::Promoted(op_id))
                            }
                            Err(start_err) => {
                                self.shared.finish_pending(1);
                                let QuantumState { workflow, then, .. } =
                                    start_err.quantum.state.into_inner();
                                let buf = match workflow {
                                    Workflow::HandleJoinWait { follow_up, .. } => follow_up
                                        .map(|f| f.buf)
                                        .unwrap_or_else(|| IoBuf::default().into()),
                                    _ => IoBuf::default().into(),
                                };
                                Err(SubmitRefused {
                                    error: io::Error::other(start_err.error),
                                    buf,
                                    then: then.expect("refused quantum retains its continuation"),
                                })
                            }
                        }
                    }
                    SubmitPrimitiveError::CompletedError {
                        error,
                        buf,
                        target: CompletionTarget::Direct(direct),
                    } => {
                        let fills = matches!(
                            direct.kind,
                            DirectKind::SingleFills
                                | DirectKind::Transfer {
                                    kind: MultiPieceKind::Read { .. },
                                    ..
                                }
                        );
                        let quantum = IoQuantum::immediate_error(
                            buf,
                            fills,
                            error,
                            direct.then,
                            direct.cancel,
                        );
                        let started = self.graph.start(quantum, [], direct.hash);
                        self.shared.finish_direct_in_flight(1);
                        match started {
                            Ok(_) => Ok(DirectSubmitResult::Promoted(op_id)),
                            Err(start_err) => {
                                self.shared.finish_pending(1);
                                let QuantumState { workflow, then, .. } =
                                    start_err.quantum.state.into_inner();
                                let buf = match workflow {
                                    Workflow::ImmediateError { buf, .. } => {
                                        buf.unwrap_or_else(|| IoBuf::default().into())
                                    }
                                    _ => IoBuf::default().into(),
                                };
                                Err(SubmitRefused {
                                    error: io::Error::other(start_err.error),
                                    buf,
                                    then: then.expect("refused quantum retains its continuation"),
                                })
                            }
                        }
                    }
                    SubmitPrimitiveError::Io {
                        error,
                        buf,
                        target: CompletionTarget::Direct(direct),
                        ..
                    } => {
                        self.shared.finish_direct_in_flight(1);
                        self.shared.finish_pending(1);
                        Err(SubmitRefused {
                            error,
                            buf,
                            then: direct.then,
                        })
                    }
                    _ => unreachable!("submit_direct always passes CompletionTarget::Direct"),
                }
            }
        }
    }

    /// Requests cancellation of `id` across direct submission, `Busy` promotion, and multi-piece
    /// continuations. Never blocks; ignores stale or foreign ids.
    pub(crate) fn cancel(&self, id: OpId) {
        self.shared.cancel_table.cancel(id, &*self.shared.transport);
    }

    /// Operations in flight (direct ops, live stage quanta, and un-handed-out retired frames).
    pub(crate) fn pending(&self) -> usize {
        self.shared.pending.load(Ordering::Acquire)
    }

    /// Stage quanta currently live in the underlying `StageGraph`, excluding internal deadline
    /// watchers.
    pub(crate) fn live(&self) -> usize {
        self.graph
            .live()
            .saturating_sub(self.shared.deadline_timers.load(Ordering::Acquire))
    }

    /// Operations whose continuation panicked.
    pub(crate) fn panicked(&self) -> usize {
        self.shared.panicked.load(Ordering::Relaxed)
    }

    /// Unreaped transport submissions (test introspection).
    #[cfg(test)]
    pub(crate) fn unreaped_count(&self) -> usize {
        self.shared.unreaped.load(Ordering::Acquire)
    }

    /// First partition's readiness pacing state, if pacing is enabled (test introspection).
    #[cfg(test)]
    pub(crate) fn first_pacing(&self) -> Option<&KeyPacing> {
        self.shared
            .pacing
            .as_deref()
            .and_then(|slots| slots.first())
    }

    /// Whether the engine is closing or closed (`complete_gracefully`, `complete`, or kill).
    pub(crate) fn is_closing(&self) -> bool {
        self.shared.closing.load(Ordering::Acquire)
    }

    /// Whether the underlying work sources have completed.
    pub(crate) fn is_complete(&self) -> bool {
        self.shared.graph_reported.load(Ordering::Acquire)
            || self.shared.compat_downstream.is_complete()
            || self.graph.source().is_some_and(|s| s.is_complete())
    }

    fn step_graph_once(&self) -> usize {
        let Some(source) = self.graph.source() else {
            return 0;
        };
        let step_budget = self.graph.live().saturating_mul(16).clamp(16, 1024) as u64;
        let mut frames = Vec::new();
        source.pull(&mut |frame| frames.push(frame), &mut |_| false, step_budget);
        let count = frames.len();
        for frame in frames {
            DefaultExecutor::new().run(frame);
        }
        count
    }

    /// Hand-driven reap for unattached engines: steps ready stage frames, polls the transport,
    /// and queues completion frames for [`pull`](Self::pull). Returns the number of operations
    /// that reached completion (including those whose continuation panicked).
    pub(crate) fn reap(&self) -> usize {
        if self.attached || self.shared.forced_closed.load(Ordering::Acquire) {
            return 0;
        }
        let has_poll_work = self.shared.unreaped.load(Ordering::Acquire) > 0
            || self.shared.transport.has_aux_pending();
        let closing_graph = self.shared.closing.load(Ordering::Acquire)
            && !self.shared.graph_reported.load(Ordering::Acquire);
        if !has_poll_work && self.graph.live() == 0 && !closing_graph {
            return 0;
        }
        let Some(_guard) = self.shared.reap_gate.try_enter() else {
            return 0;
        };
        if self.shared.forced_closed.load(Ordering::Acquire) {
            return 0;
        }
        let retired_before = self.shared.retired_ops.load(Ordering::Acquire);
        let mut direct_ended = 0usize;
        let mut last_empty_poll_events: Option<u64> = None;
        // Bounded rounds so one reap advances immediate stage transitions and drains bounded
        // transport batches without looping indefinitely on Yield/Retry stages or issuing
        // redundant idle polls.
        const MAX_ROUNDS: usize = 16;
        for _ in 0..MAX_ROUNDS {
            let stepped = self.step_graph_once();
            let events = self.shared.events.load(Ordering::Acquire);
            let polled = if last_empty_poll_events != Some(events)
                || self.shared.transport.has_aux_pending()
            {
                let res = self.shared.poll_for_reap();
                let more = self.shared.transport.poll_has_more(res.reaped)
                    || self.shared.transport.has_aux_pending();
                if more {
                    last_empty_poll_events = None;
                } else {
                    last_empty_poll_events = Some(events);
                }
                res
            } else {
                ReapPollResult {
                    reaped: 0,
                    direct_ended: 0,
                }
            };
            direct_ended += polled.direct_ended;
            if stepped == 0 && polled.reaped == 0 {
                break;
            }
        }
        if self.step_graph_once() > 0 {
            let _ = self.step_graph_once();
        }
        let retired_after = self.shared.retired_ops.load(Ordering::Acquire);
        direct_ended + retired_after.saturating_sub(retired_before)
    }

    /// Attaches a compatibility `LatticeSource` downstream (for `AsyncIo: LatticeSource`).
    pub(crate) fn add_compat_downstream(
        &self,
        owner: Arc<dyn LatticeSource>,
        downstream: Arc<dyn LatticeReceiver>,
    ) {
        self.shared.compat_downstream.attach(owner, downstream);
    }

    /// Pulls already-completed frames (and stage frames only when a compatibility downstream is
    /// attached, so hand-driven callers never receive internal `StageGraph` step frames).
    pub(crate) fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        if self.attached || demand == 0 || self.shared.forced_closed.load(Ordering::Acquire) {
            return 0;
        }
        let mut handed = 0u64;
        let mut stopped = false;
        if let Some(mut ready) = self.shared.completed_consumer.try_enter() {
            struct PullGracefulGuard<'a, T: Transport> {
                shared: &'a StageEngineShared<T>,
                armed: bool,
            }
            impl<T: Transport> Drop for PullGracefulGuard<'_, T> {
                fn drop(&mut self) {
                    if self.armed {
                        self.shared.try_finish_graceful();
                    }
                }
            }
            let mut need_graceful = false;
            let mut graceful_guard = PullGracefulGuard {
                shared: &self.shared,
                armed: false,
            };
            handed = ready.drain_while(
                |frame| {
                    let prev = self.shared.pending.fetch_sub(1, Ordering::SeqCst);
                    if prev == 1 && self.shared.closing.load(Ordering::SeqCst) {
                        need_graceful = true;
                        graceful_guard.armed = true;
                    }
                    consumer(frame);
                },
                |frame| {
                    if stop(frame) {
                        stopped = true;
                        true
                    } else {
                        false
                    }
                },
                demand,
            );
            let forced = self.shared.forced_closed.load(Ordering::SeqCst);
            let mut given_up = 0usize;
            if forced {
                let dead_letters = self.shared.dead_letters.as_ref();
                ready.drain_all(|frame| {
                    given_up += 1;
                    give_up(frame, dead_letters, DeadLetterReason::SourceDropped);
                });
            }
            ready.release_seq_cst();
            if given_up > 0 {
                let prev = self.shared.pending.fetch_sub(given_up, Ordering::SeqCst);
                if prev == given_up && self.shared.closing.load(Ordering::SeqCst) {
                    need_graceful = true;
                }
            }
            graceful_guard.armed = false;
            if need_graceful {
                self.shared.try_finish_graceful();
            }
            if forced
                || self.shared.forced_closed.load(Ordering::SeqCst)
                || self.shared.give_up_needed.load(Ordering::SeqCst)
            {
                self.shared.drain_completed_give_up();
                return handed;
            }
        }
        if !stopped
            && handed < demand
            && self.shared.compat_downstream.fast_receiver().is_some()
            && let Some(source) = self.graph.source()
        {
            handed += source.pull(consumer, stop, demand - handed);
        }
        handed
    }

    /// Drives readiness and stage frames toward the attached compatibility downstream.
    pub(crate) fn request(&self, demand: u64) {
        if self.attached || demand == 0 || self.shared.forced_closed.load(Ordering::Acquire) {
            return;
        }
        if let Some(receiver) = self.shared.compat_downstream.fast_receiver() {
            let mut delivered = 0u64;
            self.shared.run_readiness(0, demand, &mut |frame| {
                delivered += 1;
                receiver.push(frame);
            });
            if delivered < demand
                && let Some(source) = self.graph.source()
            {
                source.pull(
                    &mut |frame| receiver.push(frame),
                    &mut |_| false,
                    demand - delivered,
                );
            }
        } else if let Some(source) = self.graph.source() {
            source.request(demand);
        }
    }

    /// Stops accepting new submissions and keeps work sources open until `pending() == 0`, then
    /// completes the `StageGraph` gracefully. Idempotent and thread safe.
    pub(crate) fn complete_gracefully(&self) {
        self.shared.closing.store(true, Ordering::SeqCst);
        self.shared.try_finish_graceful();
    }

    /// Forced immediate shutdown: refuses new work, completes the `StageGraph`, and gives up any
    /// un-handed-out ready frames without running frame lifecycle methods. Idempotent and thread safe.
    pub(crate) fn complete(&self) {
        self.shared.closing.store(true, Ordering::SeqCst);
        self.shared.forced_closed.store(true, Ordering::SeqCst);
        self.shared.graph_completed.store(true, Ordering::Release);
        self.shared.transport.abandon_all();
        self.graph.complete();
        self.shared.compat_downstream.complete();
        self.shared.drain_completed_give_up();
    }

    /// Runs `callback` once the completion has finished, at once if it has; see [`LatticeSource::on_complete`].
    pub(crate) fn on_complete(&self, callback: Callback) -> Result<(), Callback> {
        self.shared.completion.register(callback)
    }

    /// Cancels active direct operations and kills all running quanta, keeping work sources open
    /// while direct operations drain and completing the graph once every live operation finishes
    /// (preserving DMA buffer holds until open gates or host completions release). Any already-
    /// retired frames still queued are given up to `dead_letters`. Idempotent.
    pub(crate) fn kill_all_and_complete(&self) {
        self.shared.closing.store(true, Ordering::SeqCst);
        self.shared.killing.store(true, Ordering::SeqCst);
        self.shared
            .cancel_table
            .cancel_all_active(&*self.shared.transport);
        self.shared.drain_completed_give_up();
        self.shared.try_finish_kill();
    }
}

#[cfg(test)]
#[path = "../tests/unit/stages.rs"]
mod tests;
