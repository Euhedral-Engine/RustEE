//! Pluggable bitstream lock execution ([`BitstreamLockRunner`]) and built-in ordered key-frame
//! lattice source ([`KeyFrameLockRunner`]).
//!
//! Thread safety: [`BitstreamLocker`], [`BitstreamLockRunner`], and [`KeyFrameLockRunner`] are
//! `Send + Sync`. [`KeyFrameLockRunner`] runs at most one lock operation at a time using
//! [`KeySlot`] and [`DownstreamSlot`] with zero locks and zero `unsafe`.

use std::fmt;
use std::sync::atomic::{AtomicBool, Ordering, fence};
use std::sync::{Arc, Weak};
use std::time::{Duration, Instant};

use euhedral_core::frames::{Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use euhedral_core::generics::{DownstreamSlot, KeySlot, LatticeReceiver, LatticeSource};
use euhedral_data_structures::sync::Callback;

use crate::buf::MediaBufPool;
use crate::error::MediaError;
use crate::types::{AccessUnit, Timestamp};

/// What the encoder reports for the frame it just locked.
///
/// With reordering, buffer `i` holds the `i`-th frame in coding order, not the frame submitted
/// with it: `pts` and `idr` are the encoder's own report and replace the submit's values.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LockedFrame {
    /// Pure wait duration spent waiting for hardware completion.
    pub wait: Duration,
    /// Timestamp the frame was submitted with ([`EncodeMeta::pts`](crate::EncodeMeta::pts)).
    pub pts: Timestamp,
    /// `true` when the encoder coded the frame as an IDR picture.
    pub idr: bool,
}

/// How a backend leaves a bitstream buffer after a failed lock.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FailedLockDisposition {
    /// The backend uses the ordinary failed completion behavior.
    Released,
    /// The same frame is still reserved and may be locked again.
    Retry,
    /// The index cannot be reused until the encoder session is replaced.
    Unavailable,
}

/// Backend-provided handle that reads one encoder bitstream buffer.
///
/// Thread safety: `Send + Sync + 'static`.
pub trait BitstreamLocker: Send + Sync + 'static {
    /// Copies compressed bytes into `out` and returns the locked frame metadata.
    fn lock_bitstream(
        &self,
        buffer_index: usize,
        out: &mut Vec<u8>,
    ) -> Result<LockedFrame, MediaError>;

    /// Reports buffer ownership after a failed lock, before the index is reused.
    fn failed_lock_disposition(
        &self,
        _buffer_index: usize,
        _error: &MediaError,
    ) -> FailedLockDisposition {
        FailedLockDisposition::Released
    }

    /// Reports a terminal buffer error when no completion was delivered.
    fn unavailable_error(&self, _buffer_index: usize) -> Option<MediaError> {
        None
    }

    /// Calls `receive` once with the exact encoded bytes while they are valid.
    ///
    /// Lock errors are reported before calling `receive`. An unlock error can be reported
    /// after `receive` has run. Bytes cannot be borrowed beyond the callback.
    /// A successful lock consumes the frame even if `receive` skips the copy or panics.
    /// Reuse the buffer for a new submission only after the lock operation has finished.
    /// Backends without borrowed access return [`MediaError::Unsupported`] without locking.
    fn with_locked_bitstream(
        &self,
        _buffer_index: usize,
        _receive: &mut dyn FnMut(&[u8]),
    ) -> Result<LockedFrame, MediaError> {
        Err(MediaError::Unsupported(
            "borrowed bitstream access is unavailable".into(),
        ))
    }
}

/// Result delivered to a [`LockRequest`]'s completion callback once a bitstream lock finishes.
///
/// On success `pts` and `idr` are what the encoder reported for the locked frame;
/// [`EncodeSession::on_lock_done`](crate::EncodeSession::on_lock_done) resolves `tag` to the
/// submitter's tag of that frame. On failure they repeat the request's values; with a
/// reordering encoder those name the buffer's submitter, not the frame that was lost.
#[derive(Debug)]
pub struct LockOutcome {
    pub tag: u64,
    pub pts: Timestamp,
    pub buffer_index: usize,
    pub idr: bool,
    pub result: Result<AccessUnit, MediaError>,
    pub lock_wait: Duration,
}

/// Completion callback invoked once a bitstream lock finishes.
pub type LockCallback = Box<dyn FnOnce(LockOutcome) + Send>;

/// One due bitstream-lock job submitted to a [`BitstreamLockRunner`].
///
/// `tag`, `pts` and `idr` identify the submission that supplied the buffer and are the identity
/// of a failed lock; a successful lock reports the real frame.
pub struct LockRequest {
    pub tag: u64,
    pub pts: Timestamp,
    pub buffer_index: usize,
    pub idr: bool,
    pub due_at: Instant,
    pub locker: Arc<dyn BitstreamLocker>,
    pub buf_pool: Arc<MediaBufPool>,
    pub on_done: LockCallback,
}

impl fmt::Debug for LockRequest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("LockRequest")
            .field("tag", &self.tag)
            .field("pts", &self.pts)
            .field("buffer_index", &self.buffer_index)
            .field("idr", &self.idr)
            .field("due_at", &self.due_at)
            .finish_non_exhaustive()
    }
}

/// Pluggable executor seam for running encoder bitstream lock operations off the submission path.
///
/// Refusal contract: [`try_submit`](Self::try_submit) returns `Err(req)` untouched whenever the
/// runner is busy or shutting down, with zero side effects on `req`.
/// A runner keeps an accepted request's callback until it has finished accessing the buffer.
///
/// Thread safety: `Send + Sync + 'static`.
pub trait BitstreamLockRunner: Send + Sync + 'static {
    fn try_submit(&self, req: LockRequest) -> Result<(), LockRequest>;

    fn is_idle(&self) -> bool;
}

struct FinishGuard<'a>(&'a KeyFrameLockRunner);

impl Drop for FinishGuard<'_> {
    fn drop(&mut self) {
        self.0.try_finish_if_idle();
    }
}

struct CompletedLock {
    on_done: LockCallback,
    outcome: LockOutcome,
}

/// Recycled ordered key frame executed by the lattice to lock one encoder bitstream buffer.
struct BitstreamLockFrame {
    owner: Weak<KeyFrameLockRunner>,
    pending: Option<LockRequest>,
    completed: Option<CompletedLock>,
}

impl BitstreamLockFrame {
    fn new(key_frame_id: u64, owner: Weak<KeyFrameLockRunner>) -> TypedFrame<Self> {
        TypedFrame::new(
            FrameHeader::new(key_frame_id),
            Self {
                owner,
                pending: None,
                completed: None,
            },
        )
    }

    fn arm(&mut self, header: &mut FrameHeader, req: LockRequest) {
        header.reset_hash();
        self.pending = Some(req);
        self.completed = None;
    }

    fn finish_with(mut frame: TypedFrame<Self>, fallback_err: MediaError) {
        let delivery = if let Some(done) = frame.completed.take() {
            frame.pending = None;
            Some(done)
        } else {
            frame.pending.take().map(|req| CompletedLock {
                on_done: req.on_done,
                outcome: LockOutcome {
                    tag: req.tag,
                    pts: req.pts,
                    buffer_index: req.buffer_index,
                    idr: req.idr,
                    result: Err(fallback_err),
                    lock_wait: Duration::ZERO,
                },
            })
        };
        let owner = Self::home_frame(frame);
        let _finish = owner.as_deref().map(FinishGuard);
        if let Some(CompletedLock { on_done, outcome }) = delivery {
            on_done(outcome);
        }
    }

    fn home_frame(mut frame: TypedFrame<Self>) -> Option<Arc<KeyFrameLockRunner>> {
        frame.pending = None;
        frame.completed = None;
        frame.header_mut().reset_hash();
        let owner = frame.owner.upgrade()?;
        // Clear `in_flight` before returning the key to `home` so a concurrent `try_submit`
        // cannot acquire the key and set `in_flight = true` before this store runs.
        owner.in_flight.store(false, Ordering::SeqCst);
        owner.home.home(frame);
        Some(owner)
    }
}

impl Frame for BitstreamLockFrame {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        let Some(req) = self.pending.as_ref() else {
            return Ok(());
        };
        let mut buf = req.buf_pool.acquire();
        let (result, locked) = match req
            .locker
            .lock_bitstream(req.buffer_index, buf.as_mut_vec())
        {
            Ok(locked) => (
                Ok(AccessUnit {
                    pts: locked.pts,
                    key: locked.idr,
                    data: buf,
                }),
                locked,
            ),
            Err(err) => (
                Err(err),
                LockedFrame {
                    wait: Duration::ZERO,
                    pts: req.pts,
                    idr: req.idr,
                },
            ),
        };
        let outcome = LockOutcome {
            tag: req.tag,
            pts: locked.pts,
            buffer_index: req.buffer_index,
            idr: locked.idr,
            result,
            lock_wait: locked.wait,
        };
        let req = self
            .pending
            .take()
            .expect("the lock request is still pending");
        self.completed = Some(CompletedLock {
            on_done: req.on_done,
            outcome,
        });
        Ok(())
    }

    fn do_finally(frame: TypedFrame<Self>) {
        Self::finish_with(
            frame,
            MediaError::DeviceLost("bitstream lock frame cancelled".into()),
        );
    }

    fn do_finally_with_error(frame: TypedFrame<Self>, error: FrameError) {
        Self::finish_with(
            frame,
            MediaError::DeviceLost(format!("bitstream lock frame failed: {error}")),
        );
    }

    fn recycle(frame: TypedFrame<Self>) {
        if let Some(owner) = Self::home_frame(frame) {
            owner.try_finish_if_idle();
        }
    }
}

impl Drop for BitstreamLockFrame {
    fn drop(&mut self) {
        // Non-core drops never invoke `do_finally`; drop any unrun payload and replace the key so
        // the slot is never permanently stranded if a downstream discards the frame.
        self.pending = None;
        self.completed = None;
        if let Some(owner) = self.owner.upgrade() {
            owner.in_flight.store(false, Ordering::SeqCst);
            owner.home.home_replacement(
                BitstreamLockFrame::new(owner.key_frame_id, self.owner.clone()),
                |replacement| replacement.owner = Weak::new(),
            );
            owner.try_finish_if_idle();
        }
    }
}

/// Built-in [`BitstreamLockRunner`] and [`LatticeSource`] backed by a single recycled ordered key
/// frame in [`KeySlot`].
///
/// The key frame keeps a caller-supplied ordered routing hash (`key_frame_id`, never randomized).
/// [`LatticeSource::pull`] returns `0` without handing out the ordered key frame;
/// [`LatticeSource::request`] pushes the armed key frame to the attached [`LatticeReceiver`].
///
/// Thread safety: `Send + Sync`; lock-free via [`KeySlot`], [`DownstreamSlot`], and atomics.
pub struct KeyFrameLockRunner {
    key_frame_id: u64,
    home: KeySlot<BitstreamLockFrame>,
    staged: KeySlot<BitstreamLockFrame>,
    downstream: DownstreamSlot,
    in_flight: AtomicBool,
    finishing: AtomicBool,
}

impl fmt::Debug for KeyFrameLockRunner {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("KeyFrameLockRunner")
            .field("key_frame_id", &self.key_frame_id)
            .field("idle", &self.is_idle())
            .field("finishing", &self.finishing.load(Ordering::Relaxed))
            .field("complete", &self.downstream.is_complete())
            .finish()
    }
}

impl KeyFrameLockRunner {
    /// Creates a lock runner whose recycled ordered key frame carries `key_frame_id`.
    pub fn new(key_frame_id: u64) -> Arc<Self> {
        Arc::new_cyclic(|me| Self {
            key_frame_id,
            home: KeySlot::with_key(BitstreamLockFrame::new(key_frame_id, me.clone())),
            staged: KeySlot::empty(),
            downstream: DownstreamSlot::new(),
            in_flight: AtomicBool::new(false),
            finishing: AtomicBool::new(false),
        })
    }

    /// Returns the ordered routing hash configured on the recycled key frame.
    #[inline]
    pub const fn key_frame_id(&self) -> u64 {
        self.key_frame_id
    }

    /// Stops accepting new lock requests and completes downstream once any already-accepted lock
    /// finishes (or immediately if idle).
    pub fn complete_gracefully(&self) {
        self.finishing.store(true, Ordering::SeqCst);
        fence(Ordering::SeqCst);
        self.try_finish_if_idle();
    }

    /// Stops accepting new lock requests and completes downstream immediately.
    ///
    /// Any staged request that has not been pushed to downstream yet has its `on_done` callback
    /// invoked with [`MediaError::DeviceLost`].
    pub fn complete(&self) {
        self.finishing.store(true, Ordering::SeqCst);
        self.downstream.complete_and_fire();
        fence(Ordering::SeqCst);
        if let Some(frame) = self.staged.take() {
            self.cancel_staged_frame(frame, "bitstream lock runner completed");
        }
    }

    /// Returns `true` once downstream completion has occurred.
    #[inline]
    pub fn is_complete(&self) -> bool {
        self.downstream.is_complete()
    }

    /// Registers a one-shot callback invoked when the runner completes (or immediately if already
    /// complete). Refuses a second registration by returning `Err(callback)` untouched.
    pub fn on_complete(&self, callback: Callback) -> Result<(), Callback> {
        self.downstream.on_complete(callback)
    }

    fn cancel_staged_frame(&self, mut frame: TypedFrame<BitstreamLockFrame>, reason: &'static str) {
        let pending = frame.pending.take();
        frame.completed = None;
        frame.header_mut().reset_hash();
        self.in_flight.store(false, Ordering::SeqCst);
        self.home.home(frame);
        let _finish = FinishGuard(self);
        if let Some(req) = pending {
            (req.on_done)(LockOutcome {
                tag: req.tag,
                pts: req.pts,
                buffer_index: req.buffer_index,
                idr: req.idr,
                result: Err(MediaError::DeviceLost(reason.into())),
                lock_wait: Duration::ZERO,
            });
        }
    }

    fn try_finish_if_idle(&self) {
        if self.finishing.load(Ordering::SeqCst)
            && !self.in_flight.load(Ordering::SeqCst)
            && !self.downstream.is_complete()
        {
            self.downstream.complete_and_fire();
        }
    }
}

impl BitstreamLockRunner for KeyFrameLockRunner {
    fn try_submit(&self, req: LockRequest) -> Result<(), LockRequest> {
        if self.finishing.load(Ordering::Acquire) || self.downstream.is_complete() {
            return Err(req);
        }
        let Some(mut frame) = self.home.take() else {
            return Err(req);
        };
        self.in_flight.store(true, Ordering::SeqCst);
        if self.finishing.load(Ordering::SeqCst) || self.downstream.is_complete() {
            self.in_flight.store(false, Ordering::SeqCst);
            self.home.home(frame);
            self.try_finish_if_idle();
            return Err(req);
        }
        let (header, body) = frame.parts_mut();
        body.arm(header, req);
        self.staged.home(frame);
        // Dekker handshake with `complete()` / `complete_gracefully()`: if shutdown raced staging,
        // reclaim the staged frame and return `req` untouched unless `complete()` or `request()`
        // already claimed ownership of delivering its completion.
        fence(Ordering::SeqCst);
        if self.finishing.load(Ordering::SeqCst) || self.downstream.is_complete() {
            if let Some(mut staged) = self.staged.take() {
                let req = staged
                    .pending
                    .take()
                    .expect("staged frame holds armed request");
                staged.completed = None;
                staged.header_mut().reset_hash();
                self.in_flight.store(false, Ordering::SeqCst);
                self.home.home(staged);
                self.try_finish_if_idle();
                return Err(req);
            }
            return Ok(());
        }
        Ok(())
    }

    #[inline]
    fn is_idle(&self) -> bool {
        !self.in_flight.load(Ordering::Acquire)
    }
}

impl LatticeSource for KeyFrameLockRunner {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        self.downstream.attach(self.clone(), downstream);
    }

    /// Returns `0`: the ordered key frame is never handed out by `pull` and leaves only through
    /// [`request`](Self::request).
    fn pull(
        &self,
        _consumer: &mut dyn FnMut(FrameBox),
        _stop: &mut dyn FnMut(&FrameBox) -> bool,
        _demand: u64,
    ) -> u64 {
        0
    }

    fn request(&self, demand: u64) {
        if demand == 0 || self.downstream.is_complete() {
            return;
        }
        let Some(receiver) = self.downstream.fast_receiver() else {
            return;
        };
        let Some(frame) = self.staged.take() else {
            self.try_finish_if_idle();
            return;
        };
        if self.downstream.is_complete() {
            self.cancel_staged_frame(frame, "bitstream lock runner completed");
            return;
        }
        receiver.push(frame.into_box());
    }

    fn complete(&self) {
        KeyFrameLockRunner::complete(self);
    }

    fn is_complete(&self) -> bool {
        KeyFrameLockRunner::is_complete(self)
    }

    fn on_complete(&self, callback: Callback) -> Result<(), Callback> {
        KeyFrameLockRunner::on_complete(self, callback)
    }
}
