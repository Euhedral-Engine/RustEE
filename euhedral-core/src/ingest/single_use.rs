//! A source of one frame.
//!
//! Java's `SingleUseSource` decides who takes the frame with `COMPLETE.compareAndSet(false, true)`;
//! the frame is read only by the winner, so it sits in a plain cell.

// The compare-and-set winner is the frame cell's only user.
#![allow(unsafe_code, reason = "the compare-and-set winner owns the frame")]

use crate::frames::{FrameBox, FrameError};
use crate::generics::{DownstreamSlot, LatticeReceiver, LatticeSource};
use euhedral_data_structures::sync::Callback;
use std::any::Any;
use std::cell::UnsafeCell;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::atomic::{AtomicBool, Ordering, fence};
use std::sync::{Arc, Weak};

/// A source of one frame. It completes once the frame is taken; completed before that, it cancels
/// the frame.
///
/// `taken` is Java's `COMPLETE`: `pull`, `request` and `complete` each try to flip it, and the one
/// that does owns the frame. A `pull` whose stop condition matches the frame gives it back and
/// leaves the source untaken.
pub struct SingleUseSource {
    taken: AtomicBool,
    /// Read and written only by the holder of `taken`, or through `&mut self`.
    frame: UnsafeCell<Option<FrameBox>>,
    downstream: DownstreamSlot,
    this: Weak<SingleUseSource>,
}

// SAFETY: the frame is reached only by the thread that flipped `taken` from false to true (it
// stays true until that thread hands the frame back or finishes with it), or through `&mut self`.
// The frame is `Send`, and the cell never shares a reference to it between threads.
unsafe impl Sync for SingleUseSource {}

impl SingleUseSource {
    pub fn wrap(frame: FrameBox) -> Arc<Self> {
        Arc::new_cyclic(|this: &Weak<Self>| Self {
            taken: AtomicBool::new(false),
            frame: UnsafeCell::new(Some(frame)),
            downstream: DownstreamSlot::new(),
            this: this.clone(),
        })
    }

    /// Flips `taken`; the caller that does so owns the frame.
    #[inline]
    fn try_take(&self) -> bool {
        self.taken
            .compare_exchange(false, true, Ordering::SeqCst, Ordering::SeqCst)
            .is_ok()
    }

    /// The frame, for the holder of `taken`.
    #[inline]
    #[allow(
        clippy::mut_from_ref,
        reason = "the `taken` flag, not the borrow, makes the access exclusive"
    )]
    fn frame_mut(&self) -> &mut Option<FrameBox> {
        // SAFETY: the caller holds `taken`, so no other thread reads or writes the cell.
        unsafe { &mut *self.frame.get() }
    }

    /// Cancels the frame if nobody has taken it.
    fn cancel_untaken(&self) {
        if self.try_take()
            && let Some(frame) = self.frame_mut().take()
        {
            frame.do_finally_with_error(FrameError::Cancelled);
        }
    }

    /// Monomorphized pull path used by concrete internal dispatch.
    #[inline]
    pub(crate) fn pull_generic(
        &self,
        consumer: &mut impl FnMut(FrameBox),
        stop: &mut impl FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        if demand == 0 || !self.try_take() {
            return 0;
        }
        let Some(frame) = self.frame_mut().take() else {
            return 0;
        };
        // A panicking stop condition ends the frame (cancelled) and the source, so the frame is
        // neither lost nor left claimed with nothing to complete the source.
        let mut stop_guard = StopGuard {
            source: self,
            frame: Some(frame),
        };
        let stopped = stop(stop_guard.frame.as_ref().expect("held until disarmed"));
        let frame = stop_guard.frame.take().expect("held until disarmed");
        drop(stop_guard);
        if stopped {
            *self.frame_mut() = Some(frame);
            self.taken.store(false, Ordering::SeqCst);
            // A `complete` that found the frame held has left it to us: it set the slot's
            // completion first, and the fence orders our store before this read.
            fence(Ordering::SeqCst);
            if self.downstream.is_complete() {
                self.cancel_untaken();
            }
            return 0;
        }
        // The frame is taken: the source completes whether or not `consumer` unwinds.
        let mut complete_guard = CompleteOnUnwind {
            source: self,
            armed: true,
        };
        consumer(frame);
        complete_guard.armed = false;
        self.complete();
        1
    }

    /// Concrete request path used by internal dispatch.
    #[inline]
    pub(crate) fn request_direct(&self, demand: u64) {
        if demand == 0 {
            return;
        }
        let Some(receiver) = self.downstream.fast_receiver() else {
            return;
        };
        if self.try_take()
            && let Some(frame) = self.frame_mut().take()
        {
            let mut complete_guard = CompleteOnUnwind {
                source: self,
                armed: true,
            };
            receiver.push(frame);
            complete_guard.armed = false;
            self.complete();
        }
    }
}

impl Drop for SingleUseSource {
    /// A frame nobody took is cancelled.
    fn drop(&mut self) {
        if let Some(frame) = self.frame.get_mut().take() {
            frame.do_finally_with_error(FrameError::Cancelled);
        }
    }
}

/// Cancels the frame and completes the source if `stop` unwinds before the guard is disarmed.
struct StopGuard<'a> {
    source: &'a SingleUseSource,
    frame: Option<FrameBox>,
}

impl Drop for StopGuard<'_> {
    fn drop(&mut self) {
        if let Some(frame) = self.frame.take() {
            let _ = catch_unwind(AssertUnwindSafe(|| {
                frame.do_finally_with_error(FrameError::Cancelled);
            }));
            let _ = catch_unwind(AssertUnwindSafe(|| {
                self.source.complete();
            }));
        }
    }
}

/// Completes the source if the guarded call unwinds before the guard is disarmed.
struct CompleteOnUnwind<'a> {
    source: &'a SingleUseSource,
    armed: bool,
}

impl Drop for CompleteOnUnwind<'_> {
    fn drop(&mut self) {
        if self.armed {
            let _ = catch_unwind(AssertUnwindSafe(|| {
                self.source.complete();
            }));
        }
    }
}

impl LatticeSource for SingleUseSource {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        self.downstream.attach(self.clone(), downstream);
    }

    /// Hands the frame to `consumer` unless `stop` matches it, then completes.
    #[inline]
    fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        self.pull_generic(
            &mut |frame| consumer(frame),
            &mut |frame| stop(frame),
            demand,
        )
    }

    /// Pushes the frame to the attached receiver, then completes.
    #[inline]
    fn request(&self, demand: u64) {
        self.request_direct(demand);
    }

    /// Completes the source, cancelling the frame if it was not taken.
    fn complete(&self) {
        // The callback runs after the release even if the receiver or a frame panics.
        let completed = catch_unwind(AssertUnwindSafe(|| self.downstream.complete()));
        let cancelled = catch_unwind(AssertUnwindSafe(|| self.cancel_untaken()));
        self.downstream.fire_completion();
        if let Err(panic) = completed.and(cancelled) {
            resume_unwind(panic);
        }
    }

    #[inline]
    fn is_complete(&self) -> bool {
        self.downstream.is_complete()
    }

    fn on_complete(&self, callback: Callback) -> Result<(), Callback> {
        self.downstream.on_complete(callback)
    }

    #[doc(hidden)]
    fn fast_source_erased(&self) -> Option<Box<dyn Any>> {
        self.this
            .upgrade()
            .map(|source| Box::new(source) as Box<dyn Any>)
    }
}

#[cfg(test)]
#[path = "../../tests/unit/ingest/single_use.rs"]
mod tests;
