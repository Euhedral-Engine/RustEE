//! A source of one frame.

#![allow(unsafe_code, reason = "the successful claimant owns the frame")]

use crate::frames::FrameBox;
use crate::generics::{DownstreamSlot, LatticeReceiver, LatticeSource};
use euhedral_data_structures::sync::Callback;
use std::any::Any;
use std::cell::UnsafeCell;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicU8, Ordering};
use std::sync::{Arc, Weak};

const READY: u8 = 0;
const HELD: u8 = 1;
const CLOSED: u8 = 2;

/// A source of one frame. It completes once the frame is taken; completed before that, it drops
/// the frame plainly.
///
/// A stopped pull gives the frame back unless completion reserved it for disposal.
pub struct SingleUseSource {
    state: AtomicU8,
    frame: UnsafeCell<Option<FrameBox>>,
    downstream: DownstreamSlot,
    this: Weak<SingleUseSource>,
}

// SAFETY: only a transition out of READY transfers cell access. A holder that cannot
// restore READY still owns the cell, since closing HELD never transfers access.
unsafe impl Sync for SingleUseSource {}

impl SingleUseSource {
    pub fn wrap(frame: FrameBox) -> Arc<Self> {
        Arc::new_cyclic(|this: &Weak<Self>| Self {
            state: AtomicU8::new(READY),
            frame: UnsafeCell::new(Some(frame)),
            downstream: DownstreamSlot::new(),
            this: this.clone(),
        })
    }

    /// Claims the frame until delivery or return.
    #[inline]
    fn try_take(&self) -> bool {
        self.state
            .compare_exchange(READY, HELD, Ordering::SeqCst, Ordering::SeqCst)
            .is_ok()
    }

    /// The frame, for the exclusive owner.
    #[inline]
    #[allow(
        clippy::mut_from_ref,
        reason = "the claim, not the borrow, makes the access exclusive"
    )]
    fn frame_mut(&self) -> &mut Option<FrameBox> {
        // SAFETY: the caller owns the frame, so no other thread reads or writes the cell.
        unsafe { &mut *self.frame.get() }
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
        // A panicking stop condition drops the frame plainly and completes the source, so the frame
        // is neither lost nor left claimed with nothing to complete the source.
        let mut stop_guard = StopGuard {
            source: self,
            frame: Some(frame),
        };
        let stopped = stop(stop_guard.frame.as_ref().expect("held until disarmed"));
        let frame = stop_guard.frame.take().expect("held until disarmed");
        drop(stop_guard);
        if stopped {
            *self.frame_mut() = Some(frame);
            if self
                .state
                .compare_exchange(HELD, READY, Ordering::SeqCst, Ordering::SeqCst)
                .is_err()
            {
                // Completion observed HELD and left disposal to this pull.
                drop(self.frame_mut().take());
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

/// Drops the frame plainly and completes the source if `stop` unwinds before the guard is disarmed.
struct StopGuard<'a> {
    source: &'a SingleUseSource,
    frame: Option<FrameBox>,
}

impl Drop for StopGuard<'_> {
    fn drop(&mut self) {
        if let Some(frame) = self.frame.take() {
            let _ = catch_unwind(AssertUnwindSafe(|| drop(frame)));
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

    /// Completes the source, dropping the frame plainly if it was not taken.
    fn complete(&self) {
        // The callback runs after the release even if the receiver panics.
        let dispose = self.state.swap(CLOSED, Ordering::SeqCst) == READY;
        self.downstream.complete();
        if dispose {
            drop(self.frame_mut().take());
        }
        self.downstream.fire_completion();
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
