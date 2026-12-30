//! A source of one frame.

#![allow(unsafe_code, reason = "the successful claimant owns the frame")]

mod access;
mod slot;

use crate::frames::FrameBox;
use crate::generics::{DownstreamSlot, LatticeReceiver, LatticeSource};
use euhedral_data_structures::sync::Callback;
use slot::Slot;
use std::any::Any;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::{Arc, Weak};

/// A source of one frame. It completes once the frame is taken; completed before that, it drops
/// the frame plainly.
///
/// A stopped pull gives the frame back unless completion reserved it for disposal.
pub struct SingleUseSource {
    slot: Slot<FrameBox>,
    downstream: DownstreamSlot,
    this: Weak<SingleUseSource>,
}

impl SingleUseSource {
    pub fn wrap(frame: FrameBox) -> Arc<Self> {
        Arc::new_cyclic(|this: &Weak<Self>| Self {
            slot: Slot::new(frame),
            downstream: DownstreamSlot::new(),
            this: this.clone(),
        })
    }

    /// Monomorphized pull path used by concrete internal dispatch.
    #[inline]
    pub(crate) fn pull_generic(
        &self,
        consumer: &mut impl FnMut(FrameBox),
        stop: &mut impl FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        if demand == 0 {
            return 0;
        }
        let (Some(frame), access) = self.slot.take(false) else {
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
            self.slot.restore(frame, access);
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
        if let (Some(frame), _) = self.slot.take(false) {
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
        let (untaken, _) = self.slot.take(true);
        self.downstream.complete();
        drop(untaken);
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
