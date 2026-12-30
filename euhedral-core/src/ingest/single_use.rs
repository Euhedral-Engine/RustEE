//! A source of one frame.

#![allow(unsafe_code, reason = "the successful claimant owns the frame")]

use super::cell;
mod slot;

use crate::frames::FrameBox;
use crate::generics::{DownstreamSlot, LatticeReceiver, LatticeSource};
use euhedral_data_structures::sync::Callback;
use slot::Slot;
use std::any::Any;
use std::mem::forget;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::{Arc, Weak};
use std::thread::panicking;

/// A source of one frame. It completes once the frame is taken; completed before that, it drops
/// the frame plainly.
///
/// A stopped pull gives the frame back unless completion reserved it for disposal.
/// The registered callback waits for frame handoff or attempted disposal and
/// the first closer's receiver notification. Notifications delivered by a
/// concurrent or late attachment are independent.
pub struct SingleUseSource {
    slot: Slot<FrameBox>,
    downstream: DownstreamSlot,
    this: Weak<SingleUseSource>,
}

impl SingleUseSource {
    pub fn wrap(frame: FrameBox) -> Arc<Self> {
        Arc::new_cyclic(|this: &Weak<Self>| Self {
            slot: Slot::shared(frame),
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
        self.slot
            .pull(
                &mut slot::concurrent(),
                demand,
                |frame| self.test_stop(frame, stop),
                |frame| self.deliver(frame, consumer),
                self.callbacks(),
            )
            .0
    }

    #[inline]
    fn test_stop(
        &self,
        frame: FrameBox,
        stop: &mut impl FnMut(&FrameBox) -> bool,
    ) -> (FrameBox, bool) {
        let mut guard = StopGuard {
            source: self,
            frame: Some(frame),
        };
        let stopped = stop(guard.frame.as_ref().expect("held until disarmed"));
        (guard.frame.take().expect("held until disarmed"), stopped)
    }

    #[inline]
    fn deliver(&self, frame: FrameBox, consume: impl FnOnce(FrameBox)) {
        let mut guard = CompleteOnUnwind {
            source: self,
            armed: true,
        };
        consume(frame);
        guard.armed = false;
    }

    fn callbacks(&self) -> (impl Fn(), impl Fn(FrameBox, bool), impl Fn()) {
        (
            || {
                self.downstream.complete();
            },
            |frame, held| self.dispose(frame, held),
            || self.downstream.fire_completion(),
        )
    }

    fn finish(&self, held: bool) {
        self.slot
            .complete(&mut slot::concurrent(), held, self.callbacks());
    }

    fn dispose(&self, frame: FrameBox, held: bool) {
        Slot::dispose(
            frame,
            held,
            |frame| catch_unwind(AssertUnwindSafe(|| drop(frame))),
            |_| self.finish(true),
            |_| self.downstream.fire_completion(),
            |dropped| {
                if let Err(payload) = dropped {
                    if !panicking() {
                        resume_unwind(payload);
                    }
                    if let Err(secondary) = catch_unwind(AssertUnwindSafe(|| drop(payload))) {
                        // A secondary panic payload may itself panic when dropped.
                        forget(secondary);
                    }
                }
            },
        );
    }

    /// Concrete request path used by internal dispatch.
    #[inline]
    pub(crate) fn request_direct(&self, demand: u64) {
        self.slot.request(
            &mut slot::concurrent(),
            demand,
            || self.downstream.fast_receiver(),
            |receiver, frame| self.deliver(frame, |frame| receiver.push(frame)),
            self.callbacks(),
        );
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
            let _ = catch_unwind(AssertUnwindSafe(|| self.source.dispose(frame, true)));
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
                self.source.finish(true);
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
        self.finish(false);
    }

    #[inline]
    fn is_complete(&self) -> bool {
        self.slot.is_closed(&slot::concurrent()).0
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
