//! A source of one frame.
//!
//! Java's `SingleUseSource` decides who takes the frame with `COMPLETE.compareAndSet(false, true)`;
//! the frame is read only by the winner, so it sits in a plain cell.

// The compare-and-set winner is the frame cell's only user.
#![allow(unsafe_code, reason = "the compare-and-set winner owns the frame")]

use crate::frames::{FrameBox, FrameError};
use crate::generics::{DownstreamSlot, LatticeReceiver, LatticeSource, PullBuffer};
use std::any::Any;
use std::cell::UnsafeCell;
use std::panic::{AssertUnwindSafe, catch_unwind};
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

    /// Monomorphized batch pull path used by concrete internal dispatch.
    #[inline]
    pub(crate) fn pull_batch_direct(&self, out: &mut PullBuffer<'_>, max: u64) -> u64 {
        if max == 0 || out.is_full() {
            return 0;
        }
        let stop = out.stop_filter();
        let mut stopped = false;
        let pulled = self.pull_generic(
            &mut |frame| out.frames_mut().push(frame),
            &mut |frame| {
                let matched = stop.matches(frame);
                stopped |= matched;
                matched
            },
            1,
        );
        if stopped {
            out.mark_stopped();
        }
        pulled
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

    #[inline]
    fn pull_batch(&self, out: &mut PullBuffer<'_>, max: u64) -> u64 {
        self.pull_batch_direct(out, max)
    }

    /// Pushes the frame to the attached receiver, then completes.
    #[inline]
    fn request(&self, demand: u64) {
        self.request_direct(demand);
    }

    /// Completes the source, cancelling the frame if it was not taken.
    fn complete(&self) {
        self.downstream.complete();
        self.cancel_untaken();
    }

    #[inline]
    fn is_complete(&self) -> bool {
        self.downstream.is_complete()
    }

    #[doc(hidden)]
    fn fast_source_erased(&self) -> Option<Box<dyn Any>> {
        self.this
            .upgrade()
            .map(|source| Box::new(source) as Box<dyn Any>)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::flow_control::testing::{Fate, Fates, TestReceiver, Tracked, frame};
    use crate::frames::{Failure, FrameHeader};
    use crate::generics::LatticeTerminal;

    #[test]
    fn a_request_pushes_the_frame_once_and_completes() {
        let source = SingleUseSource::wrap(frame(7));
        let receiver = TestReceiver::new();
        source.request(1);
        source.clone().add_downstream(receiver.clone());
        assert!(receiver.upstream.lock().unwrap().is_some());
        source.request(0);
        assert!(receiver.received().is_empty());
        source.request(1);
        source.request(1);
        assert_eq!(receiver.received(), [7]);
        assert!(source.is_complete());
        assert!(receiver.is_completed());
    }

    #[test]
    fn a_pull_takes_the_frame_unless_stopped() {
        let source = SingleUseSource::wrap(frame(7));
        let mut pulled = Vec::new();
        assert_eq!(source.pull(&mut |f| pulled.push(f), &mut |_| false, 0), 0);
        assert_eq!(source.pull(&mut |f| pulled.push(f), &mut |_| true, 1), 0);
        assert!(!source.is_complete());
        assert_eq!(source.pull(&mut |f| pulled.push(f), &mut |_| false, 1), 1);
        assert_eq!(source.pull(&mut |f| pulled.push(f), &mut |_| false, 1), 0);
        assert_eq!(pulled.len(), 1);
        assert!(source.is_complete());
    }

    #[test]
    fn completing_first_cancels_the_frame_and_completes_late_receivers() {
        let fates = Fates::default();
        let source = SingleUseSource::wrap(Tracked::new(3, &fates));
        source.complete();
        assert!(source.is_complete());
        assert_eq!(
            *fates.lock().unwrap(),
            [(3, Fate::Failed(FrameError::Cancelled.to_string()))]
        );
        let receiver = TestReceiver::new();
        source.clone().add_downstream(receiver.clone());
        assert!(receiver.is_completed());
        source.request(1);
        assert!(receiver.received().is_empty());
    }

    #[test]
    fn one_downstream_only() {
        let source = SingleUseSource::wrap(frame(1));
        source.clone().add_downstream(TestReceiver::new());
        let second = TestReceiver::new();
        source.clone().add_downstream(second.clone());
        assert_eq!(second.errors().len(), 1);
    }

    #[test]
    fn a_frame_is_delivered_or_cancelled_exactly_once() {
        use std::sync::Barrier;
        const ROUNDS: u64 = if cfg!(miri) { 20 } else { 10_000 };
        let fates = Fates::default();
        let barrier = Barrier::new(2);
        let sources: Vec<_> = (0..ROUNDS)
            .map(|id| {
                let source = SingleUseSource::wrap(Tracked::new(id, &fates));
                let receiver = TestReceiver::new();
                source.clone().add_downstream(receiver.clone());
                (source, receiver)
            })
            .collect();
        std::thread::scope(|scope| {
            scope.spawn(|| {
                barrier.wait();
                for (source, _) in &sources {
                    source.complete();
                }
            });
            barrier.wait();
            for (source, _) in &sources {
                source.request(1);
            }
        });
        let mut cancelled = 0;
        for (id, (source, receiver)) in sources.iter().enumerate() {
            assert!(source.is_complete());
            assert!(receiver.is_completed());
            let delivered = receiver.received().len();
            let fated = fates
                .lock()
                .unwrap()
                .iter()
                .filter(|(fated, _)| *fated == id as u64)
                .count();
            // Delivered frames are the receiver's to finish: `TestReceiver` drops them unfinished.
            assert_eq!(delivered + fated, 1, "round {id}");
            cancelled += fated;
        }
        assert!(cancelled <= ROUNDS as usize);
    }

    #[test]
    fn a_completed_source_delivers_nothing_to_a_later_pull() {
        let source = SingleUseSource::wrap(frame(7));
        source.complete();
        let mut pulled = Vec::new();
        assert_eq!(source.pull(&mut |f| pulled.push(f), &mut |_| false, 1), 0);
        assert!(pulled.is_empty());
        let receiver = TestReceiver::new();
        source.clone().add_downstream(receiver.clone());
        source.request(1);
        assert!(receiver.received().is_empty());
    }

    #[test]
    fn a_pull_that_stops_gives_the_frame_back_and_a_racing_complete_still_cancels_it() {
        use std::sync::Barrier;
        const ROUNDS: u64 = if cfg!(miri) { 10 } else { 5_000 };
        for id in 0..ROUNDS {
            let fates = Fates::default();
            let source = SingleUseSource::wrap(Tracked::new(id, &fates));
            let barrier = Barrier::new(2);
            std::thread::scope(|scope| {
                scope.spawn(|| {
                    barrier.wait();
                    source.complete();
                });
                barrier.wait();
                // The stop condition always matches, so the pull never delivers.
                assert_eq!(source.pull(&mut |_| unreachable!(), &mut |_| true, 1), 0);
            });
            assert_eq!(
                *fates.lock().unwrap(),
                [(id, Fate::Failed(FrameError::Cancelled.to_string()))],
                "round {id}: cancelled exactly once"
            );
        }
    }

    #[test]
    fn a_source_dropped_with_its_frame_cancels_it() {
        let fates = Fates::default();
        drop(SingleUseSource::wrap(Tracked::new(5, &fates)));
        assert_eq!(
            *fates.lock().unwrap(),
            [(5, Fate::Failed(FrameError::Cancelled.to_string()))]
        );
    }

    #[test]
    fn a_panicking_stop_condition_cancels_the_frame_and_completes_the_source() {
        let fates = Fates::default();
        let source = SingleUseSource::wrap(Tracked::new(4, &fates));
        let receiver = TestReceiver::new();
        source.clone().add_downstream(receiver.clone());
        let pulled = catch_unwind(AssertUnwindSafe(|| {
            source.pull(&mut |_| unreachable!(), &mut |_| panic!("stop failed"), 1)
        }));
        assert!(pulled.is_err());
        assert_eq!(
            *fates.lock().unwrap(),
            [(4, Fate::Failed(FrameError::Cancelled.to_string()))],
            "the frame ended once"
        );
        assert!(source.is_complete() && receiver.is_completed());
        assert_eq!(source.pull(&mut |_| unreachable!(), &mut |_| false, 1), 0);
    }

    #[test]
    fn a_panicking_consumer_still_completes_the_source() {
        let source = SingleUseSource::wrap(frame(1));
        let pulled = catch_unwind(AssertUnwindSafe(|| {
            source.pull(&mut |_| panic!("consumer failed"), &mut |_| false, 1)
        }));
        assert!(pulled.is_err());
        assert!(source.is_complete());
    }

    #[test]
    fn a_panicking_receiver_on_request_still_completes_the_source() {
        struct PanickingReceiver {
            completed: AtomicBool,
            panic_on_complete: bool,
        }

        impl LatticeTerminal for PanickingReceiver {
            fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
        }

        impl LatticeReceiver for PanickingReceiver {
            fn push(&self, _frame: FrameBox) {
                panic!("receiver push failed");
            }
            fn on_complete(&self) {
                self.completed.store(true, Ordering::Release);
                if self.panic_on_complete {
                    panic!("on_complete failed");
                }
            }
            fn on_error(&self, _error: Failure) {}
        }

        let source = SingleUseSource::wrap(frame(9));
        let receiver = Arc::new(PanickingReceiver {
            completed: AtomicBool::new(false),
            panic_on_complete: false,
        });
        source.clone().add_downstream(receiver.clone());
        let requested = catch_unwind(AssertUnwindSafe(|| {
            source.request(1);
        }));
        assert!(requested.is_err());
        assert!(source.is_complete());
        assert!(receiver.completed.load(Ordering::Acquire));

        // Even if `on_complete` also panics during unwind, the guard catches it instead of
        // aborting the process.
        let source = SingleUseSource::wrap(frame(10));
        let receiver = Arc::new(PanickingReceiver {
            completed: AtomicBool::new(false),
            panic_on_complete: true,
        });
        source.clone().add_downstream(receiver.clone());
        let requested = catch_unwind(AssertUnwindSafe(|| {
            source.request(1);
        }));
        assert!(requested.is_err());
        assert!(source.is_complete());
        assert!(receiver.completed.load(Ordering::Acquire));
    }

    #[test]
    fn panicking_stop_with_panicking_finalizer_and_on_complete_does_not_abort() {
        struct PanickingFrame {
            finalized: Arc<AtomicBool>,
        }

        impl crate::frames::Frame for PanickingFrame {
            fn do_finally_with_error(frame: crate::frames::TypedFrame<Self>, _error: FrameError) {
                frame.finalized.store(true, Ordering::Release);
                panic!("finalizer failed");
            }
        }

        struct PanickingCompleteReceiver {
            completed: AtomicBool,
        }

        impl LatticeTerminal for PanickingCompleteReceiver {
            fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
        }

        impl LatticeReceiver for PanickingCompleteReceiver {
            fn push(&self, _frame: FrameBox) {}
            fn on_complete(&self) {
                self.completed.store(true, Ordering::Release);
                panic!("on_complete failed");
            }
            fn on_error(&self, _error: Failure) {}
        }

        let finalized = Arc::new(AtomicBool::new(false));
        let source = SingleUseSource::wrap(FrameBox::new(
            FrameHeader::new(11),
            PanickingFrame {
                finalized: finalized.clone(),
            },
        ));
        let receiver = Arc::new(PanickingCompleteReceiver {
            completed: AtomicBool::new(false),
        });
        source.clone().add_downstream(receiver.clone());

        let pulled = catch_unwind(AssertUnwindSafe(|| {
            source.pull(&mut |_| unreachable!(), &mut |_| panic!("stop failed"), 1)
        }));
        assert!(pulled.is_err());
        assert!(finalized.load(Ordering::Acquire));
        assert!(source.is_complete());
        assert!(receiver.completed.load(Ordering::Acquire));
    }
}
