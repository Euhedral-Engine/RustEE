//! A frame enqueued while a stream source finishes is delivered or handed back untouched.

use super::*;

mod tests {
    use super::*;
    use euhedral_core::frames::{BenchmarkFrame, Failure};
    use euhedral_core::generics::LatticeTerminal;
    use std::panic::{self, AssertUnwindSafe};
    use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize};

    /// Counts what is pushed and completion; the first push panics when `panic_first` is set.
    struct Receiver {
        count: AtomicUsize,
        last: AtomicU64,
        completed: AtomicBool,
        panic_first: AtomicBool,
    }

    impl Receiver {
        fn new(panic_first: bool) -> Arc<Self> {
            Arc::new(Self {
                count: AtomicUsize::new(0),
                last: AtomicU64::new(0),
                completed: AtomicBool::new(false),
                panic_first: AtomicBool::new(panic_first),
            })
        }
    }

    impl LatticeTerminal for Receiver {
        fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
    }

    impl LatticeReceiver for Receiver {
        fn push(&self, frame: FrameBox) {
            if self.panic_first.swap(false, Ordering::AcqRel) {
                panic!("the receiver failed");
            }
            self.last.store(frame.header().id_hash(), Ordering::Release);
            self.count.fetch_add(1, Ordering::AcqRel);
        }

        fn on_complete(&self) {
            self.completed.store(true, Ordering::Release);
        }

        fn on_error(&self, _error: Failure) {}
    }

    fn attached(panic_first: bool) -> (Arc<StreamSourceHandle>, Arc<Receiver>) {
        let source = StreamSourceHandle::new(
            StreamToken::new(1, 1),
            NonZeroUsize::new(4).unwrap(),
            None,
            None,
        );
        let receiver = Receiver::new(panic_first);
        source.clone().add_downstream(receiver.clone());
        (source, receiver)
    }

    fn frame(id: u64) -> FrameBox {
        BenchmarkFrame::new(id, None).into_box()
    }

    #[test]
    fn an_enqueue_that_entered_before_finish_is_delivered_once_then_the_source_ends() {
        let (source, receiver) = attached(false);
        // An enqueue that has counted itself in and not yet queued its frame.
        assert!(source.queued.enter());
        source.finish();
        source.request(1);
        assert!(
            !source.is_complete(),
            "an entered enqueue holds the source open"
        );
        assert!(source.producer.offer(frame(7)).is_ok());
        source.request(1);
        assert_eq!(receiver.count.load(Ordering::Acquire), 1);
        assert_eq!(receiver.last.load(Ordering::Acquire), 7);
        assert!(source.is_complete(), "then the source ends");
        assert!(receiver.completed.load(Ordering::Acquire));
    }

    #[test]
    fn a_refused_enqueue_that_finish_waited_on_ends_the_source_when_it_leaves() {
        // This drives `end_after_refusal` itself; the call to it inside `offer_counted` is not covered.
        let (source, receiver) = attached(false);
        assert!(source.enqueue(frame(1)).is_ok());
        // A refused enqueue has counted itself in; `finish` and the drain run before it takes the entry back.
        assert!(source.queued.enter());
        source.finish();
        source.request(u64::MAX);
        assert_eq!(receiver.count.load(Ordering::Acquire), 1);
        assert!(
            !source.is_complete(),
            "the entry of the refused enqueue holds the source open"
        );
        source.queued.leave(1);
        source.end_after_refusal();
        assert!(source.is_complete(), "the refusal ends the source");
        assert!(receiver.completed.load(Ordering::Acquire));
    }

    #[test]
    fn an_enqueue_after_the_source_ended_is_handed_back_untouched() {
        let (source, receiver) = attached(false);
        source.finish();
        assert!(source.is_complete());
        let refused = source.enqueue(frame(7)).expect_err("ended");
        assert_eq!(refused.header().id_hash(), 7);
        assert_eq!(receiver.count.load(Ordering::Acquire), 0);
    }

    #[test]
    fn a_forced_complete_refuses_later_enqueues() {
        let (source, _receiver) = attached(false);
        LatticeSource::complete(&*source);
        assert!(source.enqueue(frame(7)).is_err());
        assert!(!source.is_full());
    }

    #[test]
    fn a_delivery_that_panics_still_counts_the_frame_out_so_the_source_ends() {
        let (source, receiver) = attached(true);
        assert!(source.enqueue(frame(1)).is_ok());
        source.finish();
        assert!(panic::catch_unwind(AssertUnwindSafe(|| source.request(1))).is_err());
        source.request(1);
        assert!(source.is_complete());
        assert!(receiver.completed.load(Ordering::Acquire));
    }
}
