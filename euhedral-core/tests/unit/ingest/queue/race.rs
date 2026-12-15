//! A frame offered while the sink ends is run or handed back untouched. Each test forces one interleaving on one
//! thread: the offer's closure runs what a worker does between the offer's entry and its push.

use super::*;

mod tests {
    use super::*;
    use crate::flow_control::testing::{
        Fates, LifecycleCounts, LifecycleFrame, TestReceiver, Tracked,
    };
    use crate::generics::{LatticeReceiver, LatticeTerminal};
    use std::sync::atomic::AtomicBool;

    fn attached() -> (QueueIngestSink, Arc<TestReceiver>) {
        let sink = QueueIngestSink::new();
        let receiver = TestReceiver::new();
        sink.delegate().add_downstream(receiver.clone());
        (sink, receiver)
    }

    #[test]
    fn an_offer_that_entered_before_the_close_is_delivered_once_then_the_source_ends() {
        let fates = Fates::default();
        let (sink, receiver) = attached();
        let source = sink.delegate();
        sink.complete_gracefully();
        let published = sink
            .source
            .publish(Tracked::new(7, &fates), |producer, frame| {
                // The worker finds the queue empty with the offer entered but not queued.
                source.request(1);
                assert!(
                    !sink.is_complete(),
                    "an entered offer holds the source open"
                );
                producer.offer(frame)
            });
        assert!(published.is_ok());
        source.request(1);
        assert_eq!(receiver.received(), vec![7], "delivered once");
        source.request(1);
        assert!(sink.is_complete(), "then the source ends");
        assert!(receiver.is_completed());
        assert_eq!(receiver.received(), vec![7]);
    }

    #[test]
    fn an_offer_after_the_graceful_close_is_handed_back_untouched() {
        let fates = Fates::default();
        let (sink, receiver) = attached();
        sink.complete_gracefully();
        sink.delegate().request(1);
        assert!(sink.is_complete());
        let refused = sink.offer(Tracked::new(7, &fates)).expect_err("closed");
        assert_eq!(refused.header().id_hash(), 7);
        assert!(fates.lock().unwrap().is_empty(), "never finished");
        assert!(receiver.received().is_empty());
        assert_eq!(sink.size(), 0);
    }

    #[test]
    fn a_forced_complete_inside_an_offer_drops_the_frame_with_the_queue_and_never_runs_it() {
        let counts = Arc::new(LifecycleCounts::default());
        let (sink, receiver) = attached();
        let published = sink
            .source
            .publish(LifecycleFrame::new(7, &counts), |producer, frame| {
                IngestSink::complete(&sink);
                producer.offer(frame)
            });
        assert!(
            published.is_ok(),
            "an offer racing a forced complete may be accepted"
        );
        sink.delegate().request(1);
        assert!(receiver.received().is_empty(), "never run");
        sink.clear();
        counts.assert_plainly_dropped(1);
        assert!(
            sink.offer(LifecycleFrame::new(8, &counts)).is_err(),
            "later offers are refused"
        );
        counts.assert_plainly_dropped(2);
    }

    #[test]
    fn a_clear_a_discard_and_a_pull_leave_the_count_so_the_source_still_ends() {
        let counts = Arc::new(LifecycleCounts::default());
        let (sink, receiver) = attached();
        let source = sink.delegate();
        for id in 1..=2 {
            assert!(sink.offer(LifecycleFrame::new(id, &counts)).is_ok());
        }
        sink.clear();
        for id in 3..=4 {
            assert!(sink.offer(LifecycleFrame::new(id, &counts)).is_ok());
        }
        sink.source.discard_queued(drop);
        counts.assert_plainly_dropped(4);
        for id in 5..=6 {
            assert!(sink.offer(LifecycleFrame::new(id, &counts)).is_ok());
        }
        let mut pulled = Vec::new();
        assert_eq!(
            source.pull(
                &mut |frame| pulled.push(frame.header().id_hash()),
                &mut |_| false,
                8
            ),
            2
        );
        assert_eq!(pulled, vec![5, 6]);
        sink.complete_gracefully();
        source.request(1);
        assert!(sink.is_complete(), "nothing is left counted");
        assert!(receiver.is_completed());
    }

    #[test]
    fn a_panic_or_a_refusal_while_queueing_leaves_no_entry_behind() {
        let fates = Fates::default();
        let (sink, _receiver) = attached();
        let source = sink.delegate();
        let panicked = panic::catch_unwind(AssertUnwindSafe(|| {
            let _ = sink
                .source
                .publish(Tracked::new(1, &fates), |_, _| panic!("the queue failed"));
        }));
        assert!(panicked.is_err());
        let refused = sink
            .source
            .publish(Tracked::new(2, &fates), |_, frame| Err(frame));
        assert!(refused.is_err());
        sink.complete_gracefully();
        source.request(1);
        assert!(
            sink.is_complete(),
            "no entry is left above the frames queued"
        );
    }

    /// A receiver whose first push panics.
    struct PanicsOnce(Arc<TestReceiver>, AtomicBool);

    impl LatticeTerminal for PanicsOnce {
        fn add_upstream(&self, upstream: Arc<dyn LatticeSource>) {
            self.0.add_upstream(upstream);
        }
    }

    impl LatticeReceiver for PanicsOnce {
        fn push(&self, frame: FrameBox) {
            if !self.1.swap(true, Ordering::AcqRel) {
                drop(frame);
                panic!("the receiver failed");
            }
            self.0.push(frame);
        }

        fn on_complete(&self) {
            self.0.on_complete();
        }

        fn on_error(&self, error: crate::frames::Failure) {
            self.0.on_error(error);
        }
    }

    fn attached_panicking() -> (QueueIngestSink, Arc<TestReceiver>) {
        let sink = QueueIngestSink::new();
        let receiver = TestReceiver::new();
        sink.delegate().add_downstream(Arc::new(PanicsOnce(
            receiver.clone(),
            AtomicBool::new(false),
        )));
        (sink, receiver)
    }

    #[test]
    fn a_request_whose_delivery_panics_still_counts_the_frame_out_so_the_source_ends() {
        let fates = Fates::default();
        let (sink, receiver) = attached_panicking();
        let source = sink.delegate();
        assert!(sink.offer(Tracked::new(1, &fates)).is_ok());
        assert!(panic::catch_unwind(AssertUnwindSafe(|| source.request(1))).is_err());
        sink.complete_gracefully();
        source.request(1);
        assert!(
            sink.is_complete(),
            "the frame that panicked is not counted as queued"
        );
        assert!(receiver.is_completed());
    }

    #[test]
    fn a_pull_whose_consumer_panics_still_counts_the_frame_out_so_the_source_ends() {
        let fates = Fates::default();
        let (sink, receiver) = attached_panicking();
        let source = sink.delegate();
        assert!(sink.offer(Tracked::new(1, &fates)).is_ok());
        let pulling = source.clone();
        let pulled = panic::catch_unwind(AssertUnwindSafe(|| {
            pulling.pull(&mut |_| panic!("the consumer failed"), &mut |_| false, 1)
        }));
        assert!(pulled.is_err());
        sink.complete_gracefully();
        source.request(1);
        assert!(
            sink.is_complete(),
            "the frame that panicked is not counted as queued"
        );
        assert!(receiver.is_completed());
    }
}
