//! Forced interleavings of queue operations on a single thread.

use super::*;

thread_local! {
    static CLOSE_BEFORE_BANKING: std::cell::Cell<Option<Arc<QueueSource>>> =
        const { std::cell::Cell::new(None) };
}

pub(super) fn before_banking() {
    if let Some(source) = CLOSE_BEFORE_BANKING.take() {
        source.close();
    }
}

mod tests {
    use super::*;
    use crate::flow_control::testing::frame;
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
    fn close_forgets_demand_even_when_a_request_banks_it_after_the_reset() {
        let (sink, receiver) = attached();
        CLOSE_BEFORE_BANKING.set(Some(sink.source.clone()));
        sink.delegate().request(3);
        assert!(receiver.is_completed());
        assert_eq!(sink.demand(), 0);
    }

    #[test]
    fn close_preserves_only_queued_entries_across_repeated_refusals() {
        let (sink, _) = attached();
        assert!(sink.offer(frame(1)).is_ok());
        sink.complete();
        assert_eq!(sink.offer(frame(2)).unwrap_err().header().id_hash(), 2);
        assert_eq!(
            sink.offer_to(0, frame(3)).unwrap_err().header().id_hash(),
            3
        );
        assert_eq!(sink.source.entries.count(), 1);
        sink.clear();
        assert_eq!(sink.source.entries.count(), 0);
        assert!(sink.offer_seeded(0, frame(4)).is_err());
        assert!(sink.source.entries.is_closed());
        assert_eq!(sink.source.entries.count(), 0);
    }

    #[test]
    fn each_handoff_holds_its_entry_until_the_drain_settles() {
        let sink = QueueIngestSink::with_partitions(NonZeroUsize::new(2).unwrap());
        for (partition, id) in [(0, 1), (0, 2), (1, 3)] {
            assert!(sink.offer_to(partition, frame(id)).is_ok());
        }
        let mut queue = sink.source.try_hold().unwrap();
        let removed = Leaving::new(&sink.source.entries);
        let mut seen = Vec::new();
        let delivered = deliver(
            &mut queue,
            &removed,
            |frame| seen.push((frame.header().id_hash(), removed.held())),
            |frame| frame.header().id_hash() == 2,
            3,
        );
        assert_eq!(delivered, 2);
        assert_eq!(seen, [(1, 1), (3, 2)]);
        assert_eq!(sink.source.entries.count(), 3);
        transfer::release_drain(&removed, queue);
        assert_eq!(removed.held(), 0);
        assert_eq!(sink.source.entries.count(), 1);
        sink.clear();
        assert_eq!(sink.source.entries.count(), 0);
    }

    #[test]
    fn unwinding_a_partial_delivery_releases_only_the_frames_already_taken() {
        let (sink, _) = attached();
        for id in 1..=3 {
            assert!(sink.offer_to(0, frame(id)).is_ok());
        }
        let mut ids = Vec::new();
        let outcome = panic::catch_unwind(AssertUnwindSafe(|| {
            sink.delegate().pull(
                &mut |frame| {
                    ids.push(frame.header().id_hash());
                    if ids.len() == 2 {
                        panic!("consumer stopped during its second handoff");
                    }
                },
                &mut |_| false,
                3,
            );
        }));
        assert!(outcome.is_err());
        assert_eq!(ids, [1, 2]);
        assert_eq!(sink.source.entries.count(), 1);
        assert_eq!(
            sink.delegate().pull(
                &mut |frame| ids.push(frame.header().id_hash()),
                &mut |_| false,
                3
            ),
            1
        );
        assert_eq!(ids, [1, 2, 3]);
        assert_eq!(sink.source.entries.count(), 0);
    }

    #[test]
    fn discard_settles_the_whole_batch_before_resuming_the_first_panic() {
        let sink = QueueIngestSink::with_partitions(NonZeroUsize::new(2).unwrap());
        for (partition, id) in [(0, 1), (0, 2), (1, 3)] {
            assert!(sink.offer_to(partition, frame(id)).is_ok());
        }
        let mut ids = Vec::new();
        let outcome = panic::catch_unwind(AssertUnwindSafe(|| {
            sink.source.discard_queued(|frame| {
                let id = frame.header().id_hash();
                ids.push(id);
                if id != 2 {
                    panic::panic_any(id);
                }
            });
        }));
        assert_eq!(outcome.unwrap_err().downcast_ref::<u64>(), Some(&1));
        assert_eq!(ids, [1, 2, 3]);
        assert_eq!(sink.source.entries.count(), 0);
        assert_eq!(sink.size(), 0);
        assert!(sink.source.try_hold().is_some());
    }

    #[test]
    fn a_stop_leaves_the_matching_partition_and_serves_the_next() {
        let sink = QueueIngestSink::with_partitions(NonZeroUsize::new(2).unwrap());
        let source = sink.delegate();
        source.clone().add_downstream(TestReceiver::new());
        assert!(sink.offer_to(0, frame(1)).is_ok());
        assert!(sink.offer_to(1, frame(2)).is_ok());
        let mut ids = Vec::new();
        assert_eq!(
            source.pull(
                &mut |f| ids.push(f.header().id_hash()),
                &mut |f| f.header().id_hash() == 1,
                2
            ),
            1
        );
        assert_eq!(ids, [2]);
        assert_eq!(
            source.pull(&mut |f| ids.push(f.header().id_hash()), &mut |_| false, 2),
            1
        );
        assert_eq!(ids, [2, 1]);
    }

    #[test]
    fn close_allows_the_checked_handoff_and_stops_the_next() {
        let (sink, _) = attached();
        assert!(sink.offer(frame(1)).is_ok());
        assert!(sink.offer(frame(2)).is_ok());
        let mut ids = Vec::new();
        assert_eq!(
            sink.delegate().pull(
                &mut |f| ids.push(f.header().id_hash()),
                &mut |_| {
                    sink.complete();
                    false
                },
                2
            ),
            1
        );
        assert_eq!(ids, [1]);
        assert_eq!(sink.size(), 1);
    }

    #[test]
    fn an_offer_that_entered_before_the_close_is_delivered_once_then_the_source_ends() {
        let fates = Fates::default();
        let (sink, receiver) = attached();
        let source = sink.delegate();
        sink.complete_gracefully();
        let worker = source.clone();
        super::super::tests::before_offer(move || {
            worker.request(1);
            assert!(
                !worker.is_complete(),
                "an entered offer holds the source open"
            );
        });
        let published = sink.offer(Tracked::new(7, &fates));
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
        let completing = sink.delegate();
        super::super::tests::before_offer(move || completing.complete());
        let published = sink.offer(LifecycleFrame::new(7, &counts));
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
            super::super::tests::before_offer(|| panic!("the queue failed"));
            let _ = sink.offer(Tracked::new(1, &fates));
        }));
        assert!(panicked.is_err());
        // Ask the producer for a missing partition to exercise refusal after admission.
        let refused = sink
            .source
            .publish(Tracked::new(2, &fates), Destination::Partition(1));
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
