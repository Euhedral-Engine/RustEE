use super::*;
use crate::control_plane::testing::PATIENCE;
use crate::flow_control::testing::{LifecycleCounts, LifecycleFrame, TestReceiver, frame};
use crate::frames::Failure;
use crate::generics::LatticeTerminal;
use std::sync::atomic::AtomicUsize;
use std::thread;
use std::time::Instant;

type Hook = Box<dyn Fn(&TestReceiver) + Send + Sync>;

/// A [`TestReceiver`] that runs a hook after each push and on completion, and counts completions.
#[derive(Default)]
struct Hooked {
    inner: TestReceiver,
    on_push: Option<Hook>,
    on_complete: Option<Hook>,
    completions: AtomicUsize,
}

impl Hooked {
    fn on_push(hook: impl Fn(&TestReceiver) + Send + Sync + 'static) -> Arc<Self> {
        Arc::new(Self {
            on_push: Some(Box::new(hook)),
            ..Self::default()
        })
    }

    fn on_complete(hook: impl Fn(&TestReceiver) + Send + Sync + 'static) -> Arc<Self> {
        Arc::new(Self {
            on_complete: Some(Box::new(hook)),
            ..Self::default()
        })
    }

    fn completions(&self) -> usize {
        self.completions.load(Ordering::Acquire)
    }
}

impl LatticeTerminal for Hooked {
    fn add_upstream(&self, upstream: Arc<dyn LatticeSource>) {
        self.inner.add_upstream(upstream);
    }
}

impl LatticeReceiver for Hooked {
    fn push(&self, frame: FrameBox) {
        self.inner.push(frame);
        if let Some(hook) = &self.on_push {
            hook(&self.inner);
        }
    }

    fn on_complete(&self) {
        self.completions.fetch_add(1, Ordering::AcqRel);
        self.inner.on_complete();
        if let Some(hook) = &self.on_complete {
            hook(&self.inner);
        }
    }

    fn on_error(&self, error: Failure) {
        self.inner.on_error(error);
    }
}

fn upstream(receiver: &TestReceiver) -> Arc<dyn LatticeSource> {
    receiver.upstream.lock().unwrap().clone().expect("attached")
}

fn attached() -> (QueueIngestSink, Arc<dyn LatticeSource>, Arc<TestReceiver>) {
    let sink = QueueIngestSink::new();
    let source = sink.delegate();
    let receiver = TestReceiver::new();
    source.clone().add_downstream(receiver.clone());
    (sink, source, receiver)
}

fn offer(sink: &QueueIngestSink, ids: impl IntoIterator<Item = u64>) {
    for id in ids {
        assert!(sink.offer(frame(id)).is_ok());
    }
}

#[test]
fn attaching_hands_the_receiver_its_upstream() {
    let (sink, _, receiver) = attached();
    let upstream = upstream(&receiver);
    offer(&sink, [4]);
    upstream.request(1);
    assert_eq!(receiver.received(), [4]);
}

#[test]
fn requests_deliver_up_to_the_outstanding_demand() {
    let (sink, source, receiver) = attached();
    source.request(2);
    assert_eq!(sink.demand(), 2);
    offer(&sink, 0..3);
    assert!(receiver.received().is_empty());
    source.request(1);
    assert_eq!(receiver.received(), [0, 1, 2]);
    assert_eq!(sink.demand(), 0);
    assert_eq!(sink.size(), 0);
    offer(&sink, [3]);
    source.request(0);
    assert_eq!(receiver.received().len(), 3);
    assert_eq!(sink.size(), 1);
}

#[test]
fn nothing_is_delivered_without_a_receiver() {
    let sink = QueueIngestSink::new();
    let source = sink.delegate();
    offer(&sink, [1]);
    source.request(1);
    assert_eq!(sink.demand(), 0);
    assert_eq!(source.pull(&mut drop, &mut |_| false, 1), 0);
    assert_eq!(sink.size(), 1);
}

#[test]
fn a_request_inside_a_pull_consumer_is_delivered_by_the_next_request_and_the_pull_pushes_nothing() {
    let (sink, source, receiver) = attached();
    offer(&sink, 1..=3);
    let inner = source.clone();
    let mut pulled = Vec::new();
    let count = source.pull(
        &mut |frame| {
            pulled.push(frame.header().id_hash());
            // The queue is held, as when a frame the pulling worker runs inline requests the source: the request banks
            // its demand and leaves a wakeup, and delivers nothing.
            inner.request(1);
            assert!(receiver.received().is_empty());
        },
        &mut |frame| frame.header().id_hash() == 2,
        3,
    );
    assert_eq!(count, 1);
    assert_eq!(pulled, [1]);
    assert!(
        receiver.received().is_empty(),
        "the pull pushed nothing as it let go (it used to deliver frame 2 to the receiver)"
    );
    assert_eq!(sink.size(), 2, "frames 2 and 3 are still queued");
    assert_eq!(sink.demand(), 1, "the demand the consumer banked is kept");
    // The next request delivers it, within the banked demand (1, and this request's 1).
    source.request(1);
    assert_eq!(receiver.received(), [2, 3]);
    assert_eq!(sink.size(), 0);
    assert_eq!(sink.demand(), 0);
}

#[test]
fn a_reentrant_request_drains_without_another_external_request() {
    let sink = QueueIngestSink::new();
    let source = sink.delegate();
    let receiver = Hooked::on_push(|inner| upstream(inner).request(1));
    source.clone().add_downstream(receiver.clone());
    offer(&sink, [1, 2]);
    source.request(1);
    assert_eq!(receiver.inner.received(), [1, 2]);
    assert_eq!(sink.size(), 0);
    assert_eq!(sink.demand(), 1);
}

#[test]
fn a_late_receiver_hears_of_completion_exactly_once() {
    let sink = QueueIngestSink::new();
    let source = sink.delegate();
    source.complete();
    let receiver = Arc::new(Hooked::default());
    source.clone().add_downstream(receiver.clone());
    source.complete();
    assert_eq!(receiver.completions(), 1);
    assert!(receiver.inner.upstream.lock().unwrap().is_none());
    let second = TestReceiver::new();
    source.clone().add_downstream(second.clone());
    assert_eq!(second.errors(), ["the source already has a downstream"]);
    assert!(!second.is_completed());
}

#[test]
fn publication_is_closed_before_the_receiver_hears_of_completion() {
    let sink = Arc::new(QueueIngestSink::new());
    let late = sink.clone();
    let receiver = Hooked::on_complete(move |_| {
        let late = late.clone();
        let refused = thread::spawn(move || late.offer(frame(9)).is_err())
            .join()
            .unwrap();
        assert!(refused);
    });
    sink.delegate().add_downstream(receiver.clone());
    sink.complete();
    assert_eq!(receiver.completions(), 1);
    assert_eq!(sink.size(), 0);
}

#[test]
fn attaching_while_completing_notifies_exactly_once() {
    for _ in 0..200 {
        let sink = QueueIngestSink::new();
        let source = sink.delegate();
        let receiver = Arc::new(Hooked::default());
        thread::scope(|scope| {
            let completing = source.clone();
            scope.spawn(move || completing.complete());
            source.clone().add_downstream(receiver.clone());
        });
        source.complete();
        assert_eq!(receiver.completions(), 1);
    }
}

#[test]
fn graceful_completion_keeps_work_a_pull_stopped_before() {
    let (sink, source, receiver) = attached();
    offer(&sink, [1]);
    sink.complete_gracefully();
    assert_eq!(source.pull(&mut drop, &mut |_| true, 1), 0);
    assert!(!sink.is_complete());
    assert!(sink.offer(frame(2)).is_ok());
    source.request(2);
    assert_eq!(receiver.received(), [1, 2]);
    assert!(!sink.is_complete());
    source.request(1);
    assert!(sink.is_complete());
    assert!(receiver.is_completed());
    assert!(sink.offer(frame(3)).is_err());
}

#[test]
fn graceful_completion_of_an_empty_queue_ends_on_the_next_pull() {
    let (sink, source, receiver) = attached();
    sink.complete_gracefully();
    assert!(!sink.is_complete());
    assert_eq!(source.pull(&mut drop, &mut |_| false, 1), 0);
    assert!(sink.is_complete());
    assert!(receiver.is_completed());
}

#[test]
fn completing_closes_publication_and_hands_frames_back() {
    let (sink, source, receiver) = attached();
    offer(&sink, [1]);
    sink.complete();
    assert!(sink.is_complete());
    assert!(receiver.is_completed());
    let refused = sink.offer(frame(7)).unwrap_err();
    assert_eq!(refused.header().id_hash(), 7);
    assert!(sink.offer_seeded(1, frame(8)).is_err());
    assert!(sink.offer_to(0, frame(9)).is_err());
    let sink_side: Arc<dyn FrameSink> = sink.source.clone();
    assert!(sink_side.offer(frame(10)).is_err());
    source.request(5);
    assert_eq!(source.pull(&mut drop, &mut |_| false, 5), 0);
    assert!(receiver.received().is_empty());
    assert_eq!(sink.size(), 1);
    assert_eq!(sink.demand(), 0);
}

#[test]
fn completing_during_a_request_leaves_no_demand() {
    let sink = Arc::new(QueueIngestSink::new());
    let completing = sink.clone();
    let receiver = Hooked::on_push(move |_| completing.complete());
    sink.delegate().add_downstream(receiver.clone());
    offer(&sink, [1, 2]);
    sink.delegate().request(5);
    assert_eq!(receiver.inner.received(), [1]);
    assert_eq!(receiver.completions(), 1);
    assert_eq!(sink.demand(), 0);
    assert_eq!(sink.size(), 1);
    assert!(sink.is_complete());
}

#[test]
fn completing_during_a_pull_stops_it() {
    let (sink, source, receiver) = attached();
    offer(&sink, [1, 2, 3]);
    let mut pulled = Vec::new();
    let count = source.pull(
        &mut |frame| {
            pulled.push(frame.header().id_hash());
            sink.complete();
        },
        &mut |_| false,
        3,
    );
    assert_eq!(count, 1);
    assert_eq!(pulled, [1]);
    assert!(receiver.is_completed());
    assert_eq!(sink.size(), 2);
}

#[test]
fn clearing_drops_every_queued_frame_plainly() {
    let (sink, source, receiver) = attached();
    let counts = Arc::new(LifecycleCounts::default());
    for id in 0..3 {
        assert!(sink.offer(LifecycleFrame::new(id, &counts)).is_ok());
    }
    assert!(sink.offer(LifecycleFrame::killed(3, &counts)).is_ok());
    sink.clear();
    assert_eq!(sink.size(), 0);
    counts.assert_plainly_dropped(4);
    source.request(3);
    assert!(receiver.received().is_empty());
    assert!(!sink.is_complete());
}

#[test]
fn seeded_offers_keep_their_order() {
    let sink = QueueIngestSink::with_partitions(NonZeroUsize::new(4).unwrap());
    assert_eq!(sink.partitions(), 4);
    let source = sink.delegate();
    let receiver = TestReceiver::new();
    source.clone().add_downstream(receiver.clone());
    for id in 0..32 {
        assert!(sink.offer_seeded(11, frame(id)).is_ok());
    }
    assert_eq!(sink.size(), 32);
    source.request(u64::MAX);
    assert_eq!(receiver.received(), (0..32).collect::<Vec<_>>());
}

#[test]
fn offers_to_a_partition_keep_their_order() {
    let sink = QueueIngestSink::with_partitions(NonZeroUsize::new(3).unwrap());
    let source = sink.delegate();
    let receiver = TestReceiver::new();
    source.clone().add_downstream(receiver.clone());
    for id in 0..12 {
        assert!(sink.offer_to(2, frame(id)).is_ok());
    }
    source.request(u64::MAX);
    assert_eq!(receiver.received(), (0..12).collect::<Vec<_>>());
}

#[test]
fn random_offers_reach_every_partition_and_all_arrive() {
    let sink = QueueIngestSink::with_partitions(NonZeroUsize::new(4).unwrap());
    let source = sink.delegate();
    let receiver = TestReceiver::new();
    source.clone().add_downstream(receiver.clone());
    offer(&sink, 0..256);
    source.request(u64::MAX);
    let mut received = receiver.received();
    received.sort_unstable();
    assert_eq!(received, (0..256).collect::<Vec<_>>());
}

#[test]
fn offers_to_out_of_range_partitions_return_the_frame_untouched() {
    let sink = QueueIngestSink::with_partitions(NonZeroUsize::new(3).unwrap());
    let source = sink.delegate();
    let receiver = TestReceiver::new();
    source.clone().add_downstream(receiver.clone());
    assert!(sink.offer_to(2, frame(7)).is_ok());

    let counts = Arc::new(LifecycleCounts::default());
    let candidate = LifecycleFrame::new(8, &counts);
    let header = std::ptr::from_ref(candidate.header());
    let candidate = sink.offer_to(3, candidate).unwrap_err();
    let candidate = sink.offer_to(usize::MAX, candidate).unwrap_err();
    assert_eq!(std::ptr::from_ref(candidate.header()), header);
    assert_eq!(candidate.header().id_hash(), 8);
    counts.assert_plainly_dropped(0);
    assert_eq!(sink.size(), 1);
    assert!(receiver.received().is_empty());

    assert!(sink.offer_to(2, candidate).is_ok());
    source.request(2);
    assert_eq!(receiver.received(), [7, 8]);
}

#[test]
fn a_panicking_receiver_does_not_wedge_the_queue() {
    let fail = Arc::new(AtomicBool::new(true));
    let failing = fail.clone();
    let receiver = Hooked::on_push(move |_| {
        if failing.swap(false, Ordering::AcqRel) {
            panic!("receiver failed");
        }
    });
    let sink = QueueIngestSink::new();
    let source = sink.delegate();
    source.clone().add_downstream(receiver.clone());
    offer(&sink, [1, 2, 3]);
    let request = source.clone();
    assert!(panic::catch_unwind(AssertUnwindSafe(|| request.request(1))).is_err());
    source.request(2);
    assert_eq!(receiver.inner.received(), [1, 2, 3]);
    let panicking = source.clone();
    offer(&sink, [4]);
    assert!(
        panic::catch_unwind(AssertUnwindSafe(|| {
            panicking.pull(&mut |_| panic!("consumer failed"), &mut |_| false, 1)
        }))
        .is_err()
    );
    offer(&sink, [5]);
    source.request(1);
    assert_eq!(receiver.inner.received(), [1, 2, 3, 5]);
}

#[test]
fn concurrent_publishers_and_requesters_deliver_every_frame_once() {
    const PUBLISHERS: u64 = if cfg!(miri) { 2 } else { 4 };
    const EACH: u64 = if cfg!(miri) { 12 } else { 2_000 };
    let sink = QueueIngestSink::with_partitions(NonZeroUsize::new(2).unwrap());
    let source = sink.delegate();
    let receiver = TestReceiver::new();
    source.clone().add_downstream(receiver.clone());
    thread::scope(|scope| {
        for publisher in 0..PUBLISHERS {
            let sink = &sink;
            scope.spawn(move || {
                for id in 0..EACH {
                    assert!(
                        sink.offer_seeded(publisher, frame(publisher * EACH + id))
                            .is_ok()
                    );
                }
            });
        }
        for _ in 0..2 {
            let source = source.clone();
            let receiver = &receiver;
            scope.spawn(move || {
                let deadline = Instant::now() + PATIENCE;
                while receiver.received.lock().unwrap().len() < (PUBLISHERS * EACH) as usize
                    && Instant::now() < deadline
                {
                    source.request(64);
                    thread::yield_now();
                }
            });
        }
    });
    let received = receiver.received();
    for publisher in 0..PUBLISHERS {
        let own: Vec<_> = received
            .iter()
            .copied()
            .filter(|id| id / EACH == publisher)
            .collect();
        assert_eq!(
            own,
            (publisher * EACH..(publisher + 1) * EACH).collect::<Vec<_>>()
        );
    }
    assert_eq!(sink.size(), 0);
}

#[test]
fn an_attached_receiver_hears_of_completion_exactly_once() {
    let sink = QueueIngestSink::new();
    let source = sink.delegate();
    let receiver = Arc::new(Hooked::default());
    source.clone().add_downstream(receiver.clone());
    sink.complete();
    source.complete();
    sink.complete();
    assert_eq!(receiver.completions(), 1);
}

#[test]
fn request_without_a_receiver_banks_nothing() {
    let sink = QueueIngestSink::new();
    sink.delegate().request(5);
    assert_eq!(sink.demand(), 0);
    offer(&sink, [1]);
    let receiver = TestReceiver::new();
    sink.delegate().add_downstream(receiver.clone());
    assert!(
        receiver.received().is_empty(),
        "the early request is not remembered"
    );
}

#[test]
fn demand_saturates_and_floors_at_zero() {
    let sink = QueueIngestSink::new();
    let source = &sink.source;
    let high_bit = 1_u64 << 63;
    assert_eq!(source.add_demand(high_bit - 1), high_bit - 1);
    assert_eq!(source.add_demand(1), high_bit);
    assert_eq!(sink.demand(), high_bit);
    assert_eq!(demand::adjust::<false>(&source.demand, 1), high_bit - 1);
    assert_eq!(source.add_demand(u64::MAX), u64::MAX);
    assert_eq!(sink.demand(), u64::MAX);
    assert_eq!(source.add_demand(u64::MAX), u64::MAX);
    assert_eq!(source.add_demand(1), u64::MAX);
    assert_eq!(demand::adjust::<false>(&source.demand, u64::MAX), 0);
    assert_eq!(demand::adjust::<false>(&source.demand, 7), 0);
    assert_eq!(source.add_demand(3), 3);
    assert_eq!(demand::adjust::<false>(&source.demand, 1), 2);
    assert_eq!(sink.demand(), 2);
}

#[test]
fn complete_before_attach_tells_the_late_receiver_once() {
    let sink = QueueIngestSink::new();
    sink.complete();
    let receiver = Arc::new(Hooked::default());
    sink.delegate().add_downstream(receiver.clone());
    sink.complete();
    assert_eq!(receiver.completions(), 1);
}

#[test]
fn a_request_while_a_pull_holds_the_queue_is_delivered_by_the_next_request_not_by_the_pull() {
    use std::sync::Barrier;
    let (sink, source, receiver) = attached();
    offer(&sink, 0..5);
    let inside = Barrier::new(2);
    let release = Barrier::new(2);
    thread::scope(|scope| {
        let puller = {
            let source = source.clone();
            let (inside, release) = (&inside, &release);
            scope.spawn(move || {
                source.pull(
                    &mut |_frame| {
                        inside.wait();
                        release.wait();
                    },
                    &mut |_| false,
                    1,
                )
            })
        };
        inside.wait();
        source.request(4);
        assert!(
            receiver.received().is_empty(),
            "the request did not wait for the pull, and delivered nothing yet"
        );
        assert_eq!(sink.demand(), 4, "the refused request banked its demand");
        release.wait();
        assert_eq!(puller.join().unwrap(), 1);
    });
    assert!(
        receiver.received().is_empty(),
        "the pull pushed nothing as it let go: a pull never pushes"
    );
    assert_eq!(sink.demand(), 4, "the refused request's demand is kept");
    assert_eq!(sink.size(), 4);
    // The next request serves the wakeup: it delivers within the demand banked (4, and its own 1).
    source.request(1);
    assert_eq!(receiver.received().len(), 4);
    assert_eq!(sink.demand(), 1);
    assert_eq!(sink.size(), 0);
}

#[test]
fn request_pushes_no_more_than_the_banked_demand() {
    let (sink, source, receiver) = attached();
    offer(&sink, 0..10);
    source.request(3);
    assert_eq!(receiver.received(), [0, 1, 2]);
    assert_eq!(sink.demand(), 0);
    source.request(10);
    assert_eq!(receiver.received().len(), 10);
    assert_eq!(sink.demand(), 3);
}

#[test]
fn a_source_driven_only_by_request_delivers_every_frame() {
    const PUBLISHERS: u64 = 4;
    const EACH: u64 = if cfg!(miri) { 10 } else { 250 };
    let (sink, source, receiver) = attached();
    thread::scope(|scope| {
        for publisher in 0..PUBLISHERS {
            let sink = &sink;
            scope.spawn(move || {
                for id in 0..EACH {
                    assert!(sink.offer(frame(publisher * EACH + id)).is_ok());
                }
            });
        }
        let deadline = Instant::now() + PATIENCE;
        while receiver.received.lock().unwrap().len() < (PUBLISHERS * EACH) as usize
            && Instant::now() < deadline
        {
            source.request(1);
            thread::yield_now();
        }
    });
    let mut received = receiver.received();
    received.sort_unstable();
    assert_eq!(received, (0..PUBLISHERS * EACH).collect::<Vec<_>>());
}

/// An owner that discards what is queued after the source closes, as a killed runner does.
struct Discarding;

impl Owner for Discarding {
    fn complete(&self, source: &QueueSource) {
        source.close();
        source.discard_queued(drop);
    }

    fn drain_finished(&self, source: &QueueSource) {
        if source.is_complete() {
            source.discard_queued(drop);
        }
    }
}

type ClaimHook = Box<dyn FnOnce()>;

thread_local! {
    static REQUEST_CLAIM_HOOKS: std::cell::RefCell<Option<(ClaimHook, ClaimHook)>> =
        const { std::cell::RefCell::new(None) };
}

pub(super) fn before_request_claim() -> Option<ClaimHook> {
    let (before, after) = REQUEST_CLAIM_HOOKS.with(|hooks| hooks.take())?;
    before();
    Some(after)
}

#[test]
fn cancellation_releases_frames_when_a_claim_finds_the_request_already_served() {
    let counts = Arc::new(LifecycleCounts::default());
    let dropped = Arc::new(std::sync::Mutex::new(Vec::new()));
    let source = QueueSource::new(NonZeroUsize::MIN, 64, Ending::Gracefully);
    let owner: Arc<dyn Owner> = Arc::new(Discarding);
    source.set_owner(Arc::downgrade(&owner));
    let receiver = TestReceiver::new();
    source.clone().add_downstream(receiver.clone());
    for id in 0..3 {
        assert!(
            source
                .offer(LifecycleFrame::with_dropped_ids(id, &counts, &dropped))
                .is_ok()
        );
    }
    let earlier = source.clone();
    let held = source.clone();
    let cancelling = owner.clone();
    REQUEST_CLAIM_HOOKS.with(|hooks| {
        hooks.replace(Some((
            Box::new(move || earlier.drain_requests(false)),
            Box::new(move || {
                cancelling.complete(&held);
                assert_eq!(
                    held.size(),
                    2,
                    "cancellation must leave the claim to its holder"
                );
            }),
        )));
    });

    source.request_direct(1);

    assert_eq!(receiver.received(), [0]);
    assert_eq!(source.size(), 0);
    assert_eq!(*dropped.lock().unwrap(), [0, 1, 2]);
    counts.assert_plainly_dropped(3);
}

thread_local! {
    static BEFORE_OFFER: std::cell::RefCell<Option<ClaimHook>> =
        const { std::cell::RefCell::new(None) };
    static VISIBLE_PREFIX: std::cell::Cell<Option<u64>> = const { std::cell::Cell::new(None) };
}

#[test]
fn a_panic_before_reservation_leaves_the_queue_open_and_empty() {
    let source = QueueSource::new(NonZeroUsize::MIN, 4, Ending::Gracefully);
    before_offer(|| panic!("stop before reservation"));
    let stopped = panic::catch_unwind(AssertUnwindSafe(|| source.offer(frame(1))));
    assert!(stopped.is_err());
    assert_eq!(source.entries.count(), 0);
    assert_eq!(source.size(), 0);
    assert!(source.offer(frame(2)).is_ok());
    assert_eq!(source.entries.count(), 1);
    assert_eq!(source.size(), 1);
}

pub(in crate::ingest) fn before_offer(hook: impl FnOnce() + 'static) {
    BEFORE_OFFER.with(|slot| slot.replace(Some(Box::new(hook))));
}

pub(super) fn run_before_offer_hook() {
    if let Some(hook) = BEFORE_OFFER.with(|slot| slot.take()) {
        hook();
    }
}

pub(in crate::ingest) fn with_unpublished_front(visible_prefix: u64, run: impl FnOnce()) {
    struct Restore;
    impl Drop for Restore {
        fn drop(&mut self) {
            VISIBLE_PREFIX.with(|limit| limit.set(None));
        }
    }

    VISIBLE_PREFIX.with(|limit| limit.set(Some(visible_prefix)));
    let _restore = Restore;
    run();
}

pub(super) fn discard_visible_prefix() -> Option<u64> {
    VISIBLE_PREFIX.with(|limit| {
        let visible = limit.get()?;
        assert_ne!(
            visible, 0,
            "discard retried an unpublished front without a publication"
        );
        limit.set(Some(0));
        Some(visible)
    })
}

/// An owner whose kill is under way: once `killing` is set, the tail of every drain discards what is queued, as a
/// runner's does between its kill switch and the close that completes the downstream.
struct Killing(std::sync::atomic::AtomicBool);

impl Owner for Killing {
    fn complete(&self, source: &QueueSource) {
        source.close();
    }

    fn drain_finished(&self, source: &QueueSource) {
        if self.0.load(Ordering::SeqCst) {
            source.discard_queued(drop);
        }
    }
}

#[test]
fn a_discard_from_the_tail_of_a_pull_during_a_kill_serves_no_request() {
    let source = QueueSource::new(NonZeroUsize::MIN, 64, Ending::Gracefully);
    let owner = Arc::new(Killing(std::sync::atomic::AtomicBool::new(false)));
    let as_owner: Arc<dyn Owner> = owner.clone();
    source.set_owner(Arc::downgrade(&as_owner));
    let receiver = TestReceiver::new();
    source.clone().add_downstream(receiver.clone());
    for id in 1..=3 {
        assert!(source.offer(frame(id)).is_ok());
    }
    let inner = source.clone();
    let pulled = source.pull(
        &mut |_frame| {
            // The queue is held: the request banks its demand and leaves its wakeup. The kill switch is set while the
            // pull is inside, so the tail of this pull runs the owner's discard.
            inner.request(1);
            owner.0.store(true, Ordering::SeqCst);
        },
        &mut |frame| frame.header().id_hash() == 2,
        3,
    );
    assert_eq!(pulled, 1);
    assert_eq!(
        source.size(),
        0,
        "the kill's discard from the tail of the pull cancelled the frames left in the queue"
    );
    assert!(
        receiver.received().is_empty(),
        "nothing was pushed from the pull"
    );
    // Only a request takes the wakeup (the swap in `drain_requests`): the discard used to take it, and to push what
    // was queued behind its last emptiness check, from inside the pull. The kill completes the downstream right
    // after, so a request left pending is not lost.
    assert!(
        source.request_pending.exchange(false).0,
        "the discard left the wakeup for the next request"
    );
    assert_eq!(source.demand(), 1, "and its banked demand");
}

#[test]
fn concurrent_publications_behind_a_held_cancellation_drain_are_discarded_once() {
    let counts = Arc::new(LifecycleCounts::default());
    let dropped = Arc::new(std::sync::Mutex::new(Vec::new()));
    let source = QueueSource::new(NonZeroUsize::new(3).unwrap(), 64, Ending::Gracefully);
    let owner: Arc<dyn Owner> = Arc::new(Discarding);
    source.set_owner(Arc::downgrade(&owner));
    let frame = |id| LifecycleFrame::with_dropped_ids(id, &counts, &dropped);

    assert!(source.offer_to(2, frame(2)).is_ok());
    thread::scope(|scope| {
        let guard = std::time::Duration::from_secs(10);
        let (admitted, admitted_rx) = std::sync::mpsc::channel();
        let (published, published_rx) = std::sync::mpsc::channel();
        let (resumes, publishers): (Vec<_>, Vec<_>) = (0..2)
            .map(|partition| {
                let (resume, resume_rx) = std::sync::mpsc::channel();
                let admitted = admitted.clone();
                let published = published.clone();
                let pending = frame(partition as u64);
                let queue = &source;
                let publisher = scope.spawn(move || {
                    before_offer(move || {
                        admitted.send(()).unwrap();
                        resume_rx
                            .recv_timeout(guard)
                            .expect("the cancellation drain did not reach the last partition");
                    });
                    queue.offer_to(partition, pending).unwrap();
                    published.send(()).unwrap();
                });
                (resume, publisher)
            })
            .unzip();
        for _ in 0..2 {
            admitted_rx
                .recv_timeout(guard)
                .expect("a publisher did not enter before close");
        }
        source.close();
        let mut resumes = Some(resumes);
        source.discard_queued(|frame| {
            if frame.header().id_hash() == 2 {
                // Both publishers fill partitions that this drain has already passed.
                for resume in resumes.take().unwrap() {
                    resume.send(()).unwrap();
                }
                for _ in 0..2 {
                    published_rx
                        .recv_timeout(guard)
                        .expect("a publisher did not return while the drain held the queue");
                }
            }
            drop(frame);
        });
        for publisher in publishers {
            publisher.join().unwrap();
        }
    });
    let mut ids = dropped.lock().unwrap().clone();
    ids.sort_unstable();
    assert_eq!(ids, [0, 1, 2]);
    counts.assert_plainly_dropped(3);
    assert_eq!(source.size(), 0);
}

#[test]
fn a_publish_after_close_is_discarded_by_someone() {
    const PUBLISHERS: u64 = 4;
    const EACH: u64 = if cfg!(miri) { 5 } else { 500 };
    for round in 0..if cfg!(miri) { 2 } else { 50 } {
        let counts = Arc::new(LifecycleCounts::default());
        let dropped = Arc::new(std::sync::Mutex::new(Vec::new()));
        let source = QueueSource::new(NonZeroUsize::MIN, 64, Ending::Gracefully);
        let owner: Arc<dyn Owner> = Arc::new(Discarding);
        source.set_owner(Arc::downgrade(&owner));
        let receiver = TestReceiver::new();
        source.clone().add_downstream(receiver.clone());
        thread::scope(|scope| {
            for publisher in 0..PUBLISHERS {
                let (source, counts, dropped) = (&source, &counts, &dropped);
                scope.spawn(move || {
                    for id in 0..EACH {
                        let frame = LifecycleFrame::with_dropped_ids(
                            publisher * EACH + id,
                            counts,
                            dropped,
                        );
                        let _ = source.offer(frame);
                    }
                });
            }
            let puller = {
                let source = source.clone();
                scope.spawn(move || {
                    for _ in 0..EACH {
                        source.pull(&mut drop, &mut |_| false, 8);
                        thread::yield_now();
                    }
                })
            };
            thread::yield_now();
            owner.complete(&source);
            puller.join().unwrap();
        });
        let mut ids = dropped.lock().unwrap().clone();
        ids.sort_unstable();
        assert_eq!(
            ids,
            (0..PUBLISHERS * EACH).collect::<Vec<_>>(),
            "round {round}: every frame dropped plainly exactly once"
        );
        counts.assert_plainly_dropped((PUBLISHERS * EACH) as usize);
        assert_eq!(source.size(), 0, "round {round}: none left queued");
    }
}

#[test]
fn frames_queued_when_the_source_drops_are_dropped_plainly() {
    let counts = Arc::new(LifecycleCounts::default());
    let dropped = Arc::new(std::sync::Mutex::new(Vec::new()));
    let sink = QueueIngestSink::new();
    for id in 0..10 {
        assert!(
            sink.offer(LifecycleFrame::with_dropped_ids(id, &counts, &dropped))
                .is_ok()
        );
    }
    sink.complete();
    assert_eq!(
        counts.snapshot(),
        (0, 0, 0, 0, 0),
        "a complete sink keeps its queue"
    );
    drop(sink);
    let mut ids = dropped.lock().unwrap().clone();
    ids.sort_unstable();
    assert_eq!(ids, (0..10).collect::<Vec<_>>());
    counts.assert_plainly_dropped(10);
}

#[test]
fn clear_racing_a_pull_discards_every_frame_once() {
    const FRAMES: u64 = if cfg!(miri) { 30 } else { 1_000 };
    for _ in 0..if cfg!(miri) { 2 } else { 20 } {
        let sink = QueueIngestSink::new();
        let source = sink.delegate();
        let receiver = TestReceiver::new();
        source.clone().add_downstream(receiver.clone());
        let counts = Arc::new(LifecycleCounts::default());
        let dropped = Arc::new(std::sync::Mutex::new(Vec::new()));
        for id in 0..FRAMES {
            assert!(
                sink.offer(LifecycleFrame::with_dropped_ids(id, &counts, &dropped))
                    .is_ok()
            );
        }
        let delivered = std::sync::Mutex::new(Vec::<FrameBox>::new());
        thread::scope(|scope| {
            let puller = {
                let (source, delivered) = (source.clone(), &delivered);
                scope.spawn(move || {
                    while source.pull(
                        &mut |frame| {
                            delivered.lock().unwrap().push(frame);
                        },
                        &mut |_| false,
                        1,
                    ) > 0
                    {}
                })
            };
            thread::yield_now();
            sink.clear();
            puller.join().unwrap();
        });
        // A clear that found the pull holding the queue is answered by the pull; one more pull
        // (any call that lets go of the queue) is not needed.
        assert_eq!(sink.size(), 0, "nothing left queued");
        let delivered = delivered.into_inner().unwrap();
        let mut ids: Vec<u64> = dropped
            .lock()
            .unwrap()
            .iter()
            .copied()
            .chain(delivered.iter().map(|frame| frame.header().id_hash()))
            .collect();
        ids.sort_unstable();
        assert_eq!(
            ids,
            (0..FRAMES).collect::<Vec<_>>(),
            "every frame delivered or dropped plainly, exactly once"
        );
        let cleared = dropped.lock().unwrap().len();
        counts.assert_plainly_dropped(cleared);
        drop(delivered);
        counts.assert_plainly_dropped(FRAMES as usize);
    }
}

/// A frame whose drop waits for the test: it reports that it is inside, then waits to go on.
struct SlowDrop {
    gate: Arc<(std::sync::Barrier, std::sync::Barrier)>,
}

impl crate::frames::Frame for SlowDrop {}

impl Drop for SlowDrop {
    fn drop(&mut self) {
        self.gate.0.wait();
        self.gate.1.wait();
    }
}

#[test]
fn a_request_refused_by_a_clear_holder_is_served() {
    use std::sync::Barrier;
    let sink = QueueIngestSink::with_partitions(NonZeroUsize::new(2).unwrap());
    let source = sink.delegate();
    let receiver = TestReceiver::new();
    source.clone().add_downstream(receiver.clone());
    let gate = Arc::new((Barrier::new(2), Barrier::new(2)));
    // The slow frame sits in the last partition, so the clear is inside its drop after it has
    // visited the first one.
    let slow = FrameBox::new(
        crate::frames::FrameHeader::new(100),
        SlowDrop { gate: gate.clone() },
    );
    assert!(sink.offer_to(1, slow).is_ok());
    thread::scope(|scope| {
        let clearing = scope.spawn(|| sink.clear());
        gate.0.wait();
        // The clear holds the queue and has passed partition 0: this frame is behind it.
        assert!(sink.offer_to(0, frame(7)).is_ok());
        source.request(1);
        assert!(receiver.received().is_empty(), "the clear holds the queue");
        gate.1.wait();
        clearing.join().unwrap();
    });
    assert_eq!(
        receiver.received(),
        [7],
        "the clear served the refused request as it let go"
    );
    assert_eq!(sink.size(), 0);
    assert_eq!(sink.demand(), 0);
}

/// A frame whose drop panics.
struct PanicDrop;

impl crate::frames::Frame for PanicDrop {}

impl Drop for PanicDrop {
    fn drop(&mut self) {
        panic!("drop failed");
    }
}

#[test]
fn a_panicking_drop_does_not_stop_the_clear_or_wedge_the_queue() {
    let (sink, source, receiver) = attached();
    let counts = Arc::new(LifecycleCounts::default());
    assert!(
        sink.offer(FrameBox::new(crate::frames::FrameHeader::new(1), PanicDrop))
            .is_ok()
    );
    assert!(sink.offer(LifecycleFrame::new(2, &counts)).is_ok());
    assert!(panic::catch_unwind(AssertUnwindSafe(|| sink.clear())).is_err());
    counts.assert_plainly_dropped(1);
    assert_eq!(sink.size(), 0);
    offer(&sink, [3]);
    source.request(1);
    assert_eq!(receiver.received(), [3], "the queue is not left claimed");
}

#[test]
fn a_panicking_receiver_takes_the_frames_it_was_pushed_off_the_demand() {
    let failing = Arc::new(AtomicBool::new(true));
    let flag = failing.clone();
    let receiver = Hooked::on_push(move |_| {
        if flag.swap(false, Ordering::AcqRel) {
            panic!("receiver failed");
        }
    });
    let sink = QueueIngestSink::new();
    let source = sink.delegate();
    source.clone().add_downstream(receiver.clone());
    offer(&sink, [1, 2]);
    assert!(panic::catch_unwind(AssertUnwindSafe(|| source.request(1))).is_err());
    assert_eq!(
        sink.demand(),
        0,
        "the frame whose push panicked was handed over, so it is off the demand"
    );
    source.request(1);
    assert_eq!(receiver.inner.received(), [1, 2]);
    assert_eq!(
        sink.demand(),
        0,
        "a later holder pushed no more than the demand"
    );
}
