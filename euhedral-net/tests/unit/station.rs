use euhedral_data_structures::sync::Callback;
use std::sync::atomic::AtomicUsize;
use std::time::Duration;

use euhedral_core::frames::{BenchmarkFrame, Failure};
use euhedral_core::generics::{AbstractExecutor, LatticeTerminal};
use euhedral_core::impls::DefaultExecutor;
use euhedral_graph::testing::StepClock;

use super::timeout_tests::CountingCapture;
use super::*;

struct Owner {
    station: Station<Owner>,
    runs: AtomicUsize,
}

impl Owner {
    fn new(clock: Clock) -> Arc<Self> {
        Arc::new_cyclic(|me| Self {
            station: Station::new(me.clone(), clock),
            runs: AtomicUsize::new(0),
        })
    }
}

impl Drive for Owner {
    type Event = u32;

    fn station(&self) -> &Station<Self> {
        &self.station
    }

    fn run(self: &Arc<Self>, _event: u32) {
        self.runs.fetch_add(1, Ordering::AcqRel);
    }
}

impl LatticeSource for Owner {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        self.station.add_downstream(self.clone(), downstream);
    }

    fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        self.station.pull(consumer, stop, demand)
    }

    fn request(&self, demand: u64) {
        self.station.request(demand);
    }

    fn complete(&self) {
        self.station.complete();
    }

    fn is_complete(&self) -> bool {
        self.station.is_complete()
    }

    fn on_complete(&self, callback: Callback) -> Result<(), Callback> {
        self.station.on_complete(callback)
    }
}

struct Capture {
    producer: Producer<FrameBox, Multi>,
}

impl LatticeTerminal for Capture {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for Capture {
    fn push(&self, frame: FrameBox) {
        let _ = self.producer.offer(frame);
    }

    fn on_complete(&self) {}

    fn on_error(&self, _error: Failure) {}
}

fn ordered_frame(id: u64) -> FrameBox {
    BenchmarkFrame::new(id, None).into_box()
}

fn unordered_frame(id: u64, seed: u64) -> FrameBox {
    let mut frame = BenchmarkFrame::new(id, None);
    frame.header_mut().randomize_hash(seed);
    frame.into_box()
}

struct DropCountFrame {
    drops: Arc<AtomicUsize>,
    finalized: Arc<AtomicUsize>,
}

impl Frame for DropCountFrame {
    fn do_finally(frame: TypedFrame<Self>) {
        frame.finalized.fetch_add(1, Ordering::AcqRel);
    }

    fn do_finally_with_error(frame: TypedFrame<Self>, _error: FrameError) {
        frame.finalized.fetch_add(1, Ordering::AcqRel);
    }
}

impl Drop for DropCountFrame {
    fn drop(&mut self) {
        self.drops.fetch_add(1, Ordering::AcqRel);
    }
}

#[test]
fn posts_are_unordered_and_routed_by_hashes_of_their_own() {
    let owner = Owner::new(Clock::wall());
    let first = Post::new(owner.clone(), 1);
    let second = Post::new(owner.clone(), 2);
    assert!(!first.header().is_ordered(), "a post must be unordered");
    assert!(!second.header().is_ordered(), "a post must be unordered");
    assert_ne!(
        first.header().routing_hash(),
        second.header().routing_hash(),
        "two posts must not share a routing hash"
    );
}

#[test]
fn two_stations_spread_key_frame_routing_hashes() {
    const PUSHES: usize = 8;

    let a = Owner::new(Clock::wall());
    let b = Owner::new(Clock::wall());
    let (_, qa_producer, mut rx_a) = MpscQueue::<FrameBox>::with_pool_and_handles(16, 2);
    let (_, qb_producer, mut rx_b) = MpscQueue::<FrameBox>::with_pool_and_handles(16, 2);
    let cap_a = Arc::new(Capture {
        producer: qa_producer,
    });
    let cap_b = Arc::new(Capture {
        producer: qb_producer,
    });
    a.clone().add_downstream(cap_a);
    b.clone().add_downstream(cap_b);

    let mut seq_a = Vec::with_capacity(PUSHES);
    let mut seq_b = Vec::with_capacity(PUSHES);
    let mut id_a = None;
    let mut id_b = None;

    for _ in 0..PUSHES {
        // Running a key frame drains its inbox, so each round has an event of its own.
        a.station.post(1);
        b.station.post(2);
        a.request(1);
        b.request(1);
        let fa = rx_a.poll().expect("station A pushed its key frame");
        let fb = rx_b.poll().expect("station B pushed its key frame");
        assert!(rx_a.poll().is_none());
        assert!(rx_b.poll().is_none());

        assert!(!fa.header().is_ordered(), "key frame must be unordered");
        assert!(!fb.header().is_ordered(), "key frame must be unordered");
        assert_ne!(fa.header().id_hash(), 0);
        assert_ne!(fb.header().id_hash(), 0);
        if let Some(expected) = id_a {
            assert_eq!(fa.header().id_hash(), expected);
        } else {
            id_a = Some(fa.header().id_hash());
        }
        if let Some(expected) = id_b {
            assert_eq!(fb.header().id_hash(), expected);
        } else {
            id_b = Some(fb.header().id_hash());
        }
        seq_a.push(fa.header().routing_hash());
        seq_b.push(fb.header().routing_hash());

        // Running a key frame homes it.
        DefaultExecutor::new().run(fa);
        DefaultExecutor::new().run(fb);
    }

    assert_ne!(
        id_a.unwrap(),
        id_b.unwrap(),
        "distinct stations must not share a key-frame id hash"
    );
    for k in 0..PUSHES {
        assert_ne!(seq_a[k], seq_b[k], "two stations collided on push {k}");
    }
    for k in 1..PUSHES {
        assert_ne!(
            seq_a[k - 1],
            seq_a[k],
            "station A must advance routing hash"
        );
        assert_ne!(
            seq_b[k - 1],
            seq_b[k],
            "station B must advance routing hash"
        );
    }
    let first_xor = seq_a[0] ^ seq_b[0];
    assert!(
        (1..PUSHES).any(|k| (seq_a[k] ^ seq_b[k]) != first_xor),
        "routing hashes across stations must not differ only by a constant XOR"
    );

    // Dropping a key frame without running homes a replacement keeping the station's id hash.
    a.station.post(1);
    a.request(1);
    let dropped = rx_a.poll().expect("station A pushed key frame");
    drop(dropped);
    a.request(1);
    let replacement = rx_a.poll().expect("station A pushed replacement key frame");
    assert_eq!(replacement.header().id_hash(), id_a.unwrap());
    DefaultExecutor::new().run(replacement);
}

#[test]
fn station_pull_drains_until_stop_retains_peeked_and_never_pushes_or_takes_key() {
    let owner = Owner::new(Clock::wall());
    let (_, q_producer, mut rx) = MpscQueue::<FrameBox>::with_pool_and_handles(16, 2);
    let cap = Arc::new(Capture {
        producer: q_producer,
    });
    owner.clone().add_downstream(cap);

    // Post inbox work so Key would run if pull ever touched KeySlot or Drive::run.
    owner.station.post(42);
    assert!(!owner.station.has_ready());

    owner.station.emit(ordered_frame(101)).unwrap();
    owner.station.emit(unordered_frame(102, 7)).unwrap();
    owner.station.emit(ordered_frame(103)).unwrap();
    assert!(owner.station.has_ready());

    // Zero demand is a no-op returning 0.
    let mut pulled = Vec::new();
    assert_eq!(
        owner.pull(
            &mut |f| pulled.push(f.header().id_hash()),
            &mut |_| false,
            0,
        ),
        0
    );
    assert!(pulled.is_empty());

    // Pull drains 101 and stops before 102, keeping 102 in `peeked`.
    let n = owner.pull(
        &mut |f| pulled.push(f.header().id_hash()),
        &mut |f| f.header().id_hash() == 102,
        10,
    );
    assert_eq!(n, 1);
    assert_eq!(pulled, vec![101]);
    assert!(owner.station.has_ready());
    assert!(rx.poll().is_none(), "pull must never push to downstream");
    assert_eq!(
        owner.runs.load(Ordering::Acquire),
        0,
        "pull must never execute Drive::run"
    );

    // KeySlot must still be home (untouched by pull).
    let key = owner
        .station
        .key
        .take()
        .expect("pull must not take KeySlot");
    owner.station.key.home(key);

    // Next pull delivers the retained peeked frame (102) first, then 103.
    let n2 = owner.pull(
        &mut |f| pulled.push(f.header().id_hash()),
        &mut |_| false,
        1,
    );
    assert_eq!(n2, 1);
    assert_eq!(pulled, vec![101, 102]);
    assert!(owner.station.has_ready());

    let n3 = owner.pull(
        &mut |f| pulled.push(f.header().id_hash()),
        &mut |_| false,
        5,
    );
    assert_eq!(n3, 1);
    assert_eq!(pulled, vec![101, 102, 103]);
    assert!(!owner.station.has_ready());
    assert!(rx.poll().is_none(), "pull must never bank demand or push");
    assert_eq!(owner.runs.load(Ordering::Acquire), 0);

    // Completing the station stops further pulls.
    owner.station.emit(ordered_frame(104)).unwrap();
    owner.complete();
    assert_eq!(
        owner.pull(
            &mut |f| pulled.push(f.header().id_hash()),
            &mut |_| false,
            10,
        ),
        0
    );
    assert_eq!(pulled, vec![101, 102, 103]);
}

#[test]
fn station_request_drains_ordered_and_unordered_ready_frames_before_pushing_key() {
    let clock = StepClock::new();
    let owner = Owner::new(Clock::stepped(clock.clone()));
    let (_, q_producer, mut rx) = MpscQueue::<FrameBox>::with_pool_and_handles(16, 2);
    let cap = Arc::new(Capture {
        producer: q_producer,
    });
    owner.clone().add_downstream(cap);

    // Emit ordered 201, unordered 202, ordered 203; pull-stop at 202 so 202 sits in `peeked`.
    owner.station.emit(ordered_frame(201)).unwrap();
    owner.station.emit(unordered_frame(202, 11)).unwrap();
    owner.station.emit(ordered_frame(203)).unwrap();

    let mut pulled = Vec::new();
    assert_eq!(
        owner.pull(
            &mut |f| pulled.push(f.header().id_hash()),
            &mut |f| f.header().id_hash() == 202,
            10,
        ),
        1
    );
    assert_eq!(pulled, vec![201]);

    // Queue an inbox event as well.
    owner.station.post(7);

    // demand == 0 pushes nothing.
    owner.request(0);
    assert!(rx.poll().is_none());

    // demand == 1 drains ONLY the peeked unordered frame (202); Key is not pushed yet.
    owner.request(1);
    let f202 = rx.poll().expect("request(1) pushed peeked frame 202");
    assert_eq!(f202.header().id_hash(), 202);
    assert!(!f202.header().is_ordered());
    assert!(rx.poll().is_none(), "demand 1 must not push 203 or Key");

    // demand == 5 drains ordered 203 and then pushes Key for the pending inbox event.
    owner.request(5);
    let f203 = rx.poll().expect("request(5) pushed queued frame 203");
    assert_eq!(f203.header().id_hash(), 203);
    assert!(f203.header().is_ordered());
    let key_frame = rx.poll().expect("remaining demand > 0 must push Key");
    assert!(!key_frame.header().is_ordered());
    assert!(rx.poll().is_none());
    assert!(!owner.station.has_ready());

    // Running Key runs the posted event and homes Key.
    DefaultExecutor::new().run(key_frame);
    assert_eq!(owner.runs.load(Ordering::Acquire), 1);

    // Timeout due + unordered ready frame: request(2) pushes ready frame then Key.
    let due = owner.station.now() + Duration::from_millis(10);
    let _timer = owner.station.arm(due, |_| 99).ok().unwrap();
    owner.station.emit(unordered_frame(204, 19)).unwrap();
    clock.advance_by(Duration::from_millis(10));

    owner.request(2);
    let f204 = rx.poll().expect("request(2) pushed unordered frame 204");
    assert_eq!(f204.header().id_hash(), 204);
    assert!(!f204.header().is_ordered());
    let timeout_key = rx
        .poll()
        .expect("due timeout with remaining demand pushes Key");
    assert!(rx.poll().is_none());

    DefaultExecutor::new().run(timeout_key);
    assert_eq!(owner.runs.load(Ordering::Acquire), 2);
}

#[test]
fn station_drop_cleans_up_peeked_and_queued_ready_frames_plainly() {
    let drops = Arc::new(AtomicUsize::new(0));
    let finalized = Arc::new(AtomicUsize::new(0));

    let owner = Owner::new(Clock::wall());
    owner
        .station
        .emit(FrameBox::new(
            FrameHeader::new(301),
            DropCountFrame {
                drops: drops.clone(),
                finalized: finalized.clone(),
            },
        ))
        .unwrap();
    owner
        .station
        .emit(FrameBox::new(
            FrameHeader::new(302),
            DropCountFrame {
                drops: drops.clone(),
                finalized: finalized.clone(),
            },
        ))
        .unwrap();

    // Stop immediately on 301 so 301 is held in `peeked` and 302 remains in `ready_tx`/`rx`.
    assert_eq!(owner.pull(&mut |_| {}, &mut |_| true, 1), 0);
    assert_eq!(drops.load(Ordering::Acquire), 0);

    drop(owner);
    assert_eq!(
        drops.load(Ordering::Acquire),
        2,
        "dropping Station must drop both peeked and queued ready frames"
    );
    assert_eq!(
        finalized.load(Ordering::Acquire),
        0,
        "non-core Drop must drop frames plainly without running finalizers"
    );
}

#[test]
fn station_finish_drains_ready_frames_via_pull_and_request_before_completing() {
    // Case 1: finish() with mixed unordered + ordered ready frames and pending inbox work.
    let owner = Owner::new(Clock::wall());
    let (_, q_producer, mut rx) = MpscQueue::<FrameBox>::with_pool_and_handles(16, 2);
    let completes = Arc::new(AtomicUsize::new(0));
    owner.clone().add_downstream(Arc::new(CountingCapture {
        producer: q_producer,
        completes: completes.clone(),
    }));

    owner.station.emit(unordered_frame(401, 3)).unwrap();
    owner.station.emit(ordered_frame(402)).unwrap();
    owner.station.emit(unordered_frame(403, 5)).unwrap();
    // Inbox event must never be scheduled via Key after finish().
    owner.station.post(77);

    owner.station.finish();
    assert!(
        !owner.is_complete(),
        "finish() must not complete while ready frames remain"
    );
    assert_eq!(completes.load(Ordering::Acquire), 0);

    // Emitting after finish() refuses and returns the frame untouched.
    let refused = owner
        .station
        .emit(unordered_frame(404, 9))
        .expect_err("emit after finish() must return Err(frame)");
    assert_eq!(refused.header().id_hash(), 404);
    drop(refused);

    // pull() drains unordered 401 and stops at ordered 402 (retained in peeked).
    let mut pulled = Vec::new();
    let n = owner.pull(
        &mut |f| pulled.push(f.header().id_hash()),
        &mut |f| f.header().is_ordered(),
        10,
    );
    assert_eq!(n, 1);
    assert_eq!(pulled, vec![401]);
    assert!(
        !owner.is_complete(),
        "station must remain live while peeked and queued frames remain"
    );
    assert_eq!(completes.load(Ordering::Acquire), 0);

    // request(1) drains peeked ordered 402 without completing or pushing Key.
    owner.request(1);
    let f402 = rx.poll().expect("request(1) pushed peeked ordered 402");
    assert_eq!(f402.header().id_hash(), 402);
    assert!(f402.header().is_ordered());
    assert!(rx.poll().is_none());
    assert!(!owner.is_complete());
    assert_eq!(completes.load(Ordering::Acquire), 0);

    // request(10) drains final 403, pushes no Key, and completes downstream once.
    owner.request(10);
    let f403 = rx.poll().expect("request(10) pushed final ready frame 403");
    assert_eq!(f403.header().id_hash(), 403);
    assert!(!f403.header().is_ordered());
    assert!(
        rx.poll().is_none(),
        "finish() must prevent Key pushes even with pending inbox events"
    );
    assert_eq!(owner.runs.load(Ordering::Acquire), 0);
    assert!(owner.is_complete());
    assert_eq!(completes.load(Ordering::Acquire), 1);

    // Second finish() is idempotent.
    owner.station.finish();
    assert_eq!(completes.load(Ordering::Acquire), 1);

    // Case 2: pull() draining the final ready frame completes downstream directly.
    let owner2 = Owner::new(Clock::wall());
    let q2 = MpscQueue::<FrameBox>::with_pool(16, 2);
    let completes2 = Arc::new(AtomicUsize::new(0));
    owner2.clone().add_downstream(Arc::new(CountingCapture {
        producer: q2.producer(),
        completes: completes2.clone(),
    }));
    owner2.station.emit(unordered_frame(501, 13)).unwrap();
    owner2.station.finish();
    assert!(!owner2.is_complete());
    assert_eq!(completes2.load(Ordering::Acquire), 0);

    let mut pulled2 = Vec::new();
    assert_eq!(
        owner2.pull(
            &mut |f| pulled2.push(f.header().id_hash()),
            &mut |f| f.header().is_ordered(),
            10,
        ),
        1
    );
    assert_eq!(pulled2, vec![501]);
    assert!(
        owner2.is_complete(),
        "pull() draining the final ready frame after finish() must complete downstream"
    );
    assert_eq!(completes2.load(Ordering::Acquire), 1);

    // Case 3: finish() on an already-empty ready queue completes immediately.
    let owner3 = Owner::new(Clock::wall());
    let q3 = MpscQueue::<FrameBox>::with_pool(16, 2);
    let completes3 = Arc::new(AtomicUsize::new(0));
    owner3.clone().add_downstream(Arc::new(CountingCapture {
        producer: q3.producer(),
        completes: completes3.clone(),
    }));
    owner3.station.finish();
    assert!(owner3.is_complete());
    assert_eq!(completes3.load(Ordering::Acquire), 1);
}

struct FinishOnFirstOwner {
    station: Station<FinishOnFirstOwner>,
    seen: SourceCell<Vec<u32>>,
}

impl FinishOnFirstOwner {
    fn new(clock: Clock) -> Arc<Self> {
        Arc::new_cyclic(|me| Self {
            station: Station::new(me.clone(), clock),
            seen: SourceCell::new(Vec::new()),
        })
    }
}

impl Drive for FinishOnFirstOwner {
    type Event = u32;

    fn station(&self) -> &Station<Self> {
        &self.station
    }

    fn run(self: &Arc<Self>, event: u32) {
        self.seen.enter().push(event);
        if event == 1 {
            self.station.finish();
        }
    }
}

impl LatticeSource for FinishOnFirstOwner {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        self.station.add_downstream(self.clone(), downstream);
    }

    fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        self.station.pull(consumer, stop, demand)
    }

    fn request(&self, demand: u64) {
        self.station.request(demand);
    }

    fn complete(&self) {
        self.station.complete();
    }

    fn is_complete(&self) -> bool {
        self.station.is_complete()
    }
}

#[test]
fn key_execute_checks_finishing_before_popping_next_event() {
    // Case 1: station enters finishing before an already-dispatched Key executes.
    let owner = Owner::new(Clock::wall());
    let q = MpscQueue::<FrameBox>::with_pool(16, 2);
    let Some(mut rx) = q.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    owner.clone().add_downstream(Arc::new(Capture {
        producer: q.producer(),
    }));
    owner.station.post(10);
    owner.station.post(20);
    owner.request(1);
    let key_frame = rx.poll().expect("request(1) pushed key frame");

    owner.station.finish();
    DefaultExecutor::new().run(key_frame);

    assert_eq!(owner.runs.load(Ordering::Acquire), 0);
    let mut inbox = owner.station.inbox.enter();
    assert_eq!(
        inbox.events.poll(),
        Some(10),
        "finishing before Key::execute must not pop or discard the first queued event"
    );
    assert_eq!(inbox.events.poll(), Some(20));
    assert_eq!(inbox.events.poll(), None);
    drop(inbox);

    // Case 2: owner.run(1) calls finish() while event 2 is still queued.
    let owner2 = FinishOnFirstOwner::new(Clock::wall());
    let q2 = MpscQueue::<FrameBox>::with_pool(16, 2);
    let Some(mut rx2) = q2.try_consumer() else {
        panic!("expected the test consumer to be available");
    };
    owner2.clone().add_downstream(Arc::new(Capture {
        producer: q2.producer(),
    }));
    owner2.station.post(1);
    owner2.station.post(2);
    owner2.request(1);
    let key_frame2 = rx2.poll().expect("request(1) pushed key frame");

    DefaultExecutor::new().run(key_frame2);

    assert_eq!(*owner2.seen.enter(), vec![1]);
    let mut inbox2 = owner2.station.inbox.enter();
    assert_eq!(
        inbox2.events.poll(),
        Some(2),
        "finishing during Drive::run must not pop or discard the following queued event"
    );
    assert_eq!(inbox2.events.poll(), None);
}

#[test]
fn station_fires_on_complete_once_and_at_once_when_registered_late() {
    let owner = Owner::new(Clock::wall());
    let fired = Arc::new(AtomicUsize::new(0));
    let count = |fired: &Arc<AtomicUsize>| {
        let fired = fired.clone();
        Box::new(move || {
            fired.fetch_add(1, Ordering::SeqCst);
        }) as Box<dyn FnOnce() + Send>
    };
    assert!(owner.on_complete(count(&fired)).is_ok());
    assert_eq!(fired.load(Ordering::SeqCst), 0, "not before the completion");
    owner.complete();
    owner.complete();
    assert_eq!(fired.load(Ordering::SeqCst), 1, "once");
    assert!(owner.on_complete(count(&fired)).is_ok());
    assert_eq!(fired.load(Ordering::SeqCst), 2, "registered after: at once");
}

impl<T: Drive> Station<T> {
    pub(crate) fn take_pending_test_event(&self) -> Option<T::Event> {
        self.inbox.enter().events.poll()
    }
}

#[test]
fn closing_a_ready_queue_disposes_a_frame_published_after_the_last_poll() {
    let queue = ReadyQueue::new();
    assert!(queue.entries.enter());
    queue.close_now();

    let mut closer = queue.frames.enter();
    assert!(closer.rx.poll().is_none());
    assert!(queue.tx.offer(ordered_frame(7)).is_ok());
    queue.discard_items(&mut |_| panic!("publisher cannot claim the closer's consumer"));

    let mut discarded = Vec::new();
    if queue.release_discard_claim(closer) {
        queue.discard_items(&mut |frame| discarded.push(frame.header().id_hash()));
    }

    assert_eq!(discarded, [7]);
    assert_eq!(queue.entries.count(), 0);
}

#[test]
fn a_closed_admission_gate_returns_the_original_frame_without_changing_the_count() {
    let queue = ReadyQueue::new();
    assert!(queue.offer(ordered_frame(1)).is_ok());
    // The gate can close after an offer reads the fast finishing flag.
    queue.entries.close();

    let drops = Arc::new(AtomicUsize::new(0));
    let finalized = Arc::new(AtomicUsize::new(0));
    let frame = FrameBox::new(
        FrameHeader::new(7),
        DropCountFrame {
            drops: drops.clone(),
            finalized: finalized.clone(),
        },
    );
    let original = std::ptr::from_ref(frame.downcast_ref::<DropCountFrame>().unwrap());
    let count = queue.entries.count();

    let returned = queue.offer(frame).expect_err("admission gate is closed");

    assert_eq!(
        std::ptr::from_ref(returned.downcast_ref::<DropCountFrame>().unwrap()),
        original
    );
    assert_eq!(returned.header().id_hash(), 7);
    assert!(returned.is_alive());
    assert_eq!(drops.load(Ordering::Relaxed), 0);
    assert_eq!(finalized.load(Ordering::Relaxed), 0);
    assert_eq!(queue.entries.count(), count);
}
