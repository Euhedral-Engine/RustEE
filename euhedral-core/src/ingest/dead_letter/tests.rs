use super::*;
use crate::flow_control::RoutingPolicy;
use crate::frames::{Failure, Frame, FrameHeader};
use crate::generics::{AbstractExecutor, LatticeTerminal};
use crate::impls::DefaultExecutor;
use std::sync::atomic::{AtomicUsize, fence};
use std::thread;
use std::time::{Duration, Instant};

/// Ceiling for the sender-thread test; a pass never gets near it.
const HANG_DEADLINE: Duration = Duration::from_secs(60);

/// What happened to the probe frames that share it.
#[derive(Default)]
struct Counts {
    executed: AtomicUsize,
    finalized: AtomicUsize,
    failed: AtomicUsize,
    recycled: AtomicUsize,
    dropped: AtomicUsize,
}

impl Counts {
    fn get(counter: &AtomicUsize) -> usize {
        counter.load(Ordering::SeqCst)
    }

    /// No lifecycle method ran on any probe.
    fn assert_untouched(&self) {
        assert_eq!(Self::get(&self.executed), 0, "execute ran on a dead letter");
        assert_eq!(
            Self::get(&self.finalized),
            0,
            "do_finally ran on a dead letter"
        );
        assert_eq!(
            Self::get(&self.failed),
            0,
            "do_finally_with_error ran on a dead letter"
        );
        assert_eq!(Self::get(&self.recycled), 0, "recycle ran on a dead letter");
    }
}

struct Probe {
    id: u64,
    counts: Arc<Counts>,
}

impl Frame for Probe {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.counts.executed.fetch_add(1, Ordering::SeqCst);
        Ok(())
    }

    fn do_finally(frame: TypedFrame<Self>) {
        frame.counts.finalized.fetch_add(1, Ordering::SeqCst);
    }

    fn do_finally_with_error(frame: TypedFrame<Self>, _error: FrameError) {
        frame.counts.failed.fetch_add(1, Ordering::SeqCst);
    }

    fn recycle(frame: TypedFrame<Self>) {
        frame.counts.recycled.fetch_add(1, Ordering::SeqCst);
    }
}

impl Drop for Probe {
    fn drop(&mut self) {
        self.counts.dropped.fetch_add(1, Ordering::SeqCst);
    }
}

fn probe(id: u64, counts: &Arc<Counts>) -> FrameBox {
    FrameBox::new(
        FrameHeader::new(id),
        Probe {
            id,
            counts: counts.clone(),
        },
    )
}

fn killable_probe(id: u64, counts: &Arc<Counts>, switch: &Arc<AtomicBool>) -> FrameBox {
    FrameBox::new(
        FrameHeader::with_kill_switch(id, Some(switch.clone())),
        Probe {
            id,
            counts: counts.clone(),
        },
    )
}

/// What the handler saw.
struct Seen {
    calls: AtomicUsize,
    per_id: Vec<AtomicUsize>,
    last_reason: AtomicUsize,
}

impl Seen {
    fn new(ids: usize) -> Arc<Self> {
        Arc::new(Self {
            calls: AtomicUsize::new(0),
            per_id: (0..ids).map(|_| AtomicUsize::new(0)).collect(),
            last_reason: AtomicUsize::new(0),
        })
    }

    fn calls(&self) -> usize {
        self.calls.load(Ordering::SeqCst)
    }

    fn last_reason(&self) -> usize {
        self.last_reason.load(Ordering::SeqCst)
    }
}

fn reason_code(reason: DeadLetterReason) -> usize {
    match reason {
        DeadLetterReason::SourceDropped => 1,
        DeadLetterReason::SourceCompleted => 2,
        DeadLetterReason::QueryPanicked => 3,
    }
}

fn recording_queue(
    seen: &Arc<Seen>,
    settings: DeadLetterSettings,
) -> (Arc<DeadLetterQueue>, DeadLetterHandle) {
    let seen = seen.clone();
    DeadLetterQueue::with_settings(
        move |frame, reason| {
            let probe = frame.downcast_ref::<Probe>().expect("a probe");
            seen.per_id[probe.id as usize].fetch_add(1, Ordering::SeqCst);
            seen.last_reason
                .store(reason_code(reason), Ordering::SeqCst);
            seen.calls.fetch_add(1, Ordering::SeqCst);
        },
        settings,
    )
    .expect("valid settings")
}

fn small_settings() -> DeadLetterSettings {
    DeadLetterSettings {
        chunk_size: 4,
        pool_capacity: 8,
    }
}

/// The wrappers a worker's `pull` would take.
fn pull_all(source: &DeadLetterQueue) -> Vec<FrameBox> {
    let mut taken = Vec::new();
    source.pull(&mut |frame| taken.push(frame), &mut |_| false, u64::MAX);
    taken
}

/// Runs the frames the way a worker's executor does.
fn run(frames: Vec<FrameBox>) {
    let executor = DefaultExecutor::new();
    for frame in frames {
        executor.run(frame);
    }
}

fn inner_id(wrapper: &FrameBox) -> u64 {
    let wrapper = wrapper
        .downcast_ref::<DeadLetterFrame>()
        .expect("a wrapper");
    let letter = wrapper.letter.as_ref().expect("a letter");
    letter.frame.downcast_ref::<Probe>().expect("a probe").id
}

fn recycle_queue_size(source: &DeadLetterQueue) -> u64 {
    let intake = source.inbox.intake.try_enter().expect("nobody is inside");
    intake.wrappers.recycle_queue_size()
}

#[test]
fn an_alive_frame_reaches_the_handler_once_with_its_reason() {
    let counts = Arc::new(Counts::default());
    let seen = Seen::new(1);
    let (source, handle) = recording_queue(&seen, small_settings());
    handle.send(probe(0, &counts), DeadLetterReason::SourceCompleted);
    assert_eq!(seen.calls(), 0);

    run(pull_all(&source));

    assert_eq!(seen.calls(), 1);
    assert_eq!(seen.per_id[0].load(Ordering::SeqCst), 1);
    assert_eq!(
        seen.last_reason(),
        reason_code(DeadLetterReason::SourceCompleted)
    );
    assert_eq!(Counts::get(&counts.dropped), 1);
    counts.assert_untouched();
}

#[test]
fn a_dead_frame_is_dropped_at_send() {
    let counts = Arc::new(Counts::default());
    let seen = Seen::new(1);
    let (source, handle) = recording_queue(&seen, small_settings());
    let switch = Arc::new(AtomicBool::new(true));
    handle.send(
        killable_probe(0, &counts, &switch),
        DeadLetterReason::SourceDropped,
    );
    assert_eq!(Counts::get(&counts.dropped), 1);
    assert!(pull_all(&source).is_empty());
    assert_eq!(seen.calls(), 0);
    counts.assert_untouched();
}

#[test]
fn a_send_after_completion_is_dropped_plainly() {
    let counts = Arc::new(Counts::default());
    let seen = Seen::new(1);
    let (source, handle) = recording_queue(&seen, small_settings());
    source.complete();
    handle.send(probe(0, &counts), DeadLetterReason::SourceDropped);
    assert_eq!(Counts::get(&counts.dropped), 1);
    assert!(pull_all(&source).is_empty());
    assert_eq!(seen.calls(), 0);
    counts.assert_untouched();
}

#[test]
fn letters_queued_at_completion_are_dropped_plainly() {
    let counts = Arc::new(Counts::default());
    let seen = Seen::new(3);
    let (source, handle) = recording_queue(&seen, small_settings());
    for id in 0..3 {
        handle.send(probe(id, &counts), DeadLetterReason::SourceDropped);
    }
    assert_eq!(Counts::get(&counts.dropped), 0);
    source.complete();
    assert_eq!(Counts::get(&counts.dropped), 3);
    assert!(source.is_complete());
    assert!(pull_all(&source).is_empty());
    assert_eq!(seen.calls(), 0);
    counts.assert_untouched();
}

#[test]
fn letters_queued_when_the_queue_drops_are_dropped_plainly() {
    let counts = Arc::new(Counts::default());
    let seen = Seen::new(3);
    let (source, handle) = recording_queue(&seen, small_settings());
    for id in 0..3 {
        handle.send(probe(id, &counts), DeadLetterReason::SourceDropped);
    }
    drop(source);
    assert_eq!(Counts::get(&counts.dropped), 3);
    handle.send(probe(0, &counts), DeadLetterReason::SourceDropped);
    assert_eq!(Counts::get(&counts.dropped), 4);
    assert_eq!(seen.calls(), 0);
    counts.assert_untouched();
}

#[test]
fn a_wrapper_dispatched_dead_drops_its_frame_and_goes_home() {
    let counts = Arc::new(Counts::default());
    let seen = Seen::new(1);
    let (source, handle) = recording_queue(&seen, small_settings());
    let switch = Arc::new(AtomicBool::new(false));
    handle.send(
        killable_probe(0, &counts, &switch),
        DeadLetterReason::SourceDropped,
    );
    let wrappers = pull_all(&source);
    assert_eq!(wrappers.len(), 1);
    wrappers[0].kill();
    assert!(
        !switch.load(Ordering::SeqCst),
        "killing a wrapper must not kill its frame's job"
    );

    run(wrappers);

    assert_eq!(seen.calls(), 0);
    assert_eq!(Counts::get(&counts.dropped), 1);
    counts.assert_untouched();
    assert_eq!(recycle_queue_size(&source), 1);
}

#[test]
fn a_panicking_handler_drops_its_frame_and_the_wrapper_goes_home() {
    let counts = Arc::new(Counts::default());
    let (source, handle) = DeadLetterQueue::with_settings(
        |_frame, _reason| panic!("the handler fails"),
        small_settings(),
    )
    .expect("valid settings");
    handle.send(probe(0, &counts), DeadLetterReason::QueryPanicked);

    run(pull_all(&source));

    assert_eq!(Counts::get(&counts.dropped), 1);
    counts.assert_untouched();
    assert_eq!(recycle_queue_size(&source), 1);
}

#[test]
fn a_pull_that_stops_leaves_the_letter_for_the_next_visit() {
    let counts = Arc::new(Counts::default());
    let seen = Seen::new(2);
    let (source, handle) = recording_queue(&seen, small_settings());
    handle.send(probe(0, &counts), DeadLetterReason::SourceDropped);
    handle.send(probe(1, &counts), DeadLetterReason::SourceDropped);

    let mut taken = Vec::new();
    assert_eq!(
        source.pull(&mut |frame| taken.push(frame), &mut |_| true, 2),
        0
    );
    assert!(taken.is_empty());
    assert_eq!(Counts::get(&counts.dropped), 0);

    assert_eq!(
        source.pull(&mut |frame| taken.push(frame), &mut |_| false, 1),
        1
    );
    assert_eq!(inner_id(&taken[0]), 0);
    assert_eq!(
        source.pull(&mut |frame| taken.push(frame), &mut |_| false, 5),
        1
    );
    assert_eq!(inner_id(&taken[1]), 1);
    assert_eq!(
        source.pull(&mut |frame| taken.push(frame), &mut |_| false, 0),
        0
    );
    run(taken);
    assert_eq!(seen.calls(), 2);
}

#[test]
fn a_held_letter_is_dropped_at_completion() {
    let counts = Arc::new(Counts::default());
    let seen = Seen::new(1);
    let (source, handle) = recording_queue(&seen, small_settings());
    handle.send(probe(0, &counts), DeadLetterReason::SourceDropped);
    assert_eq!(source.pull(&mut drop, &mut |_| true, 1), 0);
    source.complete();
    assert_eq!(Counts::get(&counts.dropped), 1);
    assert_eq!(seen.calls(), 0);
    counts.assert_untouched();
}

#[test]
fn wrappers_are_recycled_for_the_next_round() {
    let counts = Arc::new(Counts::default());
    let seen = Seen::new(3);
    let (source, handle) = recording_queue(&seen, small_settings());
    for round in 0..2 {
        for id in 0..3 {
            handle.send(probe(id, &counts), DeadLetterReason::SourceDropped);
        }
        let wrappers = pull_all(&source);
        assert_eq!(wrappers.len(), 3);
        let intake = source.inbox.intake.try_enter().expect("nobody is inside");
        if round == 1 {
            assert_eq!(intake.wrappers.total_recycled(), 3);
            assert_eq!(intake.wrappers.recycle_queue_size(), 0);
        }
        drop(intake);
        run(wrappers);
    }
    assert_eq!(seen.calls(), 6);
    assert_eq!(recycle_queue_size(&source), 3);
}

/// Runs each frame it is pushed.
#[derive(Default)]
struct Inline {
    pushed: AtomicUsize,
    completed: AtomicBool,
    hashes: AtomicUsize,
}

impl LatticeTerminal for Inline {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for Inline {
    fn push(&self, frame: FrameBox) {
        self.pushed.fetch_add(1, Ordering::SeqCst);
        self.hashes
            .store(frame.header().routing_hash() as usize, Ordering::SeqCst);
        DefaultExecutor::new().run(frame);
    }

    fn on_complete(&self) {
        self.completed.store(true, Ordering::SeqCst);
    }

    fn on_error(&self, _error: Failure) {}
}

#[test]
fn a_request_pushes_wrappers_downstream_within_its_demand() {
    let counts = Arc::new(Counts::default());
    let seen = Seen::new(3);
    let (source, handle) = recording_queue(&seen, small_settings());
    for id in 0..3 {
        handle.send(probe(id, &counts), DeadLetterReason::SourceDropped);
    }
    source.request(1);
    assert_eq!(seen.calls(), 0, "no downstream is attached yet");

    let receiver = Arc::new(Inline::default());
    source.clone().add_downstream(receiver.clone());
    source.request(0);
    assert_eq!(receiver.pushed.load(Ordering::SeqCst), 0);
    source.request(2);
    assert_eq!(receiver.pushed.load(Ordering::SeqCst), 2);
    assert_eq!(seen.calls(), 2);
    source.request(u64::MAX);
    assert_eq!(seen.calls(), 3);
    assert_eq!(Counts::get(&counts.dropped), 3);
    counts.assert_untouched();

    source.complete();
    assert!(receiver.completed.load(Ordering::SeqCst));
}

#[test]
fn a_wrapper_takes_the_routing_hash_of_its_frame() {
    let counts = Arc::new(Counts::default());
    let seen = Seen::new(1);
    let (source, handle) = recording_queue(&seen, small_settings());
    let mut header = FrameHeader::new(11);
    header.randomize_hash(5);
    let routing_hash = header.routing_hash();
    assert_ne!(routing_hash, header.id_hash());
    let frame = FrameBox::new(
        header,
        Probe {
            id: 0,
            counts: counts.clone(),
        },
    );
    handle.send(frame, DeadLetterReason::SourceDropped);
    let wrappers = pull_all(&source);
    assert_eq!(wrappers[0].header().routing_hash(), routing_hash);
    run(wrappers);
}

#[test]
fn settings_out_of_range_are_refused_with_the_value() {
    let refused = |chunk_size, pool_capacity| {
        DeadLetterQueue::with_settings(
            |_, _| {},
            DeadLetterSettings {
                chunk_size,
                pool_capacity,
            },
        )
        .err()
    };
    assert_eq!(refused(0, 8), Some(DeadLetterSettingsError::ChunkSize(0)));
    assert_eq!(refused(1, 8), Some(DeadLetterSettingsError::ChunkSize(1)));
    let too_big = DeadLetterSettings::MAX_CHUNK_SIZE + 1;
    assert_eq!(
        refused(too_big, 8),
        Some(DeadLetterSettingsError::ChunkSize(too_big))
    );
    assert_eq!(
        refused(4, 0),
        Some(DeadLetterSettingsError::PoolCapacity(0))
    );
    let too_many = DeadLetterSettings::MAX_POOL_CAPACITY + 1;
    assert_eq!(
        refused(4, too_many),
        Some(DeadLetterSettingsError::PoolCapacity(too_many))
    );
    assert_eq!(refused(2, 1), None);
    assert!(
        DeadLetterSettingsError::PoolCapacity(0)
            .to_string()
            .contains('0')
    );
}

#[test]
fn every_frame_from_several_senders_reaches_the_handler_exactly_once() {
    const SENDERS: usize = 3;
    let per_sender: usize = if cfg!(miri) { 12 } else { 1500 };
    let total = SENDERS * per_sender;
    let counts = Arc::new(Counts::default());
    let seen = Seen::new(total);
    let (source, handle) = recording_queue(&seen, small_settings());
    let deadline = Instant::now() + HANG_DEADLINE;

    thread::scope(|scope| {
        for sender in 0..SENDERS {
            let handle = handle.clone();
            let counts = counts.clone();
            scope.spawn(move || {
                for index in 0..per_sender {
                    let id = (sender * per_sender + index) as u64;
                    handle.send(probe(id, &counts), DeadLetterReason::SourceDropped);
                }
            });
        }
        while seen.calls() < total {
            assert!(
                Instant::now() < deadline,
                "the handler never saw all {total} frames: it saw {}",
                seen.calls()
            );
            run(pull_all(&source));
        }
    });

    run(pull_all(&source));
    assert_eq!(seen.calls(), total);
    for (id, count) in seen.per_id.iter().enumerate() {
        assert_eq!(
            count.load(Ordering::SeqCst),
            1,
            "frame {id} was handled other than once"
        );
    }
    assert_eq!(Counts::get(&counts.dropped), total);
    counts.assert_untouched();
}

#[test]
fn a_frame_killed_after_send_never_reaches_the_handler() {
    let counts = Arc::new(Counts::default());
    let seen = Seen::new(2);
    let (source, handle) = recording_queue(&seen, small_settings());
    let switch = Arc::new(AtomicBool::new(false));
    handle.send(
        killable_probe(0, &counts, &switch),
        DeadLetterReason::SourceDropped,
    );
    handle.send(
        killable_probe(1, &counts, &switch),
        DeadLetterReason::SourceDropped,
    );
    let wrappers = pull_all(&source);
    switch.store(true, Ordering::SeqCst);
    run(wrappers);
    assert_eq!(seen.calls(), 0);
    assert_eq!(Counts::get(&counts.dropped), 2);
    counts.assert_untouched();
    assert_eq!(recycle_queue_size(&source), 2);
}

#[test]
fn a_reused_wrapper_is_rebuilt_from_its_new_frame() {
    let counts = Arc::new(Counts::default());
    let seen = Seen::new(2);
    let (source, handle) = recording_queue(&seen, small_settings());
    handle.send(probe(0, &counts), DeadLetterReason::SourceDropped);
    let mut wrappers = pull_all(&source);
    wrappers[0]
        .header_mut()
        .set_routing_policy(RoutingPolicy::CacheLocal);
    let cloned_switch = wrappers[0]
        .header()
        .kill_switch()
        .cloned()
        .expect("a switch");
    wrappers[0].kill();
    assert!(cloned_switch.load(Ordering::SeqCst));
    run(wrappers);

    let mut header = FrameHeader::new(1);
    header.set_routing_policy(RoutingPolicy::SocketLocal);
    let frame = FrameBox::new(
        header,
        Probe {
            id: 1,
            counts: counts.clone(),
        },
    );
    handle.send(frame, DeadLetterReason::SourceDropped);
    let wrappers = pull_all(&source);
    assert_eq!(
        wrappers[0].header().routing_policy(),
        RoutingPolicy::SocketLocal
    );
    assert!(wrappers[0].is_alive(), "a reused wrapper starts alive");
    assert!(
        cloned_switch.load(Ordering::SeqCst),
        "reuse must not revive a switch someone cloned"
    );
    run(wrappers);
    assert_eq!(seen.per_id[1].load(Ordering::SeqCst), 1);
}

#[test]
fn a_letter_queued_while_a_worker_is_inside_is_dropped_when_it_leaves() {
    let counts = Arc::new(Counts::default());
    let seen = Seen::new(1);
    let (source, handle) = recording_queue(&seen, small_settings());
    let inside = source.inbox.intake.try_enter().expect("nobody is inside");
    handle.send(probe(0, &counts), DeadLetterReason::SourceDropped);
    source.complete();
    assert_eq!(
        Counts::get(&counts.dropped),
        0,
        "the worker is still inside"
    );
    source.inbox.leave(inside);
    assert_eq!(Counts::get(&counts.dropped), 1);
    assert_eq!(seen.calls(), 0);
    counts.assert_untouched();
}

#[test]
fn a_request_after_completion_drops_what_a_closer_could_not_reach() {
    let counts = Arc::new(Counts::default());
    let seen = Seen::new(1);
    let (source, _handle) = recording_queue(&seen, small_settings());
    // A sender that read `closed == false` offers after `complete` discarded.
    source.complete();
    let _ = source.inbox.producer.offer(DeadLetter {
        frame: probe(0, &counts),
        reason: DeadLetterReason::SourceDropped,
    });
    assert_eq!(Counts::get(&counts.dropped), 0);
    source.request(u64::MAX);
    assert_eq!(Counts::get(&counts.dropped), 1);
    assert_eq!(seen.calls(), 0);
    counts.assert_untouched();
}

#[test]
fn a_send_that_raced_completion_discards_its_own_letter() {
    let counts = Arc::new(Counts::default());
    let seen = Seen::new(1);
    let (source, _handle) = recording_queue(&seen, small_settings());
    // The sender passed its `closed` check, `complete` ran, then the sender offers.
    let inbox = source.inbox.clone();
    source.complete();
    let _ = inbox.producer.offer(DeadLetter {
        frame: probe(0, &counts),
        reason: DeadLetterReason::SourceDropped,
    });
    fence(Ordering::SeqCst);
    inbox.discard_if_closed();
    assert_eq!(Counts::get(&counts.dropped), 1);
}

#[test]
fn a_pull_stops_handing_out_letters_once_the_queue_is_closed() {
    let counts = Arc::new(Counts::default());
    let seen = Seen::new(2);
    let (source, handle) = recording_queue(&seen, small_settings());
    handle.send(probe(0, &counts), DeadLetterReason::SourceDropped);
    handle.send(probe(1, &counts), DeadLetterReason::SourceDropped);
    let mut taken = Vec::new();
    let closing = source.clone();
    source.pull(
        &mut |frame| {
            taken.push(frame);
            closing.complete();
        },
        &mut |_| false,
        2,
    );
    assert_eq!(taken.len(), 1);
    assert_eq!(
        Counts::get(&counts.dropped),
        1,
        "the second letter is dropped"
    );
    assert!(pull_all(&source).is_empty());
}
