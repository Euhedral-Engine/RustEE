use std::sync::atomic::AtomicU32;
use std::time::Duration;

use euhedral_core::frames::Failure;
use euhedral_core::generics::{AbstractExecutor, LatticeTerminal};
use euhedral_core::impls::DefaultExecutor;
use euhedral_graph::testing::StepClock;

use super::*;

/// The generation of an event posted to the inbox rather than armed.
const REPLY: u64 = u64::MAX - 1;

/// An owner that keeps one live generation, as the sources do: an event of any other
/// generation is ignored.
struct Owner {
    station: Station<Owner>,
    live: AtomicU64,
    /// The tags of the events that ran since the last `take_fired`, in order, two digits each.
    fired: AtomicU32,
}

impl Owner {
    fn arm(&self, after: Duration, tag: u32) {
        let at = self.station.now() + after;
        let generation = self.station.arm(at, |generation| (generation, tag));
        self.live.store(generation, Ordering::Relaxed);
    }
}

impl Drive for Owner {
    type Event = (u64, u32);

    fn station(&self) -> &Station<Self> {
        &self.station
    }

    fn run(self: &Arc<Self>, (generation, tag): (u64, u32)) {
        if generation == REPLY {
            // A reply answers the timeout: it cancels it.
            self.live.store(u64::MAX, Ordering::Relaxed);
        } else if self.live.load(Ordering::Relaxed) != generation {
            return;
        }
        let trail = self.fired.load(Ordering::Relaxed);
        self.fired.store(trail * 100 + tag, Ordering::Relaxed);
    }
}

impl LatticeSource for Owner {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        self.station.add_downstream(self.clone(), downstream);
    }

    fn pull(
        &self,
        _consumer: &mut dyn FnMut(FrameBox),
        _stop: &mut dyn FnMut(&FrameBox) -> bool,
        _demand: u64,
    ) -> u64 {
        0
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

pub(crate) struct Capture {
    pub(crate) producer: Producer<FrameBox, Multi>,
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

struct Rig {
    owner: Arc<Owner>,
    clock: Arc<StepClock>,
    frames: Consumer<FrameBox, Single>,
}

impl Rig {
    fn new() -> Self {
        let clock = StepClock::new();
        let owner = Arc::new_cyclic(|me| Owner {
            station: Station::new(me.clone(), Clock::stepped(Arc::clone(&clock))),
            live: AtomicU64::new(u64::MAX),
            fired: AtomicU32::new(0),
        });
        let queue = MpscQueue::<FrameBox>::with_pool(16, 2);
        let frames = queue.consumer();
        owner.clone().add_downstream(Arc::new(Capture {
            producer: queue.producer(),
        }));
        Self {
            owner,
            clock,
            frames,
        }
    }

    fn take_fired(&self) -> u32 {
        self.owner.fired.swap(0, Ordering::Relaxed)
    }

    /// One visit by a worker: request, and run the key frame if one was pushed.
    fn visit(&mut self) {
        self.owner.request(1);
        if let Some(key) = self.frames.poll() {
            DefaultExecutor::new().run(key);
        }
    }
}

const STEP: Duration = Duration::from_millis(10);

#[test]
fn a_timeout_fires_at_its_deadline_and_not_before() {
    let mut rig = Rig::new();
    rig.owner.arm(STEP, 7);
    rig.visit();
    rig.clock.advance_by(STEP - Duration::from_millis(1));
    rig.visit();
    assert_eq!(rig.take_fired(), 0, "fired before its deadline");
    rig.clock.advance_by(Duration::from_millis(1));
    rig.visit();
    assert_eq!(rig.take_fired(), 7);
    rig.visit();
    assert_eq!(rig.take_fired(), 0, "fired twice");
}

#[test]
fn a_cancelled_timeout_never_fires() {
    let mut rig = Rig::new();
    rig.owner.arm(STEP, 7);
    rig.owner.live.store(u64::MAX, Ordering::Relaxed);
    rig.clock.advance_by(STEP * 2);
    rig.visit();
    assert_eq!(rig.take_fired(), 0, "a cancelled timeout fired");
}

#[test]
fn arming_again_replaces_the_earlier_deadline() {
    let mut rig = Rig::new();
    rig.owner.arm(STEP, 1);
    rig.owner.arm(STEP * 3, 2);
    rig.clock.advance_by(STEP);
    rig.visit();
    assert_eq!(rig.take_fired(), 0, "the replaced deadline fired");
    rig.clock.advance_by(STEP * 2);
    rig.visit();
    assert_eq!(rig.take_fired(), 2);
    rig.visit();
    assert_eq!(rig.take_fired(), 0, "the replaced deadline fired late");
}

#[test]
fn a_visit_with_nothing_due_leaves_the_key_for_the_next_one() {
    let mut rig = Rig::new();
    rig.visit();
    rig.visit();
    rig.owner.arm(STEP, 3);
    rig.clock.advance_by(STEP);
    rig.visit();
    assert_eq!(rig.take_fired(), 3);
}

#[test]
fn an_event_posted_before_the_deadline_runs_before_the_timeout() {
    let mut rig = Rig::new();
    rig.owner.arm(STEP, 7);
    rig.owner.station.post((REPLY, 5));
    rig.clock.advance_by(STEP);
    rig.visit();
    assert_eq!(
        rig.take_fired(),
        5,
        "the timeout ran before the queued reply"
    );
}
