//! Shared test fixtures: a scripted lane item, a lane state with a gate, a receiver that records
//! what it is pushed, and a rig of fake lanes with their sources.

#![allow(dead_code, reason = "each test binary uses part of the fixtures")]
#![allow(
    clippy::disallowed_methods,
    clippy::disallowed_types,
    reason = "test threads stand in for workers; a long item holds one on a barrier"
)]

use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, PoisonError};
use std::time::{Duration, Instant};

use euhedral_core::frames::{Failure, Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use euhedral_core::generics::{AbstractExecutor, LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_core::impls::DefaultExecutor;
use euhedral_core::ingest::DeadLetterHandle;
use euhedral_graph::LaneSubmit as _;
use euhedral_graph::testing::{FakeLane, FakeLaneError, FakeLanes, StepClock};
use euhedral_graph::{
    Deliver, LaneCx, LaneId, LaneIntakes, LanePool, LanePoolBuilder, LaneSource, LaneState,
    LaneWork, Marker, Outcome,
};

pub fn lock<T>(mutex: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

/// How the frames made by [`Tag::frame`] ended: dropped, or finished by a lifecycle method.
#[derive(Default)]
pub struct FrameEnds {
    /// Frames dropped.
    pub dropped: AtomicUsize,
    /// Calls of `execute`, `do_finally`, `do_finally_with_error` or `recycle` on a frame.
    pub lifecycle: AtomicUsize,
}

/// A frame that carries a tag in its id hash and counts how it ended.
pub struct Tag {
    ends: Arc<FrameEnds>,
}

impl Tag {
    pub fn frame(tag: u64, ends: &Arc<FrameEnds>) -> FrameBox {
        FrameBox::new(FrameHeader::new(tag), Self { ends: ends.clone() })
    }
}

impl Frame for Tag {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.ends.lifecycle.fetch_add(1, Ordering::SeqCst);
        Ok(())
    }

    fn do_finally(frame: TypedFrame<Self>) {
        frame.ends.lifecycle.fetch_add(1, Ordering::SeqCst);
    }

    fn do_finally_with_error(frame: TypedFrame<Self>, _error: FrameError) {
        frame.ends.lifecycle.fetch_add(1, Ordering::SeqCst);
    }

    fn recycle(frame: TypedFrame<Self>) {
        frame.ends.lifecycle.fetch_add(1, Ordering::SeqCst);
    }
}

impl Drop for Tag {
    fn drop(&mut self) {
        self.ends.dropped.fetch_add(1, Ordering::SeqCst);
    }
}

/// What the items of a test record.
#[derive(Default)]
pub struct Probe {
    pub ran: Mutex<Vec<u64>>,
    pub retired: Mutex<Vec<(u64, Option<FakeLaneError>)>>,
    pub failed: Mutex<Vec<u64>>,
    pub bridged: Mutex<Vec<(u64, Marker)>>,
    pub dropped: AtomicUsize,
    /// How the frames the source made ended (the source dropped them unpushed).
    pub ends: Arc<FrameEnds>,
    /// Per-tag counts of frames made, for tests that count.
    pub counts: Mutex<Vec<u64>>,
    /// The fake lanes whose lane 0 submitter the drop-order counts look at.
    pub fake: Mutex<Option<FakeLanes>>,
    /// Items dropped before / after lane 0's submitter was dropped.
    pub dropped_before_submitter: AtomicUsize,
    pub dropped_after_submitter: AtomicUsize,
}

impl Probe {
    pub fn new() -> Arc<Self> {
        Arc::new(Self::default())
    }

    pub fn ran(&self) -> Vec<u64> {
        lock(&self.ran).clone()
    }
}

/// What a lane state's `close` saw.
pub type Closings = Arc<std::sync::Mutex<Vec<(bool, Option<u64>)>>>;
/// Where `close` looks to see whether the submitter is gone.
pub type Watch = Arc<std::sync::Mutex<Option<(euhedral_graph::testing::FakeLanes, LaneId)>>>;

/// The lane state: a gate the test opens, and a count of `check` calls.
#[derive(Clone, Default)]
pub struct Gate {
    pub value: Arc<AtomicU64>,
    pub checks: Arc<AtomicUsize>,
    /// What `close` saw: whether the lane's submitter was already dropped, and the raw handle it was given.
    pub closed: Closings,
    /// Where `close` looks to see whether the submitter is gone.
    pub watch: Watch,
}

impl LaneState for Gate {
    type Wait = u64;

    fn check(&mut self, _now: std::time::Instant) {
        self.checks.fetch_add(1, Ordering::SeqCst);
    }

    fn met(&mut self, wait: &u64, _now: std::time::Instant) -> bool {
        *wait <= self.value.load(Ordering::SeqCst)
    }

    fn close(&mut self, raw: &dyn std::any::Any) {
        let gone = lock(&self.watch)
            .as_ref()
            .is_some_and(|(fake, lane)| fake.dropped(*lane));
        lock(&self.closed).push((gone, raw.downcast_ref::<u64>().copied()));
    }
}

/// A scripted item.
pub struct Job {
    pub tag: u64,
    pub probe: Arc<Probe>,
    pub waits: Vec<Marker>,
    pub key: Option<u64>,
    /// `run` answers `Wait(n)` until the gate reaches it.
    pub need: Option<u64>,
    /// `run` answers `Submitted` (with this retire flag), or `Finished` when `None`.
    pub submit: Option<bool>,
    /// `then` queues a frame tagged with the item's tag.
    pub frame: bool,
    /// `then` delivers this item.
    pub then_deliver: Option<(Box<Job>, Deliver)>,
    /// `retired` delivers this item.
    pub retired_deliver: Option<(Box<Job>, Deliver)>,
    /// `run` requests this source (a re-entry the debug check must refuse).
    pub reenter: Option<Arc<dyn LatticeSource>>,
    /// `run` makes every armed retirement arrive and polls one away (a stolen retirement).
    pub steal: bool,
    /// `run` arms a retirement of its own through the submitter (a stray call).
    pub stray_arm: bool,
    /// `run` answers `Failed` (a submission the device refused).
    pub fail: bool,
    /// `run` panics before it records itself.
    pub panics: bool,
    /// `run` blocks on these barriers (a long item).
    pub hold: Option<(Arc<Rendezvous>, Arc<Rendezvous>)>,
}

impl Job {
    pub fn new(probe: &Arc<Probe>, tag: u64) -> Self {
        Self {
            tag,
            probe: probe.clone(),
            waits: Vec::new(),
            key: None,
            need: None,
            submit: None,
            frame: false,
            then_deliver: None,
            retired_deliver: None,
            reenter: None,
            stray_arm: false,
            steal: false,
            fail: false,
            panics: false,
            hold: None,
        }
    }

    pub fn waits(mut self, waits: &[Marker]) -> Self {
        self.waits = waits.to_vec();
        self
    }

    pub fn key(mut self, key: u64) -> Self {
        self.key = Some(key);
        self
    }

    pub fn need(mut self, need: u64) -> Self {
        self.need = Some(need);
        self
    }

    pub fn submit(mut self, retire: bool) -> Self {
        self.submit = Some(retire);
        self
    }

    pub fn frame(mut self) -> Self {
        self.frame = true;
        self
    }

    pub fn then_deliver(mut self, job: Job, to: Deliver) -> Self {
        self.then_deliver = Some((Box::new(job), to));
        self
    }

    pub fn retired_deliver(mut self, job: Job, to: Deliver) -> Self {
        self.retired_deliver = Some((Box::new(job), to));
        self
    }

    pub fn steal(mut self) -> Self {
        self.steal = true;
        self
    }

    pub fn stray_arm(mut self) -> Self {
        self.stray_arm = true;
        self
    }

    pub fn fail(mut self) -> Self {
        self.fail = true;
        self
    }

    pub fn panics(mut self) -> Self {
        self.panics = true;
        self
    }

    pub fn hold(mut self, a: &Arc<Rendezvous>, b: &Arc<Rendezvous>) -> Self {
        self.hold = Some((a.clone(), b.clone()));
        self
    }
}

impl Drop for Job {
    fn drop(&mut self) {
        self.probe.dropped.fetch_add(1, Ordering::SeqCst);
        if let Some(fake) = lock(&self.probe.fake).as_ref() {
            let counter = if fake.dropped(LaneId(0)) {
                &self.probe.dropped_after_submitter
            } else {
                &self.probe.dropped_before_submitter
            };
            counter.fetch_add(1, Ordering::SeqCst);
        }
    }
}

pub type Source = LaneSource<FakeLane, Gate, Job>;
pub type Cx<'a> = LaneCx<'a, FakeLane, Gate, Job>;

impl LaneWork<FakeLane, Gate> for Job {
    const KINDS: &'static [&'static str] = &["job"];

    fn kind(&self) -> usize {
        0
    }

    fn waits(&self) -> &[Marker] {
        &self.waits
    }

    fn order(&self) -> Option<u64> {
        self.key
    }

    fn run(&mut self, cx: &mut Cx<'_>) -> Outcome<u64, FakeLaneError> {
        if let Some(need) = self.need
            && cx.state().value.load(Ordering::SeqCst) < need
        {
            return Outcome::Wait(need);
        }
        for &marker in &self.waits {
            if cx.bridges(marker) {
                lock(&self.probe.bridged).push((self.tag, marker));
            }
        }
        if self.steal {
            lock(&self.probe.fake).as_ref().expect("a rig").retire_all();
            let _ = cx.submitter().poll_retired();
        }
        if self.stray_arm {
            let _ = cx.submitter().arm_retirement().unwrap();
        }
        if let Some(source) = &self.reenter {
            // The claim is taken: a pull hands over nothing, a request banks its demand.
            assert_eq!(source.pull(&mut |_| {}, &mut |_| false, 5), 0);
            source.request(1);
        }
        if let Some((a, b)) = &self.hold {
            a.wait();
            b.wait();
        }
        assert!(!self.panics, "an item that panics in run");
        lock(&self.probe.ran).push(self.tag);
        if self.fail {
            return Outcome::Failed(FakeLaneError::Refused);
        }
        match self.submit {
            Some(retire) => Outcome::Submitted { retire },
            None => Outcome::Finished,
        }
    }

    fn then(&mut self, _marker: Option<Marker>, cx: &mut Cx<'_>) {
        if self.frame {
            cx.ready(Tag::frame(self.tag, &self.probe.ends));
        }
        if let Some((job, to)) = self.then_deliver.take() {
            cx.deliver(*job, to).unwrap();
        }
    }

    fn retired(mut self, _marker: Marker, failure: Option<FakeLaneError>, cx: &mut Cx<'_>) {
        lock(&self.probe.retired).push((self.tag, failure));
        if let Some((job, to)) = self.retired_deliver.take() {
            cx.deliver(*job, to).unwrap();
        }
    }

    fn failed(self, _error: FakeLaneError, _cx: &mut Cx<'_>) {
        lock(&self.probe.failed).push(self.tag);
    }
}

/// Records the tags of the frames it is pushed. The source's key frame, which it knows by id (the source's `key_id`),
/// is not recorded: it stands in for a worker and runs the key at once (`DefaultExecutor`), or keeps it while it is
/// [`holding`](Self::hold_keys), for a test that runs it at a chosen point.
#[derive(Default)]
pub struct Collect {
    pub received: Mutex<Vec<u64>>,
    pub completes: AtomicUsize,
    pub complete: AtomicBool,
    /// The id of the key to run (0: none known yet).
    key: AtomicU64,
    holding: AtomicBool,
    held: Mutex<Vec<FrameBox>>,
    keys: AtomicUsize,
}

impl Collect {
    pub fn new() -> Arc<Self> {
        Arc::new(Self::default())
    }

    /// A receiver for the source whose key has id `key`.
    pub fn for_key(key: u64) -> Arc<Self> {
        let collect = Self::default();
        collect.key.store(key, Ordering::SeqCst);
        Arc::new(collect)
    }

    pub fn received(&self) -> Vec<u64> {
        lock(&self.received).clone()
    }

    /// Keys pushed so far, run or held.
    pub fn keys_pushed(&self) -> usize {
        self.keys.load(Ordering::SeqCst)
    }

    /// From now on a pushed key is kept, not run.
    pub fn hold_keys(&self) {
        self.holding.store(true, Ordering::SeqCst);
    }

    /// Keys kept and not run yet.
    pub fn held_keys(&self) -> usize {
        lock(&self.held).len()
    }

    /// Takes the kept keys, without running them.
    pub fn take_held(&self) -> Vec<FrameBox> {
        std::mem::take(&mut *lock(&self.held))
    }

    /// Runs the kept keys, in the order they were pushed, as a worker would. A key that pushes another is run too.
    pub fn run_held(&self) {
        loop {
            let frames = self.take_held();
            if frames.is_empty() {
                return;
            }
            for frame in frames {
                DefaultExecutor::new().run(frame);
            }
        }
    }
}

impl LatticeTerminal for Collect {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for Collect {
    fn push(&self, frame: FrameBox) {
        let id = frame.header().id_hash();
        let key = self.key.load(Ordering::SeqCst);
        if key != 0 && id == key {
            // No lock is held here: a key's end pushes the frames it made to this receiver.
            self.keys.fetch_add(1, Ordering::SeqCst);
            if self.holding.load(Ordering::SeqCst) {
                lock(&self.held).push(frame);
            } else {
                DefaultExecutor::new().run(frame);
            }
            return;
        }
        lock(&self.received).push(id);
    }

    fn on_complete(&self) {
        self.completes.fetch_add(1, Ordering::SeqCst);
        self.complete.store(true, Ordering::SeqCst);
    }

    fn on_error(&self, _error: Failure) {}
}

/// A meeting point for `parties` threads that gives up at a deadline, so a test whose other side never came fails with
/// a message instead of hanging.
pub struct Rendezvous {
    parties: usize,
    state: Mutex<(usize, u64)>,
    arrived: Condvar,
}

impl Rendezvous {
    const DEADLINE: Duration = Duration::from_secs(20);

    pub fn new(parties: usize) -> Self {
        Self {
            parties,
            state: Mutex::new((0, 0)),
            arrived: Condvar::new(),
        }
    }

    /// Returns when all the parties are here. Panics when they are not within the deadline.
    pub fn wait(&self) {
        let deadline = Instant::now() + Self::DEADLINE;
        let mut state = lock(&self.state);
        let generation = state.1;
        state.0 += 1;
        if state.0 == self.parties {
            *state = (0, generation + 1);
            self.arrived.notify_all();
            return;
        }
        while state.1 == generation {
            let left = deadline
                .checked_duration_since(Instant::now())
                .expect("the other party never reached the rendezvous");
            state = self
                .arrived
                .wait_timeout(state, left)
                .unwrap_or_else(PoisonError::into_inner)
                .0;
        }
    }
}

/// Fake lanes of one backend, their pool, intakes and sources.
pub struct Rig {
    /// The sources' clock (the sources of [`with_dead_letters`](Self::with_dead_letters) read the wall clock).
    pub clock: Arc<StepClock>,
    pub fake: FakeLanes,
    pub pool: Arc<LanePool>,
    pub intakes: Arc<LaneIntakes<Job>>,
    pub sources: Vec<Arc<Source>>,
    pub receivers: Vec<Arc<Collect>>,
    pub gates: Vec<Gate>,
    pub probe: Arc<Probe>,
}

impl Rig {
    /// `count` lanes; `groups` list lane indexes. Every source has a receiver.
    pub fn new(count: usize, groups: &[&[u16]]) -> Self {
        Self::with_dead_letters(count, groups, None)
    }

    /// As [`new`](Self::new), the sources sending the alive frames they hold at their drop to `dead_letters`.
    pub fn with_dead_letters(
        count: usize,
        groups: &[&[u16]],
        dead_letters: Option<DeadLetterHandle>,
    ) -> Self {
        let mut builder = LanePoolBuilder::new();
        let first = builder.reserve(count);
        let (fake, lanes, queues) = FakeLanes::open(first, count);
        for (i, queue) in queues.into_iter().enumerate() {
            builder.set(LaneId(first.0 + i as u16), queue);
        }
        let pool = builder.build();
        let groups: Vec<Vec<LaneId>> = groups
            .iter()
            .map(|g| g.iter().map(|&l| LaneId(l)).collect())
            .collect();
        let group_refs: Vec<&[LaneId]> = groups.iter().map(Vec::as_slice).collect();
        let (intakes, inputs) = LaneIntakes::new(pool.clone(), &group_refs).unwrap();
        let clock = StepClock::new();
        let mut sources = Vec::new();
        let mut receivers = Vec::new();
        let mut gates = Vec::new();
        for (lane, input) in lanes.into_iter().zip(inputs) {
            let gate = Gate::default();
            let source = match &dead_letters {
                Some(handle) => LaneSource::with_dead_letters(
                    lane,
                    gate.clone(),
                    input,
                    intakes.clone(),
                    1024,
                    handle.clone(),
                )
                .unwrap(),
                None => LaneSource::with_step_clock(
                    lane,
                    gate.clone(),
                    input,
                    intakes.clone(),
                    1024,
                    clock.clone(),
                )
                .unwrap(),
            };
            let receiver = Collect::for_key(source.key_id());
            source.clone().add_downstream(receiver.clone());
            sources.push(source);
            receivers.push(receiver);
            gates.push(gate);
        }
        let probe = Probe::new();
        *lock(&probe.fake) = Some(fake.clone());
        Self {
            clock,
            fake,
            pool,
            intakes,
            sources,
            receivers,
            gates,
            probe,
        }
    }

    /// A `request` of source `source`, a second of the sources' time after the last one: the pacing window of an empty pass
    /// is over, so the key is pushed whenever the lane holds anything.
    pub fn request(&self, source: usize, demand: u64) {
        self.clock.advance_by(std::time::Duration::from_secs(1));
        self.sources[source].request(demand);
    }

    pub fn job(&self, tag: u64) -> Job {
        Job::new(&self.probe, tag)
    }

    pub fn deliver(&self, job: Job, to: Deliver) {
        self.intakes.deliver(job, to).unwrap();
    }

    pub fn lane(&self, lane: u16) -> Deliver {
        Deliver::Lane(LaneId(lane))
    }

    /// A marker of lane `lane` of this rig, with `value`.
    pub fn marker(&self, lane: u16, value: u64) -> Marker {
        Marker::new(self.pool.lane(LaneId(lane)).id(), LaneId(lane), value)
    }

    pub fn received(&self, source: usize) -> Vec<u64> {
        self.receivers[source].received()
    }
}
