//! [`LaneSource`]: a device lane as a lattice source.

// `SourceCell::enter` is `unsafe` because the compiler cannot see the lattice's single-entry
// guarantee, and the item queue's drop order needs a `ManuallyDrop`; each use says why it holds.
#![allow(
    unsafe_code,
    reason = "the lane's state is a SourceCell, entered under the lattice's single-entry guarantee"
)]

use std::collections::{HashSet, VecDeque};
use std::mem::ManuallyDrop;
use std::panic::{self, AssertUnwindSafe};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Weak};
use std::time::Instant;

use euhedral_core::frames::{Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use euhedral_core::generics::{
    DownstreamSlot, KeyPacing, KeySlot, LatticeReceiver, LatticeSource, SourceCell, SourceGuard,
};
use euhedral_core::ingest::{DeadLetterHandle, DeadLetterReason};
use euhedral_data_structures::atomics::CachePadded;
use euhedral_data_structures::queues::{Consumer, Multi, Producer, Single, SpscQueue};
use euhedral_hashing::hasher_api::mix_with_zero_check;

use super::intake::Envelope;
use super::{
    LaneCx, LaneInputs, LaneIntakes, LaneMetrics, LaneState, LaneSubmit, LaneWork, Outcome,
};
use crate::clock::Clock;
use crate::completions::log_and_drop_panic;
use crate::lanes::{LaneId, Marker, QueueId};
#[cfg(feature = "testing")]
use crate::testing::StepClock;

/// An item the source holds back: it waits for the lane's state, or behind an earlier item of its
/// order key.
struct Waiting<W, A> {
    work: W,
    /// `None` for an item parked behind its key only.
    wait: Option<A>,
    /// Its input markers were awaited (it ran before).
    awaited: bool,
    delivered: Instant,
}

/// What running one item left to its caller.
enum Flow<W, A> {
    /// The item is finished with, or armed for its retirement.
    Done,
    /// The item could not be marked: the lane stalls.
    Stalled,
    /// The item waits.
    Waits(Waiting<W, A>),
}

/// The items a lane source makes room for when it is built with [`LaneSource::new`].
pub const DEFAULT_BOUND: usize = 1024;

/// The ready queue's chunk size.
const READY_CHUNK: usize = 256;

/// Everything only the lane's key touches, while it runs a pass.
struct Work<S: LaneSubmit, X: LaneState, W> {
    /// Dropped last, after the state (see the `Drop`): its shutdown waits for the device work the items still hold.
    submitter: ManuallyDrop<S>,
    queue_id: QueueId,
    /// Closed, then dropped, before the submitter: it may hold what was made against the submitter's queue.
    state: ManuallyDrop<X>,
    own: Consumer<Envelope<W>, Single>,
    shared: Option<Consumer<Envelope<W>, Multi>>,
    /// Frames made by items, in the order they were made: the producing end of the queue [`Out`] hands from.
    ready: Producer<FrameBox, Single>,
    waiting: VecDeque<Waiting<W, X::Wait>>,
    /// The waiting pass's scratch, swapped with `waiting`; it keeps its capacity.
    keep: VecDeque<Waiting<W, X::Wait>>,
    /// Items with a retirement armed, in arm order, with the sequence number the submitter gave it.
    /// A retirement is paired with its item by that number, never by position: a retirement armed
    /// from inside an item is not the lane's.
    armed: VecDeque<(u64, W, Marker)>,
    /// An item whose work was submitted but could not be marked (the lane's ring was full), and
    /// whether it asked for a retirement. While it is set the lane is stalled.
    unmarked: Option<(W, bool)>,
    /// Order keys held back in this pass (preallocated and reused: no allocation after warm-up).
    blocked_keys: HashSet<u64>,
    /// Whether the pass did anything: ran an item, retired one, or marked.
    moved: bool,
}

impl<S: LaneSubmit, X: LaneState, W> Work<S, X, W> {
    /// Items the lane holds that a later pass may have to look at: waiting, armed, or unmarked.
    fn held(&self) -> usize {
        self.waiting.len() + self.armed.len() + usize::from(self.unmarked.is_some())
    }
}

impl<S: LaneSubmit, X: LaneState, W> Drop for Work<S, X, W> {
    fn drop(&mut self) {
        // Order: the device work ends (`quiesce`), the state closes against the queue's raw handle and is dropped, and
        // the submitter, which owns the queue, goes last (its shutdown waits for what the items still hold). A panic in
        // any step is held back until the rest is released.
        let ended = panic::catch_unwind(AssertUnwindSafe(|| {
            self.submitter.quiesce();
            // SAFETY: the lane's work has ended, and the source is being dropped, so no item runs.
            let raw = unsafe { self.submitter.raw() };
            self.state.close(&raw);
        }));
        // SAFETY: `state` is dropped here only, and no field is used again.
        let state = panic::catch_unwind(AssertUnwindSafe(|| unsafe {
            ManuallyDrop::drop(&mut self.state);
        }));
        // SAFETY: `submitter` is dropped here only, and no field is used again.
        let shutdown = panic::catch_unwind(AssertUnwindSafe(|| unsafe {
            ManuallyDrop::drop(&mut self.submitter);
        }));
        self.armed.clear();
        self.unmarked = None;
        self.waiting.clear();
        self.keep.clear();
        // Work still in the lane's own intake: the lane is closed, so nothing more arrives.
        while self.own.poll().is_some() {}
        for result in [ended, state, shutdown] {
            if let Err(payload) = result
                && !std::thread::panicking()
            {
                panic::resume_unwind(payload);
            }
        }
    }
}

/// Everything `request` and `pull` touch: the frames the key made, and where an alive one goes if no worker took it.
struct Out {
    ready: Consumer<FrameBox, Single>,
    /// Where an alive frame no worker took goes when the source drops; none drops it plainly.
    dead_letters: Option<DeadLetterHandle>,
}

impl Drop for Out {
    fn drop(&mut self) {
        // Frames the items made and no worker took: an alive one goes to the dead-letter queue, any other is dropped
        // plainly. No lifecycle method runs here.
        let mut given = Ok(());
        while let Some(frame) = self.ready.poll() {
            let dead_letters = self.dead_letters.as_ref();
            let sent = panic::catch_unwind(AssertUnwindSafe(|| match dead_letters {
                Some(handle) => handle.send(frame, DeadLetterReason::SourceDropped),
                None => drop(frame),
            }));
            if given.is_ok() {
                given = sent;
            }
        }
        if let Err(payload) = given
            && !std::thread::panicking()
        {
            panic::resume_unwind(payload);
        }
    }
}

/// A device lane as a lattice source.
///
/// The lane's work runs in a *key frame*, not in `request` or `pull`: the source hands out one reusable frame, and the
/// worker that is run it does a pass (the lane's retirements, one read of the lane's hardware state, the released
/// waiting items, the lane's own intake, then its group's shared intake), which the executor times like any frame. A
/// [`request`](LatticeSource::request) banks the demand, hands out the ready frames within the demand banked, and
/// pushes the key when something is due: work in an intake, or items the lane holds (waiting, armed, unmarked) once the
/// pacing window of the last pass that did nothing is over, or at once when the backend counted a retirement event
/// since ([`LaneSubmit::retirement_events`]). It runs no item and does no device call. [`pull`](LatticeSource::pull)
/// hands over ready frames, within its own demand, and does nothing else. The frames a pass made go out at its end,
/// within the demand banked.
///
/// There is at most one key. The lane's own state (submitter, state, waiting and armed items, intakes) is plain state in
/// a `SourceCell` that only the key enters; the ready frames cross to `request` and `pull` through an SPSC queue and
/// their own cell. So a `pull` or a `request` is never held up by a pass, and ready frames stay takeable while an item
/// runs. A `request` that finds the hand-out side taken (a call from inside a `pull`'s consumer, or a caller that is not a
/// worker) has banked its demand and left a wakeup, and a holder that is a `request` or a key serves it when it lets go;
/// a holder that is a `pull` serves nothing (a worker that entered from a pull must not push), so the wakeup waits for
/// the lattice's next `request` of this source. The lifecycle (`complete`) touches atomics only: a key that runs after
/// it does no pass.
///
/// A pass that panics (an item's `run`, a callback) still publishes what the lane holds, releases the lane and serves
/// the requests that arrived, so the next `request` pushes the key again.
///
/// Work an item answers `Wait` for stays in this source, even when it came from the group's shared
/// intake: it runs when this lane's state meets the wait.
///
/// # Dropping the source
///
/// The last owner to let go ends the lane: the submitter's [`quiesce`](LaneSubmit::quiesce), the state's
/// [`close`](LaneState::close), then the submitter itself. When that owner is the lane's key (a source completed and
/// dropped by the lattice while a pass held the last reference), it runs on the worker that runs the key, and `quiesce`
/// is a blocking device wait (`cuStreamSynchronize` for CUDA). A caller that must not block a worker completes the
/// source and drops its own handle off the lattice.
pub struct LaneSource<S: LaneSubmit, X: LaneState, W: LaneWork<S, X>> {
    lane: LaneId,
    complete: AtomicBool,
    /// The demand banked by `request` and not yet spent on a push.
    demand: CachePadded<AtomicU64>,
    downstream: DownstreamSlot,
    /// The depth of the ready queue, published at the end of each pass and each hand-out.
    ready_len: AtomicUsize,
    /// A `request` happened that no hand-out has served yet: a wakeup, as the ingest sinks'
    /// `requestPending`. A caller that cannot enter the hand-out side leaves it set for whoever is inside, if that is a
    /// `request` or a key (it looks again after it lets go); a `pull` that was inside serves nothing, so the wakeup waits
    /// for the next `request`.
    pending: AtomicBool,
    /// What the key holds, as of the end of its last pass: waiting, armed and unmarked items.
    held: AtomicUsize,
    /// The last pass ended with an item that could not be marked: the lane's ring is full, so its intakes are left
    /// alone until a pass has room.
    stalled: AtomicBool,
    /// The home of the key.
    key: KeySlot<LaneKey<S, X, W>>,
    /// The back-off of the key's blind polling (retirements, state waits, an unmarked retry).
    pacing: KeyPacing,
    /// The backend's retirement event count, if it keeps one.
    events: Option<Arc<AtomicU64>>,
    clock: Clock,
    intakes: Arc<LaneIntakes<W>>,
    metrics: LaneMetrics,
    /// Declared before `out`: the lane ends first (see [`Work`]'s `Drop`), then the frames it made.
    work: SourceCell<Work<S, X, W>>,
    out: SourceCell<Out>,
}

/// Why a [`LaneSource`] constructor refused its parts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LaneSourceRefusal {
    /// The inputs belong to another lane than the submitter's.
    OtherLane = 0,
    /// The inputs came from another set of intakes than the one given.
    OtherIntakes = 1,
    /// The pool's queue at the lane is not the submitter's.
    OtherQueue = 2,
}

/// The parts a [`LaneSource`] constructor refused, handed back untouched, and why.
///
/// A refusal runs nothing on the parts and drops none of them: the caller decides what becomes of them.
pub struct LaneSourceRefused<S, X, W> {
    /// Why the parts were refused.
    pub reason: LaneSourceRefusal,
    pub submitter: S,
    pub state: X,
    pub inputs: LaneInputs<W>,
    pub intakes: Arc<LaneIntakes<W>>,
    /// The dead-letter handle [`LaneSource::with_dead_letters`] was given, if any.
    pub dead_letters: Option<DeadLetterHandle>,
}

impl<S, X, W> LaneSourceRefused<S, X, W> {
    /// Why the parts were refused.
    pub fn reason(&self) -> LaneSourceRefusal {
        self.reason
    }
}

impl<S, X, W> std::fmt::Debug for LaneSourceRefused<S, X, W> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("LaneSourceRefused")
            .field("reason", &self.reason)
            .finish_non_exhaustive()
    }
}

impl<S, X, W> std::fmt::Display for LaneSourceRefused<S, X, W> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self.reason {
            LaneSourceRefusal::OtherLane => {
                "the inputs belong to another lane than the submitter's"
            }
            LaneSourceRefusal::OtherIntakes => {
                "the inputs came from another set of intakes than the one given"
            }
            LaneSourceRefusal::OtherQueue => "the pool's queue at the lane is not the submitter's",
        })
    }
}

impl<S, X, W> std::error::Error for LaneSourceRefused<S, X, W> {}

impl<S: LaneSubmit, X: LaneState, W: LaneWork<S, X>> LaneSource<S, X, W> {
    /// The source of `submitter`'s lane, fed by `inputs`.
    ///
    /// `Err` hands every part back untouched: [`OtherLane`](LaneSourceRefusal::OtherLane) if `inputs` belongs to another
    /// lane than the submitter's, [`OtherIntakes`](LaneSourceRefusal::OtherIntakes) if `intakes` is not the set `inputs`
    /// came from, and [`OtherQueue`](LaneSourceRefusal::OtherQueue) if the pool's queue at the lane is not the
    /// submitter's. All three are checked in every build, in that order.
    pub fn new(
        submitter: S,
        state: X,
        inputs: LaneInputs<W>,
        intakes: Arc<LaneIntakes<W>>,
    ) -> Result<Arc<Self>, LaneSourceRefused<S, X, W>> {
        Self::with_bound(submitter, state, inputs, intakes, DEFAULT_BOUND)
    }

    /// Like [`new`](Self::new), for a lane that holds at most `bound` items at once (waiting, armed or ready): the
    /// queues the source keeps for them are allocated for `bound` at construction, so a request allocates nothing
    /// while the lane stays within it.
    ///
    /// `Err` as [`new`](Self::new).
    pub fn with_bound(
        submitter: S,
        state: X,
        inputs: LaneInputs<W>,
        intakes: Arc<LaneIntakes<W>>,
        bound: usize,
    ) -> Result<Arc<Self>, LaneSourceRefused<S, X, W>> {
        Self::build(
            submitter,
            state,
            inputs,
            intakes,
            bound,
            None,
            Clock::wall(),
        )
    }

    /// Like [`with_bound`](Self::with_bound), for a source that sends the alive frames it still holds when it drops
    /// (made by items, taken by no worker) to `dead_letters`. Without one (every other constructor) they are dropped
    /// plainly. Either way no lifecycle method of a frame runs on the dropping thread.
    ///
    /// `Err` as [`new`](Self::new); the handle comes back in [`LaneSourceRefused::dead_letters`].
    pub fn with_dead_letters(
        submitter: S,
        state: X,
        inputs: LaneInputs<W>,
        intakes: Arc<LaneIntakes<W>>,
        bound: usize,
        dead_letters: DeadLetterHandle,
    ) -> Result<Arc<Self>, LaneSourceRefused<S, X, W>> {
        Self::build(
            submitter,
            state,
            inputs,
            intakes,
            bound,
            Some(dead_letters),
            Clock::wall(),
        )
    }

    /// Like [`with_bound`](Self::with_bound), with the key's pacing and the pass's instants read from `clock`, so a
    /// test steps time. Needs feature `testing`.
    ///
    /// `Err` as [`new`](Self::new).
    #[cfg(feature = "testing")]
    pub fn with_step_clock(
        submitter: S,
        state: X,
        inputs: LaneInputs<W>,
        intakes: Arc<LaneIntakes<W>>,
        bound: usize,
        clock: Arc<StepClock>,
    ) -> Result<Arc<Self>, LaneSourceRefused<S, X, W>> {
        Self::build(
            submitter,
            state,
            inputs,
            intakes,
            bound,
            None,
            Clock::stepped(clock),
        )
    }

    fn build(
        submitter: S,
        state: X,
        inputs: LaneInputs<W>,
        intakes: Arc<LaneIntakes<W>>,
        bound: usize,
        dead_letters: Option<DeadLetterHandle>,
        clock: Clock,
    ) -> Result<Arc<Self>, LaneSourceRefused<S, X, W>> {
        let lane = submitter.lane();
        let queue_id = submitter.id();
        // Each check comes before the one that relies on it: the pool is only indexed at a lane the inputs, and so the
        // intakes, have.
        let reason = if inputs.lane() != lane {
            Some(LaneSourceRefusal::OtherLane)
        } else if inputs.intakes_id() != intakes.id() || !intakes.has_lane(lane) {
            Some(LaneSourceRefusal::OtherIntakes)
        } else if intakes.pool().lane(lane).id() != queue_id {
            Some(LaneSourceRefusal::OtherQueue)
        } else {
            None
        };
        if let Some(reason) = reason {
            return Err(LaneSourceRefused {
                reason,
                submitter,
                state,
                inputs,
                intakes,
                dead_letters,
            });
        }
        let events = submitter.retirement_events();
        let ready: SpscQueue<FrameBox> =
            SpscQueue::with_pool(READY_CHUNK, bound.div_ceil(READY_CHUNK).max(2));
        Ok(Arc::new_cyclic(|me| Self {
            lane,
            complete: AtomicBool::new(false),
            demand: CachePadded::new(AtomicU64::new(0)),
            downstream: DownstreamSlot::new(),
            ready_len: AtomicUsize::new(0),
            pending: AtomicBool::new(false),
            held: AtomicUsize::new(0),
            stalled: AtomicBool::new(false),
            key: KeySlot::with_key(LaneKey::new(me.clone())),
            pacing: KeyPacing::new(),
            events,
            clock,
            intakes,
            metrics: LaneMetrics::new(W::KINDS.len()),
            work: SourceCell::new(Work {
                submitter: ManuallyDrop::new(submitter),
                queue_id,
                state: ManuallyDrop::new(state),
                own: inputs.own,
                shared: inputs.shared,
                ready: ready.producer(),
                waiting: VecDeque::with_capacity(bound),
                keep: VecDeque::with_capacity(bound),
                armed: VecDeque::with_capacity(bound),
                unmarked: None,
                blocked_keys: HashSet::with_capacity(bound),
                moved: false,
            }),
            out: SourceCell::new(Out {
                ready: ready.consumer(),
                dead_letters,
            }),
        }))
    }

    pub fn lane(&self) -> LaneId {
        self.lane
    }

    /// The id hash of this source's key frame, to tell it from the frames the lane made. Needs feature `testing`.
    #[cfg(feature = "testing")]
    pub fn key_id(&self) -> u64 {
        mix_with_zero_check(std::ptr::from_ref(self).cast::<()>().addr() as u64)
    }

    /// The demand banked and not yet spent.
    pub fn banked(&self) -> u64 {
        self.demand.load(Ordering::Acquire)
    }

    /// The frames ready to push or pull, as of the end of the last call.
    pub fn ready_len(&self) -> usize {
        self.ready_len.load(Ordering::Relaxed)
    }

    pub fn metrics(&self) -> &LaneMetrics {
        &self.metrics
    }

    /// Runs `work` on the lane, once its input markers are ordered.
    fn run_one(
        &self,
        inner: &mut Work<S, X, W>,
        now: Instant,
        clock: &mut Instant,
        mut item: Waiting<W, X::Wait>,
    ) -> Flow<W, X::Wait> {
        if !item.awaited {
            item.awaited = true;
            let mut refused = None;
            for &marker in item.work.waits() {
                if marker.queue == inner.queue_id || !inner.submitter.accepts(marker) {
                    continue;
                }
                if let Err(error) = inner.submitter.await_marker(marker) {
                    refused = Some(error);
                    break;
                }
            }
            if let Some(error) = refused {
                self.fail(inner, now, item.work, error);
                return Flow::Done;
            }
            self.metrics
                .intake_to_run_ns
                .record_owned(ns(clock.saturating_duration_since(item.delivered)));
        }
        item.wait = None;
        inner.moved = true;
        // One clock read per item: the end of the previous item is the start of this one.
        let started = *clock;
        let outcome = {
            let mut cx = self.cx(inner, now);
            item.work.run(&mut cx)
        };
        *clock = Instant::now();
        if let Some(histogram) = self.metrics.item_ns.get(item.work.kind()) {
            histogram.record_owned(ns(clock.saturating_duration_since(started)));
        }
        match outcome {
            Outcome::Submitted { retire } => match inner.submitter.mark() {
                Ok(Some(marker)) => {
                    self.marked(inner, now, item.work, marker, retire);
                    Flow::Done
                }
                Ok(None) => {
                    inner.unmarked = Some((item.work, retire));
                    Flow::Stalled
                }
                Err(error) => {
                    self.fail(inner, now, item.work, error);
                    Flow::Done
                }
            },
            Outcome::Finished => {
                let mut cx = self.cx(inner, now);
                item.work.then(None, &mut cx);
                Flow::Done
            }
            Outcome::Wait(wait) => {
                item.wait = Some(wait);
                Flow::Waits(item)
            }
            Outcome::Failed(error) => {
                self.fail(inner, now, item.work, error);
                Flow::Done
            }
        }
    }

    fn cx<'a>(&'a self, inner: &'a mut Work<S, X, W>, now: Instant) -> LaneCx<'a, S, X, W> {
        LaneCx {
            submitter: &mut *inner.submitter,
            state: &mut inner.state,
            ready: &mut inner.ready,
            intakes: &self.intakes,
            now,
            lane: self.lane,
        }
    }

    /// The work was marked: the item delivers what follows, and a retirement is armed if asked.
    fn marked(
        &self,
        inner: &mut Work<S, X, W>,
        now: Instant,
        mut work: W,
        marker: Marker,
        retire: bool,
    ) {
        {
            let mut cx = self.cx(inner, now);
            work.then(Some(marker), &mut cx);
        }
        if !retire {
            return;
        }
        match inner.submitter.arm_retirement() {
            Ok(seq) => {
                debug_assert!(
                    inner.armed.back().is_none_or(|&(prev, _, _)| prev < seq),
                    "retirement sequence numbers must increase strictly: previous {:?}, got {seq}",
                    inner.armed.back().map(|&(prev, _, _)| prev),
                );
                inner.armed.push_back((seq, work, marker));
            }
            Err(error) => self.fail(inner, now, work, error),
        }
    }

    fn fail(&self, inner: &mut Work<S, X, W>, now: Instant, work: W, error: S::Error) {
        let mut cx = self.cx(inner, now);
        work.failed(error, &mut cx);
    }

    /// Step 1: the retirements that arrived. Each is paired with the item that armed it by its
    /// sequence number. One the lane did not arm (an item armed it itself) pairs with nothing.
    fn drain_retirements(&self, inner: &mut Work<S, X, W>, now: Instant) {
        while let Some(retired) = inner.submitter.poll_retired() {
            inner.moved = true;
            // The match is at the front unless an earlier retirement was taken from the submitter
            // by something else. Retirements arrive in arm order, so those entries can never
            // arrive: drop them, and the front of `armed` is the next to arrive again. An arrival
            // with no entry is not the lane's (an item armed it itself) and pairs with nothing.
            let Some(position) = find_armed_seq(&inner.armed, retired.seq) else {
                continue;
            };
            if position > 0 {
                // Entries that can never arrive: an item took their retirements from the submitter.
                self.metrics
                    .stranded
                    .fetch_add(position as u64, Ordering::Relaxed);
                inner.armed.drain(..position);
            }
            let (_, work, marker) = inner.armed.pop_front().expect("the match is at the front");
            let mut cx = self.cx(inner, now);
            work.retired(marker, retired.failure, &mut cx);
        }
    }

    /// Step 3: marks the item that could not be marked before. Returns whether the lane is still
    /// stalled.
    fn retry_mark(&self, inner: &mut Work<S, X, W>, now: Instant) -> bool {
        let Some((work, retire)) = inner.unmarked.take() else {
            return false;
        };
        match inner.submitter.mark() {
            Ok(Some(marker)) => {
                inner.moved = true;
                self.marked(inner, now, work, marker, retire);
                false
            }
            Ok(None) => {
                inner.unmarked = Some((work, retire));
                true
            }
            Err(error) => {
                self.fail(inner, now, work, error);
                false
            }
        }
    }

    /// Step 4: the waiting items, in order. An item behind a held-back key stays; an item whose
    /// wait is unmet stays and holds back its key.
    fn run_waiting(&self, inner: &mut Work<S, X, W>, now: Instant, clock: &mut Instant) -> bool {
        let mut stalled = false;
        debug_assert!(inner.keep.is_empty());
        while let Some(item) = inner.waiting.pop_front() {
            let key = item.work.order();
            if stalled || key.is_some_and(|k| inner.blocked_keys.contains(&k)) {
                inner.keep.push_back(item);
                continue;
            }
            if let Some(wait) = &item.wait
                && !inner.state.met(wait, now)
            {
                if let Some(k) = key {
                    inner.blocked_keys.insert(k);
                }
                inner.keep.push_back(item);
                continue;
            }
            match self.run_one(inner, now, clock, item) {
                Flow::Done => {}
                Flow::Stalled => stalled = true,
                Flow::Waits(item) => {
                    if let Some(k) = item.work.order() {
                        inner.blocked_keys.insert(k);
                    }
                    inner.keep.push_back(item);
                }
            }
        }
        std::mem::swap(&mut inner.waiting, &mut inner.keep);
        stalled
    }

    /// Runs, or parks behind its key, an envelope just taken from an intake. Returns whether the
    /// lane stalled.
    fn admit(
        &self,
        inner: &mut Work<S, X, W>,
        now: Instant,
        clock: &mut Instant,
        envelope: Envelope<W>,
    ) -> bool {
        let item = Waiting {
            work: envelope.work,
            wait: None,
            awaited: false,
            delivered: envelope.delivered,
        };
        if item
            .work
            .order()
            .is_some_and(|k| inner.blocked_keys.contains(&k))
        {
            inner.waiting.push_back(item);
            return false;
        }
        match self.run_one(inner, now, clock, item) {
            Flow::Done => false,
            Flow::Stalled => true,
            Flow::Waits(item) => {
                if let Some(k) = item.work.order() {
                    inner.blocked_keys.insert(k);
                }
                inner.waiting.push_back(item);
                false
            }
        }
    }

    /// The key's pass, with the work cell held: the lane's own retirements, state, waiting items and intakes, in
    /// that order. Frames the items made wait in the ready queue; the pass's end hands them out.
    fn pass(&self, inner: &mut Work<S, X, W>) {
        let now = self.clock.now();
        let mut clock = Instant::now();
        inner.moved = false;
        self.drain_retirements(inner, now);
        inner.state.check(now);
        if !inner.blocked_keys.is_empty() {
            inner.blocked_keys.clear();
        }
        let mut stalled = self.retry_mark(inner, now);
        if !stalled {
            stalled = self.run_waiting(inner, now, &mut clock);
        }
        while !stalled {
            let Some(envelope) = inner.own.poll() else {
                break;
            };
            stalled = self.admit(inner, now, &mut clock, envelope);
        }
        while !stalled {
            let Some(envelope) = inner.shared.as_ref().and_then(|shared| shared.poll()) else {
                break;
            };
            debug_assert!(
                envelope.work.order().is_none(),
                "work in a shared intake is not bound to a lane"
            );
            stalled = self.admit(inner, now, &mut clock, envelope);
        }
    }

    /// What the key does when it runs: one pass, then the hand-out of what it made. Nothing when the source is
    /// complete, or has no downstream to hand to.
    fn run_key(&self) {
        if self.is_complete() || self.downstream.receiver().is_none() {
            return;
        }
        self.pacing.polling(self.events_now());
        let mut end = PassEnd {
            source: self,
            guard: Some(self.work.enter()),
            started: Instant::now(),
        };
        let inner = end.guard.as_mut().expect("the guard was just set");
        self.pass(inner);
    }

    /// The backend's retirement event count, or 0 without one.
    fn events_now(&self) -> u64 {
        self.events
            .as_ref()
            .map_or(0, |events| events.load(Ordering::Acquire))
    }

    /// Whether the key has something to do: work waiting in an intake (unless the lane is stalled, which leaves the
    /// intakes alone), or items the lane holds that a poll may release, once the pacing window is over or the backend
    /// counted a retirement event since the last poll started. The clock is read only in the second case.
    fn due(&self) -> bool {
        let stalled = self.stalled.load(Ordering::Acquire);
        if !stalled && self.intakes.has_work(self.lane) {
            return true;
        }
        (stalled || self.held.load(Ordering::Acquire) > 0)
            && (self.pacing.fresh(self.events_now()) || self.pacing.ready_at(self.clock.now()))
    }

    /// Pushes the key to the downstream when something is due, the source is not complete and the key is home. The key is
    /// a control frame, not part of the demand, and there is at most one. Only `request` calls it: the key is long, so
    /// no `pull` hands it out or pushes it.
    fn push_key(&self) {
        if self.is_complete() {
            return;
        }
        let Some(receiver) = self.downstream.receiver() else {
            return;
        };
        if !self.due() {
            return;
        }
        let Some(mut key) = self.key.take() else {
            return;
        };
        LaneKey::arm(&mut key);
        receiver.push(key.into_box());
    }

    /// Serves the requests that arrived, one hand-out per claim. A caller that cannot take the claim leaves `pending` set
    /// for the holder, which looks again after it lets go when it is a `request` or a key (a `pull` never calls this:
    /// handing out pushes).
    fn drain_requests(&self) {
        while self.pending.load(Ordering::SeqCst) {
            let Some(mut out) = self.out.try_enter() else {
                return;
            };
            // One swap reads and clears the flag, so a request after it keeps the flag set.
            if self.pending.swap(false, Ordering::SeqCst) {
                self.hand_out(&mut out);
            }
            out.release_seq_cst();
        }
    }

    /// Pushes at most the banked demand of ready frames, with the hand-out side held.
    fn hand_out(&self, out: &mut Out) {
        if self.is_complete() {
            return;
        }
        let Some(receiver) = self.downstream.receiver() else {
            return;
        };
        let banked = self.demand.load(Ordering::Acquire);
        let mut pushed = 0_u64;
        while pushed < banked {
            let Some(frame) = out.ready.poll() else {
                break;
            };
            pushed += 1;
            receiver.push(frame);
        }
        // Unbounded demand is never spent, so it costs no read-modify-write.
        if pushed > 0 && banked != u64::MAX {
            let _ = self
                .demand
                .try_update(Ordering::AcqRel, Ordering::Acquire, |current| {
                    Some(spend(current, pushed))
                });
        }
        self.publish(out);
    }

    /// Publishes the ready depth for [`ready_len`](Self::ready_len).
    fn publish(&self, out: &Out) {
        let depth = usize::try_from(out.ready.size_long()).unwrap_or(usize::MAX);
        self.ready_len.store(depth, Ordering::Relaxed);
    }
}

/// The end of the key's pass, run when it goes out of scope, so also when an item's `run` or a callback panics: the lane
/// is released, what it holds is published, the pacing hears whether the pass did anything, and the requests that arrived
/// meanwhile are served. Without it a panic would leave the lane's state published as of the pass before, and the next
/// `request` could find nothing due.
struct PassEnd<'a, S: LaneSubmit, X: LaneState, W: LaneWork<S, X>> {
    source: &'a LaneSource<S, X, W>,
    guard: Option<SourceGuard<'a, Work<S, X, W>>>,
    started: Instant,
}

impl<S: LaneSubmit, X: LaneState, W: LaneWork<S, X>> Drop for PassEnd<'_, S, X, W> {
    fn drop(&mut self) {
        let Some(mut guard) = self.guard.take() else {
            return;
        };
        let source = self.source;
        let unwinding = std::thread::panicking();
        let inner = &mut *guard;
        // A pass that unwound inside the waiting pass left items in `keep` that came before the ones still in `waiting`.
        while let Some(item) = inner.keep.pop_back() {
            inner.waiting.push_front(item);
        }
        // After an unwind the state is whatever the pass left, which is what the lane really holds; the pass counts as
        // having moved, so the pacing window does not hold back the poll that finds what the lost item left.
        let moved = inner.moved || unwinding;
        source.held.store(inner.held(), Ordering::Release);
        source
            .stalled
            .store(inner.unmarked.is_some(), Ordering::Release);
        let depth = usize::try_from(inner.ready.size_long()).unwrap_or(usize::MAX);
        source.ready_len.store(depth, Ordering::Relaxed);
        source.metrics.ready_depth.record_owned(depth as f64);
        guard.release_seq_cst();
        if moved {
            source.pacing.found();
        } else {
            source
                .pacing
                .empty_at(source.events_now(), source.clock.now());
        }
        source.metrics.service_ns.record(ns(self.started.elapsed()));
        source.pending.store(true, Ordering::SeqCst);
        if unwinding {
            run_guarded(|| source.drain_requests(), "LaneSource post-pass work");
        } else {
            source.drain_requests();
        }
    }
}

/// Runs `action` inside `catch_unwind`, logging any panic and guarding the payload's drop.
fn run_guarded(action: impl FnOnce(), label: &str) {
    if let Err(panic) = panic::catch_unwind(AssertUnwindSafe(action)) {
        log_and_drop_panic(label, panic);
    }
}

/// The key frame of a [`LaneSource`]: its `execute` runs the lane's pass. Its id hash and starting routing seed derive from
/// the source's address, so distinct sources spread independently across workers.
struct LaneKey<S: LaneSubmit, X: LaneState, W: LaneWork<S, X>> {
    source: Weak<LaneSource<S, X, W>>,
    /// Per-source push counter seeded from the source's id hash so each push routes independently.
    seed: u64,
}

impl<S: LaneSubmit, X: LaneState, W: LaneWork<S, X>> LaneKey<S, X, W> {
    fn new(source: Weak<LaneSource<S, X, W>>) -> TypedFrame<Self> {
        let id = mix_with_zero_check(source.as_ptr().cast::<()>().addr() as u64);
        TypedFrame::new(FrameHeader::new(id), Self { source, seed: id })
    }

    /// Unordered, and a new routing hash for each push: the pass may run on any worker.
    fn arm(frame: &mut TypedFrame<Self>) {
        let (header, body) = frame.parts_mut();
        body.seed = body.seed.wrapping_add(1);
        header.randomize_hash(body.seed);
    }
}

impl<S: LaneSubmit, X: LaneState, W: LaneWork<S, X>> Frame for LaneKey<S, X, W> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        if let Some(source) = self.source.upgrade() {
            source.run_key();
        }
        Ok(())
    }

    /// The key goes home. (A source that is gone has no home: the frame is dropped.)
    fn recycle(frame: TypedFrame<Self>) {
        if let Some(source) = frame.source.upgrade() {
            source.key.home(frame);
        }
    }
}

impl<S: LaneSubmit, X: LaneState, W: LaneWork<S, X>> Drop for LaneKey<S, X, W> {
    /// A key that is dropped without having run (a lattice that discarded it) must not strand the lane: a new one goes
    /// home. A key that is homed does not get here, and there is no other: the slot is empty.
    fn drop(&mut self) {
        if let Some(source) = self.source.upgrade() {
            source
                .key
                .home_replacement(LaneKey::new(self.source.clone()), |frame| {
                    frame.source = Weak::new();
                });
        }
    }
}

/// Finds `seq` in `armed` (whose sequence numbers strictly increase): `O(1)` at the front or
/// outside the armed range, and `O(log len)` via binary search over `armed.as_slices()` otherwise.
fn find_armed_seq<W>(armed: &VecDeque<(u64, W, Marker)>, seq: u64) -> Option<usize> {
    #[cfg(test)]
    let mut ignored = 0usize;
    find_armed_seq_inner(
        armed,
        seq,
        #[cfg(test)]
        &mut ignored,
    )
}

fn find_armed_seq_inner<W>(
    armed: &VecDeque<(u64, W, Marker)>,
    seq: u64,
    #[cfg(test)] probes: &mut usize,
) -> Option<usize> {
    let &(front_seq, _, _) = armed.front()?;
    #[cfg(test)]
    {
        *probes += 1;
    }
    if front_seq == seq {
        return Some(0);
    }
    if seq < front_seq {
        return None;
    }
    let (head, tail) = armed.as_slices();
    if let Some(&(head_last, _, _)) = head.last()
        && seq <= head_last
    {
        return head
            .binary_search_by(|&(s, _, _)| {
                #[cfg(test)]
                {
                    *probes += 1;
                }
                s.cmp(&seq)
            })
            .ok();
    }
    if let Some(&(tail_last, _, _)) = tail.last()
        && seq <= tail_last
    {
        return tail
            .binary_search_by(|&(s, _, _)| {
                #[cfg(test)]
                {
                    *probes += 1;
                }
                s.cmp(&seq)
            })
            .ok()
            .map(|offset| head.len() + offset);
    }
    None
}

fn ns(d: std::time::Duration) -> f64 {
    d.as_nanos() as f64
}

/// Spends banked demand: floors at zero.
fn spend(current: u64, spent: u64) -> u64 {
    current.saturating_sub(spent)
}

impl<S: LaneSubmit, X: LaneState, W: LaneWork<S, X>> LaneSource<S, X, W> {
    /// Banks `demand` (non-zero): one `fetch_add` with release ordering, saturating at `u64::MAX`, which means
    /// unbounded. A sum that wrapped, or a bank that was already unbounded, is made unbounded again at once.
    fn bank(&self, demand: u64) {
        let before = self.demand.fetch_add(demand, Ordering::Release);
        if before.checked_add(demand).is_none() {
            self.demand.store(u64::MAX, Ordering::Release);
        }
    }
}

impl<S: LaneSubmit, X: LaneState, W: LaneWork<S, X>> Drop for LaneSource<S, X, W> {
    fn drop(&mut self) {
        // Refuse deliveries first; the work cell's drop then ends what the lane still holds, and the out cell's the
        // frames it made.
        self.intakes.close(self.lane);
    }
}

impl<S: LaneSubmit, X: LaneState, W: LaneWork<S, X>> std::fmt::Debug for LaneSource<S, X, W> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("LaneSource")
            .field("lane", &self.lane)
            .field("banked", &self.demand.load(Ordering::Relaxed))
            .field("ready", &self.ready_len.load(Ordering::Relaxed))
            .field("complete", &self.complete.load(Ordering::Relaxed))
            .finish()
    }
}

impl<S: LaneSubmit, X: LaneState, W: LaneWork<S, X>> LatticeSource for LaneSource<S, X, W> {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        let source: Arc<dyn LatticeSource> = self.clone();
        self.downstream.attach(source, downstream);
    }

    fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        if self.is_complete() || demand == 0 || self.downstream.receiver().is_none() {
            return 0;
        }
        let started = Instant::now();
        // The hand-out side is free unless a call from inside the consumer (or a caller that is not a worker) holds it:
        // that caller hands over nothing, as the ingest sinks' `pull` does when their drain is taken. A pass never holds
        // it, so ready frames stay takeable while an item runs.
        let Some(mut out) = self.out.try_enter() else {
            return 0;
        };
        let mut pulled = 0;
        while pulled < demand {
            let Some(front) = out.ready.peek() else {
                break;
            };
            if stop(front) {
                break;
            }
            let frame = out.ready.poll().expect("the front was just seen");
            consumer(frame);
            pulled += 1;
        }
        self.publish(&out);
        drop(out);
        self.metrics.service_ns.record(ns(started.elapsed()));
        // A request made while this pull held the hand-out side (from the consumer, or from another thread) left a wakeup, and
        // banked its demand. It is not served here: serving pushes, and a pull does not push. The wakeup stays set for
        // the next `request`, which serves it (the lattice requests whenever a pull found nothing), and the frames
        // already ready are handed out by the next `pull`.
        pulled
    }

    fn request(&self, demand: u64) {
        if self.is_complete() || demand == 0 || self.downstream.receiver().is_none() {
            return;
        }
        self.bank(demand);
        // The wakeup is published before the claim is tried: the holder either sees it when it lets go, or this caller
        // gets the claim itself. Nothing waits, and the demand is banked either way. The store is a plain release store:
        // the claim attempt that follows is a sequentially consistent read-modify-write, the full barrier this caller
        // pays anyway, and the holder reads the flag after its own sequentially consistent release of the claim.
        self.pending.store(true, Ordering::Release);
        self.drain_requests();
        self.push_key();
    }

    fn complete(&self) {
        if self
            .complete
            .compare_exchange(false, true, Ordering::SeqCst, Ordering::SeqCst)
            .is_err()
        {
            return;
        }
        self.demand.store(0, Ordering::Release);
        self.intakes.close(self.lane);
        self.downstream.complete();
    }

    fn is_complete(&self) -> bool {
        self.complete.load(Ordering::Acquire)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn marker(value: u64) -> Marker {
        Marker::new(QueueId::next(), LaneId(0), value)
    }

    #[test]
    fn find_armed_seq_checks_front_bounds_and_wrapped_slices() {
        let mut armed: VecDeque<(u64, u64, Marker)> = VecDeque::with_capacity(16);
        assert_eq!(find_armed_seq(&armed, 0), None);

        // Advance the ring buffer head so subsequent pushes wrap across both `as_slices()` halves.
        for i in 0..10u64 {
            armed.push_back((i, i, marker(i)));
            armed.pop_front();
        }
        // Populate with strictly increasing even sequence numbers (leaving odd gaps for self-armed
        // retirements) across both ring slices.
        for i in 0..12u64 {
            let seq = 20 + i * 2;
            armed.push_back((seq, i, marker(seq)));
        }
        let (head, tail) = armed.as_slices();
        assert!(
            !head.is_empty() && !tail.is_empty(),
            "test requires a wrapped VecDeque with two non-empty slices"
        );

        // Front hit, out-of-range low, out-of-range high.
        assert_eq!(find_armed_seq(&armed, 20), Some(0));
        assert_eq!(find_armed_seq(&armed, 19), None);
        assert_eq!(find_armed_seq(&armed, 0), None);
        assert_eq!(find_armed_seq(&armed, 43), None);
        assert_eq!(find_armed_seq(&armed, 100), None);

        // Every present element in both `head` and `tail` slices resolves to its exact index.
        for i in 0..12u64 {
            let seq = 20 + i * 2;
            assert_eq!(find_armed_seq(&armed, seq), Some(i as usize));
            // Interior odd gaps (simulating self-armed retirements) return None.
            assert_eq!(find_armed_seq(&armed, seq + 1), None);
        }

        // Large wrapped deque: verify O(1) front/bounds checks and O(log N) interior search.
        let mut large: VecDeque<(u64, u64, Marker)> = VecDeque::with_capacity(1024);
        for i in 0..600u64 {
            large.push_back((i, i, marker(i)));
            large.pop_front();
        }
        for i in 0..1024u64 {
            let seq = 1_000 + i * 2;
            large.push_back((seq, i, marker(seq)));
        }
        let (head, tail) = large.as_slices();
        assert!(!head.is_empty() && !tail.is_empty());

        let mut probes = 0;
        assert_eq!(find_armed_seq_inner(&large, 1_000, &mut probes), Some(0));
        assert_eq!(probes, 1, "front match must inspect only the front entry");

        let mut probes = 0;
        assert_eq!(find_armed_seq_inner(&large, 999, &mut probes), None);
        assert_eq!(probes, 1, "below-front seq must reject in O(1)");

        let mut probes = 0;
        assert_eq!(find_armed_seq_inner(&large, 99_999, &mut probes), None);
        assert_eq!(probes, 1, "above-back seq must reject in O(1)");

        // Interior hit in `tail` slice (near end of 1024 entries): binary search takes <= 12 probes.
        let mut probes = 0;
        assert_eq!(
            find_armed_seq_inner(&large, 1_000 + 900 * 2, &mut probes),
            Some(900)
        );
        assert!(
            probes <= 12,
            "binary search over 1024 entries must stay O(log N), took {probes} probes"
        );

        // Missing interior self-armed seq: binary search takes <= 12 probes.
        let mut probes = 0;
        assert_eq!(
            find_armed_seq_inner(&large, 1_000 + 900 * 2 + 1, &mut probes),
            None
        );
        assert!(
            probes <= 12,
            "missing interior self-armed seq must reject in O(log N), took {probes} probes"
        );
    }
}
