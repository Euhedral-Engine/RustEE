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
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::time::Instant;

use euhedral_core::frames::FrameBox;
use euhedral_core::generics::{
    DownstreamSlot, KeyPacing, KeySlot, LatticeReceiver, LatticeSource, SourceCell,
};
use euhedral_core::ingest::{DeadLetterHandle, DeadLetterReason};
use euhedral_data_structures::atomics::CachePadded;
use euhedral_data_structures::queues::{Consumer, Multi, Producer, Single, SpscQueue};

use super::intake::Envelope;
use super::{
    LaneCx, LaneInputs, LaneIntakes, LaneMetrics, LaneState, LaneSubmit, LaneWork, Outcome,
};
use crate::completions::{Clock, KeyFrame, Keyed};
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

/// Everything only the key touches.
struct Inner<S: LaneSubmit, X: LaneState, W> {
    /// Dropped last, after the state (see the `Drop`): its shutdown waits for the device work the items still hold.
    submitter: ManuallyDrop<S>,
    queue_id: QueueId,
    /// Closed, then dropped, before the submitter: it may hold what was made against the submitter's queue.
    state: ManuallyDrop<X>,
    own: Consumer<Envelope<W>, Single>,
    shared: Option<Consumer<Envelope<W>, Multi>>,
    /// Frames made by items, in the order they were made.
    ready: Producer<FrameBox, Single>,
    waiting: VecDeque<Waiting<W, X::Wait>>,
    /// The waiting pass's scratch, swapped with `waiting`; it keeps its capacity.
    keep: VecDeque<Waiting<W, X::Wait>>,
    /// Items with a retirement armed, in arm order, with the sequence number the submitter gave it.
    /// A retirement is paired with its item by that number, never by position: a retirement armed
    /// from inside an item is not the lane's.
    armed: VecDeque<(u64, W, Marker)>,
    /// An item whose work was submitted but could not be marked (the lane's ring was full), and
    /// whether it asked for a retirement.
    unmarked: Option<(W, bool)>,
    /// Order keys held back in this pass (preallocated and reused: no allocation after warm-up).
    blocked_keys: HashSet<u64>,
    /// The pass ran, retired or marked an item.
    moved: bool,
}

impl<S: LaneSubmit, X: LaneState, W> Drop for Inner<S, X, W> {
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

/// The frames the key made, which `request` and `pull` hand out.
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
/// The lane's items run in the source's key frame, which [`request`](LatticeSource::request) pushes when the lane has
/// work; `request` and [`pull`](LatticeSource::pull) only hand out the frames the items made. Dropping the source waits
/// for the lane's device work to end.
pub struct LaneSource<S: LaneSubmit, X: LaneState, W: LaneWork<S, X>> {
    lane: LaneId,
    complete: AtomicBool,
    /// The demand banked by `request` and not yet spent on a push.
    demand: CachePadded<AtomicU64>,
    downstream: DownstreamSlot,
    /// The depth of `ready`, published at the end of each call.
    ready_len: AtomicUsize,
    /// A `request` happened that no hand-out has served yet: a wakeup, as the ingest sinks'
    /// `requestPending`. A caller that cannot enter `out` leaves it set for whoever is inside, if that is a `request`
    /// or the key (it looks again after it lets go); a `pull` that was inside serves nothing, so the wakeup waits for the
    /// next `request`.
    pending: AtomicBool,
    /// Waiting, armed and unmarked items as of the last pass; set while a pass runs, so a pass that panics leaves the key due.
    held: AtomicUsize,
    /// The last pass left an item unmarked: intake work waits until the ring has room.
    stalled: AtomicBool,
    key: KeySlot<KeyFrame<Self>>,
    pacing: KeyPacing,
    clock: Clock,
    intakes: Arc<LaneIntakes<W>>,
    metrics: LaneMetrics,
    /// Declared before `out`: the lane ends before the frames it made are dropped.
    cell: SourceCell<Inner<S, X, W>>,
    out: SourceCell<Out>,
}

impl<S: LaneSubmit, X: LaneState, W: LaneWork<S, X>> LaneSource<S, X, W> {
    /// The source of `submitter`'s lane, fed by `inputs`.
    ///
    /// # Panics
    ///
    /// If `inputs` belongs to another lane than the submitter's. In debug builds also if `intakes`
    /// is not the set `inputs` came from, or the pool's queue at the lane is not the submitter's.
    pub fn new(
        submitter: S,
        state: X,
        inputs: LaneInputs<W>,
        intakes: Arc<LaneIntakes<W>>,
    ) -> Arc<Self> {
        Self::with_bound(submitter, state, inputs, intakes, DEFAULT_BOUND)
    }

    /// Like [`new`](Self::new), for a lane that holds at most `bound` items at once (waiting, armed or ready): the
    /// queues the source keeps for them are allocated for `bound` at construction, so a pass allocates nothing
    /// while the lane stays within it.
    ///
    /// # Panics
    ///
    /// As [`new`](Self::new).
    pub fn with_bound(
        submitter: S,
        state: X,
        inputs: LaneInputs<W>,
        intakes: Arc<LaneIntakes<W>>,
        bound: usize,
    ) -> Arc<Self> {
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
    /// # Panics
    ///
    /// As [`new`](Self::new).
    pub fn with_dead_letters(
        submitter: S,
        state: X,
        inputs: LaneInputs<W>,
        intakes: Arc<LaneIntakes<W>>,
        bound: usize,
        dead_letters: DeadLetterHandle,
    ) -> Arc<Self> {
        let dead_letters = Some(dead_letters);
        Self::build(
            submitter,
            state,
            inputs,
            intakes,
            bound,
            dead_letters,
            Clock::wall(),
        )
    }

    /// Like [`with_bound`](Self::with_bound), reading time from `clock`. Needs feature `testing`.
    #[cfg(feature = "testing")]
    pub fn with_step_clock(
        submitter: S,
        state: X,
        inputs: LaneInputs<W>,
        intakes: Arc<LaneIntakes<W>>,
        bound: usize,
        clock: Arc<StepClock>,
    ) -> Arc<Self> {
        let clock = Clock::stepped(clock);
        Self::build(submitter, state, inputs, intakes, bound, None, clock)
    }

    fn build(
        submitter: S,
        state: X,
        inputs: LaneInputs<W>,
        intakes: Arc<LaneIntakes<W>>,
        bound: usize,
        dead_letters: Option<DeadLetterHandle>,
        clock: Clock,
    ) -> Arc<Self> {
        let lane = submitter.lane();
        assert_eq!(
            inputs.lane(),
            lane,
            "a lane source takes the inputs of its own lane"
        );
        let queue_id = submitter.id();
        debug_assert_eq!(
            inputs.intakes_id(),
            intakes.id(),
            "a lane source takes the inputs of the intakes it delivers through"
        );
        debug_assert_eq!(
            intakes.pool().lane(lane).id(),
            queue_id,
            "the pool's queue at the lane is the submitter's"
        );
        let ready = SpscQueue::with_pool(256, bound.div_ceil(256).max(2));
        Arc::new_cyclic(|me| Self {
            lane,
            complete: AtomicBool::new(false),
            demand: CachePadded::new(AtomicU64::new(0)),
            downstream: DownstreamSlot::new(),
            ready_len: AtomicUsize::new(0),
            pending: AtomicBool::new(false),
            held: AtomicUsize::new(0),
            stalled: AtomicBool::new(false),
            key: KeySlot::with_key(KeyFrame::new(me.clone())),
            pacing: KeyPacing::new(),
            clock,
            intakes,
            metrics: LaneMetrics::new(W::KINDS.len()),
            cell: SourceCell::new(Inner {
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
        })
    }

    pub fn lane(&self) -> LaneId {
        self.lane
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
        inner: &mut Inner<S, X, W>,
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

    fn cx<'a>(&'a self, inner: &'a mut Inner<S, X, W>, now: Instant) -> LaneCx<'a, S, X, W> {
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
        inner: &mut Inner<S, X, W>,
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

    fn fail(&self, inner: &mut Inner<S, X, W>, now: Instant, work: W, error: S::Error) {
        let mut cx = self.cx(inner, now);
        work.failed(error, &mut cx);
    }

    /// Step 1: the retirements that arrived. Each is paired with the item that armed it by its
    /// sequence number. One the lane did not arm (an item armed it itself) pairs with nothing.
    fn drain_retirements(&self, inner: &mut Inner<S, X, W>, now: Instant) {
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
    fn retry_mark(&self, inner: &mut Inner<S, X, W>, now: Instant) -> bool {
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
    fn run_waiting(&self, inner: &mut Inner<S, X, W>, now: Instant, clock: &mut Instant) -> bool {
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
        inner: &mut Inner<S, X, W>,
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

    /// One pass of the key: the lane's retirements, state, waiting items and intakes, in that order.
    fn pass(&self, inner: &mut Inner<S, X, W>) {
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

    /// Whether the key has work: intake work the lane can take, or held items once the pacing window is over.
    fn due(&self) -> bool {
        (!self.stalled.load(Ordering::Acquire) && self.intakes.has_work(self.lane))
            || (self.held.load(Ordering::Acquire) > 0 && self.pacing.ready_at(self.clock.now()))
    }

    /// Serves the requests that arrived, one hand-out per claim. A caller that cannot take the claim leaves `pending` set
    /// for the holder, which looks again after it lets go when it is a `request` or the key (a `pull` never calls this:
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

    /// Pushes at most the banked demand of ready frames.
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

impl<S: LaneSubmit, X: LaneState, W: LaneWork<S, X>> Keyed for LaneSource<S, X, W> {
    fn key(&self) -> &KeySlot<KeyFrame<Self>> {
        &self.key
    }

    /// One pass, then the hand-out of what it made.
    fn run_key(&self) {
        if self.is_complete() || self.downstream.receiver().is_none() {
            return;
        }
        let started = Instant::now();
        self.held.store(usize::MAX, Ordering::Release);
        let mut inner = self.cell.enter();
        self.pass(&mut inner);
        let held = inner.waiting.len() + inner.armed.len() + usize::from(inner.unmarked.is_some());
        self.held.store(held, Ordering::Release);
        self.stalled
            .store(inner.unmarked.is_some(), Ordering::Release);
        let depth = inner.ready.size_long();
        self.metrics.ready_depth.record_owned(depth as f64);
        let moved = inner.moved;
        drop(inner);
        if moved {
            self.pacing.found();
        } else {
            self.pacing.empty_at(0, self.clock.now());
        }
        self.metrics.service_ns.record(ns(started.elapsed()));
        self.pending.store(true, Ordering::SeqCst);
        self.drain_requests();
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
        // Refuse deliveries first; the cell's drop then ends what the lane still holds.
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
        // The lattice serializes `pull` and `request`, so the claim is free. A caller that finds it
        // taken (a call from inside the consumer, or a caller that is not a worker) hands over
        // nothing, as the ingest sinks' `pull` does when their drain is taken.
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
        // A request made while this pull held the claim (from the consumer, or from another thread) left a wakeup, and
        // banked its demand. It is not served here: serving pushes, and a pull does not. The wakeup stays set for
        // the next `request`, which serves it (the lattice requests whenever a pull found nothing), and the frames
        // already ready are handed out by the next `pull`.
        pulled
    }

    fn request(&self, demand: u64) {
        if self.is_complete() || demand == 0 || self.downstream.receiver().is_none() {
            return;
        }
        self.bank(demand);
        // The wakeup is published before the claim is tried: the holder either sees it when it
        // lets go, or this caller gets the claim itself. Nothing waits, and the demand is banked
        // either way. The store is a plain release store: the claim attempt that follows is a
        // sequentially consistent read-modify-write, the full barrier this caller pays anyway, and the
        // holder reads the flag after its own sequentially consistent release of the claim.
        self.pending.store(true, Ordering::Release);
        self.drain_requests();
        if self.due()
            && let Some(receiver) = self.downstream.receiver()
        {
            KeyFrame::push(self, receiver);
        }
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
