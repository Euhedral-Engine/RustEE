//! A source of the lattice that is driven by an inbox: the shape of one connection and of the listener.
//!
//! A [`Station`] is the part of a [`LatticeSource`] that every such source repeats. Anything may push an event
//! into its inbox (an MPSC queue) from any thread and returns at once: the frame an I/O continuation returns
//! (see [`Post`]), a `Responder`, the stop. The source's `request`, which only a worker calls, pushes the
//! station's one *key frame* to the lattice while the inbox holds something and the key is home. The key's
//! `execute` drains the inbox and hands each event to the owner's [`Drive::run`]; its `recycle` sends it home.
//! So **at most one worker is ever inside an owner's
//! `run`**, the owner's state can be plain (a `SourceCell` that only `run` enters), and two owners are two sources
//! that run in parallel. This is how `AsyncIo` is built (`euhedral-io`, `ReapFrame` and its `key`), and the
//! rules in the `LatticeSource` documentation hold: `pull` drains any ready frames emitted via [`Station::emit`]
//! without pushing, banking demand, taking the key, or running `Drive::run`; `request` drains ready frames up to
//! demand and then pushes the key if remaining demand is positive and work is due; and nothing in the owner's
//! visits is heavy.
//!
//! A station also keeps the owner's timeouts ([`Station::arm`]): a visit runs the events queued when it
//! starts, then the timeouts due by then. An event posted before a deadline runs before the timeout, and a stream of
//! posts cannot hold a timeout back.
//!
//! A station completes immediately with [`Station::complete`], or drains already-emitted ready
//! frames before completing with [`Station::finish`]: the lattice then lets go of the source. Events
//! pushed after that are never run.
//!
//! The cost of the shape: an event waits for the next visit of a worker to its source (the lattice calls `request`
//! on every source at every visit, so the cost of a visit grows with the number of live sources, by one atomic read
//! for each that has nothing), and a source is attached to and detached from the lattice at run time (a lock of
//! the registry and a pass over its handles, once per connection).

use std::fmt;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Weak};
use std::time::Instant;

use euhedral_core::frames::{Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use euhedral_core::generics::{
    DownstreamSlot, FastReceiverRef, FrameSink, KeySlot, LatticeReceiver, LatticeSource,
    SourceCell, SourceGuard,
};
use euhedral_data_structures::atomics::{ClosableCount, Leaving};
use euhedral_data_structures::queues::{
    Consumer, MpscQueue, Multi, PointerMpscQueue, PointerSlot, Producer, QueuedBatch, Single,
};
use euhedral_data_structures::sync::Callback;
use euhedral_graph::clock::Clock;
use euhedral_hashing::hasher_api::mix_with_zero_check;

use crate::timeouts::{Timeouts, Timer};

/// Derives a non-zero per-station hash from the owner's allocation address.
fn owner_id<T>(owner: &Weak<T>) -> u64 {
    mix_with_zero_check(owner.as_ptr().cast::<()>().addr() as u64)
}

/// What a station's owner does with an event.
pub trait Drive: Send + Sync + 'static {
    type Event: Send + 'static;

    /// The owner's station.
    fn station(&self) -> &Station<Self>
    where
        Self: Sized;

    /// Runs one event. Called by the key frame only, so never twice at once.
    fn run(self: &Arc<Self>, event: Self::Event);
}

/// What the key owns: the events posted to the source and its armed timeouts.
struct Inbox<E> {
    events: Consumer<E, Single>,
    timeouts: Timeouts<E>,
}

/// Ready frames emitted by an owner or external producers, held behind `ReadyQueue`'s `SourceCell`.
struct ReadyFrames {
    rx: Consumer<FrameBox, Single, PointerSlot<FrameBox>>,
    peeked: Option<FrameBox>,
}

/// Pullable MPSC ready-frame queue with single-frame `peeked` retention for `stop(&frame)` and
/// graceful drain-before-complete via [`ClosableCount`].
///
/// Thread safe (`Send + Sync`). External handles (`CancelHandle`, `DrainHandle`, `PeerEofHandle`,
/// `StreamTxBudget`) hold a [`WeakReadySink`] instead of a strong `Arc<ReadyQueue>` so undrained
/// frames inside the queue cannot form a reference cycle on immediate [`ReadyQueue::complete`].
pub struct ReadyQueue {
    tx: Producer<FrameBox, Multi, PointerSlot<FrameBox>>,
    frames: SourceCell<ReadyFrames>,
    has_peeked: AtomicBool,
    discard_pending: AtomicBool,
    /// Offers entered and frames queued; closed once `finish` drains empty or `complete` runs.
    entries: ClosableCount,
    /// Set by `finish` or `complete`: refuses new offers and completes downstream once empty.
    finishing: AtomicBool,
}

impl Default for ReadyQueue {
    fn default() -> Self {
        Self::new()
    }
}

impl fmt::Debug for ReadyQueue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ReadyQueue")
            .field("has_ready", &self.has_ready())
            .field("finishing", &self.is_finishing())
            .finish_non_exhaustive()
    }
}

impl ReadyQueue {
    /// Creates a ready queue with default chunking and chunk pooling.
    pub fn new() -> Self {
        Self::with_pool(16, 2)
    }

    /// Creates a ready queue with `chunk_size` slots per chunk (rounded up to a power of two,
    /// minimum 2) and up to `pooled` recycled chunks.
    pub fn with_pool(chunk_size: usize, pooled: usize) -> Self {
        let (_, queue_producer, queue_consumer) =
            PointerMpscQueue::<FrameBox>::with_pool_and_handles(chunk_size, pooled);
        Self {
            tx: queue_producer,
            frames: SourceCell::new(ReadyFrames {
                rx: queue_consumer,
                peeked: None,
            }),
            has_peeked: AtomicBool::new(false),
            discard_pending: AtomicBool::new(false),
            entries: ClosableCount::new(),
            finishing: AtomicBool::new(false),
        }
    }

    /// Offers a ready frame into the queue. Never waits.
    ///
    /// Returns `Err(frame)` untouched once `finish` or `complete` has been called.
    pub fn offer(&self, frame: FrameBox) -> Result<(), FrameBox> {
        if self.finishing.load(Ordering::Acquire) {
            return Err(frame);
        }
        if !self.entries.enter() {
            self.entries.leave(1);
            return Err(frame);
        }
        let entered = Leaving::new(&self.entries);
        entered.add(1);
        // The ready queue is unbounded: it refuses nothing.
        let _ = self.tx.offer(frame);
        entered.keep();
        Ok(())
    }

    /// Publishes a frame before the caller checks whether hard-close disposal has begun.
    pub(crate) fn offer_with_discard_handoff(&self, frame: FrameBox) -> Result<(), FrameBox> {
        self.offer(frame)?;
        self.discard_pending.swap(true, Ordering::SeqCst);
        Ok(())
    }

    /// Returns `true` when at least one ready frame is peeked or queued.
    #[inline]
    pub fn has_ready(&self) -> bool {
        self.has_peeked.load(Ordering::Acquire) || !self.tx.is_empty()
    }

    /// Returns `true` once `finish` or `complete` has been requested.
    #[inline]
    pub fn is_finishing(&self) -> bool {
        self.finishing.load(Ordering::Acquire)
    }

    /// Stops accepting new ready frames without touching any `DownstreamSlot`.
    pub fn mark_finishing(&self) {
        self.finishing.store(true, Ordering::SeqCst);
    }

    /// Immediately stops accepting new ready frames and closes `entries`.
    pub fn close_now(&self) {
        self.finishing.store(true, Ordering::Release);
        self.entries.close();
    }

    /// Releases queued frames after `close_now`. A producer that entered before close and a
    /// consumer that overlapped close also call this after publishing or releasing their claim.
    pub(crate) fn discard_items(&self, consumer: &mut dyn FnMut(FrameBox)) {
        self.discard_pending.swap(true, Ordering::SeqCst);
        loop {
            let Some(mut ready) = self.frames.try_enter() else {
                return;
            };
            // Acquire publications whose callers found this consumer held.
            self.discard_pending.swap(false, Ordering::SeqCst);
            let removed = Leaving::new(&self.entries);
            if let Some(frame) = ready.peeked.take() {
                self.has_peeked.store(false, Ordering::Release);
                removed.add(1);
                consumer(frame);
            }
            while let Some(frame) = ready.rx.poll() {
                removed.add(1);
                consumer(frame);
            }
            removed.leave_now();
            if !self.release_discard_claim(ready) {
                return;
            }
        }
    }

    fn release_discard_claim(&self, ready: SourceGuard<'_, ReadyFrames>) -> bool {
        ready.release_seq_cst();
        // A publisher may have found the consumer still held after the last poll.
        self.discard_pending.load(Ordering::SeqCst)
    }

    /// Closes `entries` once `finishing` is set and no ready frame is peeked, queued, or mid-offer.
    /// Returns `true` when `entries` is closed (by this call or an earlier one).
    pub fn try_close_if_empty(&self) -> bool {
        if self.entries.is_closed() {
            return true;
        }
        if !self.finishing.load(Ordering::SeqCst) {
            return false;
        }
        loop {
            if self.entries.is_closed() {
                return true;
            }
            let Some(ready) = self.frames.try_enter() else {
                return false;
            };
            let closed =
                ready.peeked.is_none() && ready.rx.is_empty() && self.entries.close_if_empty();
            ready.release_seq_cst();
            if closed || self.entries.is_closed() {
                return true;
            }
            if self.entries.count() > 0 {
                return false;
            }
        }
    }

    /// Drains ready frames up to `demand`, stopping before any frame for which `stop(&frame)`
    /// returns `true` (retaining that frame at the head for the next `pull` or `request`).
    /// Does not touch any `DownstreamSlot`; callers composing multiple queues check
    /// [`try_close_if_empty`](Self::try_close_if_empty) after draining.
    pub fn pull_items(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        if demand == 0 || !self.has_ready() {
            return 0;
        }
        let Some(mut ready) = self.frames.try_enter() else {
            return 0;
        };
        let removed = Leaving::new(&self.entries);
        let mut pulled = 0u64;
        while pulled < demand {
            let next = if let Some(frame) = ready.peeked.take() {
                self.has_peeked.store(false, Ordering::Release);
                Some(frame)
            } else {
                ready.rx.poll()
            };
            let Some(frame) = next else {
                break;
            };
            if stop(&frame) {
                ready.peeked = Some(frame);
                self.has_peeked.store(true, Ordering::Release);
                break;
            }
            removed.add(1);
            consumer(frame);
            pulled += 1;
        }
        removed.leave_now();
        ready.release_seq_cst();
        pulled
    }

    /// Drains ready frames (both ordered and unordered, starting with `peeked`) up to `demand`
    /// through `receiver` without completing `downstream`.
    pub fn drain_items(
        &self,
        downstream: &DownstreamSlot,
        receiver: &FastReceiverRef<'_>,
        demand: u64,
    ) -> u64 {
        if demand == 0 || !self.has_ready() || downstream.is_complete() {
            return 0;
        }
        let Some(mut ready) = self.frames.try_enter() else {
            return 0;
        };
        let removed = Leaving::new(&self.entries);
        let mut pushed = 0u64;
        while pushed < demand && !downstream.is_complete() {
            let next = if let Some(frame) = ready.peeked.take() {
                self.has_peeked.store(false, Ordering::Release);
                Some(frame)
            } else {
                ready.rx.poll()
            };
            let Some(frame) = next else {
                break;
            };
            removed.add(1);
            receiver.push(frame);
            pushed += 1;
        }
        removed.leave_now();
        ready.release_seq_cst();
        pushed
    }

    /// Completes `downstream` once `finishing` is set and no ready frame is peeked, queued, or
    /// mid-offer. Returns `true` if this call completed `downstream`.
    pub fn try_complete_if_drained(&self, downstream: &DownstreamSlot) -> bool {
        if !self.finishing.load(Ordering::SeqCst) {
            return false;
        }
        loop {
            if downstream.is_complete() || self.entries.is_closed() {
                return false;
            }
            let Some(ready) = self.frames.try_enter() else {
                return false;
            };
            let completed =
                ready.peeked.is_none() && ready.rx.is_empty() && self.entries.close_if_empty();
            ready.release_seq_cst();
            if completed {
                return downstream.complete_and_fire();
            }
            if downstream.is_complete() || self.entries.is_closed() || self.entries.count() > 0 {
                return false;
            }
        }
    }

    /// Drains ready frames up to `demand`, stopping before any frame for which `stop(&frame)`
    /// returns `true` (retaining that frame at the head for the next `pull` or `request`).
    ///
    /// Returns `(pulled, completed_now)`.
    pub fn pull(
        &self,
        downstream: &DownstreamSlot,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> (u64, bool) {
        if demand == 0 || downstream.is_complete() {
            return (0, false);
        }
        if !self.has_ready() {
            let completed = if self.finishing.load(Ordering::Acquire) {
                self.try_complete_if_drained(downstream)
            } else {
                false
            };
            return (0, completed);
        }
        let Some(mut ready) = self.frames.try_enter() else {
            return (0, false);
        };
        let removed = Leaving::new(&self.entries);
        let mut pulled = 0u64;
        while pulled < demand {
            let next = if let Some(frame) = ready.peeked.take() {
                self.has_peeked.store(false, Ordering::Release);
                Some(frame)
            } else {
                ready.rx.poll()
            };
            let Some(frame) = next else {
                break;
            };
            if stop(&frame) {
                ready.peeked = Some(frame);
                self.has_peeked.store(true, Ordering::Release);
                break;
            }
            removed.add(1);
            consumer(frame);
            pulled += 1;
        }
        removed.leave_now();
        let completed = self.finishing.load(Ordering::Acquire)
            && ready.peeked.is_none()
            && ready.rx.is_empty()
            && self.entries.close_if_empty();
        ready.release_seq_cst();
        let completed_now = if completed {
            downstream.complete_and_fire()
        } else if !downstream.is_complete()
            && self.finishing.load(Ordering::SeqCst)
            && !self.entries.is_closed()
            && self.entries.count() == 0
        {
            self.try_complete_if_drained(downstream)
        } else {
            false
        };
        (pulled, completed_now)
    }

    /// Drains ready frames (both ordered and unordered, starting with `peeked`) up to `demand`
    /// through `receiver`.
    ///
    /// Returns `(pushed, completed_now)`.
    pub fn drain_to_receiver(
        &self,
        downstream: &DownstreamSlot,
        receiver: &FastReceiverRef<'_>,
        demand: u64,
    ) -> (u64, bool) {
        if demand == 0 || downstream.is_complete() {
            return (0, false);
        }
        let mut pushed = 0u64;
        if self.has_ready()
            && let Some(mut ready) = self.frames.try_enter()
        {
            let removed = Leaving::new(&self.entries);
            while pushed < demand && !downstream.is_complete() {
                let next = if let Some(frame) = ready.peeked.take() {
                    self.has_peeked.store(false, Ordering::Release);
                    Some(frame)
                } else {
                    ready.rx.poll()
                };
                let Some(frame) = next else {
                    break;
                };
                removed.add(1);
                receiver.push(frame);
                pushed += 1;
            }
            removed.leave_now();
            let completed = self.finishing.load(Ordering::Acquire)
                && ready.peeked.is_none()
                && ready.rx.is_empty()
                && self.entries.close_if_empty();
            ready.release_seq_cst();
            if completed {
                return (pushed, downstream.complete_and_fire());
            }
        }
        // Pairs with `ready.release_seq_cst()` above so a concurrent `finish()` cannot be missed.
        if self.finishing.load(Ordering::SeqCst) {
            return (pushed, self.try_complete_if_drained(downstream));
        }
        (pushed, false)
    }

    /// Stops accepting new ready frames and completes `downstream` once all already-queued frames
    /// drain. Returns `true` if this call completed `downstream`.
    pub fn finish(&self, downstream: &DownstreamSlot) -> bool {
        self.finishing.store(true, Ordering::SeqCst);
        self.try_complete_if_drained(downstream)
    }

    /// Completes `downstream` immediately without waiting for ready frames to drain.
    /// Returns `true` if this call completed `downstream`.
    pub fn complete(&self, downstream: &DownstreamSlot) -> bool {
        self.finishing.store(true, Ordering::Release);
        self.entries.close();
        downstream.complete_and_fire()
    }
}

/// Weak [`FrameSink`] handle into a [`ReadyQueue`].
///
/// Thread safe (`Send + Sync`, `Clone`). Breaks the reference cycle between undrained frames
/// queued inside a [`ReadyQueue`] and stream handles stored inside those frames (`ServerResponder`
/// -> `CancelHandle` / `DrainHandle` / `PeerEofHandle` / `StreamTxBudget`). Once the owning source
/// drops its `Arc<ReadyQueue>`, `offer` returns `Err(frame)` untouched.
#[derive(Clone)]
pub struct WeakReadySink(Weak<ReadyQueue>);

impl fmt::Debug for WeakReadySink {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WeakReadySink")
            .field("alive", &(self.0.strong_count() > 0))
            .finish()
    }
}

impl WeakReadySink {
    /// Creates a weak [`FrameSink`] pointing at `queue`.
    pub fn new(queue: &Arc<ReadyQueue>) -> Self {
        Self(Arc::downgrade(queue))
    }
}

impl FrameSink for WeakReadySink {
    #[inline]
    fn offer(&self, frame: FrameBox) -> Result<(), FrameBox> {
        match self.0.upgrade() {
            Some(queue) => queue.offer(frame),
            None => Err(frame),
        }
    }
}

/// The bounds of one visit of the key.
struct Visit {
    now: Instant,
    queued: QueuedBatch,
}

/// The inbox, ready queue, key, and downstream of one source.
///
/// Thread safe (`Send + Sync`), except [`arm`](Self::arm) and [`cancel`](Self::cancel), which
/// must only be called from [`Drive::run`].
pub struct Station<T: Drive> {
    producer: Producer<T::Event, Multi>,
    /// The inbox and the timeouts: state of the key, entered only by its holder.
    inbox: SourceCell<Inbox<T::Event>>,
    ready: ReadyQueue,
    key: KeySlot<Key<T>>,
    downstream: DownstreamSlot,
    clock: Clock,
    /// Counts the pushes of the key and the frames of [`Post`], so that each is routed by a hash of its own.
    seed: AtomicU64,
}

impl<T: Drive> fmt::Debug for Station<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Station")
            .field("has_ready", &self.has_ready())
            .field("finishing", &self.is_finishing())
            .field("complete", &self.is_complete())
            .finish_non_exhaustive()
    }
}

impl<T: Drive> Station<T> {
    /// Creates a new station owned by `owner` using `clock` for deadline checks.
    pub fn new(owner: Weak<T>, clock: Clock) -> Self {
        Self::with_timeouts(owner, clock, Timeouts::new())
    }

    pub(crate) fn with_timeouts(
        owner: Weak<T>,
        clock: Clock,
        timeouts: Timeouts<T::Event>,
    ) -> Self {
        let id = owner_id(&owner);
        let (_, queue_producer, queue_consumer) =
            MpscQueue::<T::Event>::with_pool_and_handles(16, 2);
        Self {
            producer: queue_producer,
            inbox: SourceCell::new(Inbox {
                events: queue_consumer,
                timeouts,
            }),
            ready: ReadyQueue::new(),
            key: KeySlot::with_key(Key::new(owner)),
            downstream: DownstreamSlot::new(),
            clock,
            seed: AtomicU64::new(id),
        }
    }

    /// Pushes `event` into the inbox; the key runs it at a later visit. Never waits.
    pub fn post(&self, event: T::Event) {
        // The queue is unbounded: it refuses nothing.
        let _ = self.producer.offer(event);
    }

    /// Offers a ready frame into the station's pullable ready queue. Never waits.
    ///
    /// Returns `Err(frame)` untouched if the station is finishing or complete.
    pub fn emit(&self, frame: FrameBox) -> Result<(), FrameBox> {
        if self.downstream.is_complete() {
            return Err(frame);
        }
        self.ready.offer(frame)
    }

    /// Borrows the station's pullable ready-frame queue.
    #[inline]
    pub fn ready(&self) -> &ReadyQueue {
        &self.ready
    }

    /// Returns `true` when at least one ready frame is peeked or queued.
    #[inline]
    pub fn has_ready(&self) -> bool {
        self.ready.has_ready()
    }

    /// The instant now, on the station's clock.
    pub fn now(&self) -> Instant {
        self.clock.now()
    }

    /// Arms `event_of(generation)` for `at`: `run` gets the event at the first visit at or after `at`. The owner
    /// cancels with the timer, or forgets its generation and ignores an event of one it no longer holds.
    ///
    /// # Panics
    /// Must only be called from [`Drive::run`]; panics if the inbox cell is entered concurrently or
    /// re-entrantly.
    pub fn arm<F: FnOnce(u64) -> T::Event>(&self, at: Instant, event_of: F) -> Result<Timer, F> {
        self.inbox.enter().timeouts.arm(at, event_of)
    }

    pub(crate) fn reserve_timer_slots(&self, capacity: usize) -> bool {
        self.inbox.enter().timeouts.reserve_slots(capacity).is_ok()
    }

    pub(crate) fn arm_reserved<F: FnOnce(u64) -> T::Event>(
        &self,
        at: Instant,
        event_of: F,
    ) -> Result<Timer, F> {
        self.inbox.enter().timeouts.arm_reserved(at, event_of)
    }

    /// Takes the event of `timer` out of the heap if it is still armed.
    ///
    /// # Panics
    /// Must only be called from [`Drive::run`]; panics if the inbox cell is entered concurrently or
    /// re-entrantly.
    pub fn cancel(&self, timer: Timer) -> bool {
        self.inbox.enter().timeouts.cancel(timer)
    }

    /// What one visit does: the events queued when it starts, then the timeouts due by then. The count is read
    /// after the instant, so an event queued before a deadline is in it.
    fn begin_visit(&self) -> Visit {
        let inbox = self.inbox.enter();
        let now = self.clock.now();
        Visit {
            now,
            queued: QueuedBatch::of(&inbox.events),
        }
    }

    /// The next event of the visit: one queued at its start, else one whose deadline had passed at its start.
    /// The entry is dropped before `run`, which may arm.
    fn next_event(&self, visit: &mut Visit) -> Option<T::Event> {
        let mut inbox = self.inbox.enter();
        if let Some(event) = visit.queued.next(&mut inbox.events) {
            return Some(event);
        }
        inbox.timeouts.pop_due(visit.now)
    }

    /// The source's `add_downstream`.
    pub fn add_downstream(&self, me: Arc<dyn LatticeSource>, downstream: Arc<dyn LatticeReceiver>) {
        self.downstream.attach(me, downstream);
    }

    /// The source's `pull`: drains ready frames up to `demand`, stopping before any frame for
    /// which `stop(&frame)` returns `true` (retaining that frame at the head for the next `pull`
    /// or `request`). Never pushes, never banks demand, never takes `KeySlot`, and never runs
    /// `Drive::run`.
    pub fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        self.ready.pull(&self.downstream, consumer, stop, demand).0
    }

    /// The source's `request`: first drains up to `demand` ready frames (both ordered and
    /// unordered) through `fast_receiver()`, then pushes the key if remaining demand is positive,
    /// the station is not finishing, the key is home, and the inbox holds something or a deadline
    /// has passed.
    pub fn request(&self, demand: u64) {
        if demand == 0 || self.downstream.is_complete() {
            return;
        }
        let Some(downstream) = self.downstream.fast_receiver() else {
            return;
        };
        let (pushed, completed) =
            self.ready
                .drain_to_receiver(&self.downstream, &downstream, demand);
        if completed {
            return;
        }
        let remaining = demand.saturating_sub(pushed);
        if remaining == 0 || self.ready.is_finishing() || self.downstream.is_complete() {
            return;
        }
        let Some(mut key) = self.key.take() else {
            return;
        };
        if self.ready.is_finishing() {
            self.key.home(key);
            self.ready.try_complete_if_drained(&self.downstream);
            return;
        }
        if self.producer.is_empty() && !self.deadline_passed() {
            self.key.home(key);
            return;
        }
        Key::arm(&mut key, self.seed.fetch_add(1, Ordering::Relaxed));
        downstream.push(key.into_box());
    }

    /// Whether the earliest deadline has passed. The caller holds the key, so no `run` is inside the heap.
    fn deadline_passed(&self) -> bool {
        let inbox = self.inbox.enter();
        inbox
            .timeouts
            .next_deadline()
            .is_some_and(|at| at <= self.clock.now())
    }

    /// Stops accepting new ready frames and new `Key` pushes, continues draining already-emitted
    /// ready frames via `pull` and `request`, and completes downstream once `ready` empties.
    /// Atomics only, callable from the key itself.
    pub fn finish(&self) {
        self.ready.finish(&self.downstream);
    }

    /// Returns `true` once [`finish`](Self::finish) or [`complete`](Self::complete) has been called.
    #[inline]
    pub fn is_finishing(&self) -> bool {
        self.ready.is_finishing()
    }

    /// Finishes the source immediately: the lattice lets go of it without waiting for ready frames
    /// to drain. Atomics only, callable from the key itself.
    pub fn complete(&self) {
        self.ready.complete(&self.downstream);
    }

    /// Returns `true` once the station has completed downstream.
    pub fn is_complete(&self) -> bool {
        self.downstream.is_complete()
    }

    /// Registers a one-shot callback invoked when the station completes.
    ///
    /// Fires immediately if already complete; refuses a second registration by returning
    /// `Err(callback)` untouched.
    pub fn on_complete(&self, callback: Callback) -> Result<(), Callback> {
        self.downstream.on_complete(callback)
    }
}

/// The key frame of a station: its `execute` runs the owner's events. Its id hash and the
/// station's starting routing seed derive from the owner's address so distinct stations spread
/// independently across workers.
struct Key<T: Drive> {
    owner: Weak<T>,
}

impl<T: Drive> Key<T> {
    fn new(owner: Weak<T>) -> TypedFrame<Self> {
        let id = owner_id(&owner);
        TypedFrame::new(FrameHeader::new(id), Self { owner })
    }

    /// Unordered, and a new routing hash for each push: the key may run on any worker.
    fn arm(frame: &mut TypedFrame<Self>, seed: u64) {
        frame.header_mut().randomize_hash(seed.wrapping_add(1));
    }
}

impl<T: Drive> Frame for Key<T> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        let Some(owner) = self.owner.upgrade() else {
            return Ok(());
        };
        if owner.station().is_finishing() {
            return Ok(());
        }
        // The key is one, and it is away while this runs: the entry cannot find the cell taken.
        let mut visit = owner.station().begin_visit();
        while !owner.station().is_finishing() {
            let Some(event) = owner.station().next_event(&mut visit) else {
                break;
            };
            owner.run(event);
        }
        Ok(())
    }

    /// The key goes home. (An owner that is gone has no home: the frame is dropped.)
    fn recycle(frame: TypedFrame<Self>) {
        if let Some(owner) = frame.owner.upgrade() {
            owner.station().key.home(frame);
        }
    }
}

impl<T: Drive> Drop for Key<T> {
    /// A key dropped without having run (a lattice that discarded it) must not strand the owner: a new one goes
    /// home. A key that is homed does not get here, and there is no other: the slot is empty.
    fn drop(&mut self) {
        if let Some(owner) = self.owner.upgrade() {
            owner
                .station()
                .key
                .home_replacement(Key::new(self.owner.clone()), |key| key.owner = Weak::new());
        }
    }
}

/// An unordered frame (like the station's key) that pushes an event into an owner's inbox when it runs: what an
/// I/O continuation hands the lattice for an event of a station. An I/O continuation posts nothing
/// itself: the owner hears that the operation ended only when this frame runs, which is after the `AsyncIo` handed
/// it out and stopped counting the operation as pending. A frame dropped without having run (a lattice that
/// discarded it) posts its event as it goes, so that the operation's end is never lost.
///
/// The frame is unordered, with a routing hash of its own, so that it may run on any worker: the events of different
/// owners, and of one owner, are independent as far as the lattice is concerned. Running one only pushes into the
/// inbox; the inbox keeps the order of the pushes and the key runs the events one at a time.
pub struct Post<T: Drive> {
    owner: Arc<T>,
    event: Option<T::Event>,
}

impl<T: Drive> fmt::Debug for Post<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Post")
            .field("pending", &self.event.is_some())
            .finish_non_exhaustive()
    }
}

impl<T: Drive> Post<T> {
    /// Constructs a type-erased [`FrameBox`] that posts `event` into `owner`'s station when
    /// executed (or on drop if discarded before execution).
    #[allow(
        clippy::new_ret_no_self,
        reason = "Post frames are always constructed directly as type-erased FrameBox"
    )]
    pub fn new(owner: Arc<T>, event: T::Event) -> FrameBox {
        let mut header = FrameHeader::new(0x5747_4154_494F_4E01);
        // The owner's address spreads the frames of different owners, its counter those of one owner.
        let owner_bits = Arc::as_ptr(&owner).cast::<()>().addr() as u64;
        let count = owner.station().seed.fetch_add(1, Ordering::Relaxed);
        header.randomize_hash(count.wrapping_add(owner_bits).wrapping_add(1));
        FrameBox::new(
            header,
            Self {
                owner,
                event: Some(event),
            },
        )
    }
}

impl<T: Drive> Drop for Post<T> {
    fn drop(&mut self) {
        if let Some(event) = self.event.take() {
            self.owner.station().post(event);
        }
    }
}

impl<T: Drive> Frame for Post<T> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        if let Some(event) = self.event.take() {
            self.owner.station().post(event);
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "../tests/unit/station.rs"]
mod tests;

#[cfg(test)]
#[path = "../tests/unit/station_timeouts.rs"]
pub(crate) mod timeout_tests;
