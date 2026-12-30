//! The lattice source that serves one partition.

use std::fmt;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, OnceLock};

use euhedral_core::frames::{FrameBox, TypedFrame};
use euhedral_core::generics::{
    DownstreamSlot, LatticeReceiver, LatticeSource, SourceCell, SourceGuard,
    contain_completion_panic,
};
use euhedral_core::ingest::{DeadLetterHandle, DeadLetterReason, give_up};
use euhedral_data_structures::atomics::{ClosableCount, Leaving};
use euhedral_data_structures::queues::queue_utils::MAX_SIZE;
use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single};
use euhedral_data_structures::sync::{Callback, CompletionHook};

use super::pool::{DEFAULT_CHUNK, WorkPoolError};
use super::waiting::{Deferrable, Deferred, Wait};
use crate::clock::Clock;

/// The user's readiness check: called with `(partition, limit, emit)` once per `request()` while
/// demand remains (`limit > 0`), never on `pull()`. Must emit at most `limit` ready frames via
/// `emit` and never block.
pub type Readiness = dyn Fn(usize, u64, &mut dyn FnMut(FrameBox)) + Send + Sync;

/// Configuration for a standalone [`WorkSource`].
#[derive(Clone)]
pub struct WorkSourceSpec {
    pub(super) partition: usize,
    pub(super) timelines: usize,
    pub(super) clock: Clock,
    pub(super) chunk_size: usize,
    pub(super) readiness: Option<Arc<Readiness>>,
    pub(super) ordered: bool,
    pub(super) dead_letters: Option<DeadLetterHandle>,
    pub(super) kill_switch: Option<Arc<AtomicBool>>,
}

impl WorkSourceSpec {
    /// A source with `timelines` timeline heaps reading time from `clock`, partition index 0,
    /// unordered delivery, and the default queue chunk size.
    pub fn new(timelines: usize, clock: Clock) -> Self {
        Self {
            partition: 0,
            timelines,
            clock,
            chunk_size: DEFAULT_CHUNK,
            readiness: None,
            ordered: false,
            dead_letters: None,
            kill_switch: None,
        }
    }

    /// The partition index passed to [`Readiness`] (default 0).
    pub fn with_partition(mut self, partition: usize) -> Self {
        self.partition = partition;
        self
    }

    /// Frames per queue chunk, rounded up to a power of two (default 1024; 64 under Miri).
    /// [`WorkSource::new`] refuses 0 and values above `MAX_SIZE` (2^30) with
    /// [`WorkPoolError::ChunkSize`].
    pub fn with_chunk_size(mut self, frames: usize) -> Self {
        self.chunk_size = frames;
        self
    }

    /// A readiness check called once per `request()` while demand remains; see [`Readiness`].
    pub fn with_readiness(
        mut self,
        readiness: impl Fn(usize, u64, &mut dyn FnMut(FrameBox)) + Send + Sync + 'static,
    ) -> Self {
        self.readiness = Some(Arc::new(readiness));
        self
    }

    /// Hands out frames in offer order: a live front that is not ready holds the frames behind it
    /// until it is ready.
    pub fn with_ordered(mut self) -> Self {
        self.ordered = true;
        self
    }

    /// Receives alive frames still held when the source closes or drops, with
    /// [`DeadLetterReason::SourceDropped`].
    pub fn with_dead_letters(mut self, handle: DeadLetterHandle) -> Self {
        self.dead_letters = Some(handle);
        self
    }

    /// Gives the source the kill switch checked when releasing waiting frames: while set, killed
    /// waiting frames are released on the next visit even when an earlier live frame is not ready
    /// yet.
    pub fn with_kill_switch(mut self, kill_switch: Arc<AtomicBool>) -> Self {
        self.kill_switch = Some(kill_switch);
        self
    }
}

impl fmt::Debug for WorkSourceSpec {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WorkSourceSpec")
            .field("partition", &self.partition)
            .field("timelines", &self.timelines)
            .field("chunk_size", &self.chunk_size)
            .field("ordered", &self.ordered)
            .field("has_readiness", &self.readiness.is_some())
            .field("has_dead_letters", &self.dead_letters.is_some())
            .field("has_kill_switch", &self.kill_switch.is_some())
            .finish_non_exhaustive()
    }
}

/// What only the worker inside the source touches.
struct Partition<F> {
    incoming: Consumer<TypedFrame<F>, Single>,
    deferred: Deferred<F>,
}

fn give_up_frame<F: Deferrable>(mut frame: TypedFrame<F>, dead_letters: Option<&DeadLetterHandle>) {
    if let Err(payload) = catch_unwind(AssertUnwindSafe(|| {
        frame.stranded();
    })) {
        log::error!("Deferrable::stranded panicked during give_up_frame");
        let _ = catch_unwind(AssertUnwindSafe(move || drop(payload)));
    }
    give_up(
        frame.into_box(),
        dead_letters,
        DeadLetterReason::SourceDropped,
    );
}

fn drain_partition<F: Deferrable>(
    state: &mut Partition<F>,
    dead_letters: Option<&DeadLetterHandle>,
) {
    state
        .incoming
        .drain_all(|frame| give_up_frame(frame, dead_letters));
    state
        .deferred
        .drain_all(|frame| give_up_frame(frame, dead_letters));
}

/// Serves one partition of a [`WorkPool`](super::WorkPool) (or a standalone source) to the lattice,
/// queuing frames offered to it. Once closed or dropped, held frames are told
/// [`Deferrable::stranded`] and released without running any frame lifecycle method (alive frames
/// go to the optional [`DeadLetterHandle`] with [`DeadLetterReason::SourceDropped`]). Thread safe.
pub struct WorkSource<F> {
    partition: usize,
    timelines: usize,
    downstream: DownstreamSlot,
    /// The pool's own notification: fires where `downstream`'s callback does, and is never the user's slot.
    released: CompletionHook,
    clock: Clock,
    readiness: Option<Arc<Readiness>>,
    ordered: bool,
    dead_letters: OnceLock<DeadLetterHandle>,
    kill_switch: Option<Arc<AtomicBool>>,
    /// Offers entered and frames held (queued or deferred); its sign says whether admission has closed.
    entries: ClosableCount,
    /// A graceful close was asked for: the source ends when a visit leaves it with nothing held.
    finish: AtomicBool,
    producer: Producer<TypedFrame<F>, Multi>,
    state: SourceCell<Partition<F>>,
    drain_fn: fn(&mut Partition<F>, Option<&DeadLetterHandle>),
}

/// Holds the visit claim until normal departure or unwind recovery.
struct VisitGuard<'a, F> {
    source: &'a WorkSource<F>,
    state: Option<SourceGuard<'a, Partition<F>>>,
}

impl<F> Drop for VisitGuard<'_, F> {
    #[cold]
    fn drop(&mut self) {
        if let Some(state) = self.state.take() {
            state.release_seq_cst();
            if self.source.downstream.is_complete() {
                contain_completion_panic(|| self.source.drop_held());
            }
        }
    }
}

impl<F: Deferrable> WorkSource<F> {
    /// Builds a standalone source from `spec`. Refuses `chunk_size` outside `1..=MAX_SIZE` with
    /// [`WorkPoolError::ChunkSize`].
    pub fn new(spec: WorkSourceSpec) -> Result<Self, WorkPoolError> {
        if spec.chunk_size == 0 || spec.chunk_size as u64 > MAX_SIZE {
            return Err(WorkPoolError::ChunkSize(spec.chunk_size));
        }
        let dead_letters = match spec.dead_letters {
            Some(handle) => OnceLock::from(handle),
            None => OnceLock::new(),
        };
        let (_, queue_producer, queue_consumer) = MpscQueue::new_with_handles(spec.chunk_size);
        Ok(Self {
            partition: spec.partition,
            timelines: spec.timelines,
            downstream: DownstreamSlot::new(),
            released: CompletionHook::new(),
            clock: spec.clock,
            readiness: spec.readiness,
            ordered: spec.ordered,
            dead_letters,
            kill_switch: spec.kill_switch,
            entries: ClosableCount::new(),
            finish: AtomicBool::new(false),
            producer: queue_producer,
            state: SourceCell::new(Partition {
                incoming: queue_consumer,
                deferred: Deferred::new(spec.timelines),
            }),
            drain_fn: drain_partition::<F>,
        })
    }

    /// Ends a visit. A close that found the visit in flight left the held frames to it. `delivered` is what the
    /// visit handed out.
    fn leave(&self, state: SourceGuard<'_, Partition<F>>, delivered: u64) {
        state.release_seq_cst();
        if self.downstream.is_complete() {
            self.drop_held();
        } else if self.end_if_drained(delivered) {
            self.downstream.complete();
            self.fire_completion();
        }
    }

    /// Closes admission, and so ends the source, if a graceful close was asked for, the visit that just left handed
    /// out nothing, and no frame is held or being offered.
    fn end_if_drained(&self, delivered: u64) -> bool {
        self.finish.load(Ordering::Acquire) && delivered == 0 && self.entries.close_if_empty()
    }

    /// Queues `frame` on this source. Hands it back untouched when the source is complete or has ended, or the
    /// frame waits on a timeline the source does not have. While a graceful close is under way an offer is
    /// accepted until the source has really ended, and handed back after. Thread safe.
    pub fn offer(&self, frame: TypedFrame<F>) -> Result<(), TypedFrame<F>> {
        if self.downstream.is_complete() {
            return Err(frame);
        }
        if let Some(Wait::Timeline { timeline, .. }) = frame.wait()
            && timeline >= self.timelines
        {
            return Err(frame);
        }
        // The entry stays counted while the frame is held, and is left again if the offer refuses.
        let admitted = self.entries.enter();
        let entered = Leaving::new(&self.entries);
        entered.add(1);
        if !admitted {
            return Err(frame);
        }
        self.producer.offer(frame)?;
        entered.keep();
        Ok(())
    }

    #[inline]
    fn visit_and_leave(
        &self,
        state: SourceGuard<'_, Partition<F>>,
        demand: u64,
        stop: impl FnMut(&FrameBox) -> bool,
        out: impl FnMut(FrameBox),
        with_readiness: bool,
    ) -> u64 {
        let mut guard = VisitGuard {
            source: self,
            state: Some(state),
        };
        let total = self.visit(
            guard.state.as_mut().expect("visit holds the claim"),
            demand,
            stop,
            out,
            with_readiness,
        );
        self.leave(guard.state.take().expect("visit holds the claim"), total);
        total
    }

    /// One visit: hands `out` up to `demand` frames, and reports how many.
    fn visit(
        &self,
        state: &mut Partition<F>,
        demand: u64,
        mut stop: impl FnMut(&FrameBox) -> bool,
        mut out: impl FnMut(FrameBox),
        with_readiness: bool,
    ) -> u64 {
        let now = self.clock.now();
        let sweep_killed = self
            .kill_switch
            .as_ref()
            .is_some_and(|switch| switch.load(Ordering::Acquire));
        let Partition { incoming, deferred } = state;
        // Counted before each hand-over, so an `out` that panics still counts: the frame left.
        let left = Leaving::new(&self.entries);
        let (mut total, stopped) =
            deferred.release(now, demand, sweep_killed, &mut stop, &mut |frame| {
                left.add(1);
                out(frame);
            });
        if stopped {
            return total;
        }
        if with_readiness
            && total < demand
            && let Some(readiness) = self.readiness.as_ref()
        {
            readiness(self.partition, demand - total, &mut |frame| {
                out(frame);
                total = total.saturating_add(1);
            });
        }
        while total < demand {
            let room = demand - total;
            let taken = incoming.drain_while(
                |frame| {
                    if !self.ordered
                        && frame.is_alive()
                        && let Some(wait) = frame.wait()
                        && !frame.is_ready(now)
                    {
                        if let Err(frame) = deferred.defer(frame, wait) {
                            left.add(1);
                            give_up_frame(frame, self.dead_letters.get());
                        }
                        return;
                    }
                    left.add(1);
                    out(frame.into_box());
                    total = total.saturating_add(1);
                },
                |frame| {
                    // Ordered: a live front that is not ready holds its partition, and is checked before the caller's stop.
                    (self.ordered
                        && frame.is_alive()
                        && frame.wait().is_some()
                        && !frame.is_ready(now))
                        || stop(frame.as_box())
                },
                room,
            );
            if taken == 0 {
                break;
            }
        }
        total
    }
}

impl<F> WorkSource<F> {
    /// The partition index of this source.
    pub fn partition(&self) -> usize {
        self.partition
    }

    /// Sets the dead-letter handle once; returns `Err(handle)` untouched if one is already set.
    /// Alive frames still held when the source closes or drops are sent to `handle` with
    /// [`DeadLetterReason::SourceDropped`]. Thread safe.
    pub fn set_dead_letters(&self, handle: DeadLetterHandle) -> Result<(), DeadLetterHandle> {
        self.dead_letters.set(handle)
    }

    /// Closes the downstream slot without draining held frames yet.
    pub(super) fn close_downstream(&self) {
        self.downstream.complete();
    }

    /// Whether admission has closed, either by forced close or because a graceful close ended empty.
    /// Thread safe.
    pub fn is_admission_closed(&self) -> bool {
        self.downstream.is_complete() || self.entries.is_closed()
    }

    /// Runs `notify` when the source has released what it holds, once. Meant for the pool, once, as it is built.
    pub(super) fn on_released(&self, notify: Callback) -> Result<(), Callback> {
        self.released.register(notify)
    }

    /// Fires the pool's notification before the source's notification. Callback panics on this path
    /// are caught and logged. An overlapping registration can run a stored callback.
    fn fire_completion(&self) {
        contain_completion_panic(|| {
            self.released.fire();
        });
        self.downstream.fire_completion();
    }

    /// Releases held frames without running or finalizing them, then fires the completion notifications.
    /// Call after closing the downstream slot. A visit in flight holds the state and fires the notifications
    /// after it releases the frames.
    pub(super) fn drop_held(&self) {
        if let Some(mut state) = self.state.try_enter() {
            (self.drain_fn)(&mut state, self.dead_letters.get());
            drop(state);
            self.fire_completion();
        }
    }

    /// Starts a graceful close: the source ends, completing its slot and firing its notification, once a visit
    /// leaves it holding nothing. Frames offered until then are accepted and delivered; an offer after the end is
    /// handed back untouched. A frame whose `Wait` never ends keeps it open; [`close`](Self::close)
    /// forces it. Idempotent and thread safe.
    pub fn complete_gracefully(&self) {
        self.finish.store(true, Ordering::Release);
    }

    /// Refuses all further offers and visits, notifies downstream completion, and releases held
    /// frames without running or finalizing them. Idempotent and thread safe.
    pub fn close(&self) {
        self.close_downstream();
        self.drop_held();
    }
}

impl<F> Drop for WorkSource<F> {
    fn drop(&mut self) {
        self.close();
    }
}

impl<F> fmt::Debug for WorkSource<F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WorkSource")
            .field("partition", &self.partition)
            .field("downstream", &self.downstream)
            .finish_non_exhaustive()
    }
}

impl<F: Deferrable> LatticeSource for WorkSource<F> {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        self.downstream.attach(self.clone(), downstream);
    }

    fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        if demand == 0 || self.downstream.is_complete() {
            return 0;
        }
        let Some(state) = self.state.try_enter() else {
            return 0;
        };
        self.visit_and_leave(state, demand, stop, consumer, false)
    }

    fn request(&self, demand: u64) {
        if demand == 0 {
            return;
        }
        let Some(receiver) = self.downstream.fast_receiver() else {
            return;
        };
        let Some(state) = self.state.try_enter() else {
            return;
        };
        self.visit_and_leave(state, demand, |_| false, |frame| receiver.push(frame), true);
    }

    fn complete(&self) {
        self.close();
    }

    fn is_complete(&self) -> bool {
        self.downstream.is_complete()
    }

    fn on_complete(&self, callback: Callback) -> Result<(), Callback> {
        self.downstream.on_complete(callback)
    }
}
