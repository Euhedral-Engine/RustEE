use super::IngestSink;
use crate::frames::FrameBox;
use crate::generics::{
    AbstractExecutor, DownstreamSlot, FastReceiverKind, FrameSink, LatticeReceiver, LatticeSource,
};
use euhedral_data_structures::atomics::{CachePadded, ClosableCount, Leaving};
use euhedral_data_structures::queues::PointerSlot;
use euhedral_data_structures::queues::partitioned::{
    PartitionedConsumer, PartitionedPointerMpscQueue, PartitionedProducer,
};
use euhedral_data_structures::queues::queue::{Multi, Single};
use euhedral_data_structures::sync::{Callback, ClaimCell, ClaimGuard, HotScope};
use std::any::Any;
use std::num::NonZeroUsize;
use std::panic::{self, AssertUnwindSafe};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering, fence};
use std::sync::{Arc, OnceLock, Weak};

type FrameProducer = PartitionedProducer<FrameBox, Multi, PointerSlot<FrameBox>>;
type Consumer = PartitionedConsumer<FrameBox, Single, PointerSlot<FrameBox>>;

/// The chunk size of the default queue. Under Miri it is small: initialising a chunk of the full size is most of what a
/// test that builds a queue costs there, and a small chunk also makes the tests cross chunk boundaries.
pub const DEFAULT_CHUNK: usize = if cfg!(miri) { 64 } else { 8192 };

/// When a source that was told to finish completes.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Ending {
    /// When a drain finds nothing to deliver and the queue is empty.
    Gracefully,
    /// As soon as a drain leaves the queue empty.
    Exhausted,
}

/// What an owner layered over the queue does when it completes and after each drain.
pub(super) trait Owner: Send + Sync {
    /// Completes the owner, as the lattice or a finished drain asks.
    fn complete(&self, source: &QueueSource);

    /// Runs after each drain lets go of the queue, and after a publication that raced the close.
    /// Must not block.
    fn drain_finished(&self, source: &QueueSource);
}

/// The lattice-facing side of a queue sink: a [`LatticeSource`] that delivers queued frames to
/// demand, and a [`FrameSink`] that queues them.
///
/// One drain holds the queue at a time: the `consumer` claim is Java's `draining` flag. A drain
/// blocked out by another leaves the delivery to it: a holder that is a `request` (or a `clear` or a discard) runs
/// again for requests that arrived while it held the queue, and nothing ever waits. A holder that is a `pull` does not:
/// a worker that entered from a pull must not push, so the request stays pending, with its demand banked, for the next
/// `request`.
///
/// Lifecycle calls set atomics and try the claim once: `close` closes the entry count and
/// completes the downstream slot, a kill sets the owner's kill switch, and `clear` sets
/// `clear_requested`. A holder applies them as it lets go (`drain_finished`), and the next
/// `request` or `pull` otherwise. `Drop` drops what is still queued plainly.
pub(crate) struct QueueSource {
    downstream: DownstreamSlot,
    /// Demand asked for and not yet delivered (Java's padded `demand`).
    demand: CachePadded<AtomicU64>,
    queue: PartitionedPointerMpscQueue<FrameBox>,
    producer: FrameProducer,
    consumer: ClaimCell<Consumer>,
    /// A request waiting for a drain: a wakeup, not outstanding demand, so an empty queue never
    /// spins (Java's `requestPending`).
    request_pending: AtomicBool,
    /// A `clear` waiting for whoever holds the queue.
    clear_requested: AtomicBool,
    /// A publication while closed may have missed the consumer claim.
    published_after_close: AtomicBool,
    finish: AtomicBool,
    /// Offers entered and frames still queued; its sign says whether publication has closed.
    entries: ClosableCount,
    ending: Ending,
    owner: OnceLock<Weak<dyn Owner>>,
    this: Weak<QueueSource>,
}

impl QueueSource {
    pub(super) fn new(partitions: NonZeroUsize, chunk_size: usize, ending: Ending) -> Arc<Self> {
        let (queue, producer, consumer) =
            PartitionedPointerMpscQueue::with_partitions_and_handles(partitions.get(), chunk_size);
        Arc::new_cyclic(|this: &Weak<Self>| Self {
            downstream: DownstreamSlot::new(),
            demand: CachePadded::new(AtomicU64::new(0)),
            producer,
            consumer: ClaimCell::new(consumer),
            queue,
            request_pending: AtomicBool::new(false),
            clear_requested: AtomicBool::new(false),
            published_after_close: AtomicBool::new(false),
            finish: AtomicBool::new(false),
            entries: ClosableCount::new(),
            ending,
            owner: OnceLock::new(),
            this: this.clone(),
        })
    }

    /// Hands completion and drain notifications to `owner`.
    pub(super) fn set_owner(&self, owner: Weak<dyn Owner>) {
        assert!(
            self.owner.set(owner).is_ok(),
            "the queue already has an owner"
        );
    }

    fn owner(&self) -> Option<Arc<dyn Owner>> {
        self.owner.get().and_then(Weak::upgrade)
    }

    pub(super) fn partitions(&self) -> usize {
        self.queue.partitions()
    }

    /// Queues `frame` with `offer`, unless publication has closed. The entry is counted first, and left again if
    /// the offer refuses or panics, so the count never stays above the frames queued.
    #[inline]
    fn publish(
        &self,
        frame: FrameBox,
        offer: impl FnOnce(&FrameProducer, FrameBox) -> Result<(), FrameBox>,
    ) -> Result<(), FrameBox> {
        let _hot = HotScope::enter();
        if !self.entries.enter() {
            self.entries.leave(1);
            return Err(frame);
        }
        let entered = Leaving::new(&self.entries);
        entered.add(1);
        #[cfg(test)]
        tests::run_before_offer_hook();
        offer(&self.producer, frame)?;
        entered.keep();
        // A forced close does not wait for publishers: a frame queued as the sink closes is seen either by
        // the drain after the close, or by its publisher here.
        fence(Ordering::SeqCst);
        if self.entries.is_closed()
            && let Some(owner) = self.owner()
        {
            // Chain racing publications so the consumer's swap acquires every signaled slot.
            self.published_after_close.swap(true, Ordering::SeqCst);
            owner.drain_finished(self);
        }
        Ok(())
    }

    #[inline]
    pub(super) fn offer(&self, frame: FrameBox) -> Result<(), FrameBox> {
        self.publish(frame, |producer, frame| producer.offer(frame))
    }

    #[inline]
    pub(super) fn offer_seeded(&self, seed: u64, frame: FrameBox) -> Result<(), FrameBox> {
        self.publish(frame, |producer, frame| producer.offer_seeded(seed, frame))
    }

    #[inline]
    pub(super) fn offer_to(&self, partition: usize, frame: FrameBox) -> Result<(), FrameBox> {
        if partition >= self.partitions() {
            return Err(frame);
        }
        self.publish(frame, |producer, frame| producer.offer_to(partition, frame))
    }

    #[inline]
    pub(super) fn size(&self) -> u64 {
        self.queue.size_long()
    }

    #[inline]
    pub(super) fn demand(&self) -> u64 {
        // A request past its admission check can bank demand after the closing reset.
        if self.downstream.is_complete() {
            return 0;
        }
        self.demand.load(Ordering::Acquire)
    }

    /// Adds `demand`, stopping at the largest value, and returns the total (Java's `accumulate`
    /// with a positive step, a compare-and-set loop).
    #[inline]
    fn add_demand(&self, demand: u64) -> u64 {
        self.demand
            .try_update(Ordering::SeqCst, Ordering::SeqCst, |current| {
                Some(current.saturating_add(demand))
            })
            .map_or_else(
                |current| current,
                |previous| previous.saturating_add(demand),
            )
    }

    /// Takes `delivered` off the demand, stopping at zero (Java's `accumulate` with a negative
    /// step), and returns what is left.
    #[inline]
    fn take_demand(&self, delivered: u64) -> u64 {
        self.demand
            .try_update(Ordering::SeqCst, Ordering::SeqCst, |current| {
                Some(current.saturating_sub(delivered))
            })
            .map_or_else(
                |current| current,
                |previous| previous.saturating_sub(delivered),
            )
    }

    /// Closes publication and completes the source, leaving what is queued, then fires its completion notification.
    pub(super) fn close(&self) {
        self.close_unfired();
        self.downstream.fire_completion();
    }

    /// Closes publication and completes the source. Once the caller releases the queued frames, it calls
    /// [`fire_completion`](Self::fire_completion).
    pub(super) fn close_unfired(&self) {
        self.entries.close();
        fence(Ordering::SeqCst);
        // Java forgets the demand (`lazySet(0)`) before it tells the receiver.
        self.demand.store(0, Ordering::Release);
        self.downstream.complete();
    }

    /// Fires the source's completion notification.
    pub(super) fn fire_completion(&self) {
        self.downstream.fire_completion();
    }

    /// Completes the source the way its owner does.
    fn complete_owner(&self) {
        match self.owner() {
            Some(owner) => owner.complete(self),
            None => self.close(),
        }
    }

    /// What runs after a drain lets go of the queue (Java's `onDrainFinished`): a waiting `clear`,
    /// then the owner's. A panic in either is raised after both have run.
    fn drain_finished(&self) {
        let cleared = self.apply_clear();
        if let Some(panic) = cleared {
            let _ = panic::catch_unwind(AssertUnwindSafe(|| {
                if let Some(owner) = self.owner() {
                    owner.drain_finished(self);
                }
            }));
            panic::resume_unwind(panic);
        }
        if let Some(owner) = self.owner() {
            owner.drain_finished(self);
        }
    }

    /// Completes the source once the queue has drained, as its [`Ending`] says. The source ends only when no offer
    /// is in: one that entered first is delivered, then the source ends.
    pub(super) fn finish(&self) {
        self.finish.store(true, Ordering::Release);
    }

    /// Closes publication, and so ends the source, if it is finishing and nothing is queued or entering.
    #[inline]
    fn end_if_drained(&self, delivered: u64) -> bool {
        self.finish.load(Ordering::Acquire)
            && (delivered == 0 || self.ending == Ending::Exhausted)
            && self.entries.close_if_empty()
    }

    /// The queue, unless a drain holds it.
    #[inline]
    fn try_hold(&self) -> Option<ClaimGuard<'_, Consumer>> {
        self.consumer.try_claim()
    }

    /// Hands every queued frame to `consume`, unless a drain holds the queue: that drain hands the
    /// frames queued behind it on when it lets go (Java's `discardQueued`). It serves no request. A panic in `consume`
    /// is raised after the rest are handed over and the release's tail has run.
    pub(super) fn discard_queued(&self, mut consume: impl FnMut(FrameBox)) {
        let mut panicked = None;
        loop {
            let Some(mut consumer) = self.try_hold() else {
                break;
            };
            self.published_after_close.swap(false, Ordering::SeqCst);
            self.drain_catching(&mut consumer, &mut consume, &mut panicked);
            // A racing publisher either takes the released claim or signals another drain.
            consumer.release_seq_cst();
            if !self.published_after_close.load(Ordering::SeqCst) {
                break;
            }
        }
        // No `drain_requests` here, as Java's `discardQueued` has none: this runs from the tail of a pull (the owner's
        // `drain_finished`) when a kill is under way, and a worker that entered from a pull must not push. The kill
        // completes the downstream right after, so no request is lost by leaving one pending.
        panicked = self.apply_clear().or(panicked);
        if let Some(panic) = panicked {
            panic::resume_unwind(panic);
        }
    }

    /// Hands every queued frame to `consume`, keeping the first panic and going on.
    fn drain_catching(
        &self,
        consumer: &mut Consumer,
        mut consume: impl FnMut(FrameBox),
        panicked: &mut Option<Box<dyn Any + Send>>,
    ) {
        let removed = Leaving::new(&self.entries);
        let deliver = |frame| {
            removed.add(1);
            if let Err(panic) = panic::catch_unwind(AssertUnwindSafe(|| consume(frame))) {
                panicked.get_or_insert(panic);
            }
        };
        #[cfg(test)]
        if let Some(visible) = tests::discard_visible_prefix() {
            consumer.drain_while(deliver, |_| false, visible);
            return;
        }
        consumer.drain_all(deliver);
    }

    /// Drops every queued frame plainly. A drain that holds the queue drops them when it lets go,
    /// so the call never waits.
    pub(super) fn clear(&self) {
        self.clear_requested.store(true, Ordering::SeqCst);
        let panicked = self.apply_clear();
        self.drain_requests();
        if let Some(panic) = panicked {
            panic::resume_unwind(panic);
        }
    }

    /// Drops the queued frames plainly while a `clear` is waiting, if the queue can be had. Only a
    /// holder takes the request off, so a `clear` that finds the queue held is answered by the
    /// holder. Returns the first panic from dropping a frame; the rest were dropped all the same.
    fn apply_clear(&self) -> Option<Box<dyn Any + Send>> {
        let mut panicked = None;
        while self.clear_requested.load(Ordering::SeqCst) {
            let Some(mut consumer) = self.try_hold() else {
                break;
            };
            if self.clear_requested.swap(false, Ordering::SeqCst) {
                self.drain_catching(&mut consumer, drop, &mut panicked);
            }
            consumer.release_seq_cst();
        }
        panicked
    }

    /// Delivers queued frames to the receiver while requests are waiting and no other drain holds
    /// the queue (Java's `drainRequests`).
    #[inline]
    fn drain_requests(&self) {
        // The wakeup is published before the claim is tried: the releasing holder either sees it,
        // or the requester takes the claim itself.
        while self.request_pending.load(Ordering::SeqCst) {
            #[cfg(test)]
            let after_claim = tests::before_request_claim();
            let Some(consumer) = self.try_hold() else {
                return;
            };
            #[cfg(test)]
            if let Some(after_claim) = after_claim {
                after_claim();
            }
            // One read-modify-write takes the wakeup and synchronizes with the store that set it,
            // so the demand banked before that store is seen below (a plain store of `false`
            // could overwrite a racing request's and leave this holder reading older demand).
            if !self.request_pending.swap(false, Ordering::SeqCst) {
                consumer.release_seq_cst();
                self.drain_finished();
                continue;
            }
            let delivered = match self.downstream.fast_receiver() {
                Some(receiver) if !self.downstream.is_complete() => {
                    // Counted before each push, so a push that panics still counts: the frame
                    // left the queue.
                    let pushed = Leaving::new(&self.entries);
                    let mut guard = RequestDrainGuard {
                        source: self,
                        consumer: Some(consumer),
                        pushed: &pushed,
                    };
                    let demand = self.demand.load(Ordering::SeqCst);
                    let queue = guard.consumer.as_mut().expect("held until disarmed");
                    let delivered = match receiver.kind() {
                        FastReceiverKind::Interceptor(interceptor) => queue.drain_while(
                            |frame| {
                                pushed.add(1);
                                interceptor.push_direct(frame);
                            },
                            |_| self.downstream.is_complete(),
                            demand,
                        ),
                        FastReceiverKind::DefaultExec(executor) => queue.drain_while(
                            |frame| {
                                pushed.add(1);
                                executor.run(frame);
                            },
                            |_| self.downstream.is_complete(),
                            demand,
                        ),
                        FastReceiverKind::Custom(custom) => queue.drain_while(
                            |frame| {
                                pushed.add(1);
                                custom.push(frame);
                            },
                            |_| self.downstream.is_complete(),
                            demand,
                        ),
                    };
                    let consumer = guard.consumer.take().expect("held until disarmed");
                    // Accounted before the claim is released, so the next holder cannot
                    // over-deliver.
                    self.take_demand(delivered);
                    pushed.leave_now();
                    consumer.release_seq_cst();
                    Some(delivered)
                }
                _ => {
                    consumer.release_seq_cst();
                    None
                }
            };
            self.drain_finished();
            // A request refused while the queue was held (or while `drain_finished` held it) is
            // seen by the loop's condition.
            if let Some(delivered) = delivered
                && self.end_if_drained(delivered)
            {
                self.complete_owner();
            }
        }
    }

    /// Monomorphized pull path used by concrete internal dispatch.
    #[inline]
    pub(crate) fn pull_generic(
        &self,
        consumer: &mut impl FnMut(FrameBox),
        stop: &mut impl FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        if demand == 0 || self.downstream.is_complete() || self.downstream.receiver().is_none() {
            return 0;
        }
        let Some(queue) = self.try_hold() else {
            return 0;
        };
        // Counted before each hand-over, so a consumer that panics still counts: the frame left the queue.
        let removed = Leaving::new(&self.entries);
        let mut guard = PullDrainGuard {
            source: self,
            queue: Some(queue),
            removed: &removed,
        };
        let pulled = guard
            .queue
            .as_mut()
            .expect("held until disarmed")
            .drain_while(
                |frame| {
                    removed.add(1);
                    consumer(frame);
                },
                |frame| self.downstream.is_complete() || stop(frame),
                demand,
            );
        let queue = guard.queue.take().expect("held until disarmed");
        removed.leave_now();
        queue.release_seq_cst();
        // The tail of a pull is lifecycle work only: the waiting `clear` and the owner's hook. It serves no request and
        // pushes nothing (a worker that entered from a pull must not push): a request refused the queue while this pull
        // held it stays pending, with its demand banked, for the next `request`.
        self.drain_finished();
        if self.end_if_drained(pulled) {
            self.complete_owner();
        }
        pulled
    }

    /// Concrete request path used by internal dispatch.
    #[inline]
    pub(crate) fn request_direct(&self, demand: u64) {
        if demand == 0 || self.downstream.is_complete() || self.downstream.receiver().is_none() {
            return;
        }
        #[cfg(test)]
        race::before_banking();
        self.add_demand(demand);
        self.request_pending.store(true, Ordering::SeqCst);
        self.drain_requests();
    }
}

/// Accounts pushed demand, releases the queue claim, and runs `drain_finished` if a request drain
/// unwinds before the guard is disarmed.
struct RequestDrainGuard<'a> {
    source: &'a QueueSource,
    consumer: Option<ClaimGuard<'a, Consumer>>,
    pushed: &'a Leaving<'a>,
}

impl Drop for RequestDrainGuard<'_> {
    fn drop(&mut self) {
        if let Some(consumer) = self.consumer.take() {
            // What was pushed is off the demand, so a later holder pushes no more than was asked
            // for.
            self.source.take_demand(self.pushed.held());
            self.pushed.leave_now();
            consumer.release_seq_cst();
            let _ = panic::catch_unwind(AssertUnwindSafe(|| self.source.drain_finished()));
        }
    }
}

/// Counts out what the pull removed, releases the queue claim, and runs `drain_finished` if a pull drain unwinds
/// before the guard is disarmed.
struct PullDrainGuard<'a> {
    source: &'a QueueSource,
    queue: Option<ClaimGuard<'a, Consumer>>,
    removed: &'a Leaving<'a>,
}

impl Drop for PullDrainGuard<'_> {
    fn drop(&mut self) {
        if let Some(queue) = self.queue.take() {
            self.removed.leave_now();
            queue.release_seq_cst();
            let _ = panic::catch_unwind(AssertUnwindSafe(|| self.source.drain_finished()));
        }
    }
}

impl Drop for QueueSource {
    /// Drops every frame still queued plainly.
    fn drop(&mut self) {
        self.consumer.get_mut().drain_all(drop);
    }
}

impl LatticeSource for QueueSource {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        self.downstream.attach(self.clone(), downstream);
    }

    /// Hands queued frames to `consumer`, unless another drain holds the queue. It pushes nothing,
    /// not even as it lets go: a request that arrives meanwhile stays pending, with its demand
    /// banked, and the next `request` delivers it. A drain stops once the source completes.
    #[inline]
    fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        self.pull_generic(
            &mut |frame| consumer(frame),
            &mut |frame| stop(frame),
            demand,
        )
    }

    /// Adds `demand` and delivers queued frames up to the total demand.
    #[inline]
    fn request(&self, demand: u64) {
        self.request_direct(demand);
    }

    /// Completes the source the way its owner does.
    fn complete(&self) {
        self.complete_owner();
    }

    #[inline]
    fn is_complete(&self) -> bool {
        self.downstream.is_complete()
    }

    fn on_complete(&self, callback: Callback) -> Result<(), Callback> {
        self.downstream.on_complete(callback)
    }

    #[doc(hidden)]
    fn fast_source_erased(&self) -> Option<Box<dyn Any>> {
        self.this
            .upgrade()
            .map(|source| Box::new(source) as Box<dyn Any>)
    }
}

impl FrameSink for QueueSource {
    /// Queues `frame` in a random partition, or hands it back once publication has closed.
    #[inline]
    fn offer(&self, frame: FrameBox) -> Result<(), FrameBox> {
        QueueSource::offer(self, frame)
    }
}

/// A partitioned queue that any thread publishes frames to, delivered to the lattice as it asks.
///
/// Frames in one partition are delivered in order; partitions have no order between them. A pull
/// leaves a matching frame queued and stops that partition only. Other partitions can still
/// supply frames up to the remaining demand. A handoff past its completion check may finish
/// after completion. The next check stops delivery.
pub struct QueueIngestSink {
    source: Arc<QueueSource>,
}

impl Default for QueueIngestSink {
    /// One partition.
    fn default() -> Self {
        Self::new()
    }
}

impl QueueIngestSink {
    /// One partition.
    pub fn new() -> Self {
        Self::with_partitions(NonZeroUsize::MIN)
    }

    pub fn with_partitions(partitions: NonZeroUsize) -> Self {
        Self {
            source: QueueSource::new(partitions, DEFAULT_CHUNK, Ending::Gracefully),
        }
    }

    pub fn partitions(&self) -> usize {
        self.source.partitions()
    }

    /// Queues `frame` in a random partition, or hands it back untouched once the sink has completed. While the sink
    /// completes gracefully an offer is accepted until it has really ended, and handed back after.
    #[inline]
    pub fn offer(&self, frame: FrameBox) -> Result<(), FrameBox> {
        self.source.offer(frame)
    }

    /// Queues `frame` in the partition `seed` picks: the same seed always picks the same one.
    #[inline]
    pub fn offer_seeded(&self, seed: u64, frame: FrameBox) -> Result<(), FrameBox> {
        self.source.offer_seeded(seed, frame)
    }

    /// Queues `frame` in `partition`, or returns it untouched if the partition is out of range
    /// or the sink has completed.
    #[inline]
    pub fn offer_to(&self, partition: usize, frame: FrameBox) -> Result<(), FrameBox> {
        self.source.offer_to(partition, frame)
    }

    /// Drops every queued frame plainly. If a drain holds the queue it drops them when it lets go,
    /// so the call never waits, and may be made from a drain.
    pub fn clear(&self) {
        self.source.clear();
    }

    /// Frames queued, give or take those being published or drained.
    pub fn size(&self) -> u64 {
        self.source.size()
    }

    /// Demand asked for and not yet delivered, or zero after completion.
    pub fn demand(&self) -> u64 {
        self.source.demand()
    }

    /// Completes the sink once the lattice has drained the queue. Frames may still be published
    /// until then: an accepted frame is always delivered, and an offer after the end is handed back untouched.
    pub fn complete_gracefully(&self) {
        self.source.finish();
    }
}

impl IngestSink for QueueIngestSink {
    fn delegate(&self) -> Arc<dyn LatticeSource> {
        self.source.clone()
    }

    /// Stops publication and detaches from the lattice; queued frames stay until cleared. An offer racing it may be
    /// accepted and stranded: the frame stays queued and never runs.
    fn complete(&self) {
        // Completing is lifecycle work, also when a frame does it.
        let _cold = HotScope::leave();
        self.source.close();
    }

    fn is_complete(&self) -> bool {
        self.source.is_complete()
    }
}

#[cfg(test)]
#[path = "../../tests/unit/ingest/queue.rs"]
pub(super) mod tests;

#[cfg(test)]
#[path = "../../tests/unit/ingest/queue/race.rs"]
mod race;
