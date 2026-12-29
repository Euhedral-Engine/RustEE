use super::IngestSink;
use super::queue::{DEFAULT_CHUNK, Ending, Owner, QueueSource};
use crate::frames::{Chain, FrameBox, Outcome, PipelineBuilder, PipelineFrame, TypedFrame};
use crate::generics::{FrameSink, LatticeSource};
use crate::impls::FrameManager;
use euhedral_data_structures::pool::{PoolRecycler, SinglePool};
use std::cell::UnsafeCell;
use std::error::Error;
use std::fmt;
use std::num::NonZeroUsize;
use std::panic::{self, AssertUnwindSafe};
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicU64, Ordering};
use std::sync::{Arc, Weak};

/// Set in the admission word once admission closes; the rest counts accepted chains that have not
/// finished.
const ADMISSION_CLOSED: u64 = 1 << 63;

/// Input refused because the runner no longer admits chains; the input is handed back.
pub struct AdmissionClosed<I>(pub I);

impl<I> fmt::Debug for AdmissionClosed<I> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("AdmissionClosed(..)")
    }
}

impl<I> fmt::Display for AdmissionClosed<I> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("pipeline admission is closed")
    }
}

impl<I> Error for AdmissionClosed<I> {}

/// A partitioned submission refused before the runner takes ownership of its input.
pub enum PartitionAdmissionError<I> {
    /// The runner no longer admits chains.
    AdmissionClosed(AdmissionClosed<I>),
    /// The requested partition is out of range.
    InvalidPartition {
        partition: usize,
        partitions: usize,
        input: I,
    },
}

impl<I> fmt::Debug for PartitionAdmissionError<I> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::AdmissionClosed(closed) => fmt::Debug::fmt(closed, f),
            Self::InvalidPartition {
                partition,
                partitions,
                ..
            } => f
                .debug_struct("InvalidPartition")
                .field("partition", partition)
                .field("partitions", partitions)
                .finish_non_exhaustive(),
        }
    }
}

impl<I> fmt::Display for PartitionAdmissionError<I> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::AdmissionClosed(closed) => fmt::Display::fmt(closed, f),
            Self::InvalidPartition {
                partition,
                partitions,
                ..
            } => write!(
                f,
                "partition {partition} is out of range for {partitions} partitions"
            ),
        }
    }
}

impl<I> Error for PartitionAdmissionError<I> {}

/// How a submitted chain ended: an [`Outcome`] published once by the chain's last frame. Nothing
/// waits: [`take`](Self::take) is `None` until the chain has ended. A reader can only check and take.
/// Thread safe: one chain publishes while any thread checks and takes.
///
/// A chain that is dropped without ending (a lattice closed under it) publishes [`Outcome::Cancelled`], so a reader never has to
/// infer that nothing is coming.
pub struct OutcomeSlot {
    /// [`EMPTY`], [`WRITING`], [`SET`] or [`TAKING`]: who may touch `outcome`.
    state: AtomicU8,
    outcome: UnsafeCell<Option<Outcome>>,
    /// The runner's pool of slots, which a slot rejoins when its chain has ended.
    home: PoolRecycler<Arc<OutcomeSlot>>,
}

const EMPTY: u8 = 0;
const WRITING: u8 = 1;
const SET: u8 = 2;
const TAKING: u8 = 3;

// SAFETY: `outcome` is touched only by the one thread whose compare-exchange moved `state` to
// WRITING or TAKING, and `Outcome` is `Send`; `home` is a multi-producer recycler, shared by design.
unsafe impl Sync for OutcomeSlot {}

impl OutcomeSlot {
    #[inline]
    fn publish(&self, outcome: Outcome) {
        let claimed = self
            .state
            .compare_exchange(EMPTY, WRITING, Ordering::Acquire, Ordering::Relaxed)
            .is_ok();
        debug_assert!(claimed, "a chain ends once");
        if claimed {
            // SAFETY: WRITING gives this call alone access to `outcome`.
            unsafe { *self.outcome.get() = Some(outcome) };
            self.state.store(SET, Ordering::Release);
        }
    }

    /// Empties the slot for its next chain; only a slot nobody else holds can be reached.
    fn clear(&mut self) {
        *self.outcome.get_mut() = None;
        *self.state.get_mut() = EMPTY;
    }

    /// Publishes `outcome` and returns the slot to the runner's pool.
    pub(crate) fn finish(self: Arc<Self>, outcome: Outcome) {
        self.publish(outcome);
        self.home.clone().recycle(self);
    }

    /// Whether the chain has ended and its outcome has not been taken.
    #[inline]
    pub fn is_set(&self) -> bool {
        self.state.load(Ordering::Acquire) == SET
    }

    /// The outcome, once the chain has ended; `None` before, and after it was taken.
    #[inline]
    pub fn take(&self) -> Option<Outcome> {
        self.state
            .compare_exchange(SET, TAKING, Ordering::Acquire, Ordering::Relaxed)
            .ok()?;
        // SAFETY: TAKING gives this call alone access to `outcome`, and the acquire makes the
        // publisher's write visible.
        let outcome = unsafe { (*self.outcome.get()).take() };
        self.state.store(EMPTY, Ordering::Release);
        outcome
    }
}

impl fmt::Debug for OutcomeSlot {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("OutcomeSlot")
            .field("set", &self.is_set())
            .finish()
    }
}

/// A slot from `slots` that no reader holds, emptied, or a new one that rejoins `slots` when its chain ends. A slot a reader
/// still holds is dropped from the pool.
pub(crate) fn reusable_slot(slots: &mut SinglePool<Arc<OutcomeSlot>>) -> Arc<OutcomeSlot> {
    while let Some(mut slot) = slots.take() {
        if let Some(unshared) = Arc::get_mut(&mut slot) {
            unshared.clear();
            return slot;
        }
    }
    Arc::new(OutcomeSlot {
        state: AtomicU8::new(EMPTY),
        outcome: UnsafeCell::new(None),
        home: slots.recycler(),
    })
}

/// What a runner shares with its chains and with whoever closes it.
struct Shared {
    source: Arc<QueueSource>,
    kill_switch: Arc<AtomicBool>,
    admission: AtomicU64,
    cancellation_ready: AtomicBool,
}

impl Shared {
    /// Counts in one more chain, unless admission is closed.
    #[inline]
    fn admit(&self) -> bool {
        self.admission
            .try_update(Ordering::AcqRel, Ordering::Acquire, |state| {
                (state & ADMISSION_CLOSED == 0).then_some(state + 1)
            })
            .is_ok()
    }

    /// Counts a chain out; the last one after admission closed ends the source.
    #[inline]
    fn chain_finished(&self) {
        if self.admission.fetch_sub(1, Ordering::AcqRel) - 1 == ADMISSION_CLOSED {
            self.end();
        }
    }

    /// Closes admission; returns whether no accepted chain is left.
    fn close_admission(&self) -> bool {
        self.admission.fetch_or(ADMISSION_CLOSED, Ordering::AcqRel) & !ADMISSION_CLOSED == 0
    }

    /// Ends the source once no chain is left: completes it, drops what a kill left queued, then
    /// fires its completion notification.
    fn end(&self) {
        self.source.close_unfired();
        self.cancel_queued(&self.source);
        self.source.fire_completion();
    }

    fn complete_gracefully(&self) {
        if self.close_admission() {
            self.end();
        }
    }

    /// Kills every chain, closes admission and the source, then drops whatever is queued. The kill
    /// counts as a chain until then, so the source ends after the last running chain and this drop,
    /// whichever is later.
    fn kill(&self) {
        self.kill_switch.store(true, Ordering::SeqCst);
        self.admission.fetch_add(1, Ordering::AcqRel);
        self.close_admission();
        let closed = panic::catch_unwind(AssertUnwindSafe(|| self.source.close_unfired()));
        // The holder checks this after it releases the claim. If it misses the store,
        // the cancellation attempt below can claim the released queue.
        self.cancellation_ready.store(true, Ordering::SeqCst);
        let cancelled = panic::catch_unwind(AssertUnwindSafe(|| self.cancel_queued(&self.source)));
        let finished = panic::catch_unwind(AssertUnwindSafe(|| self.chain_finished()));
        if let Err(panic) = closed.and(cancelled).and(finished) {
            panic::resume_unwind(panic);
        }
    }

    fn cancel_queued(&self, source: &QueueSource) {
        if self.cancellation_ready.load(Ordering::SeqCst) {
            source.discard_queued(drop);
        }
    }
}

impl Owner for Shared {
    /// The lattice completing the source kills the runner.
    fn complete(&self, _source: &QueueSource) {
        self.kill();
    }

    fn drain_finished(&self, source: &QueueSource) {
        self.cancel_queued(source);
    }
}

/// Runs typed [`PipelineFrame`] chains through the lattice.
///
/// Once its pools are warm, a chain that does not fail allocates nothing. One owner submits, through
/// `&mut self`; chains finish on whichever threads run them.
///
/// [`complete_gracefully`](Self::complete_gracefully) stops admission and completes the runner
/// once every accepted chain has finished. [`complete`](IngestSink::complete), or the lattice
/// completing the delegate, kills the chains instead: queued ones are dropped plainly (reporting
/// cancelled), and running ones end cancelled when their stage returns. Complete a runner before
/// dropping it: queued chains keep its queue alive.
pub struct PipelineRunner<I: Send + 'static, C: Chain<Input = I>> {
    manager: FrameManager<I, PipelineFrame<I, C>>,
    /// The slots of ended chains, for the next submissions.
    slots: SinglePool<Arc<OutcomeSlot>>,
    shared: Arc<Shared>,
    completion: Arc<dyn Fn() + Send + Sync>,
}

impl<I: Send + 'static> PipelineRunner<I, Option<I>> {
    /// A runner of `builder`'s pipeline with one partition. `consumer` takes each output, in
    /// parallel across chains if `consume_in_parallel`, in order otherwise.
    pub fn new<B: Chain<Input = I>, K: Fn(B::Output) + Send + Sync + 'static>(
        builder: &PipelineBuilder<B>,
        consumer: K,
        consume_in_parallel: bool,
    ) -> PipelineRunner<I, impl Chain<Input = I> + use<I, B, K>> {
        Self::with_partitions(builder, consumer, consume_in_parallel, NonZeroUsize::MIN)
    }

    /// Like [`new`](Self::new), with `partitions` queue partitions.
    pub fn with_partitions<B: Chain<Input = I>, K: Fn(B::Output) + Send + Sync + 'static>(
        builder: &PipelineBuilder<B>,
        consumer: K,
        consume_in_parallel: bool,
        partitions: NonZeroUsize,
    ) -> PipelineRunner<I, impl Chain<Input = I> + use<I, B, K>> {
        let source = QueueSource::new(partitions, DEFAULT_CHUNK, Ending::Gracefully);
        let shared = Arc::new(Shared {
            source: source.clone(),
            kill_switch: Arc::new(AtomicBool::new(false)),
            admission: AtomicU64::new(0),
            cancellation_ready: AtomicBool::new(false),
        });
        let owner: Arc<dyn Owner> = shared.clone();
        source.set_owner(Arc::downgrade(&owner));
        let sink: Arc<dyn FrameSink> = source;
        let kill_switch = shared.kill_switch.clone();
        let manager = builder.compose(sink, consumer, !consume_in_parallel, kill_switch);
        let finished = Arc::downgrade(&shared);
        let completion: Arc<dyn Fn() + Send + Sync> = Arc::new(move || {
            if let Some(shared) = Weak::upgrade(&finished) {
                shared.chain_finished();
            }
        });
        PipelineRunner {
            manager,
            slots: SinglePool::new(),
            shared,
            completion,
        }
    }
}

impl<I: Send + 'static, C: Chain<Input = I>> PipelineRunner<I, C> {
    pub fn partitions(&self) -> usize {
        self.shared.source.partitions()
    }

    /// Runs `data` through the pipeline from a random partition.
    #[inline]
    pub fn run(&mut self, data: I) -> Result<(), AdmissionClosed<I>> {
        let root = self.checkout(data, None)?;
        self.publish(root, |source, root| source.offer(root));
        Ok(())
    }

    /// Runs `data` from the partition `seed` picks: the same seed always picks the same one.
    #[inline]
    pub fn run_seeded(&mut self, seed: u64, data: I) -> Result<(), AdmissionClosed<I>> {
        let root = self.checkout(data, None)?;
        self.publish(root, |source, root| source.offer_seeded(seed, root));
        Ok(())
    }

    /// Runs `data` from `partition`, or returns it untouched if the partition is out of range
    /// or admission is closed.
    #[inline]
    pub fn run_on(&mut self, partition: usize, data: I) -> Result<(), PartitionAdmissionError<I>> {
        let data = self.check_partition(partition, data)?;
        let root = self
            .checkout(data, None)
            .map_err(PartitionAdmissionError::AdmissionClosed)?;
        self.publish(root, |source, root| source.offer_to(partition, root));
        Ok(())
    }

    /// Like [`run`](Self::run), and reports how the chain ended.
    #[inline]
    pub fn submit(&mut self, data: I) -> Result<Arc<OutcomeSlot>, AdmissionClosed<I>> {
        let outcome = self.slot();
        let root = self.checkout(data, Some(outcome.clone()))?;
        self.publish(root, |source, root| source.offer(root));
        Ok(outcome)
    }

    /// Like [`run_seeded`](Self::run_seeded), and reports how the chain ended.
    #[inline]
    pub fn submit_seeded(
        &mut self,
        seed: u64,
        data: I,
    ) -> Result<Arc<OutcomeSlot>, AdmissionClosed<I>> {
        let outcome = self.slot();
        let root = self.checkout(data, Some(outcome.clone()))?;
        self.publish(root, |source, root| source.offer_seeded(seed, root));
        Ok(outcome)
    }

    /// Like [`run_on`](Self::run_on), and reports how the chain ended.
    #[inline]
    pub fn submit_on(
        &mut self,
        partition: usize,
        data: I,
    ) -> Result<Arc<OutcomeSlot>, PartitionAdmissionError<I>> {
        let data = self.check_partition(partition, data)?;
        let outcome = self.slot();
        let root = self
            .checkout(data, Some(outcome.clone()))
            .map_err(PartitionAdmissionError::AdmissionClosed)?;
        self.publish(root, |source, root| source.offer_to(partition, root));
        Ok(outcome)
    }

    /// An empty slot: one an ended chain returned and no reader holds any more, or a new one.
    #[inline]
    fn slot(&mut self) -> Arc<OutcomeSlot> {
        reusable_slot(&mut self.slots)
    }

    #[inline]
    fn check_partition(&self, partition: usize, data: I) -> Result<I, PartitionAdmissionError<I>> {
        let partitions = self.partitions();
        if partition >= partitions {
            return Err(PartitionAdmissionError::InvalidPartition {
                partition,
                partitions,
                input: data,
            });
        }
        Ok(data)
    }

    /// A chain for `data`, counted in, reporting to `outcome` and the runner's completion.
    #[inline]
    fn checkout(
        &mut self,
        data: I,
        outcome: Option<Arc<OutcomeSlot>>,
    ) -> Result<TypedFrame<PipelineFrame<I, C>>, AdmissionClosed<I>> {
        if !self.shared.admit() {
            return Err(AdmissionClosed(data));
        }
        let mut root = self.manager.get_or_create(data);
        root.report_to(outcome, self.completion.clone());
        Ok(root)
    }

    /// Queues `root` with `offer`, dropping it plainly if the runner has completed.
    #[inline]
    fn publish(
        &self,
        root: TypedFrame<PipelineFrame<I, C>>,
        offer: impl FnOnce(&QueueSource, FrameBox) -> Result<(), FrameBox>,
    ) {
        let _ = offer(&self.shared.source, root.into_box());
    }
}

impl<I: Send + 'static, C: Chain<Input = I>> PipelineRunner<I, C> {
    /// A handle that completes this runner from any thread.
    pub fn control(&self) -> PipelineControl {
        PipelineControl {
            shared: self.shared.clone(),
        }
    }

    /// Stops admission, and completes the runner once every accepted chain has finished.
    pub fn complete_gracefully(&self) {
        self.shared.complete_gracefully();
    }

    /// Queued chains, give or take those being published or drained.
    pub fn size(&self) -> u64 {
        self.shared.source.size()
    }

    /// Demand asked for and not yet delivered.
    pub fn demand(&self) -> u64 {
        self.shared.source.demand()
    }
}

impl<I: Send + 'static, C: Chain<Input = I>> IngestSink for PipelineRunner<I, C> {
    fn delegate(&self) -> Arc<dyn LatticeSource> {
        self.shared.source.clone()
    }

    /// Kills every chain: queued ones are dropped plainly (reporting cancelled), running ones end
    /// cancelled when their stage returns. Admission closes.
    fn complete(&self) {
        self.shared.kill();
    }

    fn is_complete(&self) -> bool {
        self.shared.source.is_complete()
    }
}

/// Completes a [`PipelineRunner`] from any thread.
#[derive(Clone)]
pub struct PipelineControl {
    shared: Arc<Shared>,
}

impl PipelineControl {
    /// See [`PipelineRunner::complete_gracefully`].
    pub fn complete_gracefully(&self) {
        self.shared.complete_gracefully();
    }

    /// See [`IngestSink::complete`] on [`PipelineRunner`].
    pub fn complete(&self) {
        self.shared.kill();
    }

    pub fn is_complete(&self) -> bool {
        self.shared.source.is_complete()
    }
}

#[cfg(test)]
#[path = "../../tests/unit/ingest/pipeline_runner.rs"]
mod tests;
