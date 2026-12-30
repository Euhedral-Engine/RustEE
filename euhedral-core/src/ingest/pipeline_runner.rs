mod admission;
mod cancellation;
mod outcome;
mod submission;

use super::IngestSink;
use super::cell;
use super::queue::{DEFAULT_CHUNK, Ending, Owner, QueueSource};
use crate::frames::{Chain, FrameBox, Outcome, PipelineBuilder, PipelineFrame};
use crate::generics::{FrameSink, LatticeSource};
use crate::impls::FrameManager;
use admission::Admission;
use cancellation::Cancellation;
use euhedral_data_structures::pool::{PoolRecycler, SinglePool};
use std::error::Error;
use std::fmt;
use std::num::NonZeroUsize;
use std::panic::{self, AssertUnwindSafe};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Weak};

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
    outcome: outcome::Slot<Outcome>,
    home: PoolRecycler<Arc<OutcomeSlot>>,
}

impl OutcomeSlot {
    /// Only the last reference may replace the publication right.
    fn clear(&mut self) {
        self.outcome.reset();
    }

    /// Publishes `outcome` and returns the slot to the runner's pool.
    pub(crate) fn finish(self: Arc<Self>, outcome: Outcome) {
        let claimed = self.outcome.publish(outcome);
        debug_assert!(claimed, "a chain ends once");
        self.home.clone().recycle(self);
    }

    /// Whether the chain has ended and its outcome has not been taken.
    #[inline]
    pub fn is_set(&self) -> bool {
        self.outcome.is_set().0
    }

    /// The outcome, once the chain has ended; `None` before, and after it was taken.
    #[inline]
    pub fn take(&self) -> Option<Outcome> {
        self.outcome.take().0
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
        outcome: outcome::Slot::new().0,
        home: slots.recycler(),
    })
}

/// What a runner shares with its chains and with whoever closes it.
struct Shared {
    source: Arc<QueueSource>,
    kill_switch: Arc<AtomicBool>,
    admission: Admission,
    cancellation_ready: Cancellation,
}

impl Shared {
    #[inline]
    fn chain_finished(&self) {
        self.admission.chain_finished(|| self.end());
    }

    /// Ends the source once no chain is left: completes it, drops what a kill left queued, then
    /// fires its completion notification.
    fn end(&self) {
        self.source.close_unfired();
        self.cancel_queued(&self.source);
        self.source.fire_completion();
    }

    fn complete_gracefully(&self) {
        self.admission.graceful(|| self.end());
    }

    /// Kills every chain, closes admission and the source, then drops whatever is queued. The kill
    /// counts as a chain until then, so the source ends after the last running chain and this drop,
    /// whichever is later.
    fn kill(&self) {
        let (closed, cancelled, last) = self.admission.cancel(
            || self.kill_switch.store(true, Ordering::SeqCst),
            || panic::catch_unwind(AssertUnwindSafe(|| self.source.close_unfired())),
            &self.cancellation_ready,
            || {
                panic::catch_unwind(AssertUnwindSafe(|| {
                    self.source.discard_queued(::core::mem::drop)
                }))
            },
        );
        let finished = panic::catch_unwind(AssertUnwindSafe(|| {
            if last {
                self.end();
            }
        }));
        if let Err(panic) = closed.and(cancelled).and(finished) {
            panic::resume_unwind(panic);
        }
    }

    fn cancel_queued(&self, source: &QueueSource) {
        self.cancellation_ready
            .discard_if_ready(|| source.discard_queued(::core::mem::drop));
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
            admission: Admission::new().0,
            cancellation_ready: Cancellation::new().0,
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
        self.start(data, (), |_| None, |source, root| source.offer(root))
    }

    /// Runs `data` from the partition `seed` picks: the same seed always picks the same one.
    #[inline]
    pub fn run_seeded(&mut self, seed: u64, data: I) -> Result<(), AdmissionClosed<I>> {
        self.start(
            data,
            (),
            |_| None,
            |source, root| source.offer_seeded(seed, root),
        )
    }

    /// Runs `data` from `partition`, or returns it untouched if the partition is out of range
    /// or admission is closed.
    #[inline]
    pub fn run_on(&mut self, partition: usize, data: I) -> Result<(), PartitionAdmissionError<I>> {
        let data = self.check_partition(partition, data)?;
        self.start(
            data,
            (),
            |_| None,
            |source, root| source.offer_to(partition, root),
        )
        .map_err(PartitionAdmissionError::AdmissionClosed)
    }

    /// Like [`run`](Self::run), and reports how the chain ended.
    #[inline]
    pub fn submit(&mut self, data: I) -> Result<Arc<OutcomeSlot>, AdmissionClosed<I>> {
        let outcome = self.slot();
        self.start(
            data,
            outcome,
            |slot| Some(Arc::clone(slot)),
            |source, root| source.offer(root),
        )
    }

    /// Like [`run_seeded`](Self::run_seeded), and reports how the chain ended.
    #[inline]
    pub fn submit_seeded(
        &mut self,
        seed: u64,
        data: I,
    ) -> Result<Arc<OutcomeSlot>, AdmissionClosed<I>> {
        let outcome = self.slot();
        self.start(
            data,
            outcome,
            |slot| Some(Arc::clone(slot)),
            |source, root| source.offer_seeded(seed, root),
        )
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
        self.start(
            data,
            outcome,
            |slot| Some(Arc::clone(slot)),
            |source, root| source.offer_to(partition, root),
        )
        .map_err(PartitionAdmissionError::AdmissionClosed)
    }

    /// An empty slot: one an ended chain returned and no reader holds any more, or a new one.
    #[inline]
    fn slot(&mut self) -> Arc<OutcomeSlot> {
        reusable_slot(&mut self.slots)
    }

    #[inline]
    fn check_partition(&self, partition: usize, data: I) -> Result<I, PartitionAdmissionError<I>> {
        let partitions = self.partitions();
        submission::partition(partition, partitions, data).map_err(|input| {
            PartitionAdmissionError::InvalidPartition {
                partition,
                partitions,
                input,
            }
        })
    }

    #[inline]
    fn start<S>(
        &mut self,
        data: I,
        handle: S,
        report: impl FnOnce(&S) -> Option<Arc<OutcomeSlot>>,
        offer: impl FnOnce(&QueueSource, FrameBox) -> Result<(), FrameBox>,
    ) -> Result<S, AdmissionClosed<I>> {
        submission::start(
            &self.shared.admission,
            data,
            handle,
            |input, handle| {
                let mut root = self.manager.get_or_create(input);
                root.report_to(report(&handle), self.completion.clone());
                (root.into_box(), handle)
            },
            |root| offer(&self.shared.source, root),
            ::core::mem::drop,
        )
        .map_err(AdmissionClosed)
    }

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
