//! The pool: the sources that own each partition's work, and the shared frame pool.

use std::error::Error;
use std::fmt;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use euhedral_core::control_plane::{ControlPlaneLattice, LatticeError};
use euhedral_core::frames::{FrameBox, TypedFrame};
use euhedral_core::generics::{FrameSink, LatticeSource, SourceCell};
use euhedral_core::impls::{DEFAULT_CAPACITY, FrameFactory, FrameManager, Recycler};
use euhedral_core::ingest::DeadLetterHandle;
use euhedral_data_structures::pool::PoolCapacityError;
use euhedral_data_structures::queues::queue_utils::{MAX_SIZE, unsigned_multiply_high};
use euhedral_data_structures::sync::{Callback, CompletionHook};

use super::source::{Readiness, WorkSource, WorkSourceSpec};
use super::waiting::Deferrable;
use crate::clock::Clock;

/// Frames per queue chunk unless [`WorkPoolSpec::with_chunk_size`] or
/// [`WorkSourceSpec::with_chunk_size`] says otherwise (1024; 64 under Miri).
pub const DEFAULT_CHUNK: usize = if cfg!(miri) { 64 } else { 1024 };

type MakeFactory<D, F> = dyn Fn(Recycler<F>) -> FrameFactory<D, F> + Send + Sync;

/// Counts the sources that have released what they hold. The last fires the pool's completion notification.
struct Released {
    left: AtomicUsize,
    hook: CompletionHook,
}

impl Released {
    fn source_released(&self) {
        if self.left.fetch_sub(1, Ordering::AcqRel) == 1 {
            self.hook.fire();
        }
    }
}

/// Why a [`WorkPool`] or [`WorkSource`] was not built.
#[derive(Debug)]
pub enum WorkPoolError {
    /// The pool needs at least one partition.
    NoPartitions,
    /// The queue chunk size is outside 1 to `MAX_SIZE` (2^30).
    ChunkSize(usize),
    /// The frame pool cannot hold this many frames.
    FrameCapacity(PoolCapacityError),
    /// The lattice would not take the sources.
    Lattice(LatticeError),
}

impl fmt::Display for WorkPoolError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NoPartitions => f.write_str("a work pool needs at least one partition, got 0"),
            Self::ChunkSize(chunk) => {
                write!(f, "a queue chunk size must be 1 to {MAX_SIZE}, got {chunk}")
            }
            Self::FrameCapacity(error) => {
                write!(f, "the frame pool capacity is refused: {error:?}")
            }
            Self::Lattice(error) => write!(f, "the lattice refused the work sources: {error:?}"),
        }
    }
}

impl Error for WorkPoolError {}

/// What a [`WorkPool`] is built from. `make_factory` is given the frame pool's [`Recycler`] and makes the factory
/// that turns the data of [`WorkPool::take_frame`] into a frame; the frame returns itself through the recycler.
/// It is called again on every take when reuse is off (frame capacity 0), and when a take loses the claim
/// on the frame pool.
pub struct WorkPoolSpec<D, F> {
    partitions: usize,
    timelines: usize,
    clock: Clock,
    frame_capacity: usize,
    chunk_size: usize,
    readiness: Option<Arc<Readiness>>,
    ordered: bool,
    dead_letters: Option<DeadLetterHandle>,
    kill_switch: Option<Arc<AtomicBool>>,
    make_factory: Arc<MakeFactory<D, F>>,
}

impl<D, F> WorkPoolSpec<D, F> {
    /// `partitions` partitions, `timelines` timelines for `Wait::Timeline`, reading time from `clock`.
    /// `make_factory` is called again, on any thread, whenever a take loses the claim on the frame pool.
    pub fn new(
        partitions: usize,
        timelines: usize,
        clock: Clock,
        make_factory: impl Fn(Recycler<F>) -> FrameFactory<D, F> + Send + Sync + 'static,
    ) -> Self {
        Self {
            partitions,
            timelines,
            clock,
            frame_capacity: DEFAULT_CAPACITY,
            chunk_size: DEFAULT_CHUNK,
            readiness: None,
            ordered: false,
            dead_letters: None,
            kill_switch: None,
            make_factory: Arc::new(make_factory),
        }
    }

    /// The most frames the shared frame pool keeps for reuse (default 8192; 0 turns reuse off).
    pub fn with_frame_capacity(mut self, frames: usize) -> Self {
        self.frame_capacity = frames;
        self
    }

    /// Frames per queue chunk of each partition, rounded up to a power of two (default 1024; 64 under Miri). A larger
    /// chunk allocates less often as a backlog grows; a smaller one holds less memory per partition. The chunk is rounded
    /// up to a power of two, with a minimum of 2. A very large value reserves that memory up front. Building the pool
    /// refuses 0 and any value above 2^30 with [`WorkPoolError::ChunkSize`].
    pub fn with_chunk_size(mut self, frames: usize) -> Self {
        self.chunk_size = frames;
        self
    }

    /// A check each partition calls once per request while demand remains; see [`Readiness`].
    pub fn with_readiness(
        mut self,
        readiness: impl Fn(usize, u64, &mut dyn FnMut(FrameBox)) + Send + Sync + 'static,
    ) -> Self {
        self.readiness = Some(Arc::new(readiness));
        self
    }

    /// Makes every partition hand out its frames in offer order: a front frame that is alive and not ready holds the
    /// frames behind it, in its own partition only, until it is ready. A killed front goes out at once, so a frame
    /// that holds what its wait still guards must carry no kill flag. Order is
    /// promised only after submission: a frame offered again goes to the back.
    pub fn with_ordered(mut self) -> Self {
        self.ordered = true;
        self
    }

    /// Gives the pool `kill_switch`, which the caller owns: every offered frame with no kill switch of its own
    /// carries it. [`WorkPool::kill`] sets it and [`WorkPool::reset_kill_switch`] clears it.
    pub fn with_kill_switch(mut self, kill_switch: Arc<AtomicBool>) -> Self {
        self.kill_switch = Some(kill_switch);
        self
    }

    /// Receives alive frames still held in any partition when the pool completes or its sources
    /// drop, with [`DeadLetterReason::SourceDropped`](euhedral_core::ingest::DeadLetterReason::SourceDropped).
    pub fn with_dead_letters(mut self, handle: DeadLetterHandle) -> Self {
        self.dead_letters = Some(handle);
        self
    }
}

impl<D, F> fmt::Debug for WorkPoolSpec<D, F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WorkPoolSpec")
            .field("partitions", &self.partitions)
            .field("timelines", &self.timelines)
            .finish_non_exhaustive()
    }
}

/// The shared frame pool: one manager, taken by whoever claims it first.
struct FramePool<D, F> {
    /// `None` when reuse is off.
    manager: Option<SourceCell<FrameManager<D, F>>>,
    recycler: Recycler<F>,
    make_factory: Arc<MakeFactory<D, F>>,
}

impl<D: 'static, F: Deferrable> FramePool<D, F> {
    fn new(
        capacity: usize,
        make_factory: Arc<MakeFactory<D, F>>,
    ) -> Result<Self, PoolCapacityError> {
        if capacity == 0 {
            // Reuse is off: the manager is dropped here, so a returned frame finds no queue and is dropped.
            let recycler = FrameManager::<D, F>::with_capacity(1)?.recycler();
            return Ok(Self {
                manager: None,
                recycler,
                make_factory,
            });
        }
        let mut manager = FrameManager::with_capacity(capacity)?;
        let recycler = manager.recycler();
        manager
            .set_factory(make_factory(recycler.clone()))
            .expect("a new manager has no factory");
        Ok(Self {
            manager: Some(SourceCell::new(manager)),
            recycler,
            make_factory,
        })
    }

    /// A returned frame refilled with `data`; a take that loses the claim makes a new frame instead.
    fn take(&self, data: D) -> TypedFrame<F> {
        match self
            .manager
            .as_ref()
            .and_then(|manager| manager.try_enter())
        {
            Some(mut manager) => manager.get_or_create(data),
            None => (self.make_factory)(self.recycler.clone()).create(data),
        }
    }
}

/// N partitions of work for a lattice, and one shared pool of reusable frames.
///
/// [`offer`](Self::offer) gives a frame to the partition the caller names, from any thread. A frame that is ready
/// runs on a lattice worker; one that waits is held until its wait is over; a killed frame is sent to a worker so its
/// cleanup runs. [`complete`](Self::complete) refuses all further work and releases the frames still held without
/// running or finalizing them (sending alive frames to any [`DeadLetterHandle`] set via
/// [`WorkPoolSpec::with_dead_letters`], or dropping them plainly). [`kill`](Self::kill) kills the frames that carry the
/// pool's kill switch without closing the pool; [`reset_kill_switch`](Self::reset_kill_switch) lets them run again. Thread safe.
pub struct WorkPool<D, F> {
    sources: Box<[Arc<WorkSource<F>>]>,
    released: Arc<Released>,
    frames: FramePool<D, F>,
    kill_switch: Option<Arc<AtomicBool>>,
}

impl<D: 'static, F: Deferrable> WorkPool<D, F> {
    /// A pool whose sources are all added to `lattice` now.
    pub fn attached(
        lattice: &ControlPlaneLattice,
        spec: WorkPoolSpec<D, F>,
    ) -> Result<Self, WorkPoolError> {
        let pool = Self::unattached(spec)?;
        for source in &pool.sources {
            lattice
                .add_upstream(source.clone())
                .map_err(WorkPoolError::Lattice)?;
        }
        Ok(pool)
    }

    /// A pool attached to nothing: the caller takes [`sources`](Self::sources) and drives them.
    pub fn unattached(spec: WorkPoolSpec<D, F>) -> Result<Self, WorkPoolError> {
        if spec.partitions == 0 {
            return Err(WorkPoolError::NoPartitions);
        }
        if spec.chunk_size == 0 || spec.chunk_size as u64 > MAX_SIZE {
            return Err(WorkPoolError::ChunkSize(spec.chunk_size));
        }
        let chunk_size = spec.chunk_size;
        let frames = FramePool::new(spec.frame_capacity, spec.make_factory)
            .map_err(WorkPoolError::FrameCapacity)?;
        let sources = (0..spec.partitions)
            .map(|partition| {
                let source_spec = WorkSourceSpec {
                    partition,
                    timelines: spec.timelines,
                    clock: spec.clock.clone(),
                    chunk_size,
                    readiness: spec.readiness.clone(),
                    ordered: spec.ordered,
                    dead_letters: spec.dead_letters.clone(),
                    kill_switch: spec.kill_switch.clone(),
                };
                WorkSource::new(source_spec).map(Arc::new)
            })
            .collect::<Result<Box<[_]>, _>>()?;
        let released = Arc::new(Released {
            left: AtomicUsize::new(sources.len()),
            hook: CompletionHook::new(),
        });
        for source in &sources {
            let counting = released.clone();
            if source
                .on_released(Box::new(move || counting.source_released()))
                .is_err()
            {
                unreachable!("a new source has no registration");
            }
        }
        Ok(Self {
            sources,
            released,
            frames,
            kill_switch: spec.kill_switch,
        })
    }

    /// The source of each partition, in partition order.
    pub fn sources(&self) -> &[Arc<WorkSource<F>>] {
        &self.sources
    }

    /// A pooled frame holding `data`: a returned one, or a new one when none is at hand.
    pub fn take_frame(&self, data: D) -> TypedFrame<F> {
        let mut frame = self.frames.take(data);
        frame.header_mut().return_kill_switch();
        frame
    }

    /// Kills every frame that carries the pool's kill switch, wherever it is: each runs only its `do_finally`. A frame
    /// offered while killed is killed too. Does nothing without a kill switch. Thread safe.
    pub fn kill(&self) {
        if let Some(switch) = &self.kill_switch {
            switch.store(true, Ordering::Release);
        }
    }

    /// Clears the pool's kill switch, so frames still in the pool that carry it run normally; call it once the killed
    /// work has ended. Clears only the kill switch and never reopens a completed pool. Thread safe.
    pub fn reset_kill_switch(&self) {
        if let Some(switch) = &self.kill_switch {
            switch.store(false, Ordering::Release);
        }
    }

    /// The pool's kill switch, if it was built with one. Thread safe.
    pub fn kill_switch(&self) -> Option<&Arc<AtomicBool>> {
        self.kill_switch.as_ref()
    }

    /// Queues `frame` on `partition`. Hands it back untouched, running nothing on it, when the pool is complete, the
    /// partition does not exist, or the frame waits on a timeline the pool does not have. A frame offered while the
    /// pool is killed is lent the set switch, so it runs only its `do_finally`.
    pub fn offer(&self, partition: usize, mut frame: TypedFrame<F>) -> Result<(), TypedFrame<F>> {
        let Some(source) = self.sources.get(partition) else {
            return Err(frame);
        };
        let lent = match &self.kill_switch {
            Some(switch) => frame.header_mut().lend_kill_switch(switch.clone()),
            None => false,
        };
        let result = source.offer(frame);
        match result {
            Err(mut refused) if lent => {
                refused.header_mut().return_kill_switch();
                Err(refused)
            }
            other => other,
        }
    }

    /// The partition index `hash` maps to. Thread safe.
    pub fn partition_for_hash(&self, hash: u64) -> usize {
        unsigned_multiply_high(hash, self.sources.len() as u64) as usize
    }

    /// Queues `frame` on the partition its routing hash picks: the high half of the hash times N. Hands it back
    /// as [`offer`](Self::offer) does.
    pub fn offer_by_hash(&self, frame: TypedFrame<F>) -> Result<(), TypedFrame<F>> {
        let partition = self.partition_for_hash(frame.header().routing_hash());
        self.offer(partition, frame)
    }

    /// Refuses all further offers, completes every source, and releases the frames still held without running or
    /// finalizing them: each receives [`Deferrable::stranded`], alive frames go to any [`DeadLetterHandle`] set via
    /// [`WorkPoolSpec::with_dead_letters`] with
    /// [`DeadLetterReason::SourceDropped`](euhedral_core::ingest::DeadLetterReason::SourceDropped), and dead frames
    /// (or all frames without a handle) are dropped plainly. Idempotent. A frame offered while this runs may be left
    /// in its queue until `complete` is called again; a caller racing its own `complete` manages that. Thread safe.
    /// Its owner calls this to release the sources' held work; closing the lattice does not.
    pub fn complete(&self) {
        for source in &self.sources {
            source.close_downstream();
        }
        for source in &self.sources {
            source.drop_held();
        }
    }

    /// Starts a graceful close: each source ends once a visit leaves it holding nothing, and the pool's
    /// [`on_complete`](Self::on_complete) fires once every source has ended. Offers until a source ends are accepted
    /// and delivered; after it, handed back untouched. A frame whose `Wait` never ends keeps the pool
    /// open: [`complete`](Self::complete) forces it. Idempotent and thread safe.
    pub fn complete_gracefully(&self) {
        for source in &self.sources {
            source.complete_gracefully();
        }
    }

    /// Registers a callback for when all sources have released what they hold. The last source fires
    /// the notification. Its thread or an overlapping registering thread can run the stored callback.
    /// An overlapping registrant can run it even if its own callback is refused. After firing,
    /// the registering thread runs its own callback during registration.
    ///
    /// On normal return, a refusal hands back the supplied callback unrun. The pool's registration
    /// leaves each source's [`WorkSource::on_complete`] available. Thread safe. The callback must handle
    /// its own panics and must not wait.
    pub fn on_complete(&self, callback: Callback) -> Result<(), Callback> {
        self.released.hook.register(callback)
    }

    /// Whether every source is complete: [`complete`](Self::complete) was called, a graceful close has ended, or the
    /// lattice completed the sources.
    pub fn is_complete(&self) -> bool {
        self.sources.iter().all(|source| source.is_complete())
    }
}

impl<D, F> fmt::Debug for WorkPool<D, F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WorkPool")
            .field("partitions", &self.sources.len())
            .finish_non_exhaustive()
    }
}

impl<D: 'static, F: Deferrable> FrameSink for WorkPool<D, F> {
    /// Offers a frame of the pool's type by its routing hash. A frame of another type is handed back untouched.
    fn offer(&self, frame: FrameBox) -> Result<(), FrameBox> {
        let frame = frame.downcast::<F>()?;
        self.offer_by_hash(frame).map_err(TypedFrame::into_box)
    }
}

impl<D, F> Drop for WorkPool<D, F> {
    fn drop(&mut self) {
        for source in &self.sources {
            source.close_downstream();
        }
    }
}
