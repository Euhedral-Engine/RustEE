//! The pool: every partition's queue and waiting heaps, the sources that serve them, and the shared frame pool.

use std::error::Error;
use std::fmt;
use std::sync::Arc;

use euhedral_core::control_plane::{ControlPlaneLattice, LatticeError};
use euhedral_core::frames::{FrameBox, TypedFrame};
use euhedral_core::generics::{FrameSink, LatticeSource, SourceCell};
use euhedral_core::impls::{DEFAULT_CAPACITY, FrameFactory, FrameManager, Recycler};
use euhedral_data_structures::pool::PoolCapacityError;
use euhedral_data_structures::queues::queue_utils::{MAX_SIZE, unsigned_multiply_high};
use euhedral_data_structures::queues::{MpscQueue, Multi, Producer};

use super::source::{Readiness, WorkSource};
use super::waiting::{Deferrable, Wait};
use crate::clock::Clock;

/// Frames per queue chunk unless [`WorkPoolSpec::with_chunk_size`] says otherwise.
pub(crate) const DEFAULT_CHUNK: usize = if cfg!(miri) { 64 } else { 1024 };

type MakeFactory<D, F> = dyn Fn(Recycler<F>) -> FrameFactory<D, F> + Send + Sync;

/// Why a [`WorkPool`] was not built.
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
pub struct WorkPoolSpec<D, F> {
    partitions: usize,
    streams: usize,
    clock: Clock,
    frame_capacity: usize,
    chunk_size: usize,
    readiness: Option<Arc<Readiness<F>>>,
    make_factory: Arc<MakeFactory<D, F>>,
}

impl<D, F> WorkPoolSpec<D, F> {
    /// `partitions` partitions, `streams` device streams for `Wait::Stream`, reading time from `clock`.
    pub fn new(
        partitions: usize,
        streams: usize,
        clock: Clock,
        make_factory: impl Fn(Recycler<F>) -> FrameFactory<D, F> + Send + Sync + 'static,
    ) -> Self {
        Self {
            partitions,
            streams,
            clock,
            frame_capacity: DEFAULT_CAPACITY,
            chunk_size: DEFAULT_CHUNK,
            readiness: None,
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

    /// A check each partition calls once per request; see [`Readiness`].
    pub fn with_readiness(
        mut self,
        readiness: impl Fn(usize, &mut dyn FnMut(TypedFrame<F>)) + Send + Sync + 'static,
    ) -> Self {
        self.readiness = Some(Arc::new(readiness));
        self
    }
}

impl<D, F> fmt::Debug for WorkPoolSpec<D, F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WorkPoolSpec")
            .field("partitions", &self.partitions)
            .field("streams", &self.streams)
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
/// cleanup runs. [`complete`](Self::complete) refuses all further work. Frames still held after the pool is complete stay
/// until it is dropped, and nothing of them runs. Thread safe.
pub struct WorkPool<D, F> {
    producers: Box<[Producer<TypedFrame<F>, Multi>]>,
    sources: Box<[Arc<WorkSource<F>>]>,
    streams: usize,
    frames: FramePool<D, F>,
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
        let (producers, sources) = (0..spec.partitions)
            .map(|partition| {
                let queue = MpscQueue::new(chunk_size);
                let source = WorkSource::new(
                    partition,
                    queue.consumer(),
                    spec.streams,
                    spec.clock.clone(),
                    spec.readiness.clone(),
                );
                (queue.producer(), Arc::new(source))
            })
            .unzip::<_, _, Vec<_>, Vec<_>>();
        Ok(Self {
            producers: producers.into(),
            sources: sources.into(),
            streams: spec.streams,
            frames,
        })
    }

    /// The source of each partition, in partition order.
    pub fn sources(&self) -> &[Arc<WorkSource<F>>] {
        &self.sources
    }

    /// A pooled frame holding `data`: a returned one, or a new one when none is at hand.
    pub fn take_frame(&self, data: D) -> TypedFrame<F> {
        self.frames.take(data)
    }

    /// Queues `frame` on `partition`. Hands it back untouched, running nothing on it, when the pool is complete, the
    /// partition does not exist, or the frame waits on a stream the pool does not have.
    pub fn offer(&self, partition: usize, frame: TypedFrame<F>) -> Result<(), TypedFrame<F>> {
        let Some(source) = self.sources.get(partition) else {
            return Err(frame);
        };
        if source.is_complete() {
            return Err(frame);
        }
        if let Some(Wait::Stream { stream, .. }) = frame.wait()
            && stream >= self.streams
        {
            return Err(frame);
        }
        self.producers[partition].offer(frame)
    }

    /// Queues `frame` on the partition its routing hash picks: the high half of the hash times N. Hands it back
    /// as [`offer`](Self::offer) does.
    pub fn offer_by_hash(&self, frame: TypedFrame<F>) -> Result<(), TypedFrame<F>> {
        let hash = frame.header().routing_hash();
        let partition = unsigned_multiply_high(hash, self.sources.len() as u64) as usize;
        self.offer(partition, frame)
    }

    /// Refuses all further offers and completes every source. Idempotent. Nothing is drained and nothing is dropped:
    /// frames still held stay until the pool is dropped.
    pub fn complete(&self) {
        for source in &self.sources {
            source.close();
        }
    }

    /// Whether [`complete`](Self::complete) was called (or the lattice completed the sources).
    pub fn is_complete(&self) -> bool {
        self.sources.iter().all(|source| source.is_complete())
    }
}

impl<D, F> fmt::Debug for WorkPool<D, F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WorkPool")
            .field("partitions", &self.sources.len())
            .field("streams", &self.streams)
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
            source.close();
        }
    }
}
