//! The lake: the pool of ready work of one kind, as several ingest sinks that are each an upstream
//! source of the lattice.
//!
//! Producers offer frames from anywhere: a stage that made its successors ready, a driver
//! callback, a request. A frame goes into the sink its routing hash selects, so the frames of one
//! lane (equal hashes) keep to one sink and the frames that may run in parallel spread over all of
//! them. The sink is the unsigned multiply high of the hash and the sink count, as a vertex picks a
//! downstream: ids are xxHash64 values whose high bits avalanche well, so the choice is
//! deterministic yet spreads lanes evenly over the sinks. Every sink is a [`QueueIngestSink`] of one partition, attached to the lattice on its own:
//! the workers pull from many sources at once instead of all queuing at one, which keeps producers
//! and consumers off a common cache line.
//!
//! A sink is like a GPU stream. It has one producer partition, so it keeps the order frames were
//! offered in, whatever mixture of ordered and unordered frames it carries, and an ordered frame
//! runs in its own chain's order (frames of one id hash), not in queue order: two chains in one
//! sink may run at the same time. More sinks, not producer partitions, reduce contention.
//!
//! **Shards.** The lake is generic over its shard ([`LakeShard`]): admission, the generation view, the idle watch and
//! attach and detach are the lake's, and the shard holds and delivers. [`FrameLake`] (`Lake`'s default) shards over
//! [`QueueIngestSink`]s; [`WorkLake`](crate::WorkLake) shards over sources that also take unmaterialized work items.
//!
//! **Units.** The lake counts the units it carries (a quantum, a host task). [`Lake::admit`]
//! counts one in and returns its [`UnitGuard`]; dropping the guard terminates the unit. A frame is
//! accepted only while a unit is admitted, so none is in flight when the sinks go.
//! [`Lake::complete_gracefully`] closes admission; once every admitted unit terminated, the sinks
//! complete and the lattice detaches them. A frame lake's sinks first deliver what they hold;
//! a work shard gives up what it holds.
//!
//! **Busy periods.** A worker polls every source attached to the lattice for as long as it is
//! attached, and an idle worker looks again within microseconds, so sinks that stayed attached
//! would keep a core busy after the last request. The sinks are therefore attached for a busy
//! period: beside them the lake attaches an idle watch, a source the workers poll like the sinks,
//! and when no unit has been admitted for the idle time the watch detaches the sinks and itself,
//! leaving the lattice with nothing to poll. The next unit attaches a fresh set.
//! [`Duration::ZERO`] as the idle time keeps the sinks attached.
//!
//! **The watch only looks; a frame detaches.** The watch's `request` and `pull` read two atomics (the
//! unit count, and when it last reached zero) and push nothing while the lake is busy (a `pull` pushes nothing at all). When the lake has
//! been idle for the idle time, a `request` pushes the watch's one key frame, and the worker that runs it
//! detaches the set (taking the attach lock, completing the sinks), where its cost is measured like any
//! other frame's. A `pull` neither hands the frame out nor pushes it: the detach is long work (a lock, and the
//! completion of every sink), which no pulling worker should run while it holds the handle. A frame that finds the lake
//! busy again leaves the set alone and goes home, and the watch pushes it again at the next idle time.
//!
//! **The hot side is lock-free** (Java's volatile `generation`): the attached set is a cell of the lattice's registry,
//! so [`Lake::offer`] and [`Lake::admit`] read it from the calling thread's view with no lock. A producer thread gets a
//! light view on its first call and upgrades a weak reference for the length of each call (one reference-count update);
//! one that offers every frame calls [`UpstreamRegistry::register_reader`] once to hold the set and pay nothing.
//! Attaching a set (the first unit of a busy period) and detaching it are rebalance work under a lifecycle lock, taken
//! off the hot scope; a set that is detached stays allocated until the registered readers that hold it have applied
//! the change.

use std::error::Error;
use std::fmt;
use std::num::NonZeroUsize;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Weak};
use std::time::{Duration, Instant};

use euhedral_core::control_plane::{ControlPlaneLattice, LatticeError};
use euhedral_core::flow_control::Cell;
use euhedral_core::flow_control::UpstreamRegistry;
use euhedral_core::frames::{Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use euhedral_core::generics::{
    DownstreamSlot, FrameSink, KeySlot, LatticeReceiver, LatticeSource, SourceCell,
};
use euhedral_core::impls::{DEFAULT_CAPACITY, FrameFactory, FrameManager, Recycler};
use euhedral_core::ingest::{DeadLetterHandle, DeadLetterReason, IngestSink, QueueIngestSink};
use euhedral_core::utils::math::unsigned_multiply_high;
use euhedral_data_structures::pool::PoolCapacityError;
use euhedral_data_structures::queues::{
    Consumer, MpscQueue, Multi, PointerMpscQueue, PointerSlot, Producer, Single,
};
use euhedral_data_structures::sync::{HotScope, LifecycleMutex};
use euhedral_hashing::hasher_api::mix_with_zero_check;

use crate::completions::give_up;

/// Set in the admission word once admission closes; the rest counts the units admitted and not
/// yet terminated.
const CLOSED: u64 = 1 << 63;

/// Chunk size of a work shard's queues; small under Miri, which pays per allocated byte.
const WORK_CHUNK: usize = if cfg!(miri) { 64 } else { 1024 };

/// Why a lake takes no new unit.
#[derive(Debug)]
pub enum LakeClosed {
    /// [`Lake::complete_gracefully`] closed admission, or the lake completed.
    Completed,
    /// The lattice would not take the lake's sinks.
    Lattice(LatticeError),
}

impl fmt::Display for LakeClosed {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Completed => f.write_str("the lake is closed"),
            Self::Lattice(error) => {
                write!(f, "the lattice would not take the lake's sinks: {error:?}")
            }
        }
    }
}

impl Error for LakeClosed {}

/// The units a lake carries, and when it last had none. Shared with the idle watch, which the
/// workers poll often, so reading it takes no lock.
pub(crate) struct Admission {
    /// The admission word: [`CLOSED`] and the count of admitted units.
    word: AtomicU64,
    epoch: Instant,
    /// When the last unit terminated, in nanoseconds since `epoch`.
    idle_since: AtomicU64,
}

impl Admission {
    pub(crate) fn new() -> Self {
        Self {
            word: AtomicU64::new(0),
            epoch: Instant::now(),
            idle_since: AtomicU64::new(0),
        }
    }

    fn nanos(&self) -> u64 {
        u64::try_from(self.epoch.elapsed().as_nanos()).unwrap_or(u64::MAX)
    }

    pub(crate) fn units(&self) -> u64 {
        self.word.load(Ordering::Acquire) & !CLOSED
    }

    /// Counts a unit in, unless admission is closed.
    pub(crate) fn admit(&self) -> bool {
        self.word
            .try_update(Ordering::AcqRel, Ordering::Acquire, |word| {
                (word & CLOSED == 0).then_some(word + 1)
            })
            .is_ok()
    }

    /// Closes admission; true when no unit is left, so the caller completes.
    pub(crate) fn close(&self) -> bool {
        self.word.fetch_or(CLOSED, Ordering::AcqRel) == 0
    }

    /// Counts a unit out; true when admission is closed and no unit is left, so the caller completes.
    pub(crate) fn leave(&self) -> bool {
        self.terminate() == CLOSED
    }

    /// Counts a unit out; returns the word after.
    fn terminate(&self) -> u64 {
        // Before the count can reach zero, so a watch that sees the lake idle sees when it became so.
        self.idle_since.store(self.nanos(), Ordering::Release);
        let before = self.word.fetch_sub(1, Ordering::AcqRel);
        debug_assert!(
            before & !CLOSED > 0,
            "a unit terminated that was not admitted"
        );
        before - 1
    }

    /// Has the lake been without a unit for `idle`?
    fn idle_for(&self, idle: Duration) -> bool {
        // The count first: a terminate stores the time before it lowers the count, so a watch that sees the count
        // at zero sees the time it reached zero, not an earlier one.
        if self.units() != 0 {
            return false;
        }
        let since = self.idle_since.load(Ordering::Acquire);
        u128::from(self.nanos().saturating_sub(since)) >= idle.as_nanos()
    }
}

/// The sinks attached for one busy period, and the watch that detaches them.
struct Generation<S: LakeShard> {
    id: u64,
    sinks: Box<[S]>,
    watch: Option<Arc<IdleWatch<S>>>,
}

impl<S: LakeShard> Generation<S> {
    fn shard_of(&self, routing_hash: u64) -> &S {
        let index = unsigned_multiply_high(routing_hash, self.sinks.len() as u64);
        &self.sinks[index as usize]
    }

    /// The sinks complete; the watch ends.
    fn finish(&self) {
        for sink in &self.sinks {
            sink.complete_gracefully();
        }
        if let Some(watch) = &self.watch {
            watch.complete();
        }
    }

    /// The sinks never reached the lattice: they refuse frames and cancel what they hold.
    fn abort(&self) {
        for sink in &self.sinks {
            sink.abort();
        }
        if let Some(watch) = &self.watch {
            watch.complete();
        }
    }
}

/// One shard of a [`Lake`]: an upstream source of the lattice that also takes ready frames. The lake owns
/// admission, the busy period, the idle watch and the attach and detach of its shards; a shard owns what it
/// holds and how it delivers it.
pub trait LakeShard: Send + Sync + 'static {
    /// The source the lattice ingests.
    fn delegate(&self) -> Arc<dyn LatticeSource>;

    /// Queues a ready frame, or hands that same frame back once the shard refuses: it does nothing else with it.
    fn offer(&self, frame: FrameBox) -> Result<(), FrameBox>;

    /// Completes the shard: a `QueueIngestSink` delivers what it holds first, a `WorkShard` does not.
    fn complete_gracefully(&self);

    /// The shard never reached the lattice: it refuses new input and cancels what it holds.
    fn abort(&self);

    /// Whether the shard has completed.
    fn is_complete(&self) -> bool;
}

impl LakeShard for QueueIngestSink {
    fn delegate(&self) -> Arc<dyn LatticeSource> {
        IngestSink::delegate(self)
    }

    fn offer(&self, frame: FrameBox) -> Result<(), FrameBox> {
        QueueIngestSink::offer(self, frame)
    }

    fn complete_gracefully(&self) {
        QueueIngestSink::complete_gracefully(self);
    }

    fn abort(&self) {
        IngestSink::complete(self);
        self.clear();
    }

    fn is_complete(&self) -> bool {
        IngestSink::is_complete(self)
    }
}

/// The lake of ready frames: each shard is a [`QueueIngestSink`].
pub type FrameLake = Lake<QueueIngestSink>;

/// The pool of ready work of one kind, over shards of kind `S`. See the [module](self) documentation.
pub struct Lake<S: LakeShard = QueueIngestSink> {
    lattice: Arc<ControlPlaneLattice>,
    /// The lattice's registry, whose epoch domain `generation` is read under.
    registry: Arc<UpstreamRegistry>,
    sinks: NonZeroUsize,
    make_shard: Box<dyn Fn(usize) -> S + Send + Sync>,
    idle_release: Duration,
    admission: Arc<Admission>,
    /// The sinks attached now with their watch, or empty while none are (Java's volatile `generation`): read with
    /// a pinned load, changed under `current`.
    generation: Cell<Generation<S>>,
    /// The attach lock (Java's `synchronized (attachedSources)`) and the set it guards: the one attached now. Taken
    /// by `attach`, `detach`, `discard` and `complete`, off the hot scope.
    current: LifecycleMutex<Option<Arc<Generation<S>>>>,
    /// Generations made so far.
    attachments: AtomicU64,
    /// Generations taken out of `generation` whose sinks have not all completed yet: draining.
    retiring: LifecycleMutex<Vec<Arc<Generation<S>>>>,
    finished: AtomicBool,
    this: Weak<Lake<S>>,
}

impl<S: LakeShard> fmt::Debug for Lake<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Lake")
            .field("sinks", &self.sinks)
            .field("idle_release", &self.idle_release)
            .field("active", &self.active())
            .finish_non_exhaustive()
    }
}

impl Lake {
    /// A lake of `sinks` ingest sinks. They attach to `lattice` when the first unit is admitted,
    /// not before, and detach once no unit has been admitted for `idle_release`
    /// ([`Duration::ZERO`]: they stay attached).
    pub fn new(
        lattice: Arc<ControlPlaneLattice>,
        sinks: NonZeroUsize,
        idle_release: Duration,
    ) -> Arc<Self> {
        Self::with_shards(lattice, sinks, idle_release, |_| QueueIngestSink::new())
    }
}

impl<S: LakeShard> Lake<S> {
    /// A lake of `sinks` shards, each made by `make_shard(index)` when a busy period attaches its set; a shard that is to hand what it holds to
    /// the next generation's shard of the same index keeps it where `make_shard` can give it again. They attach
    /// to `lattice` when the first unit is admitted, not before, and detach once no unit has been admitted for
    /// `idle_release` ([`Duration::ZERO`]: they stay attached).
    pub fn with_shards(
        lattice: Arc<ControlPlaneLattice>,
        sinks: NonZeroUsize,
        idle_release: Duration,
        make_shard: impl Fn(usize) -> S + Send + Sync + 'static,
    ) -> Arc<Self> {
        let registry = lattice.registry().clone();
        Arc::new_cyclic(|this| Self {
            generation: registry.cell(),
            registry,
            lattice,
            sinks,
            make_shard: Box::new(make_shard),
            idle_release,
            admission: Arc::new(Admission::new()),
            current: LifecycleMutex::new(None),
            attachments: AtomicU64::new(0),
            retiring: LifecycleMutex::new(Vec::new()),
            finished: AtomicBool::new(false),
            this: this.clone(),
        })
    }

    /// Counts a unit in and attaches the sinks if they are detached. Dropping the guard
    /// terminates the unit.
    ///
    /// Fails once admission is closed ([`complete_gracefully`](Self::complete_gracefully)), or if
    /// the lattice would not take the sinks.
    pub fn admit(&self) -> Result<UnitGuard<S>, LakeClosed> {
        if !self.admission.admit() {
            return Err(LakeClosed::Completed);
        }
        // Counted first: a watch that finds the lake idle after this cannot detach the set that
        // `attach` returns. The guard ends the unit again if the attach fails.
        let guard = UnitGuard {
            lake: self
                .this
                .upgrade()
                .expect("a lake that is being used is alive"),
        };
        self.ensure_attached()?;
        Ok(guard)
    }

    /// Queues `frame` in the sink its routing hash selects, or hands it back when no unit is
    /// admitted or the lake has completed.
    ///
    /// Java's `publish` loop: read the set, offer to the sink the routing hash picks; a set detached while the
    /// frame was on its way refuses it, and the frame goes to the set attached since. A lake that finished, or an
    /// attach that returns the set that refused, hands the frame back.
    pub fn offer(&self, frame: FrameBox) -> Result<(), FrameBox> {
        let hash = frame.header().routing_hash();
        self.publish(hash, frame, |shard, frame| shard.offer(frame))
    }

    /// Hands `item` to the shard `routing_hash` selects through `offer`, attaching a set that was detached while it
    /// was on its way; hands it back when no unit is admitted or the lake has completed.
    pub(crate) fn publish<T>(
        &self,
        routing_hash: u64,
        item: T,
        offer: impl Fn(&S, T) -> Result<(), T>,
    ) -> Result<(), T> {
        let _hot = HotScope::enter();
        let mut frame = item;
        let mut refused_by = None;
        loop {
            if self.admission.units() == 0 || self.is_complete() {
                return Err(frame);
            }
            let attempt = self
                .registry
                .with_view(|view| match view.get(&self.generation) {
                    None => Attempt::Detached(frame),
                    Some(generation) => match offer(generation.shard_of(routing_hash), frame) {
                        Ok(()) => Attempt::Done,
                        Err(refused) => Attempt::Refused(refused, generation.id),
                    },
                });
            match attempt {
                Attempt::Done => return Ok(()),
                Attempt::Detached(returned) => frame = returned,
                Attempt::Refused(returned, id) => {
                    frame = returned;
                    refused_by = Some(id);
                }
            }
            // The set detached while the frame was on its way, or none is attached: the frame goes to the set
            // attached since, if its unit still holds the lake open.
            match self.attach(true) {
                Ok(next) if refused_by != Some(next.id) => {}
                _ => return Err(frame),
            }
        }
    }

    /// Closes admission. The lake completes once every admitted unit terminated: the sinks
    /// complete and the lattice detaches them. Units already admitted may still
    /// offer frames and [`fork`](UnitGuard::fork) more units until then.
    pub fn complete_gracefully(&self) {
        if self.admission.close() {
            self.complete();
        }
    }

    /// Units admitted and not yet terminated.
    pub fn active(&self) -> u64 {
        self.admission.units()
    }

    /// Whether the lake has completed: admission closed and every unit terminated.
    pub fn is_complete(&self) -> bool {
        self.finished.load(Ordering::Acquire)
    }

    /// Whether any sink of the lake is still attached to the lattice: the sinks of a busy period
    /// that is under way, and those of a set that was detached or completed and is still draining
    /// what it holds. False once every sink has delivered its frames and completed.
    pub fn is_attached(&self) -> bool {
        let live =
            |generation: &Generation<S>| generation.sinks.iter().any(|sink| !sink.is_complete());
        if self
            .current
            .lock()
            .as_ref()
            .is_some_and(|generation| live(generation))
        {
            return true;
        }
        let mut retiring = self.retiring.lock();
        retiring.retain(|generation| live(generation));
        !retiring.is_empty()
    }

    /// Finishes a generation taken out of the lake, and keeps track of it until its sinks complete.
    fn retire(&self, generation: Arc<Generation<S>>) {
        // Retiring is rebalance work, also when the idle watch's poll or a frame ends the last unit.
        let _cold = HotScope::leave();
        generation.finish();
        let mut retiring = self.retiring.lock();
        retiring.retain(|generation| generation.sinks.iter().any(|sink| !sink.is_complete()));
        retiring.push(generation);
    }

    /// How many times a set of sinks has been attached: one per busy period.
    pub fn attachments(&self) -> u64 {
        self.attachments.load(Ordering::Acquire)
    }

    /// The number of ingest sinks (upstream sources of the lattice) while attached.
    pub fn sinks(&self) -> usize {
        self.sinks.get()
    }

    /// Makes sure a set is attached: one pinned load while one is.
    fn ensure_attached(&self) -> Result<(), LakeClosed> {
        let attached = self
            .registry
            .with_view(|view| view.get(&self.generation).is_some());
        if attached {
            return Ok(());
        }
        self.attach(false).map(drop)
    }

    /// The sinks attached now; attaches a fresh set (and the watch) when there are none (Java's `attach`, under
    /// the attach lock, which is rebalance work and so taken off the hot scope).
    ///
    /// `for_offer`: the attach is for a frame, so no generation is made unless a unit is admitted
    /// when the lock is held (a unit that ended since the caller looked must not leave sinks
    /// attached for nothing).
    fn attach(&self, for_offer: bool) -> Result<Arc<Generation<S>>, LakeClosed> {
        let _cold = HotScope::leave();
        let (generation, fresh) = {
            let mut current = self.current.lock();
            if let Some(attached) = current.as_ref() {
                return Ok(attached.clone());
            }
            if self.finished.load(Ordering::Acquire) {
                return Err(LakeClosed::Completed);
            }
            if for_offer && self.admission.units() == 0 {
                return Err(LakeClosed::Completed);
            }
            let generation = Arc::new(self.generation_of_sinks());
            self.registry
                .set_cell(&self.generation, Some(generation.clone()));
            *current = Some(generation.clone());
            (generation, true)
        };
        // Outside the lock: attaching asks the new sources for demand, and a watch may poll at once.
        if fresh && let Err(error) = self.register(&generation) {
            self.discard(&generation);
            return Err(error);
        }
        Ok(generation)
    }

    fn generation_of_sinks(&self) -> Generation<S> {
        // Called under the attach lock, which makes this the only writer: a load and a store, and `attachments()` reads it.
        let id = self.attachments.load(Ordering::Relaxed);
        self.attachments.store(id + 1, Ordering::Release);
        Generation {
            id,
            sinks: (0..self.sinks.get())
                .map(|index| (self.make_shard)(index))
                .collect(),
            watch: (!self.idle_release.is_zero()).then(|| {
                IdleWatch::new(
                    self.this.clone(),
                    self.admission.clone(),
                    self.idle_release,
                    id,
                )
            }),
        }
    }

    /// Hands the new generation's sources to the lattice.
    fn register(&self, generation: &Generation<S>) -> Result<(), LakeClosed> {
        for sink in &generation.sinks {
            self.lattice
                .add_upstream(sink.delegate())
                .map_err(LakeClosed::Lattice)?;
        }
        if let Some(watch) = &generation.watch {
            self.lattice
                .add_upstream(watch.clone())
                .map_err(LakeClosed::Lattice)?;
        }
        Ok(())
    }

    /// Drops a generation the lattice would not take.
    fn discard(&self, generation: &Arc<Generation<S>>) {
        {
            let mut current = self.current.lock();
            if current
                .as_ref()
                .is_some_and(|attached| Arc::ptr_eq(attached, generation))
            {
                *current = None;
                self.registry.set_cell(&self.generation, None);
            }
        }
        generation.abort();
    }

    /// Detaches generation `id` when no unit is admitted: its watch found the lake idle (Java's `detach`, under
    /// the attach lock).
    fn detach(&self, id: u64) {
        // The idle watch detaches from a poll: rebalance work on a worker's thread.
        let _cold = HotScope::leave();
        let detached = {
            let mut current = self.current.lock();
            // A unit admitted after this check attaches a fresh set: it counts itself before it
            // asks for one.
            if self.admission.units() == 0
                && !self.is_complete()
                && current.as_ref().is_some_and(|attached| attached.id == id)
            {
                self.registry.set_cell(&self.generation, None);
                current.take()
            } else {
                None
            }
        };
        if let Some(generation) = detached {
            self.retire(generation);
        }
    }

    /// Admission is closed and no unit is left: the sinks complete.
    fn complete(&self) {
        // The last unit ending completes the lake, from whichever thread ends it.
        let _cold = HotScope::leave();
        if self.finished.swap(true, Ordering::AcqRel) {
            return;
        }
        let attached = {
            let mut current = self.current.lock();
            self.registry.set_cell(&self.generation, None);
            current.take()
        };
        if let Some(generation) = attached {
            self.retire(generation);
        }
    }
}

impl<S: LakeShard> Drop for Lake<S> {
    /// A lake dropped before it completed completes its sinks.
    fn drop(&mut self) {
        // The last reference may go in a frame, inside a hot scope: letting go is lifecycle work.
        let _cold = HotScope::leave();
        let attached = self.current.lock().take();
        // The registry holds the set too: let go of it with the lake.
        self.registry.set_cell(&self.generation, None);
        if let Some(generation) = attached {
            generation.finish();
        }
    }
}

#[cfg(feature = "testing")]
impl<S: LakeShard> Lake<S> {
    /// An idle watch of the set attached now, with its own downstream and the idle time `idle`, for a test to
    /// drive by hand (the watch the lake attaches to its lattice is not reachable). `None` while no set is attached.
    pub fn idle_watch_by_hand(&self, idle: Duration) -> Option<Arc<dyn LatticeSource>> {
        let generation = self.current.lock().as_ref()?.id;
        Some(IdleWatch::new(
            self.this.clone(),
            self.admission.clone(),
            idle,
            generation,
        ))
    }
}

impl<S: LakeShard> FrameSink for Lake<S> {
    fn offer(&self, frame: FrameBox) -> Result<(), FrameBox> {
        Lake::offer(self, frame)
    }
}

/// One admitted unit of a lake. Dropping it terminates the unit.
pub struct UnitGuard<S: LakeShard = QueueIngestSink> {
    lake: Arc<Lake<S>>,
}

impl<S: LakeShard> fmt::Debug for UnitGuard<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UnitGuard").finish_non_exhaustive()
    }
}

impl<S: LakeShard> UnitGuard<S> {
    /// Another unit of the same lake, admitted even while the lake drains: a unit that is still
    /// running may start more work before it ends.
    pub fn fork(&self) -> UnitGuard<S> {
        // This guard holds the count above zero, so the sinks are attached and stay so.
        self.lake.admission.word.fetch_add(1, Ordering::AcqRel);
        UnitGuard {
            lake: self.lake.clone(),
        }
    }
}

impl<S: LakeShard> Drop for UnitGuard<S> {
    fn drop(&mut self) {
        if self.lake.admission.leave() {
            self.lake.complete();
        }
    }
}

/// What one pinned look at the attached set came to.
enum Attempt<T> {
    /// A sink took the item.
    Done,
    /// No set is attached: the item comes back.
    Detached(T),
    /// The set `id` refused the item, having detached: the item comes back.
    Refused(T, u64),
}

/// A source the workers poll beside the sinks: it notices that the lake has been idle long enough, and
/// then pushes the frame that detaches the set.
struct IdleWatch<S: LakeShard> {
    lake: Weak<Lake<S>>,
    admission: Arc<Admission>,
    idle: Duration,
    generation: u64,
    /// Java's idle watch is an ingest delegate: the downstream is installed once and completed once.
    downstream: DownstreamSlot,
    /// The frame that detaches the set, while it is home.
    detach: KeySlot<DetachFrame<S>>,
}

impl<S: LakeShard> IdleWatch<S> {
    fn new(
        lake: Weak<Lake<S>>,
        admission: Arc<Admission>,
        idle: Duration,
        generation: u64,
    ) -> Arc<Self> {
        Arc::new_cyclic(|me| Self {
            lake,
            admission,
            idle,
            generation,
            downstream: DownstreamSlot::new(),
            detach: KeySlot::with_key(DetachFrame::new(me.clone())),
        })
    }

    /// Whether the detach frame is wanted now: the lake has been idle for the idle time and the watch has a
    /// downstream. The look is two atomic loads while the lake is busy; it detaches nothing itself.
    fn detach_due(&self) -> bool {
        !self.downstream.is_complete()
            && self.downstream.receiver().is_some()
            && self.admission.idle_for(self.idle)
    }

    /// Pushes the detach frame when it is wanted and home. Only `request` calls it: the detach is long (a lock and the
    /// completion of every sink), so no `pull` hands it out or pushes it.
    fn push_detach(&self) {
        let Some(receiver) = self.downstream.receiver() else {
            return;
        };
        if !self.detach_due() {
            return;
        }
        let Some(mut frame) = self.detach.take() else {
            return;
        };
        DetachFrame::arm(&mut frame);
        receiver.push(frame.into_box());
    }
}

/// The key frame of an [`IdleWatch`]: its `execute` detaches the set, if the lake is still idle.
/// Its id hash and starting routing seed derive from the watch's address so distinct watches spread
/// independently across workers.
struct DetachFrame<S: LakeShard> {
    watch: Weak<IdleWatch<S>>,
    /// Per-source push counter seeded from the watch's id hash so each push routes independently.
    seed: u64,
}

impl<S: LakeShard> DetachFrame<S> {
    fn new(watch: Weak<IdleWatch<S>>) -> TypedFrame<Self> {
        let id = mix_with_zero_check(watch.as_ptr().cast::<()>().addr() as u64);
        TypedFrame::new(FrameHeader::new(id), Self { watch, seed: id })
    }

    /// Unordered, and a new routing hash for each push: the detach may run on any worker.
    fn arm(frame: &mut TypedFrame<Self>) {
        let (header, body) = frame.parts_mut();
        body.seed = body.seed.wrapping_add(1);
        header.randomize_hash(body.seed);
    }
}

impl<S: LakeShard> Frame for DetachFrame<S> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        let Some(watch) = self.watch.upgrade() else {
            return Ok(());
        };
        match watch.lake.upgrade() {
            // A unit admitted since the watch looked keeps the set: `detach` looks again under the lock.
            Some(lake) => lake.detach(watch.generation),
            None => watch.complete(),
        }
        Ok(())
    }

    /// The frame goes home, so that a lake that was busy again is detached at its next idle time. (A set
    /// that was detached has completed its watch, which asks for nothing more.)
    fn recycle(frame: TypedFrame<Self>) {
        if let Some(watch) = frame.watch.upgrade() {
            watch.detach.home(frame);
        }
    }
}

impl<S: LakeShard> Drop for DetachFrame<S> {
    /// A frame that is dropped without having run (a lattice that discarded it) must not leave the lake
    /// attached for good: a new one goes home. A frame that is homed does not get here, and there is no other: the slot is empty.
    fn drop(&mut self) {
        if let Some(watch) = self.watch.upgrade() {
            watch
                .detach
                .home_replacement(DetachFrame::new(self.watch.clone()), |frame| {
                    frame.watch = Weak::new();
                });
        }
    }
}

impl<S: LakeShard> LatticeSource for IdleWatch<S> {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        let source: Arc<dyn LatticeSource> = self.clone();
        self.downstream.attach(source, downstream);
    }

    /// It holds no frames to hand over, and a `pull` pushes nothing: the detach frame leaves only through `request`.
    fn pull(
        &self,
        _consumer: &mut dyn FnMut(FrameBox),
        _stop: &mut dyn FnMut(&FrameBox) -> bool,
        _demand: u64,
    ) -> u64 {
        0
    }

    /// Looks at the lake (two atomic loads while it is busy) and, once it has been idle for the idle time, pushes the
    /// frame that detaches the set.
    fn request(&self, _demand: u64) {
        self.push_detach();
    }

    fn complete(&self) {
        // Completing is lifecycle work, also when a frame does it.
        let _cold = HotScope::leave();
        self.downstream.complete();
    }

    fn is_complete(&self) -> bool {
        self.downstream.is_complete()
    }
}

/// Frames that run work items: a [`Lake`] of [`WorkShard`]s.
pub type WorkLake<W, F> = Lake<Arc<WorkShard<W, F>>>;

impl<W: Send + 'static, F: Frame> Lake<Arc<WorkShard<W, F>>> {
    /// A lake of `shards` work shards, each making its frames with a factory from `make_factory`.
    pub fn with_factory(
        lattice: Arc<ControlPlaneLattice>,
        shards: NonZeroUsize,
        idle_release: Duration,
        make_factory: impl Fn(Recycler<F>) -> FrameFactory<W, F> + Send + Sync + 'static,
    ) -> Arc<Self> {
        Self::with_shards(lattice, shards, idle_release, move |_| {
            let shard = WorkShard::with_capacity(DEFAULT_CAPACITY, &make_factory);
            Arc::new(shard.expect("DEFAULT_CAPACITY is within the frame pool capacity range"))
        })
    }

    /// Queues `work` on the shard `routing_hash` picks; hands it back when the lake takes no work.
    pub fn offer_work(&self, routing_hash: u64, work: W) -> Result<(), W> {
        self.publish(routing_hash, work, |shard, work| shard.offer_work(work))
    }
}

/// A lattice source that delivers the frames offered to it, then makes frames of its queued work
/// items for the demand left. Thread safe: any thread may offer.
pub struct WorkShard<W: Send + 'static, F: Frame> {
    downstream: DownstreamSlot,
    ready: Producer<FrameBox, Multi, PointerSlot<FrameBox>>,
    incoming: Producer<W, Multi>,
    dead_letters: Option<DeadLetterHandle>,
    intake: SourceCell<Intake<W, F>>,
}

/// What only the worker inside the shard touches.
struct Intake<W, F> {
    ready: Consumer<FrameBox, Single, PointerSlot<FrameBox>>,
    incoming: Consumer<W, Single>,
    frames: FrameManager<W, F>,
}

impl<W: Send + 'static, F: Frame> WorkShard<W, F> {
    /// A shard whose frame pool holds `capacity` frames, made by the factory `make_factory` returns.
    pub fn with_capacity(
        capacity: usize,
        make_factory: impl FnOnce(Recycler<F>) -> FrameFactory<W, F>,
    ) -> Result<Self, PoolCapacityError> {
        let mut frames = FrameManager::with_capacity(capacity)?;
        let factory = make_factory(frames.recycler());
        frames
            .set_factory(factory)
            .expect("a new manager has no factory");
        let ready = PointerMpscQueue::new(WORK_CHUNK);
        let incoming = MpscQueue::new(WORK_CHUNK);
        Ok(Self {
            downstream: DownstreamSlot::new(),
            ready: ready.producer(),
            incoming: incoming.producer(),
            dead_letters: None,
            intake: SourceCell::new(Intake {
                ready: ready.consumer(),
                incoming: incoming.consumer(),
                frames,
            }),
        })
    }

    /// Sends the alive frames the shard gives up to `dead_letters` instead of dropping them.
    pub fn with_dead_letters(mut self, dead_letters: DeadLetterHandle) -> Self {
        self.dead_letters = Some(dead_letters);
        self
    }

    /// Queues `work`; hands it back once the shard completed.
    pub fn offer_work(&self, work: W) -> Result<(), W> {
        let _hot = HotScope::enter();
        if self.downstream.is_complete() {
            return Err(work);
        }
        self.incoming.offer(work)
    }

    fn give_up_ready(
        ready: &mut Consumer<FrameBox, Single, PointerSlot<FrameBox>>,
        dead_letters: Option<&DeadLetterHandle>,
    ) {
        ready.drain_all(|frame| {
            if frame.is_alive() {
                give_up(frame, dead_letters, Some(DeadLetterReason::SourceDropped));
            }
        });
    }
}

impl<W: Send + 'static, F: Frame> fmt::Debug for WorkShard<W, F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WorkShard").finish_non_exhaustive()
    }
}

impl<W: Send + 'static, F: Frame> Drop for WorkShard<W, F> {
    fn drop(&mut self) {
        Self::give_up_ready(&mut self.intake.get_mut().ready, self.dead_letters.as_ref());
    }
}

impl<W: Send + 'static, F: Frame> FrameSink for WorkShard<W, F> {
    fn offer(&self, frame: FrameBox) -> Result<(), FrameBox> {
        let _hot = HotScope::enter();
        if self.downstream.is_complete() {
            return Err(frame);
        }
        self.ready.offer(frame)
    }
}

impl<W: Send + 'static, F: Frame> LakeShard for Arc<WorkShard<W, F>> {
    fn delegate(&self) -> Arc<dyn LatticeSource> {
        self.clone()
    }

    fn offer(&self, frame: FrameBox) -> Result<(), FrameBox> {
        FrameSink::offer(&**self, frame)
    }

    fn complete_gracefully(&self) {
        self.downstream.complete();
    }

    fn abort(&self) {
        self.downstream.complete();
        if let Some(mut intake) = self.intake.try_enter() {
            WorkShard::<W, F>::give_up_ready(&mut intake.ready, self.dead_letters.as_ref());
        }
    }

    fn is_complete(&self) -> bool {
        self.downstream.is_complete()
    }
}

impl<W: Send + 'static, F: Frame> LatticeSource for WorkShard<W, F> {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        self.downstream.attach(self.clone(), downstream);
    }

    /// Hands out ready frames only.
    fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        if self.downstream.is_complete() {
            return 0;
        }
        let Some(mut intake) = self.intake.try_enter() else {
            return 0;
        };
        intake.ready.drain_while(consumer, stop, demand)
    }

    /// Pushes ready frames first, then makes frames of queued items for the demand left.
    fn request(&self, demand: u64) {
        let Some(receiver) = self.downstream.receiver() else {
            return;
        };
        let Some(mut intake) = self.intake.try_enter() else {
            return;
        };
        let Intake {
            ready,
            incoming,
            frames,
        } = &mut *intake;
        let pushed = ready.drain(|frame| receiver.push(frame), demand);
        for _ in pushed..demand {
            let Some(item) = incoming.poll() else {
                break;
            };
            receiver.push(frames.get_or_create(item).into_box());
        }
    }

    fn complete(&self) {
        self.downstream.complete();
    }

    fn is_complete(&self) -> bool {
        self.downstream.is_complete()
    }
}

#[cfg(test)]
#[path = "../tests/unit/lake.rs"]
mod tests;
