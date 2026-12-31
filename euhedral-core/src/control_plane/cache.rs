use crate::config::{CacheConfig, CloneConfig};
use crate::flow_control::{
    Cell, LatticeEdge, LatticeNode, RoutingPolicy, UpstreamQueue, UpstreamRegistry,
};
use crate::frames::{DummyFrame, Failure, FrameBox};
use crate::metrics::{CacheMetrics, Meter, MeterSource};
use crate::utils::FlowContext;
use crate::utils::math::{ewma, unsigned_multiply_high};
use crate::utils::spin_wait;
use euhedral_data_structures::atomics::CachePadded;
use euhedral_data_structures::queues::PointerSlot;
use euhedral_data_structures::queues::partitioned::{
    PartitionedPointerMpscQueue, PartitionedProducer,
};
use euhedral_data_structures::queues::queue::{Consumer, Multi, Single};
use euhedral_data_structures::sync::{ClaimCell, ClaimGuard, HotScope};
use euhedral_hardware_utils::monitor::CoreSnapshot;
use euhedral_hardware_utils::topology::{CpuCacheLayout, Topology};
use euhedral_hardware_utils::util::CpuSet;
use std::any::Any;
use std::sync::atomic::{AtomicBool, AtomicI64, AtomicU64, Ordering};
use std::sync::{Arc, OnceLock, Weak};
use std::{fmt, mem, ptr};

type Partition = Consumer<FrameBox, Single, PointerSlot<FrameBox>>;

/// The smallest chunk, in frames, a partition is sized to.
const MIN_CHUNK: usize = 512;
/// The lowest cap factor heavy pressure can push a cache to.
const MIN_CAP_FACTOR: f64 = 0.15;
/// How many times over [`ControlPlaneCache::first_touch`] fills each partition's chunks.
const FIRST_TOUCH_ROUNDS: usize = 3;

/// The caches of one lattice, indexed by CPU for work stealing.
/// Each worker reads a snapshot that holds only weak references to the caches.
pub struct CacheDirectory {
    registry: Arc<UpstreamRegistry>,
    topology: Topology,
    slots: Cell<Vec<CacheSlot>>,
}

#[derive(Clone, Default)]
struct CacheSlot {
    cache: Option<Weak<ControlPlaneCache>>,
    /// First occupied CPU at or after this slot, wrapping over the CPU span.
    next: usize,
}

impl fmt::Debug for CacheDirectory {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CacheDirectory")
            .field("cpu_span", &self.topology.cpu_span())
            .finish_non_exhaustive()
    }
}

impl CacheDirectory {
    /// An empty directory with a slot for every CPU of `topology`.
    pub fn new(registry: Arc<UpstreamRegistry>, topology: Topology) -> Arc<Self> {
        let slots = registry.cell();
        registry.set_cell(
            &slots,
            Some(Arc::new(vec![CacheSlot::default(); topology.cpu_span()])),
        );
        Arc::new(Self {
            registry,
            topology,
            slots,
        })
    }

    pub fn registry(&self) -> &Arc<UpstreamRegistry> {
        &self.registry
    }

    pub fn topology(&self) -> &Topology {
        &self.topology
    }

    fn cache_at(&self, cursor: usize) -> Option<Arc<ControlPlaneCache>> {
        self.registry.with_view(|view| {
            let slots = view.get(&self.slots)?;
            if slots.is_empty() {
                return None;
            }
            slots[cursor % slots.len()].cache.as_ref()?.upgrade()
        })
    }

    fn neighbor(&self, cursor: &mut usize, thief: usize) -> Option<Arc<ControlPlaneCache>> {
        self.registry.with_view(|view| {
            let slots = view.get(&self.slots)?;
            if slots.is_empty() {
                return None;
            }
            let start = if *cursor < slots.len() {
                *cursor
            } else {
                *cursor % slots.len()
            };
            let mut cpu = slots[start].next;
            if cpu == thief {
                cpu = slots.get(cpu + 1).unwrap_or(&slots[0]).next;
                if cpu == thief {
                    return None;
                }
            }
            // An expired weak reference must not strand the cursor.
            *cursor = cpu + 1;
            slots[cpu].cache.as_ref()?.upgrade()
        })
    }

    fn claim(&self, cpu: usize, cache: Weak<ControlPlaneCache>) {
        self.publish(cpu, |_| true, Some(cache));
    }

    fn withdraw(&self, cpu: usize, cache: &Weak<ControlPlaneCache>) {
        self.publish(
            cpu,
            |held| held.is_some_and(|held| Weak::ptr_eq(held, cache)),
            None,
        );
    }

    /// Rebuild the routes at registration or withdrawal. Retry if another cache changed the directory.
    #[cold]
    fn publish(
        &self,
        cpu: usize,
        expected: impl Fn(Option<&Weak<ControlPlaneCache>>) -> bool,
        cache: Option<Weak<ControlPlaneCache>>,
    ) {
        let span = self.topology.cpu_span();
        if cpu >= span {
            return;
        }
        while let Some(current) = self.registry.cell_value(&self.slots) {
            if !expected(current[cpu].cache.as_ref()) {
                return;
            }
            let mut slots = current.as_ref().clone();
            slots[cpu].cache = cache.clone();
            let mut next = slots
                .iter()
                .position(|slot| slot.cache.is_some())
                .unwrap_or(0);
            for (index, slot) in slots.iter_mut().enumerate().rev() {
                if slot.cache.is_some() {
                    next = index;
                }
                slot.next = next;
            }
            if self.registry.set_cell_if(
                &self.slots,
                |held| held.is_some_and(|held| ptr::eq(held, current.as_ref())),
                Some(Arc::new(slots)),
            ) {
                return;
            }
        }
    }
}

/// A core-local cache of frames, and the demand that keeps it filled.
///
/// The cache is a lattice node: placed below its core's edge with [`attach`](Self::attach), it
/// queues the frames pushed to it. [`request`](Self::request) asks the calling worker's upstreams
/// for a batch sized to the cache's capacity, which shrinks under CPU pressure. The owner takes
/// frames out with [`greedy`](Self::greedy), or one at a time with [`poll`](Self::poll).
///
/// The queue is split into partitions by routing hash, so frames of one ordered stream stay in one
/// partition, in order. With work stealing on, other caches of the lattice may take a partition's
/// unordered frames from the front with [`work_steal`](Self::work_steal), as far as the frames'
/// [routing policy](RoutingPolicy) lets them leave; a partition is held by one
/// consumer at a time, and the others pass it over. A greedy take holds a partition while it runs the
/// frames it takes, so it consumes them as fast as it can without touching the producer side; a poll
/// holds it only while it
/// takes a frame out, so a frame that blocks leaves the unordered frames behind it to stealers.
///
/// With SMT, the two hardware threads of a core each run a cache, and the first takes the core's
/// frames for both: [`pair_with`](Self::pair_with) prefers the sibling whose CPU matches
/// `origin.cpu` for [`RoutingPolicy::CacheLocal`] frames with an origin, and splits all other
/// frames by `routing_hash & 1 == 1` (odd hashes to the second).
///
/// Build the cache on its owner's CPU and call [`first_touch`](Self::first_touch) there before it
/// receives work, so its queue's memory lands on that CPU's NUMA node.
///
/// A closed cache leaves the lattice's work stealing and closes its edge, while keeping what it
/// holds for its owner to drain; frames still pushed to it are queued and freed when drained or
/// dropped.
pub struct ControlPlaneCache {
    name: String,
    core: usize,
    socket: usize,
    cpu: usize,
    cpus: CpuSet,
    config: CacheConfig,
    directory: Arc<CacheDirectory>,
    edge: LatticeEdge,
    queue: PartitionedPointerMpscQueue<FrameBox>,
    producer: PartitionedProducer<FrameBox, Multi, PointerSlot<FrameBox>>,
    /// One claim per partition, as Java's `pLocks`: a consumer holds a partition while it takes from it, and
    /// another that finds it held passes it over.
    partitions: Box<[CachePadded<ClaimCell<Partition>>]>,
    chunk_size: usize,
    frame_quota: u64,
    pull_multiplier: u64,
    socket_count: u64,
    /// Frames queued, including pushes about to offer and frames held by an active take.
    count: AtomicI64,
    /// The partition the next poll starts its walk at.
    poll_cursor: AtomicU64,
    cap_factor: AtomicU64,
    retired: AtomicBool,
    primed: AtomicBool,
    sibling: OnceLock<Arc<ControlPlaneCache>>,
    /// The backlog and cap-factor meters, when the config has a registry.
    metrics: Option<Box<CachePadded<CacheMetrics>>>,
    this: Weak<ControlPlaneCache>,
}

impl ControlPlaneCache {
    /// A cache for the clone `clone` places, run from `cpu`, in `directory`'s lattice.
    /// `smt_enabled` says whether the core's SMT siblings each run a cache, which then share the
    /// core's L1 and L2.
    pub fn new(
        config: &CacheConfig,
        clone: &CloneConfig,
        cpu: usize,
        smt_enabled: bool,
        directory: &Arc<CacheDirectory>,
    ) -> Arc<Self> {
        let topology = directory.topology();
        let partitions = config.partitions().get();
        let chunk_size = chunk_size(config, topology.cache_layout(cpu), smt_enabled);
        let (queue, producer, consumers) =
            PartitionedPointerMpscQueue::<FrameBox>::with_pool_and_handles(
                partitions,
                chunk_size,
                config.max_pooled_chunks(),
            );
        let socket = topology
            .core_info(clone.core_id())
            .map_or(0, |core| core.socket);
        let socket_cores = topology
            .socket_info(socket)
            .map_or(0, |socket| socket.cores.len() as u64);
        // 37.5% of the socket's cores.
        let pull_multiplier = ((socket_cores * 3) >> 3).max(2);
        let name = format!(
            "{}-ControlPlaneCache-{}",
            clone.shard_name(),
            clone.core_id()
        );
        log::debug!(
            target: &name,
            "partitions: {partitions}, partition chunk size: {chunk_size}, capacity: {}",
            partitions * chunk_size
        );

        let cache = Arc::new_cyclic(|this: &Weak<Self>| {
            let node: Weak<dyn LatticeNode> = this.clone();
            Self {
                core: clone.core_id(),
                socket,
                cpu,
                cpus: clone.effective_cpus().clone(),
                config: config.clone(),
                directory: directory.clone(),
                edge: LatticeEdge::for_node(directory.registry(), Default::default(), node),
                producer,
                partitions: consumers
                    .into_partitions()
                    .into_iter()
                    .map(|consumer| CachePadded::new(ClaimCell::new(consumer)))
                    .collect(),
                chunk_size,
                frame_quota: (chunk_size * partitions) as u64,
                pull_multiplier,
                socket_count: topology.socket_count().max(1) as u64,
                count: AtomicI64::new(0),
                poll_cursor: AtomicU64::new(0),
                cap_factor: AtomicU64::new(1.0f64.to_bits()),
                retired: AtomicBool::new(false),
                primed: AtomicBool::new(false),
                sibling: OnceLock::new(),
                metrics: CacheMetrics::new(config.metrics(), clone.core_id(), cpu),
                queue,
                this: this.clone(),
                name,
            }
        });
        directory.claim(cpu, Arc::downgrade(&cache));
        if let Some(metrics) = &cache.metrics {
            let source: Weak<dyn MeterSource> = Arc::downgrade(&cache) as Weak<dyn MeterSource>;
            metrics.registry().register(source);
        }
        cache
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn core(&self) -> usize {
        self.core
    }

    /// The socket of the cache's core.
    pub fn socket(&self) -> usize {
        self.socket
    }

    /// The CPU the cache runs from, and its slot in the lattice's work stealing.
    pub fn cpu(&self) -> usize {
        self.cpu
    }

    /// Frames per chunk of each partition.
    pub fn chunk_size(&self) -> usize {
        self.chunk_size
    }

    /// What the cache's first chunks hold: the most it asks for at full capacity. The queue still
    /// grows past it.
    pub fn frame_quota(&self) -> u64 {
        self.frame_quota
    }

    /// Retired chunks kept for reuse, over every partition: with pooling configured, the chunks
    /// [`first_touch`](Self::first_touch) wrote.
    pub fn pooled_chunks(&self) -> usize {
        self.queue
            .iter_partitions()
            .map(|partition| partition.pooled_chunks())
            .sum()
    }

    /// The share of the frame quota the cache currently asks for, in `[0.15, 1]`.
    pub fn cap_factor(&self) -> f64 {
        f64::from_bits(self.cap_factor.load(Ordering::Acquire))
    }

    /// The most frames the cache currently asks for.
    pub fn max_local_cache_count(&self) -> u64 {
        (self.frame_quota as f64 * self.cap_factor()) as u64
    }

    /// The frames queued.
    pub fn local_cache_count(&self) -> u64 {
        self.count.load(Ordering::Acquire).max(0) as u64
    }

    pub fn is_drained(&self) -> bool {
        self.count.load(Ordering::Acquire) <= 0
    }

    /// Sets or clears the drain flag on the cache's edge. While set, edge demand is ignored and
    /// new upstream handles wait.
    pub fn set_drain_mode(&self, drain: bool) {
        self.edge.drain_flag().store(drain, Ordering::Release);
    }

    /// Fills every partition three chunks over with dummy frames, then clears them and resets the
    /// cache, so the queue's chunks are written first from the calling thread: call it once, on the
    /// owner's CPU, before the cache starts receiving work. Chunks beyond each partition's first stay
    /// only if the config pools them. Does nothing after the first call.
    pub fn first_touch(&self) {
        if self.primed.swap(true, Ordering::AcqRel) {
            return;
        }
        for _ in 0..FIRST_TOUCH_ROUNDS {
            for partition in 0..self.partitions.len() {
                for _ in 0..self.chunk_size {
                    if self
                        .producer
                        .offer_to(partition, DummyFrame::boxed())
                        .is_err()
                    {
                        unreachable!("an unbounded partition takes every frame");
                    }
                }
            }
        }
        for partition in &self.partitions {
            hold(partition).clear();
        }
        self.cap_factor.store(1.0f64.to_bits(), Ordering::Release);
    }

    /// Pairs this cache with `sibling`, the cache of the core's other SMT thread, which takes no
    /// frames of its own. [`RoutingPolicy::CacheLocal`] frames whose `origin.cpu` matches one of
    /// the two CPUs land on that sibling's cache (while the other SMT buddy may still work-steal
    /// them); all other frames split by odd routing hash (`routing_hash & 1 == 1`) to `sibling`.
    /// Call it before the cache is attached.
    ///
    /// # Panics
    ///
    /// If the cache already has a sibling, or `sibling` is this cache.
    pub fn pair_with(&self, sibling: Arc<ControlPlaneCache>) {
        assert!(
            !ptr::eq(&*sibling, self),
            "a cache cannot be its own sibling"
        );
        assert!(
            self.sibling.set(sibling).is_ok(),
            "{} already has a sibling",
            self.name
        );
    }

    /// The cache of the core's other SMT thread, if this cache shares the core's frames with it.
    pub fn sibling(&self) -> Option<&Arc<ControlPlaneCache>> {
        self.sibling.get()
    }

    /// Places the cache below `edge`, so the frames pushed into `edge` arrive here.
    pub fn attach(&self, edge: &LatticeEdge) {
        let this = self.this.upgrade().expect("a live cache is shared");
        edge.add_downstream_node(this);
    }

    /// Takes up to `limit` frames from the calling worker's upstreams straight into `consume`,
    /// bypassing the cache, and stops before the first ordered frame and the first frame its
    /// routing policy keeps off this core ([`RoutingPolicy`]): those go through the lattice's
    /// routing instead.
    #[inline]
    pub fn upstream_pull(&self, consume: impl FnMut(FrameBox), limit: u64) -> u64 {
        if limit == 0 {
            return 0;
        }
        self.directory
            .registry()
            .with_thread_queue(|queue| self.upstream_pull_on(queue, consume, limit))
            .unwrap_or(0)
    }

    /// Like [`upstream_pull`](Self::upstream_pull), using an already-borrowed worker
    /// [`UpstreamQueue`].
    #[inline]
    pub fn upstream_pull_on(
        &self,
        queue: &mut UpstreamQueue,
        mut consume: impl FnMut(FrameBox),
        limit: u64,
    ) -> u64 {
        if limit == 0 {
            return 0;
        }
        let here = (self.core, self.socket);
        queue.pull_generic(
            &mut consume,
            |frame| frame.header().is_ordered() || !locality_allows(frame, here, None),
            limit,
        )
    }

    /// Asks the calling worker's upstreams for a batch: `batch_size` scaled by the socket's size,
    /// capped at what the cache currently asks for, from every socket. Resets the worker's
    /// [`FlowContext`] counters and records the demand as its original request.
    pub fn request(&self, batch_size: u64) {
        self.directory
            .registry()
            .with_thread_queue(|queue| self.request_on(queue, batch_size));
    }

    /// Like [`request`](Self::request), using an already-borrowed worker [`UpstreamQueue`].
    #[inline]
    pub fn request_on(&self, queue: &mut UpstreamQueue, batch_size: u64) {
        let demand = batch_size
            .saturating_mul(self.pull_multiplier)
            .min(self.max_local_cache_count());
        FlowContext::with(|context| {
            if let Some(context) = context {
                context.clear_counters();
                context.set_original_request(demand);
            }
        });
        let demand = demand.saturating_mul(self.socket_count);
        queue.request(demand);
    }

    /// Moves up to `limit` frames into `consume`, partition by partition, and returns how many,
    /// greedily: it holds each partition while it runs the frames it takes from it.
    pub fn greedy(&self, consume: impl FnMut(FrameBox), limit: u64) -> u64 {
        self.greedy_while(consume, |_| false, limit)
    }

    /// Like [`greedy`](Self::greedy), but leaves each partition at its first frame `stop` matches.
    ///
    /// The partitions are walked in turn, skipping any another consumer holds, and walked again
    /// while a walk collects more than the ring-walk reset threshold.
    pub fn greedy_while(
        &self,
        mut consume: impl FnMut(FrameBox),
        mut stop: impl FnMut(&FrameBox) -> bool,
        limit: u64,
    ) -> u64 {
        let _hot = HotScope::enter();
        if limit == 0 || self.count.load(Ordering::Acquire) <= 0 {
            return 0;
        }
        let mut taken = Taken {
            count: &self.count,
            frames: 0,
        };
        loop {
            let walk_start = taken.frames;
            for partition in &self.partitions {
                let remaining = limit - taken.frames;
                if remaining == 0 {
                    break;
                }
                let Some(mut partition) = try_hold(partition) else {
                    continue;
                };
                partition.drain_while(
                    |frame| {
                        taken.frames += 1;
                        consume(frame);
                    },
                    |frame| stop(frame),
                    remaining,
                );
            }
            let walked = taken.frames - walk_start;
            if taken.frames >= limit || walked <= self.config.ring_walk_reset_threshold() {
                return taken.frames;
            }
        }
    }

    /// Moves up to `limit` frames into `consume` one at a time and returns how many, holding a
    /// partition only while it takes a frame out: while `consume` runs a frame, its partition is
    /// free, so another worker may steal the unordered frames queued behind it. For workers whose
    /// frames may block ([`FragmentConfig::polls`](crate::config::FragmentConfig::polls)); a greedy
    /// take is cheaper when frames are short.
    ///
    /// Ordered frames keep their order: only the cache's owner takes them (stealers stop at an
    /// ordered head, and an SMT buddy takes from its own cache), and it runs them one after another.
    pub fn poll(&self, consume: impl FnMut(FrameBox), limit: u64) -> u64 {
        self.poll_while(consume, |_| false, limit)
    }

    /// Like [`poll`](Self::poll), but leaves each partition at its first frame `stop` matches.
    ///
    /// The walk starts one partition further on each call, so a busy partition does not starve the
    /// others.
    pub fn poll_while(
        &self,
        mut consume: impl FnMut(FrameBox),
        mut stop: impl FnMut(&FrameBox) -> bool,
        limit: u64,
    ) -> u64 {
        let _hot = HotScope::enter();
        if limit == 0 || self.count.load(Ordering::Acquire) <= 0 {
            return 0;
        }
        let partitions = self.partitions.len();
        let start = self.poll_cursor.fetch_add(1, Ordering::Relaxed) as usize;
        let mut taken = 0;
        loop {
            let walk_start = taken;
            for step in 0..partitions {
                if taken >= limit {
                    return taken;
                }
                let partition = &self.partitions[(start + step) % partitions];
                let Some(frame) = take_one(partition, &mut stop) else {
                    continue;
                };
                // Hold the count across `consume` so a victim cache stays undrained while a polled
                // stealer runs its frame.
                let _taken = Taken {
                    count: &self.count,
                    frames: 1,
                };
                taken += 1;
                consume(frame);
            }
            if taken == walk_start {
                return taken;
            }
        }
    }

    /// Takes up to `limit` unordered frames from the front of the partitions of the cache at
    /// `cursor` in the lattice's work stealing, which wraps over the CPUs, stopping in each
    /// partition at the first frame that is ordered or that its routing policy keeps where it is
    /// ([`RoutingPolicy`]). Nothing without work stealing.
    pub fn work_steal(&self, consume: impl FnMut(FrameBox), limit: u64, cursor: usize) -> u64 {
        let _hot = HotScope::enter();
        if !self.config.work_steal() {
            return 0;
        }
        match self.directory.cache_at(cursor) {
            Some(target) => self.steal_from::<false>(&target, consume, limit),
            None => 0,
        }
    }

    /// Visits one peer, advancing past it even when it cannot give us work.
    pub(super) fn steal_next<const POLLED: bool>(
        &self,
        consume: impl FnMut(FrameBox),
        limit: u64,
        cursor: &mut usize,
    ) -> u64 {
        if !self.config.work_steal() || limit == 0 {
            return 0;
        }
        let Some(target) = self.directory.neighbor(cursor, self.cpu) else {
            return 0;
        };
        self.steal_from::<POLLED>(&target, consume, limit)
    }

    fn steal_from<const POLLED: bool>(
        &self,
        target: &Self,
        consume: impl FnMut(FrameBox),
        limit: u64,
    ) -> u64 {
        let stop = self.steal_stop(target);
        if POLLED {
            target.poll_while(consume, stop, limit)
        } else {
            target.greedy_while(consume, stop, limit)
        }
    }

    /// What a steal from `victim` leaves: ordered frames, and frames whose routing policy keeps
    /// them off this cache's core.
    fn steal_stop(&self, victim: &ControlPlaneCache) -> impl FnMut(&FrameBox) -> bool + use<> {
        let here = (self.core, self.socket);
        let queued = (victim.core, victim.socket);
        move |frame| frame.header().is_ordered() || !locality_allows(frame, here, Some(queued))
    }

    /// Like [`work_steal`](Self::work_steal), but polls the victim ([`poll`](Self::poll)): a
    /// stolen frame that blocks does not hold up the victim's partition.
    pub fn work_steal_polled(
        &self,
        consume: impl FnMut(FrameBox),
        limit: u64,
        cursor: usize,
    ) -> u64 {
        let _hot = HotScope::enter();
        if !self.config.work_steal() {
            return 0;
        }
        match self.directory.cache_at(cursor) {
            Some(target) => self.steal_from::<true>(&target, consume, limit),
            None => 0,
        }
    }

    /// Moves the cap factor toward what the core's CPU pressure allows: quickly down, slowly up,
    /// and records it in the cap-factor summary when metrics are on.
    pub fn update(&self, snapshot: &CoreSnapshot) {
        let pressure = self
            .cpus
            .iter()
            .filter_map(|cpu| snapshot.cpu_snapshots.get(cpu)?.as_ref())
            .map(|cpu| cpu.pressure)
            .fold(0.0, f64::max)
            .clamp(0.0, 1.0);
        let pressure = (pressure * 10_000.0).round() / 10_000.0;
        let target = 1.0 - 0.85 * pressure;
        let current = self.cap_factor();
        let alpha = if target < current { 0.2 } else { 0.02 };
        let next = ewma(current, target, alpha).clamp(MIN_CAP_FACTOR, 1.0);
        self.cap_factor.store(next.to_bits(), Ordering::Release);
        if let Some(metrics) = &self.metrics {
            metrics.record_cap_factor(next);
        }
    }

    /// Drops every queued frame and restores full capacity, for a new trial once ingest is frozen.
    /// Waits for a partition another consumer holds. Returns how many frames were dropped.
    pub fn reset_for_next_trial(&self) -> u64 {
        let mut cleared = 0;
        for partition in &self.partitions {
            let mut partition = hold(partition);
            loop {
                let drained = partition.drain_all(drop);
                if drained == 0 {
                    break;
                }
                cleared += drained;
            }
        }
        // Subtract the exact drained count rather than zeroing so active consumers keep theirs.
        self.count.fetch_sub(cleared as i64, Ordering::AcqRel);
        self.cap_factor.store(1.0f64.to_bits(), Ordering::Release);
        cleared
    }

    /// Drops the queued frames of a closed cache the way a worker takes them, one at a time. It
    /// never waits, so it is safe while a worker is stuck in a frame; a partition another consumer
    /// holds is left to that consumer. Returns how many frames were dropped.
    pub fn drop_queued(&self) -> u64 {
        let _hot = HotScope::enter();
        let mut dropped = 0;
        for partition in &self.partitions {
            while let Some(frame) = take_one(partition, &mut |_| false) {
                drop(frame);
                dropped += 1;
            }
        }
        self.count.fetch_sub(dropped as i64, Ordering::AcqRel);
        dropped
    }

    /// Retires the cache: other caches stop stealing from it, its edge closes, and its meters
    /// leave their registry. What it holds stays for its owner to drain.
    pub fn close(&self) {
        if self.retired.swap(true, Ordering::AcqRel) {
            return;
        }
        self.directory.withdraw(self.cpu, &self.this);
        self.edge.close_edge();
        if let Some(metrics) = &self.metrics {
            metrics.registry().remove(ptr::from_ref(self).cast());
        }
    }

    /// Queues `frame` and counts it toward the calling worker's request.
    #[inline]
    pub(crate) fn push_direct(&self, frame: FrameBox) {
        let _hot = HotScope::enter();
        self.offer(frame);
        FlowContext::with(|context| {
            if let Some(context) = context {
                context.add_satisfied_request(1);
            }
        });
    }

    /// Queues `frame` in its partition of this cache or its SMT sibling.
    ///
    /// When paired with a sibling cache, a [`RoutingPolicy::CacheLocal`] frame with an origin
    /// prefers the cache whose owning CPU matches `origin.cpu` (leaving the SMT buddy on the same
    /// physical core free to work-steal it). Frames with a looser policy, no origin, or an origin
    /// CPU matching neither sibling split by `routing_hash & 1 == 1`.
    #[inline]
    fn offer(&self, frame: FrameBox) {
        let header = frame.header();
        let hash = header.routing_hash();
        let lane = match self.sibling.get() {
            Some(sibling) => {
                if header.routing_policy() >= RoutingPolicy::CacheLocal
                    && let Some(origin) = header.origin()
                {
                    if origin.cpu == self.cpu {
                        self
                    } else if origin.cpu == sibling.cpu || hash & 1 == 1 {
                        sibling
                    } else {
                        self
                    }
                } else if hash & 1 == 1 {
                    sibling
                } else {
                    self
                }
            }
            None => self,
        };
        let partition = unsigned_multiply_high(hash, lane.partitions.len() as u64) as usize;
        // Count before offering so `is_drained` never sees 0 while a pushed frame is already
        // queued, and a concurrent consumer cannot take the frame and drive `count` below zero
        // before this increment runs.
        lane.count.fetch_add(1, Ordering::AcqRel);
        if lane.producer.offer_to(partition, frame).is_err() {
            unreachable!("an unbounded partition takes every frame");
        }
    }
}

impl Drop for ControlPlaneCache {
    fn drop(&mut self) {
        // An owner may release its cache without closing it.
        if !*self.retired.get_mut() {
            self.directory.withdraw(self.cpu, &self.this);
        }
    }
}

impl MeterSource for ControlPlaneCache {
    fn collect(&self, out: &mut Vec<Meter>) {
        if let Some(metrics) = &self.metrics {
            metrics.collect(self.local_cache_count(), out);
        }
    }
}

impl LatticeNode for ControlPlaneCache {
    fn edge(&self) -> &LatticeEdge {
        &self.edge
    }

    /// Queues `frame` and counts it toward the calling worker's request.
    fn push(&self, frame: FrameBox) {
        self.push_direct(frame);
    }

    /// The cache is the floor of its branch: errors stop here.
    fn on_error(&self, error: Failure) {
        log::debug!(target: &self.name, "ignoring an upstream error: {error}");
    }

    fn close(&self) {
        ControlPlaneCache::close(self);
    }

    fn is_closed(&self) -> bool {
        self.retired.load(Ordering::Acquire)
    }

    #[doc(hidden)]
    fn fast_node_erased(&self) -> Option<Box<dyn Any>> {
        self.this
            .upgrade()
            .map(|cache| Box::new(cache) as Box<dyn Any>)
    }
}

/// Subtracts the frames a greedy or polled take removed from the count when dropped, keeping the
/// cache undrained while `consume` runs and leaving the count right if `consume` panics.
struct Taken<'a> {
    count: &'a AtomicI64,
    frames: u64,
}

impl Drop for Taken<'_> {
    fn drop(&mut self) {
        self.count.fetch_sub(self.frames as i64, Ordering::AcqRel);
    }
}

/// The partition, unless another consumer holds it. A consumer that panicked mid-take released its claim as it
/// unwound and left the partition intact.
fn try_hold(partition: &ClaimCell<Partition>) -> Option<ClaimGuard<'_, Partition>> {
    partition.try_claim()
}

/// Whether a worker on core `here.0` of socket `here.1` may run `frame`, which waits in the queue of
/// a cache on core `queued.0` of socket `queued.1` (`None`: in an upstream, not yet routed), as far
/// as the frame's [routing policy](RoutingPolicy) goes. The cache that holds a frame always may: this
/// rules what other workers take, by stealing or straight from an upstream.
///
/// - [`Anywhere`](RoutingPolicy::Anywhere), or no origin: any worker.
/// - [`CacheLocal`](RoutingPolicy::CacheLocal): a worker on the origin's core (where routing sends
///   it: the core's SMT threads, not a wider cache). If its core was inactive, routing fell back to
///   a hashed core; such a frame keeps to the origin's socket, so it is never left to one worker.
/// - [`SocketLocal`](RoutingPolicy::SocketLocal): a worker on the origin's socket; one that fell
///   back to another socket goes anywhere.
pub fn locality_allows(
    frame: &FrameBox,
    here: (usize, usize),
    queued: Option<(usize, usize)>,
) -> bool {
    let header = frame.header();
    let Some(origin) = header.origin() else {
        return true;
    };
    let policy = header.routing_policy();
    if policy >= RoutingPolicy::CacheLocal && queued.is_none_or(|(core, _)| core == origin.core) {
        return here.0 == origin.core;
    }
    if policy >= RoutingPolicy::SocketLocal
        && queued.is_none_or(|(_, socket)| socket == origin.socket)
    {
        return here.1 == origin.socket;
    }
    true
}

/// The partition's front frame, unless another consumer holds the partition, the partition is empty, or `stop` matches
/// the frame; the hold ends before the frame is returned.
///
/// The frame taken is the frame `stop` was asked about. The hold makes this the partition's only consumer, so the front
/// it looked at is still the front when it takes it: a frame published meanwhile queues behind it. A partition that
/// looked empty yields nothing, even if a frame arrives before the take would have run: `stop` never saw that frame,
/// and taking it would hand a stealer a frame that is ordered or bound to the victim's core.
fn take_one(
    partition: &ClaimCell<Partition>,
    stop: &mut impl FnMut(&FrameBox) -> bool,
) -> Option<FrameBox> {
    let mut partition = try_hold(partition)?;
    if stop(partition.peek()?) {
        return None;
    }
    #[cfg(test)]
    tests::between_look_and_take();
    partition.poll()
}

/// The partition, waiting for its holder to let go: for start and reset, which are lifecycle work (a hot-path
/// consumer passes a held partition over).
fn hold(partition: &ClaimCell<Partition>) -> ClaimGuard<'_, Partition> {
    loop {
        if let Some(guard) = partition.try_claim() {
            return guard;
        }
        spin_wait::await_while(|| partition.is_claimed());
    }
}

/// Frames per chunk: the configured share of the L1 and L2 the cache gets, split over the
/// partitions and rounded down to a power of two, at least [`MIN_CHUNK`].
fn chunk_size(config: &CacheConfig, layout: Option<&CpuCacheLayout>, smt_enabled: bool) -> usize {
    let Some(layout) = layout else {
        return MIN_CHUNK;
    };
    let share = |bytes: u64, sharers: usize| {
        if sharers > 2 || smt_enabled {
            bytes / sharers.max(1) as u64
        } else {
            bytes
        }
    };
    let bytes = share(layout.bytes_l2, layout.shares_l2())
        .saturating_add(share(layout.bytes_l1, layout.shares_l1()));
    let per_partition = bytes / config.partitions().get() as u64;
    let budgeted = (per_partition as f64 * config.memory_budget()) as u64;
    let power = if budgeted == 0 {
        0
    } else {
        1 << budgeted.ilog2()
    };
    let frames = power / mem::size_of::<FrameBox>() as u64;
    usize::try_from(frames).unwrap_or(usize::MAX).max(MIN_CHUNK)
}

#[cfg(test)]
#[path = "../../tests/unit/control_plane/cache/tests.rs"]
mod tests;

#[cfg(test)]
#[path = "../../tests/unit/control_plane/cache.rs"]
mod closed_cache;
