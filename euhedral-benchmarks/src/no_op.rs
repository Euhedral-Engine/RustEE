//! The benchmark's frame and source.
//!
//! [`NoOpFrame`] does no work: finishing it bumps its CPU's cell of a striped completion counter and hands the frame back to its source,
//! so a fixed set of frames circulates, as the same frame objects are pushed again and again. [`RepeatingSource`]
//! pushes those frames to whatever receiver the lattice attaches, as many as the demand allows.

use crate::latency::Recorders;
use euhedral_core::frames::{Frame, FrameBox, FrameHeader, TypedFrame};
use euhedral_core::generics::{DownstreamSlot, LatticeReceiver, LatticeSource, SourceCell};
use euhedral_data_structures::atomics::CachePadded;
use euhedral_data_structures::queues::{
    Consumer, Multi, PointerMpscQueue, PointerSlot, Producer, Single,
};
use euhedral_data_structures::sync::Callback;
use euhedral_hardware_utils::affinity;
use euhedral_hardware_utils::util::CpuSet;
use std::cell::{Cell, UnsafeCell};
use std::mem::MaybeUninit;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicI64, AtomicU64, AtomicUsize, Ordering};
use std::time::Instant;

/// One push in this many, counted by each source, is stamped and timed.
pub const SAMPLE_EVERY: u64 = 64;

/// How many frames a source circulates.
pub const FRAMES_PER_SOURCE: usize = 2_048;

/// Where a thread that finishes frames counts and records: a cell of the [`Tally`] and whether the thread is the only
/// writer of it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Slot {
    pub index: usize,
    /// Whether no other thread writes the cell, so that writing it is a load and a store.
    pub owned: bool,
}

/// The completion counter: one 128-byte-padded [`AtomicI64`] cell per CPU id followed by an equal number of shared
/// fallback cells, so adjacent-line prefetchers never couple two cells.
///
/// A worker is pinned to its own CPU, so the cell of the CPU it runs on has exactly one writer and finishing a frame
/// is a load and a store, not a read-modify-write. The CPU is read once, when the thread first finishes a frame, from
/// the worker's affinity, and the resolved slot and direct cell pointer are cached in thread-local storage; nothing
/// asks the OS or re-indexes the backing slice per increment. The cell is claimed on that first use, so two threads
/// that resolve to the same CPU (workers that share one, an unpinned thread) cannot both own it: the second one, and
/// any thread whose CPU is not in the worker set or is unknown (a platform that does not pin), takes a shared cell by
/// its arrival order, which is a `fetch_add`, and says so once on stderr. The harness thread never counts.
///
/// The cells after the first `cpus` are those shared cells. The harness sums all of them with acquire loads.
///
/// A claimed cell stays claimed: a tally lives for one fork (one lattice), and its worker threads end with it, so
/// nothing is released on a worker's exit.
///
/// **Where it differs from Java.** Java's `NoOpFrame` counts with `PaddedLongAdder.getAndAdd`, a read-modify-write on a
/// slot chosen by CPU id. Here a cell with one writer is a load and a store (the user's choice, for a path that takes
/// no locked instruction); only the shared fallback keeps the add.
pub struct Tally {
    id: u64,
    counters: Arc<[CachePadded<AtomicI64>]>,
    cpus: usize,
    workers: CpuSet,
    claimed: Vec<AtomicBool>,
    next_shared: AtomicUsize,
}

/// Distinguishes tallies, so that a thread-local cell of an earlier tally is never taken for this one's.
/// Starts at `1` so `0` can serve as the empty sentinel in [`Resolved`].
static NEXT_TALLY: AtomicU64 = AtomicU64::new(1);
/// Whether the fallback was already reported.
static FALLBACK_REPORTED: AtomicBool = AtomicBool::new(false);

/// Thread-local cache entry binding a [`Tally`] id to the calling thread's resolved [`Slot`] and direct cell pointer.
#[derive(Clone, Copy)]
struct Resolved {
    tally_id: u64,
    slot: Slot,
    cell: *const AtomicI64,
}

impl Resolved {
    const EMPTY: Self = Self {
        tally_id: 0,
        slot: Slot {
            index: 0,
            owned: false,
        },
        cell: std::ptr::null(),
    };
}

thread_local! {
    /// The calling thread's cached tally cell, keyed by tally id (`0` means uninitialized).
    static RESOLVED: Cell<Resolved> = const { Cell::new(Resolved::EMPTY) };
}

impl Tally {
    /// A tally for workers pinned to `workers`, with a cell for each of `cpus` CPU ids.
    ///
    /// # Panics
    ///
    /// If a worker CPU is not below `cpus`.
    pub fn new(cpus: usize, workers: CpuSet) -> Self {
        let cpus = cpus.max(1);
        assert!(
            workers.last().is_none_or(|last| last < cpus),
            "a worker CPU is beyond the {cpus} cells"
        );
        Self {
            id: NEXT_TALLY.fetch_add(1, Ordering::Relaxed),
            // One cell per CPU id, then as many shared cells as there are CPU ids.
            counters: (0..cpus * 2)
                .map(|_| CachePadded::new(AtomicI64::new(0)))
                .collect(),
            cpus,
            workers,
            claimed: (0..cpus).map(|_| AtomicBool::new(false)).collect(),
            next_shared: AtomicUsize::new(0),
        }
    }

    /// The wrapping sum of all counter cells, read with acquire loads.
    pub fn sum(&self) -> i64 {
        self.counters.iter().fold(0_i64, |sum, cell| {
            sum.wrapping_add(cell.load(Ordering::Acquire))
        })
    }

    /// The value of cell `index`, read with acquire ordering.
    pub fn get(&self, index: usize) -> i64 {
        self.counters[index].load(Ordering::Acquire)
    }

    /// Adds `value` to cell `index` with release ordering.
    pub fn add_at(&self, index: usize, value: i64) {
        self.counters[index].fetch_add(value, Ordering::Release);
    }

    /// The number of cells that record latency: one per cell of the tally.
    pub fn cells(&self) -> usize {
        self.counters.len()
    }

    #[inline]
    fn resolved(&self) -> Resolved {
        RESOLVED.with(|resolved| {
            let cached = resolved.get();
            if cached.tally_id == self.id {
                return cached;
            }
            self.resolve_slow(resolved)
        })
    }

    #[cold]
    #[inline(never)]
    fn resolve_slow(&self, resolved: &Cell<Resolved>) -> Resolved {
        let slot = self.resolve();
        let entry = Resolved {
            tally_id: self.id,
            slot,
            cell: std::ptr::from_ref::<AtomicI64>(&self.counters[slot.index]),
        };
        resolved.set(entry);
        entry
    }

    /// The calling thread's cell, resolved on its first call.
    #[inline]
    pub fn slot(&self) -> Slot {
        self.resolved().slot
    }

    fn resolve(&self) -> Slot {
        let cpu = affinity::current_cpu();
        if let Some(cpu) = cpu
            && self.workers.contains(cpu)
            && !self.claimed[cpu].swap(true, Ordering::AcqRel)
        {
            return Slot {
                index: cpu,
                owned: true,
            };
        }
        if !FALLBACK_REPORTED.swap(true, Ordering::Relaxed) {
            eprintln!(
                "a thread that finishes frames is not the only one on its CPU ({cpu:?}) or is not pinned to a worker \
                 CPU; it counts into a shared cell with a read-modify-write"
            );
        }
        let shared = self.next_shared.fetch_add(1, Ordering::Relaxed) % self.cpus;
        Slot {
            index: self.cpus + shared,
            owned: false,
        }
    }

    /// Counts one completion in the calling thread's cell.
    #[inline]
    pub fn increment(&self) {
        let entry = self.resolved();
        // SAFETY: `entry.tally_id == self.id` guarantees `entry.cell` was derived from
        // `self.counters` (a heap-allocated `Arc<[CachePadded<AtomicI64>]>` with shared
        // provenance that is never reallocated and is not invalidated by moving `Tally` by value),
        // and `&self` keeps `self.counters` live for the duration of this call.
        let cell = unsafe { &*entry.cell };
        if entry.slot.owned {
            let count = cell.load(Ordering::Relaxed);
            cell.store(count + 1, Ordering::Release);
        } else {
            cell.fetch_add(1, Ordering::Release);
        }
    }
}

/// Where a finished frame goes back to: its source's queue. Leaked once per source, so that finishing a frame touches
/// no reference count that every worker shares; a benchmark process builds a handful.
type Home = &'static Producer<TypedFrame<NoOpFrame>, Multi, PointerSlot<TypedFrame<NoOpFrame>>>;

/// A frame that does nothing, and counts itself when it finishes (`NoOpFrame` upstream).
pub struct NoOpFrame {
    tally: Arc<Tally>,
    /// The source's queue, or `None` for a frame of a pooled source, which goes back to the pool of the thread that
    /// finished it.
    home: Option<Home>,
    /// Where the latency of a timed push is recorded; `None` when latency is not sampled.
    latency: Option<Arc<Recorders>>,
    /// When the source handed the frame out, if this push is being timed.
    stamp: Option<Instant>,
}

impl NoOpFrame {
    /// Notes, as a source hands the frame out, the time of a push that is timed, and that a push that is not is not
    /// (the stamp of a frame that was never executed, a killed one, is not the next push's).
    ///
    /// Untimed pushes leave `self.stamp` untouched when it is already `None`, avoiding a heap write on the common path.
    #[inline]
    fn stamp(&mut self, timed: bool) {
        if timed && self.latency.is_some() {
            self.stamp = Some(Instant::now());
        } else if self.stamp.is_some() {
            self.stamp = None;
        }
    }

    /// Records the time since a timed push left its source, if this frame carries a stamp.
    #[inline]
    fn sample(&mut self) {
        if self.stamp.is_some() {
            self.record_stamp_slow();
        }
    }

    /// Returns the frame to its home source, or to the pool when it has none.
    #[inline]
    fn return_to_pool(frame: TypedFrame<Self>) {
        match frame.home {
            None => pool_put(frame),
            // Outlined so the pooled path stays compact and avoids jumping over inlined `mp_reserve`.
            Some(home) => offer_home(home, frame),
        }
    }

    #[cold]
    #[inline(never)]
    fn record_stamp_slow(&mut self) {
        if let Some(stamp) = self.stamp.take()
            && let Some(recorders) = &self.latency
        {
            let nanos = u64::try_from(stamp.elapsed().as_nanos()).unwrap_or(u64::MAX);
            let slot = self.tally.slot();
            recorders.slot(slot.index).record(nanos, slot.owned);
        }
    }
}

impl Frame for NoOpFrame {
    /// Records the time since a timed push left its source, on the worker that runs it.
    #[inline]
    fn execute(
        &mut self,
        _header: &mut FrameHeader,
    ) -> Result<(), euhedral_core::frames::FrameError> {
        self.sample();
        Ok(())
    }

    /// Counts the completion, then returns the frame to its source.
    #[inline]
    fn do_finally(frame: TypedFrame<Self>) {
        frame.tally.increment();
        Self::return_to_pool(frame);
    }

    #[inline]
    fn recycle(frame: TypedFrame<Self>) {
        Self::return_to_pool(frame);
    }
}

/// Returns a circulating frame to its source's unbounded MPSC queue.
#[inline(never)]
fn offer_home(home: Home, frame: TypedFrame<NoOpFrame>) {
    // The queue is unbounded: a frame always fits.
    let _ = home.offer(frame);
}

/// The finished frames of a pooled source, per thread: a frame goes back to the pool of the thread that finished it
/// and the next request on that thread takes it, so a frame crosses no core between two uses unless the work moved.
const POOL_CAP: usize = 4096;

/// Fixed-capacity single-threaded LIFO stack backed by `Cell` and `UnsafeCell`.
///
/// Invariant: slots `0..len` are initialized and slots `len..CAP` are uninitialized.
struct LocalPool<T, const CAP: usize> {
    len: Cell<usize>,
    slots: UnsafeCell<Box<[MaybeUninit<T>; CAP]>>,
}

impl<T, const CAP: usize> LocalPool<T, CAP> {
    fn new() -> Self {
        let slots: Box<[MaybeUninit<T>; CAP]> = Box::<[T]>::new_uninit_slice(CAP)
            .try_into()
            .expect("uninit slice length matches CAP");
        Self {
            len: Cell::new(0),
            slots: UnsafeCell::new(slots),
        }
    }

    #[inline]
    fn push(&self, item: T) {
        let len = self.len.get();
        if len < CAP {
            // SAFETY: `LocalPool` is `!Sync`, so only the owning thread accesses `slots`.
            // `len < CAP` guarantees slot `len` is in bounds and uninitialized. No user code runs
            // while the raw pointer is in use, so no re-entrant access can alias `slots`.
            unsafe {
                (*self.slots.get())
                    .as_mut_ptr()
                    .add(len)
                    .write(MaybeUninit::new(item));
            }
            self.len.set(len + 1);
        }
        // When full, `item` drops here after all accesses to `self.slots` have ended.
    }

    #[inline]
    fn pop(&self) -> Option<T> {
        let len = self.len.get();
        if len == 0 {
            return None;
        }
        let next = len - 1;
        self.len.set(next);
        // SAFETY: `LocalPool` is `!Sync`, so only the owning thread accesses `slots`.
        // `next < len <= CAP` guarantees slot `next` is initialized, and decrementing `len` first
        // transfers ownership out so it cannot be read or dropped again.
        unsafe { Some((*self.slots.get()).get_unchecked(next).assume_init_read()) }
    }
}

impl<T, const CAP: usize> Drop for LocalPool<T, CAP> {
    fn drop(&mut self) {
        let len = self.len.get();
        self.len.set(0);
        let slots = self.slots.get_mut();
        for slot in &mut slots[..len] {
            // SAFETY: slots `0..len` are initialized and `len` has been reset to 0, so each
            // initialized element is dropped exactly once.
            unsafe {
                slot.assume_init_drop();
            }
        }
    }
}

thread_local! {
    static POOL: LocalPool<TypedFrame<NoOpFrame>, POOL_CAP> = LocalPool::new();
}

#[inline]
fn pool_put(frame: TypedFrame<NoOpFrame>) {
    let _ = POOL.try_with(|pool| pool.push(frame));
}

#[inline]
fn pool_take() -> Option<TypedFrame<NoOpFrame>> {
    POOL.try_with(LocalPool::pop).ok().flatten()
}

/// Makes frames for a pooled source when its thread's pool is empty.
struct Maker {
    id_hash: u64,
    seed: u64,
    made: std::sync::atomic::AtomicU64,
    tally: Arc<Tally>,
    latency: Option<Arc<Recorders>>,
}

impl Maker {
    fn fresh(&self) -> TypedFrame<NoOpFrame> {
        let index = self.made.fetch_add(1, Ordering::Relaxed);
        let mut header = FrameHeader::new(self.id_hash);
        header.randomize_hash(self.seed.wrapping_add(index));
        TypedFrame::new(
            header,
            NoOpFrame {
                tally: self.tally.clone(),
                home: None,
                latency: self.latency.clone(),
                stamp: None,
            },
        )
    }
}

/// `length` unordered frames of `id_hash`, each with a routing hash of its own from `seed`
/// (`NoOpFrame.generate` upstream).
pub fn generate(
    id_hash: u64,
    length: usize,
    seed: u64,
    tally: &Arc<Tally>,
    latency: Option<&Arc<Recorders>>,
    home: Home,
) -> Vec<TypedFrame<NoOpFrame>> {
    (0..length as u64)
        .map(|index| {
            let mut header = FrameHeader::new(id_hash);
            header.randomize_hash(seed.wrapping_add(index));
            TypedFrame::new(
                header,
                NoOpFrame {
                    tally: tally.clone(),
                    home: Some(home),
                    latency: latency.cloned(),
                    stamp: None,
                },
            )
        })
        .collect()
}

/// What only a source's `request` and `pull` touch: the queue the finished frames come back to, read by its one
/// consumer, and the banked demand.
struct Inner {
    /// The queue the finished frames come back to; `None` for a pooled source.
    frames: Option<Consumer<TypedFrame<NoOpFrame>, Single, PointerSlot<TypedFrame<NoOpFrame>>>>,
    /// Banked demand; `u64::MAX` is unbounded. The demand a request leaves unmet stays banked for the next one.
    demand: u64,
    /// The pushes made so far; every [`SAMPLE_EVERY`]th is timed, the first included.
    pushes: u64,
}

/// A source that pushes a fixed set of [`NoOpFrame`]s over and over (`RepeatingSink` upstream): a request or pull takes
/// the next frames that are back from the lattice, as many as the demand allows.
///
/// **Where it differs from Java, and why.** Java's sink re-pushes a fixed array of frames and takes nothing back. A
/// Rust frame is a `FrameBox` that the lattice owns while it runs and that cannot be aliased, so the source
/// gets each frame back through a queue (`recycle`) and pushes it again. That return path, one queue slot claimed per
/// finished frame, is a harness cost with no Java counterpart (the audit lists it as row 26). Its consumer side is a
/// single consumer: the lattice serializes a source's `request` and `pull`, and a [`SourceCell`] holds the consumer and
/// the demand, so the per-frame consumer lock a multi-consumer queue would take is gone and only one claim per call
/// is left.
pub struct RepeatingSource {
    downstream: DownstreamSlot,
    inner: SourceCell<Inner>,
    home: Option<Home>,
    maker: Option<Maker>,
}

impl RepeatingSource {
    /// A source of `length` frames counting into `tally`; `seed` randomizes their routing hashes.
    pub fn new(
        id_hash: u64,
        length: usize,
        seed: u64,
        tally: &Arc<Tally>,
        latency: Option<&Arc<Recorders>>,
    ) -> Arc<Self> {
        // Many workers return frames; the one request or pull in progress takes them.
        // `length + 1` ensures the single-chunk window (`chunk_len - 1`) fits all `length` frames
        // without allocating a second chunk, and pooling 2 chunks absorbs any transient burst.
        let (_, queue_producer, queue_consumer) =
            PointerMpscQueue::with_pool_and_handles((length + 1).next_power_of_two(), 2);
        let home: Home = Box::leak(Box::new(queue_producer));
        for frame in generate(id_hash, length, seed, tally, latency, home) {
            let _ = home.offer(frame);
        }
        Arc::new(Self {
            downstream: DownstreamSlot::new(),
            inner: SourceCell::new(Inner {
                frames: Some(queue_consumer),
                demand: 0,
                pushes: 0,
            }),
            home: Some(home),
            maker: None,
        })
    }

    /// A source that keeps no frames of its own: each frame it pushes comes from the pool of the thread that runs the
    /// request (or is made when that pool is empty), and goes back to the pool of the thread that finishes it. This is
    /// the nearest Rust has to Java's sink re-pushing one array: no frame travels from the worker that finished it to
    /// the worker that pushes it again. The number of frames made is bounded by the demand the lattice grants.
    pub fn pooled(
        id_hash: u64,
        seed: u64,
        tally: &Arc<Tally>,
        latency: Option<&Arc<Recorders>>,
    ) -> Arc<Self> {
        Arc::new(Self {
            downstream: DownstreamSlot::new(),
            inner: SourceCell::new(Inner {
                frames: None,
                demand: 0,
                pushes: 0,
            }),
            home: None,
            maker: Some(Maker {
                id_hash,
                seed,
                made: std::sync::atomic::AtomicU64::new(0),
                tally: tally.clone(),
                latency: latency.cloned(),
            }),
        })
    }

    /// Pushes frames to the receiver while demand is banked and frames are back.
    #[inline]
    fn push_banked(&self, inner: &mut Inner) {
        let Some(receiver) = self.downstream.receiver() else {
            return;
        };
        if let Some(frames) = inner.frames.as_mut() {
            self.push_banked_queued(frames, &mut inner.demand, &mut inner.pushes, receiver);
        } else if let Some(maker) = &self.maker {
            self.push_banked_pooled(maker, &mut inner.demand, &mut inner.pushes, receiver);
        }
    }

    #[inline(never)]
    fn push_banked_queued(
        &self,
        frames: &mut Consumer<TypedFrame<NoOpFrame>, Single, PointerSlot<TypedFrame<NoOpFrame>>>,
        demand: &mut u64,
        pushes: &mut u64,
        receiver: &Arc<dyn LatticeReceiver>,
    ) {
        while !self.downstream.is_complete() {
            if *demand == 0 {
                return;
            }
            let Some(mut frame) = frames.poll() else {
                return;
            };
            if *demand != u64::MAX {
                *demand -= 1;
            }
            frame.stamp(take_timed_push(pushes));
            receiver.push(frame.into_box());
        }
    }

    #[inline(never)]
    fn push_banked_pooled(
        &self,
        maker: &Maker,
        demand: &mut u64,
        pushes: &mut u64,
        receiver: &Arc<dyn LatticeReceiver>,
    ) {
        while !self.downstream.is_complete() {
            if *demand == 0 {
                return;
            }
            let mut frame = pool_take().unwrap_or_else(|| maker.fresh());
            if *demand != u64::MAX {
                *demand -= 1;
            }
            frame.stamp(take_timed_push(pushes));
            receiver.push(frame.into_box());
        }
    }

    #[inline(never)]
    fn pull_queued(
        &self,
        frames: &mut Consumer<TypedFrame<NoOpFrame>, Single, PointerSlot<TypedFrame<NoOpFrame>>>,
        pushes: &mut u64,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        let mut taken = 0;
        while taken < demand && !self.downstream.is_complete() {
            let Some(mut frame) = frames.poll() else {
                break;
            };
            if stop(frame.as_box()) {
                // Left in the source, behind the others: the frames of this source are interchangeable.
                if let Some(home) = self.home {
                    offer_home(home, frame);
                }
                break;
            }
            frame.stamp(take_timed_push(pushes));
            consumer(frame.into_box());
            taken += 1;
        }
        taken
    }

    #[inline(never)]
    fn pull_pooled(
        &self,
        maker: &Maker,
        pushes: &mut u64,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        let mut taken = 0;
        while taken < demand && !self.downstream.is_complete() {
            let mut frame = pool_take().unwrap_or_else(|| maker.fresh());
            if stop(frame.as_box()) {
                pool_put(frame);
                break;
            }
            frame.stamp(take_timed_push(pushes));
            consumer(frame.into_box());
            taken += 1;
        }
        taken
    }
}

/// Whether the next push is timed, advancing `pushes`.
#[inline]
fn take_timed_push(pushes: &mut u64) -> bool {
    let timed = (*pushes).is_multiple_of(SAMPLE_EVERY);
    *pushes = pushes.wrapping_add(1);
    timed
}

impl LatticeSource for RepeatingSource {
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
        let mut guard = self.inner.enter();
        let inner = &mut *guard;
        if let Some(frames) = inner.frames.as_mut() {
            self.pull_queued(frames, &mut inner.pushes, consumer, stop, demand)
        } else if let Some(maker) = &self.maker {
            self.pull_pooled(maker, &mut inner.pushes, consumer, stop, demand)
        } else {
            0
        }
    }

    fn request(&self, demand: u64) {
        let mut inner = self.inner.enter();
        inner.demand = inner.demand.saturating_add(demand);
        self.push_banked(&mut inner);
    }

    fn complete(&self) {
        self.downstream.complete_and_fire();
    }

    fn is_complete(&self) -> bool {
        self.downstream.is_complete()
    }

    fn on_complete(&self, callback: Callback) -> Result<(), Callback> {
        self.downstream.on_complete(callback)
    }
}

#[cfg(test)]
#[path = "../tests/unit/no_op.rs"]
mod tests;
