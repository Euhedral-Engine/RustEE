//! Device lanes and markers (the upstream Java `LanePool`).

use std::fmt;
use std::num::NonZeroU64;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock};

use std::time::{Duration, Instant};

use euhedral_data_structures::queues::{Multi, Producer};

use crate::sync::{AtomicPtr, AtomicU64 as SyncAtomicU64};

/// Which lane of a [`LanePool`] a marker belongs to.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct LaneId(pub u16);

/// The identity of a [`DeviceQueue`], unique in the process. It is opaque: a queue draws one with
/// [`QueueId::next`] when it is made and stamps it on the [`Marker`]s it makes, so a marker can be
/// told from one of another queue even when their lanes and values coincide.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct QueueId(NonZeroU64);

static NEXT_QUEUE: AtomicU64 = AtomicU64::new(1);

impl QueueId {
    /// A new identity, never drawn before in this process.
    pub fn next() -> Self {
        let id = NEXT_QUEUE.fetch_add(1, Ordering::Relaxed);
        Self(
            NonZeroU64::new(id)
                .expect("the counter starts at 1 and does not wrap in a process's life"),
        )
    }

    /// The identity as a number, for logs.
    pub fn get(self) -> u64 {
        self.0.get()
    }
}

impl fmt::Display for QueueId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "queue#{}", self.0)
    }
}

/// A point on a lane's timeline: the lane's work up to `value` (a Vulkan timeline-semaphore value;
/// for CUDA, the index of an event the lane recorded). Copyable; querying it never blocks.
///
/// A marker names the queue that made it (`queue`, from [`DeviceQueue::id`]) as well as the lane
/// and value, so a marker of another queue is never mistaken for one of this pool: a pool does not
/// reach it, and a backend refuses to wait for it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Marker {
    pub queue: QueueId,
    pub lane: LaneId,
    pub value: u64,
}

impl Marker {
    pub fn new(queue: QueueId, lane: LaneId, value: u64) -> Self {
        Self { queue, lane, value }
    }
}

/// A device queue that runs its submissions in order: a Vulkan queue with a timeline semaphore, a
/// CUDA stream with an event ring, a fixed-function hardware engine behind a session, or a fake.
///
/// Submitting is technology-specific and lives in the adapter that owns the queue; what is generic
/// is the query. An adapter's submit takes the [`Marker`]s its work must wait for on the device and
/// returns the marker of the new work.
pub trait DeviceQueue: Send + Sync + fmt::Debug {
    /// This queue's identity, stamped on its markers. Draw it once, with [`QueueId::next`].
    fn id(&self) -> QueueId;

    /// The highest value whose work has completed. One cheap query (`vkGetSemaphoreCounterValue`,
    /// `cuEventQuery`); never blocks.
    ///
    /// A killed quantum's hold waits on its markers, so this must advance past the markers of a faulted device as well
    /// (CUDA's poison does, by reporting them claimed): a value that stays behind a marker for good leaves the quantum
    /// live and it never retires.
    fn completed(&self) -> u64;

    /// The highest value of a marker issued on this queue: the lane's work up to it has been submitted. When
    /// [`completed`](Self::completed) has reached it, the queue has no marked work in flight. One cheap atomic read. The
    /// default is [`completed`](Self::completed): a queue that cannot say what it issued reports itself idle.
    fn issued(&self) -> u64 {
        self.completed()
    }

    /// A short name for logs and metrics.
    fn name(&self) -> &str;

    /// The control side of this lane, if it has one: a lane that can order other lanes' work behind markers and arm
    /// retirements through `&self` (a backend's shared lane). A stage graph on such lanes joins every lane a quantum
    /// used to its home lane and arms one retirement there, as Java's `quiesce` does; on a lane that is only a query
    /// side (`None`, the default) it polls the markers of each lane instead.
    fn control(&self) -> Option<&dyn LaneControl> {
        None
    }
}

/// Why a lane's control call did not do its work.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ControlError {
    /// A resource is busy (a marker ring full, a slot an awaiter holds): nothing was done, and the call may be tried
    /// again. It never waits.
    Busy,
    /// The call named something this lane does not know (a marker of another queue).
    Invalid(String),
    /// The backend failed.
    Failed(String),
}

impl fmt::Display for ControlError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Busy => f.write_str("the lane is busy"),
            Self::Invalid(what) => write!(f, "invalid: {what}"),
            Self::Failed(what) => f.write_str(what),
        }
    }
}

impl std::error::Error for ControlError {}

/// A source's event counter, which a [`RetireCell`] rings.
pub(crate) type Bell = SyncAtomicU64;

/// Pending with no active watcher installed in [`RetireCell::state`].
const PENDING_UNWATCHED: u64 = 0;

/// High bit of [`RetireCell::state`]: set once the callback has arrived.
///
/// When clear, `0` (`PENDING_UNWATCHED`) means pending and unwatched, and `1..ARRIVED_BIT`
/// encodes a watched slab slot as `slot + 1`. When set, the lower 32 bits hold `status as u32`.
const ARRIVED_BIT: u64 = 1u64 << 63;

#[inline]
const fn encode_arrived(status: i32) -> u64 {
    ARRIVED_BIT | (status as u32 as u64)
}

#[inline]
fn encode_watched(slot: usize) -> Option<u64> {
    let slot_u64 = u64::try_from(slot).ok()?;
    if slot_u64 >= ARRIVED_BIT - 1 {
        return None;
    }
    Some(slot_u64 + 1)
}

#[inline]
const fn decode_status(state: u64) -> Option<i32> {
    if (state & ARRIVED_BIT) == 0 {
        None
    } else {
        Some(state as u32 as i32)
    }
}

/// Notification target claimed by a [`Completions`](crate::Completions) on a [`RetireCell`].
///
/// The retirement callback pushes the watched slab slot index onto `arrived` (when present) and
/// increments `events` so the poll frame wakes. Both operations are lock-free and allocate nothing
/// in steady state.
pub(crate) struct RetireNotify {
    events: Bell,
    arrived: Option<Producer<usize, Multi>>,
    #[cfg(all(loom, test))]
    pushed_mask: SyncAtomicU64,
}

impl RetireNotify {
    pub(crate) fn new(arrived: Producer<usize, Multi>) -> Self {
        Self {
            events: Bell::new(0),
            arrived: Some(arrived),
            #[cfg(all(loom, test))]
            pushed_mask: SyncAtomicU64::new(0),
        }
    }

    #[cfg(test)]
    pub(crate) fn bell_only() -> Self {
        Self {
            events: Bell::new(0),
            arrived: None,
            #[cfg(all(loom, test))]
            pushed_mask: SyncAtomicU64::new(0),
        }
    }

    pub(crate) fn load(&self, ordering: Ordering) -> u64 {
        self.events.load(ordering)
    }

    pub(crate) fn fetch_add(&self, value: u64, ordering: Ordering) -> u64 {
        self.events.fetch_add(value, ordering)
    }

    fn push_arrived(&self, slot: usize) {
        #[cfg(all(loom, test))]
        if slot < 64 {
            self.pushed_mask.fetch_or(1u64 << slot, Ordering::Release);
        }
        if let Some(arrived) = &self.arrived {
            let _ = arrived.offer(slot);
        }
    }

    #[cfg(all(loom, test))]
    fn take_pushed_mask(&self) -> u64 {
        self.pushed_mask.swap(0, Ordering::AcqRel)
    }

    #[cfg(all(loom, test))]
    fn pushed_mask(&self) -> u64 {
        self.pushed_mask.load(Ordering::Acquire)
    }
}

/// Where a lane's retirement callback leaves its status: the sink an arm names (Java's `notifyRetired(listener)`).
///
/// The callback only reads the clock and stores the arrival stamp, fills the cell with one atomic exchange (and notifies
/// the claiming source with one lock-free push and bell add): it makes no driver call, takes no lock and allocates
/// nothing in steady state. Whoever armed the retirement finds the cell filled via [`Completions::after_retired`](crate::Completions)
/// and settles the status in a frame, so a retirement is never anonymous: two parties arming on one lane each read their
/// own cell.
#[derive(Debug)]
pub struct RetireCell {
    /// Packed pending/watched/arrived state (see [`PENDING_UNWATCHED`] and [`ARRIVED_BIT`]).
    state: SyncAtomicU64,
    /// The notification target of the [`Completions`](crate::Completions) that waits for this cell:
    /// a [`RetireNotify`] the cell holds a strong reference to (`Arc::into_raw`), or null. At most
    /// one source claims a cell.
    bell: AtomicPtr<RetireNotify>,
    /// When the callback arrived: 1 + nanoseconds since the process's first stamp, or 0 before. Written before the
    /// status exchange, so whoever sees the status sees the stamp.
    arrived_at: SyncAtomicU64,
}

/// The origin of [`RetireCell`] stamps.
fn stamp_origin() -> Instant {
    static ORIGIN: OnceLock<Instant> = OnceLock::new();
    *ORIGIN.get_or_init(Instant::now)
}

impl RetireCell {
    /// A cell no callback has filled.
    pub fn new() -> Self {
        // The origin is set here, so the callback never initializes it.
        stamp_origin();
        Self {
            state: SyncAtomicU64::new(PENDING_UNWATCHED),
            bell: AtomicPtr::new(std::ptr::null_mut()),
            arrived_at: SyncAtomicU64::new(0),
        }
    }

    /// The callback's one exchange: stores the status of the work before the retirement (0 for
    /// success), claims any watched slot in the same atomic swap, and notifies the claiming source
    /// with one arrival push and doorbell increment.
    ///
    /// `state` packs pending/watched/arrived into a single atomic word so `arrive` touches `state`
    /// once with `SeqCst` and never modifies it again:
    /// - Against `ring`: either `ring` installed `bell` before `state.swap` (so this call sees
    ///   `bell` and rings it), or `state.swap` preceded `ring`'s `state.fetch_add(0, SeqCst)` (so
    ///   the source sees the cell filled).
    /// - Against `watch`: either `watch` installed `slot + 1` before `state.swap` (so this call
    ///   receives `slot + 1` and pushes `slot` before ringing `events`), or `state.swap` preceded
    ///   `watch`'s `compare_exchange` (so `watch` observes `ARRIVED_BIT` and returns `Ok(true)`).
    /// - Against `rearm`: because `arrive` never touches `state` again after `swap`, a delayed
    ///   callback from a settled retirement cannot disturb a slot installed after `rearm`.
    #[allow(
        unsafe_code,
        reason = "the bell is an `Arc::into_raw` the cell keeps alive; SAFETY below"
    )]
    pub fn arrive(&self, status: i32) {
        // One clock read: the instant a source measures the lateness of its poll from.
        let nanos = stamp_origin().elapsed().as_nanos();
        self.arrived_at.store(
            u64::try_from(nanos).unwrap_or(u64::MAX - 1) + 1,
            Ordering::Relaxed,
        );
        let prev = self.state.swap(encode_arrived(status), Ordering::SeqCst);
        let watched = if (prev & ARRIVED_BIT) == 0 && prev != PENDING_UNWATCHED {
            usize::try_from(prev - 1).ok()
        } else {
            None
        };
        let bell = self.bell.load(Ordering::Acquire);
        if !bell.is_null() {
            // SAFETY: a non-null bell is an `Arc::into_raw` that the cell owns a strong reference to until it drops, and
            // `&self` keeps the cell alive.
            let notify = unsafe { &*bell };
            if let Some(slot) = watched {
                notify.push_arrived(slot);
            }
            notify.fetch_add(1, Ordering::Release);
        }
    }

    /// Claims the cell for the source whose notification target is `notify`: from now on the
    /// callback pushes any watched slot and adds one to `notify.events`. Returns whether the cell
    /// notifies `notify` (it does, unless another source claimed it first).
    ///
    /// A callback that arrived before the claim rang nothing, and the claim cannot miss it:
    /// installing `notify` is followed by a read-modify-write of the status (see
    /// [`arrive`](Self::arrive)), and what the source does after this call sees that or a later
    /// value.
    #[allow(
        unsafe_code,
        reason = "reclaims the reference a lost exchange did not hand over; SAFETY below"
    )]
    pub(crate) fn ring(&self, notify: &Arc<RetireNotify>) -> bool {
        let mine = Arc::as_ptr(notify).cast_mut();
        let current = self.bell.load(Ordering::Acquire);
        if !current.is_null() {
            return current == mine;
        }
        let raw = Arc::into_raw(Arc::clone(notify)).cast_mut();
        match self.bell.compare_exchange(
            std::ptr::null_mut(),
            raw,
            Ordering::AcqRel,
            Ordering::Acquire,
        ) {
            Ok(_) => {
                // Orders this claim against a callback that is running: either it reads this write and rings the bell,
                // or this reads its status. Adding 0 preserves every packed bit in `state`.
                self.state.fetch_add(0, Ordering::SeqCst);
                true
            }
            Err(other) => {
                // SAFETY: `raw` is the reference made above, which the failed exchange did not hand to the cell.
                drop(unsafe { Arc::from_raw(raw) });
                other == mine
            }
        }
    }

    /// Whether the cell notifies `notify`.
    pub(crate) fn rings(&self, notify: &Arc<RetireNotify>) -> bool {
        self.bell.load(Ordering::Acquire) == Arc::as_ptr(notify).cast_mut()
    }

    /// Installs `slot` as the active watcher on this cell if it is pending and unwatched.
    ///
    /// Returns:
    /// - `Ok(true)` if the callback has already arrived;
    /// - `Ok(false)` if `slot` is now installed and the callback will push `slot` on arrival;
    /// - `Err(())` if `slot` cannot be encoded or another active slot is already watching this cell
    ///   (caller falls back to blind polling).
    pub(crate) fn watch(&self, slot: usize) -> Result<bool, ()> {
        let encoded = encode_watched(slot).ok_or(())?;
        match self.state.compare_exchange(
            PENDING_UNWATCHED,
            encoded,
            Ordering::AcqRel,
            Ordering::Acquire,
        ) {
            Ok(_) => Ok(false),
            Err(cur) if (cur & ARRIVED_BIT) != 0 => Ok(true),
            Err(_) => Err(()),
        }
    }

    /// Removes `slot` as the active watcher if it is still installed (safe no-op if `arrive`
    /// already swapped it out or another slot is watching).
    pub(crate) fn unwatch(&self, slot: usize) {
        let Some(encoded) = encode_watched(slot) else {
            return;
        };
        let _ = self.state.compare_exchange(
            encoded,
            PENDING_UNWATCHED,
            Ordering::AcqRel,
            Ordering::Relaxed,
        );
    }

    /// Whether the callback arrived.
    pub fn arrived(&self) -> bool {
        (self.state.load(Ordering::Acquire) & ARRIVED_BIT) != 0
    }

    /// When the callback arrived, once it did (the clock read at the start of [`arrive`](Self::arrive)).
    pub(crate) fn arrived_at(&self) -> Option<Instant> {
        match self.arrived_at.load(Ordering::Relaxed) {
            0 => None,
            stamp => Some(stamp_origin() + Duration::from_nanos(stamp - 1)),
        }
    }

    /// The status the callback stored, once it arrived.
    pub fn status(&self) -> Option<i32> {
        decode_status(self.state.load(Ordering::Acquire))
    }

    /// Readies the cell for another retirement. Only once the last one arrived and was settled.
    pub fn rearm(&self) {
        debug_assert!(
            {
                let cur = self.state.load(Ordering::Acquire);
                (cur & ARRIVED_BIT) != 0 || cur == PENDING_UNWATCHED
            },
            "cannot rearm a RetireCell while a Completions entry still watches it"
        );
        self.arrived_at.store(0, Ordering::Relaxed);
        self.state.store(PENDING_UNWATCHED, Ordering::Release);
    }
}

impl Drop for RetireCell {
    #[allow(
        unsafe_code,
        reason = "releases the reference `ring` handed to the cell; SAFETY below"
    )]
    fn drop(&mut self) {
        let bell = self.bell.swap(std::ptr::null_mut(), Ordering::Acquire);
        if !bell.is_null() {
            // SAFETY: the cell's strong reference (see `ring`), released once, here.
            drop(unsafe { Arc::from_raw(bell) });
        }
    }
}

impl Default for RetireCell {
    fn default() -> Self {
        Self::new()
    }
}

/// What a stage graph asks of a lane it joins and retires: ordering behind another lane's marker, and a retirement.
/// Java's `GpuStream.await`, `notifyRetired` and `confirmRetired`.
pub trait LaneControl: Send + Sync {
    /// Later work on this lane waits, on the device, for `marker` of a lane of its pool. The host does not wait. A
    /// marker of a queue that is not one of this lane's pool is `Err(Invalid)`, never treated as done.
    fn await_marker(&self, marker: Marker) -> Result<(), ControlError>;

    /// Arms a retirement after the work submitted to this lane so far: when that work ended, the backend's callback
    /// stores its status in `cell` (see [`RetireCell`]) and does nothing else. The lane holds a clone of `cell` until
    /// then.
    fn notify_retired(&self, cell: &Arc<RetireCell>) -> Result<(), ControlError>;

    /// Settles a retirement's `status`: the device failure behind it, or `None`. Never panics, takes no claim.
    fn confirm_retired(&self, status: i32) -> Option<ControlError>;
}

/// How a stage picks one of its allowed lanes when it continues none (and, for `Fixed`, whatever it continues).
#[derive(Clone, Copy, Debug, Default)]
pub enum Placement {
    /// A random allowed lane from a per-thread generator (Java's `ThreadLocalRandom`): independent frames spread over
    /// many device orderings and the workers that submit them rarely share one, with no shared counter to contend on.
    #[default]
    Random,
    /// The lane is a function of the stage: `allowed[f(stage) % allowed.len()]`, whichever thread asks and in whatever
    /// order, and it overrides the continued lane too (Java's `fixed` placement, a test placement). Deterministic under
    /// any number of workers.
    Fixed(fn(usize) -> usize),
}

/// The device lanes shared by every stage graph of a process.
///
/// A stage chooses its lane each time it runs: it continues the lane of the predecessor whose
/// critical successor it is (each stage's lane is continued by one successor only), a root continues its graph's home
/// lane ([`next_home`](Self::next_home)), and any other branch of a fan-out takes a random lane. A dependency between
/// stages on different lanes is a device-side wait on the predecessor's marker; stages on one lane rely on the lane's
/// order.
///
/// The pool is typed over its lane, as Java's `LanePool` holds `GpuStream`s: with the default `dyn DeviceQueue` a lane
/// is only the query side; a pool of a backend's shared lane type gives a stage the lane it was given to submit to
/// (see [`StageCx::lane_handle`](crate::StageCx::lane_handle)).
pub struct LanePool<L: DeviceQueue + ?Sized = dyn DeviceQueue> {
    lanes: Vec<Arc<L>>,
    placement: Placement,
    /// The lanes reserved for work of a kind of their own (transfers, an engine), which a graph run is never homed on
    /// (Java's reserved transfer lane): a bit per lane.
    reserved: u64,
    /// The home lane of the next graph run ([`next_home`](Self::next_home)).
    next_home: AtomicUsize,
}

impl<L: DeviceQueue + ?Sized> fmt::Debug for LanePool<L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("LanePool")
            .field("lanes", &self.lanes.len())
            .finish()
    }
}

impl LanePool {
    /// A pool over `lanes`; [`LaneId`] `i` is `lanes[i]`. Panics with no lanes or more than 64.
    pub fn new(lanes: Vec<Arc<dyn DeviceQueue>>) -> Self {
        Self::typed(lanes)
    }
}

impl<L: DeviceQueue + Sized + 'static> LanePool<L> {
    /// The query side of this pool: the same lanes as `dyn DeviceQueue`, for what polls them without submitting
    /// ([`Completions`](crate::Completions), the lane intakes). Made once, at set-up.
    pub fn as_queues(&self) -> Arc<LanePool> {
        let queues = self
            .lanes
            .iter()
            .map(|lane| lane.clone() as Arc<dyn DeviceQueue>)
            .collect();
        Arc::new(LanePool::new(queues).with_placement(self.placement))
    }
}

impl<L: DeviceQueue + ?Sized> LanePool<L> {
    /// A pool over lanes of one type; [`LaneId`] `i` is `lanes[i]`. Panics with no lanes or more than 64.
    pub fn typed(lanes: Vec<Arc<L>>) -> Self {
        assert!(
            !lanes.is_empty() && lanes.len() <= 64,
            "a lane pool needs 1 to 64 lanes"
        );
        Self {
            lanes,
            placement: Placement::default(),
            reserved: 0,
            next_home: AtomicUsize::new(0),
        }
    }

    /// The same pool with `placement` for stages that continue no lane.
    #[must_use]
    pub fn with_placement(mut self, placement: Placement) -> Self {
        self.placement = placement;
        self
    }

    /// The same pool with `lanes` reserved for work of a kind of their own (Java's transfer lane): a graph run's home
    /// lane is never one of them. Stages still name the lanes they may run on, so a stage allowed there runs there.
    /// Panics if every lane is reserved.
    #[must_use]
    pub fn with_reserved_lanes(mut self, lanes: &[LaneId]) -> Self {
        for lane in lanes {
            assert!(
                usize::from(lane.0) < self.lanes.len(),
                "lane {} is not in the pool",
                lane.0
            );
            self.reserved |= 1 << lane.0;
        }
        assert!(
            self.reserved.count_ones() as usize != self.lanes.len(),
            "a pool needs a lane that is not reserved"
        );
        self
    }

    pub fn len(&self) -> usize {
        self.lanes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.lanes.is_empty()
    }

    pub fn lane(&self, id: LaneId) -> &Arc<L> {
        &self.lanes[id.0 as usize]
    }

    /// Whether `marker`'s work has completed. Never blocks. A marker of another queue, or of a lane
    /// this pool does not have, is never reached.
    pub fn reached(&self, marker: Marker) -> bool {
        self.lanes
            .get(usize::from(marker.lane.0))
            .is_some_and(|queue| queue.id() == marker.queue && queue.completed() >= marker.value)
    }

    /// Whether no lane has marked work in flight: every lane's [`completed`](DeviceQueue::completed) has reached its
    /// [`issued`](DeviceQueue::issued) marker. A moment of this reading is not a hold: a lane may submit the next instant.
    /// Work a lane has submitted but not yet marked is not seen; a lane that marks after each unit of work (as the lane
    /// sources do) has none outside a unit.
    pub fn idle(&self) -> bool {
        self.lanes.iter().all(|q| q.completed() >= q.issued())
    }

    /// The home lane of a new graph run, taken in turn over the pool's compute lanes (the lanes that are not
    /// [reserved](Self::with_reserved_lanes); Java `LanePool.nextHome`): the lane its roots, and so its critical chain,
    /// continue in every quantum.
    pub fn next_home(&self) -> LaneId {
        let compute = self.lanes.len() - self.reserved.count_ones() as usize;
        let mut turn = self.next_home.fetch_add(1, Ordering::Relaxed) % compute;
        for lane in 0..self.lanes.len() {
            if self.reserved & (1 << lane) != 0 {
                continue;
            }
            if turn == 0 {
                return LaneId(u16::try_from(lane).expect("at most 64 lanes"));
            }
            turn -= 1;
        }
        unreachable!("a pool has a compute lane")
    }

    /// The lane for `stage`. With [`Placement::Fixed`] it is the placement's, whatever `continued` says (Java's `fixed`
    /// overrides the continued lane: a test placement). Otherwise it is `continued` (the lane of the predecessor the
    /// stage is the critical successor of, or the home lane of a root) when given and among `allowed`, else a random
    /// one of `allowed`. `allowed` lists the lanes able to run the stage's kind of work (compute, copy, a hardware
    /// engine). Panics if `allowed` is empty (a CPU-only stage chooses no lane).
    pub fn choose(&self, stage: usize, allowed: &[LaneId], continued: Option<LaneId>) -> LaneId {
        assert!(
            !allowed.is_empty(),
            "a stage with device work needs at least one allowed lane"
        );
        if let Placement::Fixed(lane_of) = self.placement {
            return allowed[lane_of(stage) % allowed.len()];
        }
        if let Some(lane) = continued
            && allowed.contains(&lane)
        {
            return lane;
        }
        if let [only] = allowed {
            return *only;
        }
        let pick = euhedral_data_structures::atomics::thread_random::next_u64() as usize;
        allowed[pick % allowed.len()]
    }
}

/// Composes a [`LanePool`] from the queues of one or several backends.
///
/// A backend takes a range of lane ids with [`reserve`](Self::reserve), opens its queues at those
/// ids, and [`set`](Self::set)s each one. The builder is plain and single-threaded; the pool it
/// builds is immutable.
#[derive(Debug, Default)]
pub struct LanePoolBuilder {
    lanes: Vec<Option<Arc<dyn DeviceQueue>>>,
}

impl LanePoolBuilder {
    pub fn new() -> Self {
        Self::default()
    }

    /// The first of `count` consecutive lane ids, reserved for one backend's queues. Panics past
    /// 64 lanes.
    pub fn reserve(&mut self, count: usize) -> LaneId {
        let first = self.lanes.len();
        assert!(
            first + count <= 64,
            "a lane pool holds at most 64 lanes ({first} reserved, {count} more asked)"
        );
        self.lanes.resize_with(first + count, || None);
        LaneId(u16::try_from(first).expect("at most 64 lanes"))
    }

    /// Puts `queue` at a reserved `lane`. Panics if the lane was not reserved or is already set.
    pub fn set(&mut self, lane: LaneId, queue: Arc<dyn DeviceQueue>) {
        let slot = self
            .lanes
            .get_mut(usize::from(lane.0))
            .unwrap_or_else(|| panic!("lane {} was not reserved", lane.0));
        assert!(slot.is_none(), "lane {} is already set", lane.0);
        *slot = Some(queue);
    }

    /// The pool: lane `i` is the queue set at `i`. Panics if a reserved lane is unset.
    pub fn build(self) -> Arc<LanePool> {
        let queues = self
            .lanes
            .into_iter()
            .enumerate()
            .map(|(i, queue)| queue.unwrap_or_else(|| panic!("reserved lane {i} was never set")))
            .collect();
        Arc::new(LanePool::new(queues))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::Ordering;

    #[test]
    fn a_cell_rings_the_bell_of_the_source_that_claimed_it_and_no_other() {
        let (ours, theirs) = (
            Arc::new(RetireNotify::bell_only()),
            Arc::new(RetireNotify::bell_only()),
        );
        let cell = RetireCell::new();
        assert!(!cell.rings(&ours), "unclaimed");
        assert!(cell.ring(&ours));
        assert!(cell.ring(&ours), "claiming again changes nothing");
        assert!(!cell.ring(&theirs), "a cell has one bell");
        assert!(cell.rings(&ours) && !cell.rings(&theirs));
        cell.arrive(0);
        assert_eq!(
            (ours.load(Ordering::Acquire), theirs.load(Ordering::Acquire)),
            (1, 0)
        );
        assert_eq!(Arc::strong_count(&ours), 2, "the cell holds the bell");
        assert_eq!(Arc::strong_count(&theirs), 1, "and not the one it refused");
        drop(cell);
        assert_eq!(
            Arc::strong_count(&ours),
            1,
            "and lets go of it with the cell"
        );
    }

    #[test]
    fn a_callback_that_arrived_before_the_claim_rings_nothing_and_the_claim_finds_it_filled() {
        let bell = Arc::new(RetireNotify::bell_only());
        let cell = RetireCell::new();
        cell.arrive(3);
        assert!(cell.ring(&bell));
        assert_eq!(
            bell.load(Ordering::Acquire),
            0,
            "nothing was claimed to ring"
        );
        assert_eq!(
            cell.status(),
            Some(3),
            "what the source looks at after the claim"
        );
    }

    #[test]
    fn retire_cell_packed_state_round_trips_statuses_and_watch_bounds() {
        let cell = RetireCell::new();
        assert!(!cell.arrived());
        assert_eq!(cell.status(), None);

        // Watch slot 0 (encoded as 1), reject duplicate watcher, ignore mismatched unwatch.
        assert_eq!(cell.watch(0), Ok(false));
        assert_eq!(cell.watch(1), Err(()));
        assert!(!cell.arrived());
        assert_eq!(cell.status(), None);
        cell.unwatch(99);
        assert_eq!(cell.watch(1), Err(()));
        cell.unwatch(0);
        assert_eq!(cell.watch(1), Ok(false));
        cell.unwatch(1);

        // Slot encoding upper bound: `ARRIVED_BIT - 2` succeeds; `ARRIVED_BIT - 1` and above fail.
        if let Ok(limit) = usize::try_from(ARRIVED_BIT - 1) {
            assert_eq!(cell.watch(limit), Err(()));
            assert_eq!(cell.watch(usize::MAX), Err(()));
            assert_eq!(cell.watch(limit - 1), Ok(false));
            cell.unwatch(limit - 1);
        }

        // Round-trip every boundary i32 status across rearm cycles.
        for status in [0, 1, -1, i32::MIN, i32::MAX] {
            assert_eq!(cell.watch(7), Ok(false));
            cell.arrive(status);
            assert!(cell.arrived());
            assert_eq!(cell.status(), Some(status));
            assert_eq!(cell.watch(8), Ok(true));
            cell.unwatch(7);
            assert_eq!(cell.status(), Some(status));
            cell.rearm();
            assert!(!cell.arrived());
            assert_eq!(cell.status(), None);
        }
    }

    #[derive(Debug)]
    struct Idle(QueueId);

    impl DeviceQueue for Idle {
        fn id(&self) -> QueueId {
            self.0
        }

        fn completed(&self) -> u64 {
            0
        }

        fn name(&self) -> &str {
            "idle"
        }
    }

    /// A queue with a settable issued and completed value.
    #[derive(Debug)]
    struct Counting {
        id: QueueId,
        issued: std::sync::atomic::AtomicU64,
        completed: std::sync::atomic::AtomicU64,
    }

    impl DeviceQueue for Counting {
        fn id(&self) -> QueueId {
            self.id
        }

        fn completed(&self) -> u64 {
            self.completed.load(Ordering::Acquire)
        }

        fn issued(&self) -> u64 {
            self.issued.load(Ordering::Acquire)
        }

        fn name(&self) -> &str {
            "counting"
        }
    }

    #[test]
    fn a_pool_is_idle_when_every_lane_reached_what_it_issued() {
        let make = || {
            Arc::new(Counting {
                id: QueueId::next(),
                issued: 0.into(),
                completed: 0.into(),
            })
        };
        let (a, b) = (make(), make());
        let pool = LanePool::new(vec![a.clone(), b.clone()]);
        assert!(pool.idle(), "nothing issued");
        a.issued.store(3, Ordering::Release);
        assert!(!pool.idle(), "lane a has marked work in flight");
        a.completed.store(2, Ordering::Release);
        assert!(!pool.idle());
        a.completed.store(3, Ordering::Release);
        assert!(pool.idle());
        b.issued.store(1, Ordering::Release);
        assert!(!pool.idle(), "lane b has");
        assert!(
            LanePool::new(vec![Arc::new(Idle(QueueId::next()))]).idle(),
            "the default issued is completed"
        );
    }

    fn pool(lanes: usize) -> LanePool {
        LanePool::new(
            (0..lanes)
                .map(|_| Arc::new(Idle(QueueId::next())) as Arc<dyn DeviceQueue>)
                .collect(),
        )
    }

    #[test]
    fn a_stage_continues_its_predecessors_lane_when_it_may_run_there() {
        let pool = pool(4);
        let compute = [LaneId(1), LaneId(2)];
        for _ in 0..10 {
            assert_eq!(pool.choose(0, &compute, Some(LaneId(2))), LaneId(2));
        }
    }

    #[test]
    fn a_random_placement_picks_only_allowed_lanes_and_reaches_every_one() {
        let pool = pool(4);
        let allowed = [LaneId(1), LaneId(2), LaneId(3)];
        let mut seen = [false; 4];
        for _ in 0..2_000 {
            let lane = pool.choose(0, &allowed, Some(LaneId(0)));
            assert!(
                allowed.contains(&lane),
                "a lane it may not run on: {lane:?}"
            );
            seen[usize::from(lane.0)] = true;
        }
        assert_eq!(
            seen,
            [false, true, true, true],
            "every allowed lane, and no other"
        );
    }

    #[test]
    fn a_fixed_placement_is_a_function_of_the_stage_whichever_thread_asks() {
        let pool = pool(4).with_placement(Placement::Fixed(|stage| stage));
        let compute = [LaneId(1), LaneId(2), LaneId(3)];
        let expected = |stage: usize| compute[stage % compute.len()];
        for stage in 0..9 {
            assert_eq!(pool.choose(stage, &compute, None), expected(stage));
        }
        assert_eq!(
            pool.choose(65_536, &compute, None),
            expected(65_536),
            "stage indices past u16::MAX are not narrowed"
        );
        let pool = &pool;
        std::thread::scope(|scope| {
            for _ in 0..4 {
                scope.spawn(move || {
                    for stage in (0..9).rev() {
                        assert_eq!(pool.choose(stage, &compute, None), expected(stage));
                    }
                });
            }
        });
        assert_eq!(
            pool.choose(5, &compute, Some(LaneId(1))),
            expected(5),
            "a continued lane does not win over the fixed one"
        );
        assert_ne!(expected(5), LaneId(1), "the test continues another lane");
    }

    #[test]
    fn homes_are_taken_in_turn_over_the_lanes() {
        let pool = pool(3);
        let homes: Vec<LaneId> = (0..7).map(|_| pool.next_home()).collect();
        assert_eq!(
            homes,
            [0, 1, 2, 0, 1, 2, 0].map(LaneId),
            "Java `nextHome`: a graph's home lane, round robin"
        );
    }

    #[test]
    fn a_single_allowed_lane_is_taken_whatever_the_placement() {
        let pool = pool(4).with_placement(Placement::Fixed(|_| 7));
        assert_eq!(pool.choose(0, &[LaneId(3)], None), LaneId(3));
    }

    #[test]
    fn a_reserved_lane_is_never_a_home() {
        let pool = pool(4).with_reserved_lanes(&[LaneId(1), LaneId(3)]);
        let homes: Vec<LaneId> = (0..6).map(|_| pool.next_home()).collect();
        assert_eq!(
            homes,
            [0, 2, 0, 2, 0, 2].map(LaneId),
            "Java `nextHome`: compute lanes only"
        );
    }

    #[test]
    #[should_panic(expected = "at least one allowed lane")]
    fn a_stage_with_no_allowed_lane_cannot_choose() {
        let _ = pool(1).choose(0, &[], None);
    }

    #[test]
    fn a_marker_is_reached_once_its_lane_completed_it() {
        let pool = pool(1);
        let queue = pool.lane(LaneId(0)).id();
        assert!(pool.reached(Marker::new(queue, LaneId(0), 0)));
        assert!(!pool.reached(Marker::new(queue, LaneId(0), 1)));
    }

    #[test]
    fn a_marker_of_another_queue_or_lane_is_never_reached() {
        let (ours, theirs) = (pool(2), pool(2));
        let foreign = theirs.lane(LaneId(0)).id();
        assert_ne!(foreign, ours.lane(LaneId(0)).id());
        // The lane exists here and the value is long done, but the queue is another's.
        assert!(!ours.reached(Marker::new(foreign, LaneId(0), 0)));
        // A lane this pool does not have.
        let own = ours.lane(LaneId(0)).id();
        assert!(!ours.reached(Marker::new(own, LaneId(9), 0)));
        // A queue's own lane in the wrong place.
        assert!(!ours.reached(Marker::new(own, LaneId(1), 0)));
    }

    #[test]
    fn queue_ids_are_unique_and_non_zero() {
        let ids: Vec<QueueId> = (0..100).map(|_| QueueId::next()).collect();
        for (i, a) in ids.iter().enumerate() {
            assert!(a.get() > 0);
            assert!(ids[i + 1..].iter().all(|b| a != b));
        }
    }

    #[test]
    fn a_built_pool_holds_each_reserved_lane_at_its_id() {
        let mut builder = LanePoolBuilder::new();
        let a = builder.reserve(2);
        let b = builder.reserve(3);
        assert_eq!((a, b), (LaneId(0), LaneId(2)));
        let queues: Vec<Arc<dyn DeviceQueue>> = (0..5)
            .map(|_| Arc::new(Idle(QueueId::next())) as Arc<dyn DeviceQueue>)
            .collect();
        // Set out of order: ids, not call order, place a queue.
        for i in [3usize, 0, 4, 1, 2] {
            builder.set(LaneId(i as u16), queues[i].clone());
        }
        let pool = builder.build();
        assert_eq!(pool.len(), 5);
        for (i, queue) in queues.iter().enumerate() {
            assert_eq!(pool.lane(LaneId(i as u16)).id(), queue.id());
        }
    }

    #[test]
    fn a_pool_of_two_backends_reaches_markers_of_both() {
        let mut builder = LanePoolBuilder::new();
        let first = builder.reserve(1);
        let second = builder.reserve(1);
        let (x, y) = (
            Arc::new(Idle(QueueId::next())),
            Arc::new(Idle(QueueId::next())),
        );
        builder.set(first, x.clone());
        builder.set(second, y.clone());
        let pool = builder.build();
        assert!(pool.reached(Marker::new(x.id(), first, 0)));
        assert!(pool.reached(Marker::new(y.id(), second, 0)));
        assert!(
            !pool.reached(Marker::new(x.id(), second, 0)),
            "a queue at another lane"
        );
    }

    #[test]
    #[should_panic(expected = "never set")]
    fn building_with_an_unset_lane_panics() {
        let mut builder = LanePoolBuilder::new();
        builder.reserve(2);
        builder.set(LaneId(0), Arc::new(Idle(QueueId::next())));
        let _ = builder.build();
    }

    #[test]
    #[should_panic(expected = "already set")]
    fn setting_a_lane_twice_panics() {
        let mut builder = LanePoolBuilder::new();
        let lane = builder.reserve(1);
        builder.set(lane, Arc::new(Idle(QueueId::next())));
        builder.set(lane, Arc::new(Idle(QueueId::next())));
    }

    #[test]
    #[should_panic(expected = "at most 64")]
    fn reserving_past_64_lanes_panics() {
        let mut builder = LanePoolBuilder::new();
        builder.reserve(60);
        builder.reserve(5);
    }
}

/// Loom models of the one store a retirement callback makes and the readers that settle it.
#[cfg(all(loom, test))]
#[allow(
    unsafe_code,
    reason = "the model writes and reads a cell the status orders"
)]
mod loom_tests {
    use super::*;
    use crate::sync::UnsafeCell;
    use loom::sync::Arc;
    use loom::thread;

    /// The callback writes what the status stands for and then arrives; whoever sees the status sees that write. A
    /// reader that sees nothing yet reads nothing.
    #[test]
    fn loom_a_reader_that_sees_the_status_sees_what_was_written_before_it() {
        loom::model(|| {
            let cell = Arc::new(RetireCell::new());
            let data = Arc::new(UnsafeCell::new(0u32));
            let callback = {
                let (cell, data) = (cell.clone(), data.clone());
                thread::spawn(move || {
                    // SAFETY: the readers read only after they saw the status, which this thread stores after.
                    data.with_mut(|d| unsafe { *d = 7 });
                    cell.arrive(3);
                })
            };
            let reader = {
                let (cell, data) = (cell.clone(), data.clone());
                thread::spawn(move || {
                    if cell.status() == Some(3) {
                        // SAFETY: the status was seen, so the write before it happened first.
                        assert_eq!(data.with(|d| unsafe { *d }), 7);
                    }
                })
            };
            callback.join().unwrap();
            reader.join().unwrap();
            assert_eq!(cell.status(), Some(3));
        });
    }

    /// A cell is armed again after its last status was settled: the next arrival is seen once, whatever the reader of
    /// the first did, and the re-arming cannot hide an arrival that follows it.
    #[test]
    fn loom_a_rearmed_cell_shows_only_the_arrival_that_follows_the_arming() {
        loom::model(|| {
            let cell = Arc::new(RetireCell::new());
            cell.arrive(1);
            assert_eq!(cell.status(), Some(1));
            // The arming publishes the cell to the lane (here, a thread spawn orders it); the callback then arrives.
            cell.rearm();
            let callback = {
                let cell = cell.clone();
                thread::spawn(move || cell.arrive(2))
            };
            let seen = cell.status();
            assert!(matches!(seen, None | Some(2)), "never the settled 1");
            callback.join().unwrap();
            assert_eq!(cell.status(), Some(2));
        });
    }

    /// A source claims the cell, publishes its event and looks at the cell, while the callback arrives. The look that
    /// finds the cell still pending is always followed by a ring: the wake-up is never lost. (With the callback's
    /// status a plain store and the bell read after it, both sides can read the old value and nothing wakes the source.)
    #[test]
    fn loom_a_claim_racing_the_callback_never_loses_the_wake_up() {
        loom::model(|| {
            let cell = Arc::new(RetireCell::new());
            let bell = std::sync::Arc::new(RetireNotify::bell_only());
            let callback = {
                let cell = cell.clone();
                thread::spawn(move || cell.arrive(0))
            };
            // The source: claim the cell, publish the event (the registration), and look (the key's poll).
            assert!(cell.ring(&bell));
            bell.fetch_add(1, Ordering::Release);
            let seen = cell.arrived();
            callback.join().unwrap();
            if !seen {
                assert!(
                    bell.load(Ordering::Acquire) >= 2,
                    "the look found the cell pending and the callback rang nothing"
                );
            }
        });
    }

    /// A source installs a watched slot on a claimed cell while the callback arrives: either `watch`
    /// observes the arrival immediately (`Ok(true)`), or `arrive` observes the watched slot and
    /// pushes it to the notification target before ringing the bell.
    #[test]
    fn loom_a_watch_racing_the_callback_never_loses_the_arrival() {
        loom::model(|| {
            let cell = Arc::new(RetireCell::new());
            let notify = std::sync::Arc::new(RetireNotify::bell_only());
            assert!(cell.ring(&notify));
            let callback = {
                let cell = cell.clone();
                thread::spawn(move || cell.arrive(0))
            };
            let already_arrived = cell.watch(42).expect("sole watcher installs cleanly");
            callback.join().unwrap();
            if !already_arrived {
                assert_eq!(
                    notify.pushed_mask(),
                    1u64 << 42,
                    "watch saw pending, so arrive must push the watched slot"
                );
                assert!(
                    notify.load(Ordering::Acquire) >= 1,
                    "watch saw pending, so arrive must ring the bell"
                );
            }
        });
    }

    /// A first callback races `watch(slot1)`, then the cell is rearmed and watched by `slot2` for
    /// a second retirement while the first callback may still be finishing. The first callback
    /// must never steal `slot2`, and the second callback must deliver `slot2` (or the second
    /// `watch` observes the second arrival directly).
    #[test]
    fn loom_a_rearmed_watch_never_loses_its_arrival_to_a_prior_callback() {
        const SLOT1: usize = 1;
        const SLOT2: usize = 2;

        loom::model(|| {
            let cell = Arc::new(RetireCell::new());
            let notify = std::sync::Arc::new(RetireNotify::bell_only());
            assert!(cell.ring(&notify));

            let cb1 = {
                let cell = cell.clone();
                thread::spawn(move || cell.arrive(1))
            };

            let already1 = cell.watch(SLOT1).expect("first sole watcher");
            if already1 || cell.arrived() {
                if !already1 {
                    cell.unwatch(SLOT1);
                }
                assert_eq!(cell.status(), Some(1));
                cell.rearm();
                let already2 = cell.watch(SLOT2).expect("second sole watcher");
                assert!(!already2, "second retirement has not arrived yet");

                cb1.join().unwrap();
                let spurious = notify.take_pushed_mask();
                assert_eq!(
                    spurious & (1u64 << SLOT2),
                    0,
                    "first callback must never steal the second watcher's slot"
                );
                assert!(!cell.arrived(), "second retirement has still not arrived");

                let cb2 = {
                    let cell = cell.clone();
                    thread::spawn(move || cell.arrive(2))
                };
                cb2.join().unwrap();
                assert_ne!(
                    notify.pushed_mask() & (1u64 << SLOT2),
                    0,
                    "second callback must push the second watcher's slot"
                );
                assert_eq!(cell.status(), Some(2));
            } else {
                cb1.join().unwrap();
                assert_ne!(
                    notify.take_pushed_mask() & (1u64 << SLOT1),
                    0,
                    "first callback must push the first watcher's slot"
                );
                assert_eq!(cell.status(), Some(1));

                cell.rearm();
                let cb2 = {
                    let cell = cell.clone();
                    thread::spawn(move || cell.arrive(2))
                };
                let already2 = cell.watch(SLOT2).expect("second sole watcher");
                cb2.join().unwrap();
                if !already2 {
                    assert_ne!(
                        notify.pushed_mask() & (1u64 << SLOT2),
                        0,
                        "second watch saw pending, so second callback must push SLOT2"
                    );
                }
                assert_eq!(cell.status(), Some(2));
            }
        });
    }
}
