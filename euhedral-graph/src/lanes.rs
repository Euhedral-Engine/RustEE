//! Device lanes and markers (the upstream Java `LanePool`).

use std::fmt;
use std::num::NonZeroU64;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use crate::retire_slot::RetireSlot;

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
/// for an event-based backend, the index of an event the lane recorded). Copyable; querying it never blocks.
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
/// stream of a device backend with an event ring, a fixed-function hardware engine behind a session, or a fake.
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
    /// Whoever waits on a marker needs this to advance past the markers of a faulted device as well (a backend does,
    /// by reporting them claimed): a value that stays behind a marker for good leaves that wait unanswered.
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
    /// retirements through `&self` (a backend's shared lane). A lane that is only a query side (`None`, the default)
    /// is checked through [`completed`](Self::completed) alone.
    fn control(&self) -> Option<&dyn LaneControl> {
        None
    }

    /// The health handle of the device behind this queue: every queue of one device gives the same handle, so one
    /// declaration reaches every pool over that device's streams. A queue with no device of its own gives none
    /// (`None`, the default) and shares the handle its pool makes.
    fn health(&self) -> Option<Arc<DeviceHealth>> {
        None
    }
}

/// Whether the user declared a device dead: one flag, shared by every [`LanePool`] over that device's queues. Thread
/// safe; never blocks; a declaration cannot be undone.
#[derive(Debug, Default)]
pub struct DeviceHealth {
    dead: AtomicBool,
}

impl DeviceHealth {
    pub fn new() -> Arc<Self> {
        Arc::default()
    }

    /// Marks the device dead. Idempotent.
    pub fn declare_dead(&self) {
        self.dead.store(true, Ordering::Release);
    }

    /// Whether [`declare_dead`](Self::declare_dead) was called.
    pub fn is_dead(&self) -> bool {
        self.dead.load(Ordering::Acquire)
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

/// What a caller asks of a lane it joins and retires: ordering behind another lane's marker, and a retirement.
/// Java's `GpuStream.await`, `notifyRetired` and `confirmRetired`.
pub trait LaneControl: Send + Sync {
    /// Later work on this lane waits, on the device, for `marker` of a lane of its pool. The host does not wait. A
    /// marker of a queue that is not one of this lane's pool is `Err(Invalid)`, never treated as done.
    fn await_marker(&self, marker: Marker) -> Result<(), ControlError>;

    /// Arms a retirement after the work submitted to this lane so far: when that work ended, the backend's callback
    /// calls [`RetireSlot::arrive`] with its status, which marks the retirement arrived and does nothing else. The lane holds a clone of `slot` until then.
    fn notify_retired(&self, slot: &Arc<RetireSlot>) -> Result<(), ControlError>;

    /// Settles a retirement's `status`: the device failure behind it, or `None`. Never panics, takes no claim.
    fn confirm_retired(&self, status: i32) -> Option<ControlError>;
}

/// The device lanes of a process: a numbered set of queues, their markers and the health of their devices.
///
/// A marker names the queue and lane that issued it; [`reached`](Self::reached) says whether its work completed. Which
/// lane a piece of work goes to is the caller's choice.
///
/// The pool is typed over its lane: with the default `dyn DeviceQueue` a lane is only the query side; a pool of a
/// backend's shared lane type gives the caller the lane itself to submit to ([`lane`](Self::lane)).
pub struct LanePool<L: DeviceQueue + ?Sized = dyn DeviceQueue> {
    lanes: Vec<Arc<L>>,
    /// The health handles of the lanes' devices, each once; lanes that give none share one the pool made.
    health: Vec<Arc<DeviceHealth>>,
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
    /// The query side of this pool: the same lanes as `dyn DeviceQueue`, for what only reads them without submitting.
    /// Made once, at set-up.
    pub fn as_queues(&self) -> Arc<LanePool> {
        let lanes = self
            .lanes
            .iter()
            .map(|lane| lane.clone() as Arc<dyn DeviceQueue>)
            .collect();
        Arc::new(LanePool {
            lanes,
            health: self.health.clone(),
        })
    }
}

impl<L: DeviceQueue + ?Sized> LanePool<L> {
    /// A pool over lanes of one type; [`LaneId`] `i` is `lanes[i]`. Panics with no lanes or more than 64.
    pub fn typed(lanes: Vec<Arc<L>>) -> Self {
        assert!(
            !lanes.is_empty() && lanes.len() <= 64,
            "a lane pool needs 1 to 64 lanes"
        );
        let mut health: Vec<Arc<DeviceHealth>> = Vec::new();
        let mut unowned = false;
        for lane in &lanes {
            match lane.health() {
                Some(handle) if !health.iter().any(|known| Arc::ptr_eq(known, &handle)) => {
                    health.push(handle);
                }
                Some(_) => {}
                None => unowned = true,
            }
        }
        if unowned {
            health.push(DeviceHealth::new());
        }
        Self { lanes, health }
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

    /// Marks every device behind these lanes dead: every wait on one of their streams (a marker, a retirement), in
    /// this pool, in a view [`as_queues`](Self::as_queues) made, or in any other pool over the same device's streams,
    /// ends as failed, including waits that are not answered. A pool of several devices marks all of them: to isolate
    /// one device, build one pool per device. Nothing detects a fault for the pool: the caller who learns the device
    /// failed calls this. It cannot be undone. Idempotent, thread safe, never blocks.
    pub fn declare_dead(&self) {
        for health in &self.health {
            health.declare_dead();
        }
    }

    /// Whether [`declare_dead`](Self::declare_dead) was called on this pool or on any pool over one of its devices.
    pub fn is_dead(&self) -> bool {
        self.health.iter().any(|health| health.is_dead())
    }

    /// Whether a wait on `slot`'s retirement is over: the callback arrived, or the device was declared dead (the
    /// declaration releases a retirement that will never be answered). Never blocks.
    pub fn retired(&self, slot: &RetireSlot) -> bool {
        slot.arrived() || self.is_dead()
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
    /// Work a lane has submitted but not yet marked is not seen.
    pub fn idle(&self) -> bool {
        self.lanes.iter().all(|q| q.completed() >= q.issued())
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

    /// A queue of the device behind `health`.
    #[derive(Debug)]
    struct OfDevice(QueueId, Arc<DeviceHealth>);

    impl OfDevice {
        fn on(health: &Arc<DeviceHealth>) -> Arc<dyn DeviceQueue> {
            Arc::new(Self(QueueId::next(), health.clone()))
        }
    }

    impl DeviceQueue for OfDevice {
        fn id(&self) -> QueueId {
            self.0
        }

        fn completed(&self) -> u64 {
            0
        }

        fn name(&self) -> &str {
            "of-device"
        }

        fn health(&self) -> Option<Arc<DeviceHealth>> {
            Some(self.1.clone())
        }
    }

    #[test]
    fn a_view_made_by_as_queues_shares_the_dead_flag() {
        let typed = LanePool::<Idle>::typed(vec![Arc::new(Idle(QueueId::next()))]);
        let view = typed.as_queues();
        assert!(!typed.is_dead() && !view.is_dead());
        view.declare_dead();
        assert!(typed.is_dead(), "the view's declaration reaches its pool");
        let other = LanePool::<Idle>::typed(vec![Arc::new(Idle(QueueId::next()))]);
        let other_view = other.as_queues();
        other.declare_dead();
        assert!(other_view.is_dead(), "and the pool's reaches its view");
    }

    #[test]
    fn pools_over_one_device_share_its_dead_flag() {
        let device = DeviceHealth::new();
        let first = LanePool::new(vec![OfDevice::on(&device)]);
        let second = LanePool::new(vec![OfDevice::on(&device), OfDevice::on(&device)]);
        let elsewhere = LanePool::new(vec![OfDevice::on(&DeviceHealth::new())]);
        first.declare_dead();
        assert!(second.is_dead());
        assert!(!elsewhere.is_dead());
    }

    #[test]
    fn a_pool_wide_declaration_marks_every_device_of_a_mixed_pool() {
        let (one, two) = (DeviceHealth::new(), DeviceHealth::new());
        let mixed = LanePool::new(vec![
            OfDevice::on(&one),
            OfDevice::on(&two),
            Arc::new(Idle(QueueId::next())),
        ]);
        mixed.declare_dead();
        assert!(one.is_dead() && two.is_dead() && mixed.is_dead());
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
