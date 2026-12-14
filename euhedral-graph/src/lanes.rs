//! Lanes and markers (the upstream Java `LanePool`).

use std::fmt;
use std::num::NonZeroU64;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use crate::retire_slot::RetireSlot;

/// Which lane of a [`LanePool`] a marker belongs to.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct LaneId(pub u16);

/// The identity of a [`Timeline`], unique in the process. It is opaque: a queue draws one with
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

/// A point on a lane's timeline: the lane's work up to `value` (the backend's counter value;
/// for an event-based backend, the index of an event the lane recorded). Copyable; querying it never blocks.
///
/// A marker names the queue that made it (`queue`, from [`Timeline::id`]) as well as the lane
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

/// Inserts `marker` into `markers`, keeping the highest value for each `(queue, lane)` pair.
pub fn merge_marker(markers: &mut Vec<Marker>, marker: Marker) {
    match markers
        .iter_mut()
        .find(|m| m.queue == marker.queue && m.lane == marker.lane)
    {
        Some(m) => m.value = m.value.max(marker.value),
        None => markers.push(marker),
    }
}

/// A timeline that runs its submissions in order: a backend queue with a completion counter, a backend
/// ring of recorded events, a fixed-function engine behind a session, or a fake.
///
/// Submitting is technology-specific and lives in the adapter that owns the queue; what is generic
/// is the query. An adapter's submit takes the [`Marker`]s its work must wait for on the timeline and
/// returns the marker of the new work.
pub trait Timeline: Send + Sync + fmt::Debug {
    /// This queue's identity, stamped on its markers. Draw it once, with [`QueueId::next`].
    fn id(&self) -> QueueId;

    /// The highest value whose work has completed. One cheap query; never blocks.
    ///
    /// Whoever waits on a marker needs this to advance past the markers of a faulted timeline as well (a backend does,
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

    /// The failure domain this queue belongs to: every queue of one failure domain gives the same handle, so one
    /// declaration reaches every pool over its timelines. A queue that gives none (`None`, the default) shares the one
    /// its pool makes.
    fn failure_domain(&self) -> Option<Arc<FailureDomain>> {
        None
    }
}

/// Whether the user declared a failure domain dead: one flag, shared by every [`LanePool`] over the queues of that
/// domain. Thread safe; never blocks; a declaration cannot be undone.
#[derive(Debug, Default)]
pub struct FailureDomain {
    dead: AtomicBool,
}

impl FailureDomain {
    pub fn new() -> Arc<Self> {
        Arc::default()
    }

    /// Permanently marks this failure domain dead; every [`LanePool`] sharing it observes the
    /// declaration. Cannot be undone. Idempotent, thread safe, never blocks.
    pub fn declare_dead(&self) {
        self.dead.store(true, Ordering::Release);
    }

    /// Whether [`declare_dead`](Self::declare_dead) was called on this failure domain (directly or
    /// through a [`LanePool`] over it). Thread safe; never blocks.
    pub fn is_dead(&self) -> bool {
        self.dead.load(Ordering::Acquire)
    }
}

/// Why a lane's control call, or a lane pool's or its builder's call, did not do its work.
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
    /// Later work on this lane waits, on the timeline, for `marker` of a lane of its pool. The host does not wait. A
    /// marker of a queue that is not one of this lane's pool is `Err(Invalid)`, never treated as done.
    fn await_marker(&self, marker: Marker) -> Result<(), ControlError>;

    /// Arms a retirement after the work submitted to this lane so far: when that work ended, the backend's callback
    /// calls [`RetireSlot::arrive`] with its status, which marks the retirement arrived and does nothing else. The lane holds a clone of `slot` until then.
    fn notify_retired(&self, slot: &Arc<RetireSlot>) -> Result<(), ControlError>;

    /// Settles a retirement's `status`: the timeline failure behind it, or `None`. Never panics, takes no claim.
    fn confirm_retired(&self, status: i32) -> Option<ControlError>;
}

/// The lanes of a process: a numbered set of queues, their markers and the failure domains they belong to.
///
/// A marker names the queue and lane that issued it; [`reached`](Self::reached) says whether its work completed. Which
/// lane a piece of work goes to is the caller's choice.
///
/// The pool is typed over its lane: with the default `dyn Timeline` a lane is only the query side; a pool of a
/// backend's shared lane type gives the caller the lane itself to submit to ([`lane`](Self::lane)).
pub struct LanePool<L: Timeline + ?Sized = dyn Timeline> {
    lanes: Vec<Arc<L>>,
    /// The failure domains of the lanes, each once; lanes that give none share one the pool made.
    domains: Vec<Arc<FailureDomain>>,
}

impl<L: Timeline + ?Sized> fmt::Debug for LanePool<L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("LanePool")
            .field("lanes", &self.lanes.len())
            .finish()
    }
}

impl LanePool {
    /// A pool over `lanes`; [`LaneId`] `i` is `lanes[i]`. `Err(Invalid)` with no lanes or more than 64.
    pub fn new(lanes: Vec<Arc<dyn Timeline>>) -> Result<Self, ControlError> {
        Self::typed(lanes)
    }
}

impl<L: Timeline + Sized + 'static> LanePool<L> {
    /// The query side of this pool: the same lanes as `dyn Timeline`, for what only reads them without submitting.
    /// Made once, at set-up.
    pub fn as_queues(&self) -> Arc<LanePool> {
        let lanes = self
            .lanes
            .iter()
            .map(|lane| lane.clone() as Arc<dyn Timeline>)
            .collect();
        Arc::new(LanePool {
            lanes,
            domains: self.domains.clone(),
        })
    }
}

impl<L: Timeline + ?Sized> LanePool<L> {
    /// A pool over lanes of one type; [`LaneId`] `i` is `lanes[i]`. `Err(Invalid)` with no lanes or more than 64.
    pub fn typed(lanes: Vec<Arc<L>>) -> Result<Self, ControlError> {
        if lanes.is_empty() || lanes.len() > 64 {
            return Err(ControlError::Invalid(format!(
                "a lane pool needs 1 to 64 lanes, got {}",
                lanes.len()
            )));
        }
        let mut domains: Vec<Arc<FailureDomain>> = Vec::new();
        let mut unowned = false;
        for lane in &lanes {
            match lane.failure_domain() {
                Some(handle) if !domains.iter().any(|known| Arc::ptr_eq(known, &handle)) => {
                    domains.push(handle);
                }
                Some(_) => {}
                None => unowned = true,
            }
        }
        if unowned {
            domains.push(FailureDomain::new());
        }
        Ok(Self { lanes, domains })
    }

    pub fn len(&self) -> usize {
        self.lanes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.lanes.is_empty()
    }

    /// The lane `id`, or `Err(Invalid)` when the pool has no such lane.
    pub fn lane(&self, id: LaneId) -> Result<&Arc<L>, ControlError> {
        self.lanes.get(usize::from(id.0)).ok_or_else(|| {
            ControlError::Invalid(format!("lane {} of a pool of {}", id.0, self.lanes.len()))
        })
    }

    /// The lane `id` of a caller that validated it against [`len`](Self::len); panics on a bad id.
    pub(crate) fn lane_unchecked(&self, id: LaneId) -> &Arc<L> {
        &self.lanes[usize::from(id.0)]
    }

    /// Marks every failure domain of these lanes dead: every wait on one of their timelines (a marker, a retirement), in
    /// this pool, in a view [`as_queues`](Self::as_queues) made, or in any other pool over the same domain, ends as
    /// failed, including waits that are not answered. A pool over several failure domains marks all of them: to isolate
    /// one, build one pool per failure domain. Nothing detects a failure for the pool: the caller who learns of it
    /// calls this. It cannot be undone. Idempotent, thread safe, never blocks.
    pub fn declare_dead(&self) {
        for domain in &self.domains {
            domain.declare_dead();
        }
    }

    /// Whether [`declare_dead`](Self::declare_dead) was called on this pool or on any pool over one of its failure domains.
    pub fn is_dead(&self) -> bool {
        self.domains.iter().any(|domain| domain.is_dead())
    }

    /// Whether a wait on `slot`'s retirement is over: the callback arrived, or the failure domain was declared dead (the
    /// declaration releases a retirement that will never be answered). Never blocks.
    pub fn retired(&self, slot: &RetireSlot) -> bool {
        slot.arrived() || self.is_dead()
    }

    /// Whether `marker` names a lane of this pool and matches that lane's [`QueueId`].
    /// Thread safe; never blocks.
    pub fn contains_marker(&self, marker: Marker) -> bool {
        self.lanes
            .get(usize::from(marker.lane.0))
            .is_some_and(|queue| queue.id() == marker.queue)
    }

    /// Whether `marker`'s work has completed. Never blocks. A marker of another queue, or of a lane
    /// this pool does not have, is never reached.
    pub fn reached(&self, marker: Marker) -> bool {
        self.lanes
            .get(usize::from(marker.lane.0))
            .is_some_and(|queue| queue.id() == marker.queue && queue.completed() >= marker.value)
    }

    /// Whether no lane has marked work in flight: every lane's [`completed`](Timeline::completed) has reached its
    /// [`issued`](Timeline::issued) marker. A moment of this reading is not a hold: a lane may submit the next instant.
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
    lanes: Vec<Option<Arc<dyn Timeline>>>,
}

impl LanePoolBuilder {
    pub fn new() -> Self {
        Self::default()
    }

    /// The first of `count` consecutive lane ids, reserved for one backend's queues. `Err(Invalid)` past 64 lanes,
    /// and nothing is reserved.
    pub fn reserve(&mut self, count: usize) -> Result<LaneId, ControlError> {
        let first = self.lanes.len();
        if count > 64 - first.min(64) {
            return Err(ControlError::Invalid(format!(
                "a lane pool holds at most 64 lanes ({first} reserved, {count} more asked)"
            )));
        }
        self.lanes.resize_with(first + count, || None);
        Ok(LaneId(first as u16))
    }

    /// Puts `queue` at a reserved `lane`. `Err(Invalid)` if the lane was not reserved or is already set; the builder is
    /// unchanged.
    pub fn set(&mut self, lane: LaneId, queue: Arc<dyn Timeline>) -> Result<(), ControlError> {
        let Some(slot) = self.lanes.get_mut(usize::from(lane.0)) else {
            return Err(ControlError::Invalid(format!(
                "lane {} was not reserved",
                lane.0
            )));
        };
        if slot.is_some() {
            return Err(ControlError::Invalid(format!(
                "lane {} is already set",
                lane.0
            )));
        }
        *slot = Some(queue);
        Ok(())
    }

    /// The pool: lane `i` is the queue set at `i`. `Err(Invalid)` if a reserved lane is unset, or if nothing is
    /// reserved; the builder is unchanged, so the caller may set the lane and build again. Pools built from one builder
    /// share no failure state for lanes that give no failure domain: each makes its own, so `declare_dead` on one does not reach the other.
    pub fn build(&self) -> Result<Arc<LanePool>, ControlError> {
        let mut queues = Vec::with_capacity(self.lanes.len());
        for (i, queue) in self.lanes.iter().enumerate() {
            let Some(queue) = queue else {
                return Err(ControlError::Invalid(format!(
                    "reserved lane {i} was never set"
                )));
            };
            queues.push(queue.clone());
        }
        LanePool::new(queues).map(Arc::new)
    }
}

#[cfg(test)]
#[path = "../tests/unit/lanes.rs"]
mod tests;
