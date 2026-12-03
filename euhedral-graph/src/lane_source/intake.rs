//! Delivery into the lanes' intakes.
//!
//! A lane's own intake is an MPSC queue: any thread delivers, the lane's source takes, and delivery
//! order is kept per lane. A lane group's shared intake is an MPMC queue every source of the group
//! takes from, one item at a time. Delivery is an `offer` and nothing more, and it is the only thing an outside thread
//! (a submitter, a completion poller, another runtime) does to get work to a lane: it never calls the source's
//! `request` or `pull` to have the work admitted. A worker admits it at its next `request` of the source.

use std::fmt;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::time::Instant;

use euhedral_data_structures::queues::{Consumer, MpmcQueue, MpscQueue, Multi, Producer, Single};

use crate::lanes::{LaneId, LanePool};

/// Chunk size and pooled chunks of every intake.
const CHUNK: usize = 256;
const POOLED_CHUNKS: usize = 4;

/// A lane group: lanes whose sources share one intake.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct GroupId(pub u16);

/// Where delivered work goes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Deliver {
    /// One lane's own intake: work bound to that lane.
    Lane(LaneId),
    /// A group's shared intake: work that runs on whichever source of the group a worker enters
    /// first.
    Group(GroupId),
}

static NEXT_INTAKES: AtomicU64 = AtomicU64::new(1);

/// Why [`LaneIntakes::deliver`] refused work.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeliveryRefusal {
    /// The lane (or, for a group, every lane of it) completed or was dropped, so it takes no more work.
    Closed = 0,
    /// The lane is not one of the pool's lanes.
    UnknownLane = 1,
    /// The group does not exist.
    UnknownGroup = 2,
}

/// Work [`LaneIntakes::deliver`] refused: the work, untouched, and why.
///
/// The refusal runs nothing and drops nothing: the deliverer decides what becomes of the work.
pub struct DeliveryRefused<W> {
    /// Why the delivery was refused.
    pub reason: DeliveryRefusal,
    /// The work, exactly as delivered.
    pub refused: W,
}

impl<W> DeliveryRefused<W> {
    /// Why the delivery was refused.
    pub fn reason(&self) -> DeliveryRefusal {
        self.reason
    }

    /// Returns the work.
    pub fn into_inner(self) -> W {
        self.refused
    }
}

impl<W> fmt::Debug for DeliveryRefused<W> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DeliveryRefused")
            .field("reason", &self.reason)
            .finish_non_exhaustive()
    }
}

impl<W> fmt::Display for DeliveryRefused<W> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.reason {
            DeliveryRefusal::Closed => {
                f.write_str("the lane completed or was dropped, so it takes no more work")
            }
            DeliveryRefusal::UnknownLane => f.write_str("the lane is not a lane of the pool"),
            DeliveryRefusal::UnknownGroup => f.write_str("the group does not exist"),
        }
    }
}

impl<W> std::error::Error for DeliveryRefused<W> {}

/// A lane the intakes do not have.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UnknownLane(pub LaneId);

impl fmt::Display for UnknownLane {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "lane {} is not a lane of the pool", (self.0).0)
    }
}

impl std::error::Error for UnknownLane {}

/// A group the intakes do not have.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UnknownGroup(pub GroupId);

impl fmt::Display for UnknownGroup {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "group {} does not exist", (self.0).0)
    }
}

impl std::error::Error for UnknownGroup {}

/// Why [`LaneIntakes::new`] refused its groups.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LaneGroupsError {
    /// A group lists a lane the pool does not have.
    NotInPool(LaneId),
    /// A lane is listed in two groups (or twice in one).
    InTwoGroups(LaneId),
    /// More groups than a [`GroupId`] can name: the count given.
    TooManyGroups(usize),
}

/// Groups [`LaneIntakes::new`] refused: why, and the pool, handed back.
pub struct LaneIntakesRefused {
    /// Why the groups were refused.
    pub reason: LaneGroupsError,
    /// The pool the caller passed.
    pub pool: Arc<LanePool>,
}

impl fmt::Debug for LaneIntakesRefused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("LaneIntakesRefused")
            .field("reason", &self.reason)
            .finish_non_exhaustive()
    }
}

impl fmt::Display for LaneIntakesRefused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.reason {
            LaneGroupsError::NotInPool(lane) => {
                write!(f, "lane {} is not a lane of the pool", lane.0)
            }
            LaneGroupsError::InTwoGroups(lane) => write!(f, "lane {} is in two groups", lane.0),
            LaneGroupsError::TooManyGroups(count) => {
                write!(f, "{count} groups: at most 65536 are allowed")
            }
        }
    }
}

impl std::error::Error for LaneIntakesRefused {}

/// Delivered work and when it was delivered.
pub(crate) struct Envelope<W> {
    pub(crate) work: W,
    pub(crate) delivered: Instant,
}

/// The delivery side of every lane's intakes.
pub struct LaneIntakes<W> {
    /// Tells this set of intakes from another, for `LaneInputs`.
    id: u64,
    pool: Arc<LanePool>,
    /// Per lane: set when the lane's source completes or is dropped.
    closed: Box<[AtomicBool]>,
    own: Box<[Producer<Envelope<W>, Multi>]>,
    shared: Box<[Producer<Envelope<W>, Multi>]>,
    group_of: Box<[Option<GroupId>]>,
    /// Each group's lanes.
    members: Box<[Box<[LaneId]>]>,
    /// A consumer of each shared intake, for tests that watch it from outside a source.
    #[cfg(feature = "testing")]
    probes: Box<[Consumer<Envelope<W>, Multi>]>,
}

impl<W> std::fmt::Debug for LaneIntakes<W> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("LaneIntakes")
            .field("lanes", &self.own.len())
            .field("groups", &self.shared.len())
            .finish()
    }
}

/// The taking side of one lane's intakes, for its [`LaneSource`](super::LaneSource).
pub struct LaneInputs<W> {
    lane: LaneId,
    /// The `LaneIntakes` these inputs belong to.
    intakes: u64,
    pub(crate) own: Consumer<Envelope<W>, Single>,
    pub(crate) shared: Option<Consumer<Envelope<W>, Multi>>,
}

impl<W> std::fmt::Debug for LaneInputs<W> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("LaneInputs")
            .field("lane", &self.lane)
            .field("grouped", &self.shared.is_some())
            .finish()
    }
}

impl<W> LaneInputs<W> {
    pub fn lane(&self) -> LaneId {
        self.lane
    }

    /// The identity of the `LaneIntakes` these inputs were made with.
    pub(crate) fn intakes_id(&self) -> u64 {
        self.intakes
    }
}

impl<W> LaneIntakes<W> {
    /// Whether `lane`'s source completed or was dropped; `Err` for a lane the pool does not have.
    pub fn is_closed(&self, lane: LaneId) -> Result<bool, UnknownLane> {
        self.closed
            .get(usize::from(lane.0))
            .map(|closed| closed.load(Ordering::SeqCst))
            .ok_or(UnknownLane(lane))
    }

    /// Closes `lane`: later deliveries to it are refused. A lane the pool lacks is ignored.
    pub(crate) fn close(&self, lane: LaneId) {
        if let Some(closed) = self.closed.get(usize::from(lane.0)) {
            closed.store(true, Ordering::SeqCst);
        }
    }

    /// Whether the intakes have `lane`.
    pub(crate) fn has_lane(&self, lane: LaneId) -> bool {
        usize::from(lane.0) < self.closed.len()
    }

    pub(crate) fn id(&self) -> u64 {
        self.id
    }

    /// Whether `lane`'s own intake, or its group's shared intake, holds work. Two reads of a queue's counters.
    pub(crate) fn has_work(&self, lane: LaneId) -> bool {
        self.own
            .get(usize::from(lane.0))
            .is_some_and(|own| !own.is_empty())
            || self
                .group_of
                .get(usize::from(lane.0))
                .copied()
                .flatten()
                .and_then(|group| self.shared.get(usize::from(group.0)))
                .is_some_and(|shared| !shared.is_empty())
    }
}

impl<W: Send + 'static> LaneIntakes<W> {
    /// One MPSC intake per lane of `pool` and one MPMC intake per group; `groups[g]` lists group
    /// `g`'s lanes. The inputs come back in lane order: `inputs[i]` is lane `i`'s.
    ///
    /// `Err` hands the pool back, with [`LaneGroupsError::NotInPool`] for a lane the pool lacks,
    /// [`InTwoGroups`](LaneGroupsError::InTwoGroups) for a lane listed twice, and
    /// [`TooManyGroups`](LaneGroupsError::TooManyGroups) for more groups than a [`GroupId`] names. Nothing is
    /// built for a refusal.
    pub fn new(
        pool: Arc<LanePool>,
        groups: &[&[LaneId]],
    ) -> Result<(Arc<Self>, Vec<LaneInputs<W>>), LaneIntakesRefused> {
        let lanes = pool.len();
        if groups.len() > usize::from(u16::MAX) + 1 {
            return Err(LaneIntakesRefused {
                reason: LaneGroupsError::TooManyGroups(groups.len()),
                pool,
            });
        }
        let mut group_of: Vec<Option<GroupId>> = vec![None; lanes];
        for (g, members) in groups.iter().enumerate() {
            let id = GroupId(u16::try_from(g).expect("the count was checked"));
            for lane in *members {
                let reason = match group_of.get_mut(usize::from(lane.0)) {
                    None => LaneGroupsError::NotInPool(*lane),
                    Some(Some(_)) => LaneGroupsError::InTwoGroups(*lane),
                    Some(slot) => {
                        *slot = Some(id);
                        continue;
                    }
                };
                return Err(LaneIntakesRefused { reason, pool });
            }
        }
        let mut shared = Vec::with_capacity(groups.len());
        let mut shared_queues = Vec::with_capacity(groups.len());
        for _ in groups {
            let queue: MpmcQueue<Envelope<W>> = MpmcQueue::with_pool(CHUNK, POOLED_CHUNKS);
            shared.push(queue.producer());
            shared_queues.push(queue);
        }
        let id = NEXT_INTAKES.fetch_add(1, Ordering::Relaxed);
        let mut own = Vec::with_capacity(lanes);
        let mut inputs = Vec::with_capacity(lanes);
        for (i, group) in group_of.iter().enumerate() {
            let queue: MpscQueue<Envelope<W>> = MpscQueue::with_pool(CHUNK, POOLED_CHUNKS);
            own.push(queue.producer());
            inputs.push(LaneInputs {
                lane: LaneId(u16::try_from(i).expect("at most 64 lanes")),
                intakes: id,
                own: queue.consumer(),
                shared: group.map(|g| shared_queues[usize::from(g.0)].consumer()),
            });
        }
        let intakes = Arc::new(Self {
            id,
            closed: (0..lanes).map(|_| AtomicBool::new(false)).collect(),
            pool,
            own: own.into_boxed_slice(),
            shared: shared.into_boxed_slice(),
            group_of: group_of.into_boxed_slice(),
            members: groups
                .iter()
                .map(|g| g.to_vec().into_boxed_slice())
                .collect(),
            #[cfg(feature = "testing")]
            probes: shared_queues.iter().map(MpmcQueue::consumer).collect(),
        });
        Ok((intakes, inputs))
    }

    /// Queues `work` in a lane's own intake or a group's shared intake. It never runs the work and
    /// never waits.
    ///
    /// A lane that completed or was dropped refuses the work, and so does a group whose lanes all
    /// did ([`DeliveryRefusal::Closed`]); a lane the pool lacks and a group that does not exist are refused too. The work
    /// comes back untouched as `Err`, so the deliverer ends it with an error. A delivery that races the lane's closing
    /// can still land in the intake just after the lane drained it; that item is dropped with the intakes.
    pub fn deliver(&self, work: W, to: Deliver) -> Result<(), DeliveryRefused<W>> {
        let producer = match to {
            Deliver::Lane(lane) => {
                let Some(producer) = self.own.get(usize::from(lane.0)) else {
                    return Err(refuse(DeliveryRefusal::UnknownLane, work));
                };
                if self.closed[usize::from(lane.0)].load(Ordering::SeqCst) {
                    return Err(refuse(DeliveryRefusal::Closed, work));
                }
                producer
            }
            Deliver::Group(group) => {
                let Some(producer) = self.shared.get(usize::from(group.0)) else {
                    return Err(refuse(DeliveryRefusal::UnknownGroup, work));
                };
                if self.members[usize::from(group.0)]
                    .iter()
                    .all(|&lane| self.closed[usize::from(lane.0)].load(Ordering::SeqCst))
                {
                    return Err(refuse(DeliveryRefusal::Closed, work));
                }
                producer
            }
        };
        let envelope = Envelope {
            work,
            delivered: Instant::now(),
        };
        if producer.offer(envelope).is_err() {
            unreachable!("an unbounded intake takes every offer");
        }
        Ok(())
    }

    pub fn pool(&self) -> &Arc<LanePool> {
        &self.pool
    }

    pub fn group_of(&self, lane: LaneId) -> Option<GroupId> {
        self.group_of.get(usize::from(lane.0)).copied().flatten()
    }

    /// Takes the next item of `group`'s shared intake as a bystander would, for tests that check
    /// the intake is free while a source is inside an item. Needs feature `testing`.
    #[cfg(feature = "testing")]
    pub fn probe_shared(&self, group: GroupId) -> Result<Option<W>, UnknownGroup> {
        let probe = self.probes.get(usize::from(group.0));
        Ok(probe.ok_or(UnknownGroup(group))?.poll().map(|e| e.work))
    }

    /// Items waiting in `lane`'s own intake. Needs feature `testing`.
    #[cfg(feature = "testing")]
    pub fn own_len(&self, lane: LaneId) -> Result<u64, UnknownLane> {
        let own = self.own.get(usize::from(lane.0));
        Ok(own.ok_or(UnknownLane(lane))?.size_long())
    }

    /// Items waiting in `group`'s shared intake. Needs feature `testing`.
    #[cfg(feature = "testing")]
    pub fn shared_len(&self, group: GroupId) -> Result<u64, UnknownGroup> {
        let shared = self.shared.get(usize::from(group.0));
        Ok(shared.ok_or(UnknownGroup(group))?.size_long())
    }
}

fn refuse<W>(reason: DeliveryRefusal, work: W) -> DeliveryRefused<W> {
    DeliveryRefused {
        reason,
        refused: work,
    }
}
