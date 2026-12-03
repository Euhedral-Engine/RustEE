//! Delivery into the lanes' intakes.
//!
//! A lane's own intake is an MPSC queue: any thread delivers, the lane's source takes, and delivery
//! order is kept per lane. A lane group's shared intake is an MPMC queue every source of the group
//! takes from, one item at a time. Delivery is an `offer` and nothing more, and it is the only thing an outside thread
//! (a submitter, a completion poller, another runtime) does to get work to a lane: it never calls the source's
//! `request` or `pull` to have the work admitted. The lane's key admits it at its next pass.

use std::fmt;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::time::Instant;

use euhedral_data_structures::queues::{Consumer, MpmcQueue, MpscQueue, Multi, Producer, Single};

use crate::lanes::{LaneId, LanePool};

/// Chunk size and pooled chunks of every intake.
const CHUNK: usize = 256;
const POOLED_CHUNKS: usize = 4;

static NEXT_INTAKES: AtomicU64 = AtomicU64::new(1);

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

/// Work [`LaneIntakes::deliver`] refused, untouched: the lane or group is unknown, or closed.
pub struct DeliveryRefused<W>(pub W);

impl<W> fmt::Debug for DeliveryRefused<W> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("DeliveryRefused")
    }
}

impl<W> fmt::Display for DeliveryRefused<W> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("the lane or group is unknown or closed")
    }
}

impl<W> std::error::Error for DeliveryRefused<W> {}

/// A lane the intakes do not have.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UnknownLane(pub LaneId);

/// Why [`LaneIntakes::new`] refused its groups.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LaneGroupsError {
    NotInPool(LaneId),
    /// A lane is listed in two groups (or twice in one).
    InTwoGroups(LaneId),
    /// More groups than a [`GroupId`] can name: the count given.
    TooManyGroups(usize),
}

/// Delivered work and when it was delivered.
pub(crate) struct Envelope<W> {
    pub(crate) work: W,
    pub(crate) delivered: Instant,
}

/// The delivery side of every lane's intakes.
pub struct LaneIntakes<W> {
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

    pub(crate) fn intakes_id(&self) -> u64 {
        self.intakes
    }
}

impl<W> LaneIntakes<W> {
    /// Whether `lane`'s source completed or was dropped.
    pub fn is_closed(&self, lane: LaneId) -> Result<bool, UnknownLane> {
        let closed = self.closed.get(usize::from(lane.0));
        Ok(closed.ok_or(UnknownLane(lane))?.load(Ordering::SeqCst))
    }

    /// Closes `lane`: later deliveries to it are refused.
    pub(crate) fn close(&self, lane: LaneId) {
        self.closed[usize::from(lane.0)].store(true, Ordering::SeqCst);
    }

    pub(crate) fn id(&self) -> u64 {
        self.id
    }

    /// Whether `lane`'s own intake, or its group's shared intake, holds work.
    pub(crate) fn has_work(&self, lane: LaneId) -> bool {
        let lane = usize::from(lane.0);
        !self.own[lane].is_empty()
            || self.group_of[lane].is_some_and(|g| !self.shared[usize::from(g.0)].is_empty())
    }
}

impl<W: Send + 'static> LaneIntakes<W> {
    /// One MPSC intake per lane of `pool` and one MPMC intake per group; `groups[g]` lists group
    /// `g`'s lanes. The inputs come back in lane order: `inputs[i]` is lane `i`'s.
    pub fn new(
        pool: &Arc<LanePool>,
        groups: &[&[LaneId]],
    ) -> Result<(Arc<Self>, Vec<LaneInputs<W>>), LaneGroupsError> {
        let lanes = pool.len();
        let mut group_of: Vec<Option<GroupId>> = vec![None; lanes];
        let mut shared_queues = Vec::with_capacity(groups.len());
        for (g, members) in groups.iter().enumerate() {
            let Ok(id) = u16::try_from(g).map(GroupId) else {
                return Err(LaneGroupsError::TooManyGroups(groups.len()));
            };
            for lane in *members {
                match group_of.get_mut(usize::from(lane.0)) {
                    None => return Err(LaneGroupsError::NotInPool(*lane)),
                    Some(Some(_)) => return Err(LaneGroupsError::InTwoGroups(*lane)),
                    Some(slot) => *slot = Some(id),
                }
            }
            shared_queues.push(MpmcQueue::with_pool(CHUNK, POOLED_CHUNKS));
        }
        let own_queues: Vec<MpscQueue<Envelope<W>>> = (0..lanes)
            .map(|_| MpscQueue::with_pool(CHUNK, POOLED_CHUNKS))
            .collect();
        let id = NEXT_INTAKES.fetch_add(1, Ordering::Relaxed);
        let intakes = Arc::new(Self {
            id,
            closed: (0..lanes).map(|_| AtomicBool::new(false)).collect(),
            pool: pool.clone(),
            own: own_queues.iter().map(MpscQueue::producer).collect(),
            shared: shared_queues.iter().map(MpmcQueue::producer).collect(),
            group_of: group_of.into_boxed_slice(),
            members: groups
                .iter()
                .map(|g| g.to_vec().into_boxed_slice())
                .collect(),
            #[cfg(feature = "testing")]
            probes: shared_queues.iter().map(MpmcQueue::consumer).collect(),
        });
        let inputs = own_queues
            .iter()
            .zip(&intakes.group_of)
            .enumerate()
            .map(|(i, (queue, group))| LaneInputs {
                lane: LaneId(u16::try_from(i).expect("at most 64 lanes")),
                intakes: id,
                own: queue.consumer(),
                shared: group.map(|g| shared_queues[usize::from(g.0)].consumer()),
            })
            .collect();
        Ok((intakes, inputs))
    }

    /// Queues `work` in a lane's own intake or a group's shared intake. It never runs the work and
    /// never waits.
    ///
    /// A lane that completed or was dropped refuses the work, and so does a group whose lanes all
    /// did, an unknown lane and an unknown group: it comes back as `Err`, so the deliverer ends it with an error. A
    /// delivery that races the lane's closing can still land in the intake just after the lane drained it; that item
    /// is dropped with the intakes.
    pub fn deliver(&self, work: W, to: Deliver) -> Result<(), DeliveryRefused<W>> {
        let closed = |lane: &LaneId| self.closed[usize::from(lane.0)].load(Ordering::SeqCst);
        let producer = match to {
            Deliver::Lane(lane) => self.own.get(usize::from(lane.0)).filter(|_| !closed(&lane)),
            Deliver::Group(group) => self
                .shared
                .get(usize::from(group.0))
                .filter(|_| !self.members[usize::from(group.0)].iter().all(closed)),
        };
        let Some(producer) = producer else {
            return Err(DeliveryRefused(work));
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
    pub fn probe_shared(&self, group: GroupId) -> Option<W> {
        self.probes[usize::from(group.0)].poll().map(|e| e.work)
    }

    /// Items waiting in `lane`'s own intake. Needs feature `testing`.
    #[cfg(feature = "testing")]
    pub fn own_len(&self, lane: LaneId) -> u64 {
        self.own[usize::from(lane.0)].size_long()
    }

    /// Items waiting in `group`'s shared intake. Needs feature `testing`.
    #[cfg(feature = "testing")]
    pub fn shared_len(&self, group: GroupId) -> u64 {
        self.shared[usize::from(group.0)].size_long()
    }
}
