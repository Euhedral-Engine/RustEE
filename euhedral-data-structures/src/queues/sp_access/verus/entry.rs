// verus: proven
//! Chunk entry custody and cached producer credit.

use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, LoadData, StoreData, group_view_history};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
use vstd::prelude::*;

use super::{HeadFloor, HeadRight, ProducerTickets};

verus! {

broadcast use group_view_history;

pub(in crate::queues) ghost struct EntryPublication {
    pub read: LoadData,
    pub after_read: ThreadView,
    pub write: Option<StoreData>,
}

/// The head floor published by this activation's single entry write.
pub(in crate::queues) ghost struct EntryWrite {
    pub stamp: nat,
    pub floor: HeadFloor,
}

/// Custody of the marker and its current activation.
pub(in crate::queues) tracked struct EntryRight {
    pub(in crate::queues::sp_access) point: AtomicPointsTo<bool>,
    pub(in crate::queues::sp_access) owner: Ghost<Option<CellId>>,
    pub(in crate::queues::sp_access) reset: Ghost<nat>,
    pub(in crate::queues::sp_access) reset_seen: Ghost<ThreadView>,
    pub(in crate::queues::sp_access) initial_entered: Ghost<bool>,
    pub(in crate::queues::sp_access) start: Ghost<int>,
    pub(in crate::queues::sp_access) entry: Ghost<Option<EntryWrite>>,
}

impl EntryRight {
    pub(in crate::queues) closed spec fn word(self) -> AtomicPointsTo<bool> {
        self.point
    }

    pub(in crate::queues) closed spec fn owner(self) -> Option<CellId> {
        self.owner@
    }

    pub(in crate::queues) closed spec fn reset(self) -> nat {
        self.reset@
    }

    pub(in crate::queues) closed spec fn reset_seen(self) -> ThreadView {
        self.reset_seen@
    }

    pub(in crate::queues) closed spec fn initial_entered(self) -> bool {
        self.initial_entered@
    }

    pub(in crate::queues) closed spec fn start(self) -> int {
        self.start@
    }

    pub(in crate::queues) closed spec fn entry(self) -> Option<EntryWrite> {
        self.entry@
    }

    pub(in crate::queues) open spec fn activation(self) -> (CellId, nat) {
        (self.word().loc(), self.reset())
    }

    pub(in crate::queues) open spec fn latest(self) -> nat {
        match self.entry() {
            Some(write) => write.stamp,
            None => self.reset(),
        }
    }

    pub(in crate::queues) open spec fn valid(self) -> bool {
        &&& !self.initial_entered() ==> self.owner().is_some()
        &&& self.word().hist().get_value(self.reset()) == Some(self.initial_entered())
        &&& self.word().hist().is_max_timestamp(self.latest())
        &&& self.word().get_timestamp(self.reset_seen()).is_some()
        &&& self.reset() <= self.word().get_timestamp(self.reset_seen()).unwrap()
        &&& forall|stamp: nat| #[trigger] self.word().hist().contains_timestamp(stamp)
            && self.reset() < stamp ==> stamp == self.latest()
        &&& match self.entry() {
            Some(write) => {
                &&& !self.initial_entered()
                &&& self.reset() < write.stamp
                &&& write.floor.position == self.start()
                &&& self.owner() == Some(write.floor.head)
                &&& self.word().hist().get_value(write.stamp) == Some(true)
                &&& self.word().hist().thread_view(write.stamp).contains(write.floor.seen)
            }
            None => true,
        }
    }
}

impl EntryRight {
    /// Two entry rights held at once name different marker words.
    pub(in crate::queues) proof fn separate(tracked &mut self, tracked other: &EntryRight)
        ensures
            *final(self) == *old(self),
            final(self).word().loc() != other.word().loc(),
    {
        self.point.disjoint(&other.point);
    }

    /// A chunk that starts entered is never reset or written, so it keeps no entry floor and its
    /// recorded start is only the position its next owner gives it.
    pub(in crate::queues) proof fn restart(tracked &mut self, start: int)
        requires old(self).valid(), old(self).initial_entered(),
        ensures
            final(self).valid(), final(self).start() == start,
            final(self).word() == old(self).word(), final(self).owner() == old(self).owner(),
            final(self).reset() == old(self).reset(), final(self).reset_seen() == old(self).reset_seen(),
            final(self).initial_entered(), final(self).entry() == old(self).entry(),
            final(self).latest() == old(self).latest(), final(self).activation() == old(self).activation(),
    {
        self.start = Ghost(start);
    }
}

/// The fields of an entry right, as objective values, so that a shared invariant can hold the right.
pub(in crate::queues) type EntryParts = (
    AtomicPointsTo<bool>,
    (Ghost<Option<CellId>>, (Ghost<nat>, (Ghost<ThreadView>, (Ghost<bool>, (Ghost<int>, Ghost<Option<EntryWrite>>))))),
);

impl EntryRight {
    /// The right that `parts` make up.
    pub(in crate::queues) closed spec fn of_parts(parts: EntryParts) -> EntryRight {
        let (point, (owner, (reset, (reset_seen, (initial_entered, (start, entry)))))) = parts;
        EntryRight { point, owner, reset, reset_seen, initial_entered, start, entry }
    }

    /// The right is taken apart into its fields.
    pub(in crate::queues) proof fn into_parts(tracked self) -> (tracked parts: EntryParts)
        ensures Self::of_parts(parts) == self,
    {
        let tracked EntryRight { point, owner, reset, reset_seen, initial_entered, start, entry } = self;
        (point, (owner, (reset, (reset_seen, (initial_entered, (start, entry))))))
    }

    /// The fields make the right again.
    pub(in crate::queues) proof fn from_parts(tracked parts: EntryParts) -> (tracked right: EntryRight)
        ensures right == Self::of_parts(parts),
    {
        let tracked (point, (owner, (reset, (reset_seen, (initial_entered, (start, entry)))))) = parts;
        EntryRight { point, owner, reset, reset_seen, initial_entered, start, entry }
    }
}

/// The sole producer's credit origin and cached entry for its current activation.
pub(in crate::queues) tracked struct EntryCache {
    pub(in crate::queues::sp_access) ghost owner: CellId,
    pub(in crate::queues::sp_access) ghost marker: Option<(CellId, nat)>,
    pub(in crate::queues::sp_access) ghost start: int,
    pub(in crate::queues::sp_access) ghost floor: Option<HeadFloor>,
    pub(in crate::queues::sp_access) ghost renewed: Option<HeadFloor>,
}

impl EntryCache {
    pub(in crate::queues) closed spec fn owner(self) -> CellId {
        self.owner
    }

    pub(in crate::queues) closed spec fn marker(self) -> Option<(CellId, nat)> {
        self.marker
    }

    pub(in crate::queues) closed spec fn start(self) -> int {
        self.start
    }

    pub(in crate::queues) closed spec fn floor(self) -> Option<HeadFloor> {
        self.floor
    }

    pub(in crate::queues) closed spec fn renewed(self) -> Option<HeadFloor> {
        self.renewed
    }

    pub(in crate::queues) open spec fn matches(self, entry: EntryRight, waiting: bool) -> bool {
        &&& entry.owner() == Some(self.owner())
        &&& self.marker() == Some(entry.activation())
        &&& self.start() == entry.start()
        &&& !entry.initial_entered()
        &&& waiting == self.floor().is_none()
        &&& self.floor().is_some() ==> {
            &&& entry.entry().is_some()
            &&& self.floor().unwrap() == entry.entry().unwrap().floor
        }
    }

    pub(in crate::queues) open spec fn origin(self) -> HeadFloor {
        match self.renewed() {
            Some(renewal) => renewal,
            None => self.floor().unwrap(),
        }
    }

    pub(in crate::queues) open spec fn current_for(self, tickets: ProducerTickets) -> bool {
        &&& self.owner() == tickets.positions().head
        &&& self.marker() == tickets.positions().current
        &&& tickets.positions().pending.is_none()
    }

    pub(in crate::queues) open spec fn entered(self, head: HeadRight) -> bool {
        &&& self.owner() == head.word().loc()
        &&& self.floor().is_some()
        &&& self.floor().unwrap().position == self.start()
        &&& self.floor().unwrap().matches(head)
        &&& self.origin().matches(head)
        &&& self.start() <= self.origin().position
    }
}

pub(in crate::queues::sp_access) broadcast proof fn marker_fields(value: EntryRight)
    ensures
        #![trigger value.word()]
        #![trigger value.owner()]
        #![trigger value.reset()]
        #![trigger value.reset_seen()]
        #![trigger value.initial_entered()]
        #![trigger value.start()]
        #![trigger value.entry()]
        value.word() == value.point,
        value.owner() == value.owner@,
        value.reset() == value.reset@,
        value.reset_seen() == value.reset_seen@,
        value.initial_entered() == value.initial_entered@,
        value.start() == value.start@,
        value.entry() == value.entry@,
{
}

pub(in crate::queues::sp_access) broadcast proof fn cache_fields(value: EntryCache)
    ensures
        #![trigger value.owner()]
        #![trigger value.marker()]
        #![trigger value.start()]
        #![trigger value.floor()]
        #![trigger value.renewed()]
        value.owner() == value.owner,
        value.marker() == value.marker,
        value.start() == value.start,
        value.floor() == value.floor,
        value.renewed() == value.renewed,
{
}

} // verus!
