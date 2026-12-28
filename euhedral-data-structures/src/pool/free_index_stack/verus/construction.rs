// verus: proven
//! Startup custody and invariant namespaces for a constructed free-index stack.

use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

use crate::pool::banked_lifo::trusted::BankedReady;
use crate::pool::banked_lifo::trusted::{
    InitialHeadActors, LinkOwner, RosterInvariant, RosterStartup,
};
use crate::pool::free_index_stack::WordInvariant;
use crate::pool::trusted::free_index_bitmap::SlotCustody;
use crate::pool::trusted::{FreeIndexBitmapHandle, FreeIndexBitmapInstance};

verus! {

/// The startup receipt retains a proof handle to each physical word.
pub(in crate::pool) type WordHandles = Map<nat, (FreeIndexBitmapHandle<WordInvariant>, FreeIndexBitmapInstance)>;

pub tracked struct FreeIndexStackInitial {
    pub(in crate::pool) tracked lifo: BankedReady,
    pub(in crate::pool) ghost initial_actors: InitialHeadActors,
    pub(in crate::pool) ghost full: bool,
    pub(in crate::pool) ghost head_rosters: RosterStartup,
    pub(in crate::pool) tracked actor_census: RosterInvariant,
    pub(in crate::pool) ghost bitmap_owners: Map<nat, SlotCustody>,
    pub(in crate::pool) ghost owners: Map<nat, LinkOwner>,
    pub(in crate::pool) ghost allocated: ThreadView,
    pub(in crate::pool) ghost headed: ThreadView,
    pub(in crate::pool) ghost bitmap: InstanceId,
    pub(in crate::pool) tracked handles: WordHandles,
    pub(in crate::pool) ghost identity: (CellId, InstanceId),
}

impl FreeIndexStackInitial {
    pub closed spec fn access_id(&self) -> (InstanceId, InstanceId, u32) {
        (self.bitmap, self.actor_census.constant().0, self.actor_census.constant().1)
    }

    /// The physical selector and history installed by this construction.
    pub closed spec fn identity(&self) -> (CellId, InstanceId) {
        self.identity
    }

    /// The initial actor custody belongs to a full head.
    pub closed spec fn keeps_initial_slot_actors(&self) -> bool { self.full }

    pub(in crate::pool) proof fn project_receipt(&self)
        ensures
            self.identity() == self.identity,
            self.access_id() == (self.bitmap, self.actor_census.constant().0, self.actor_census.constant().1),
            self.keeps_initial_slot_actors() == self.full,
    {}

}

pub(in crate::pool) ghost struct StackNamespaces {
    pub(in crate::pool) records: (int, int, int, int),
    pub(in crate::pool) epochs: (int, int, int),
    pub(in crate::pool) links: int,
    pub(in crate::pool) head: (int, int, int),
    pub(in crate::pool) inline_epoch: (int, int),
    pub(in crate::pool) bitmap: int,
    pub(in crate::pool) debt: int,
    pub(in crate::pool) actor_census: int,
}

pub(in crate::pool) open spec fn constructor_namespaces(start: int) -> StackNamespaces {
    StackNamespaces {
        records: (start, start + 1, start + 2, start + 3),
        epochs: (start + 4, start + 5, start + 6),
        links: start + 7,
        head: (start + 8, start + 9, start + 10),
        inline_epoch: (start + 11, start + 12),
        bitmap: start + 13,
        debt: start + 14,
        actor_census: start + 15,
    }
}

} // verus!
