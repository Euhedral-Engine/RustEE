// verus: proven
//! Exact slot ownership and retirement after detached removal.

use super::CursorStep;
use crate::pool::banked_lifo::encoding::FIRST_EPOCH;
use crate::pool::banked_lifo::trusted::chain::owns_write;
use crate::pool::banked_lifo::trusted::epoch_refs::EpochLifetime;
use crate::pool::banked_lifo::trusted::epoch_retirement::EpochRetirement;
use crate::pool::banked_lifo::trusted::link_model::LinkOwner;
use crate::pool::banked_lifo::trusted::pending::BackedPop;
use crate::pool::banked_lifo::trusted::tagged_actors::{SlotActors, returning};
use crate::pool::banked_lifo::{BankedLifo, LifoHead};
use core::sync::atomic::Ordering::{AcqRel, Acquire};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

verus! {

pub(in crate::pool::banked_lifo) tracked struct DetachedCheckout {
    pub tracked owner: LinkOwner,
    pub tracked actors: SlotActors,
    /// The charge returned to the actor before checkout.
    pub ghost retired: Option<EpochRetirement>,
    pub ghost cursor: CursorStep,
    pub ghost before_word: u64,
    pub ghost after_word: u64,
}

impl DetachedCheckout {
    pub(in crate::pool::banked_lifo) open spec fn witnessed(
        self, lifo: &BankedLifo, head: &LifoHead, id: usize, lifetime: EpochLifetime,
        pop: BackedPop, actor: SlotActors, slot: u32, entered: ThreadView, finished: ThreadView,
    ) -> bool {
        let epoch = lifo.detached_epoch(head, id);
        let cursor = self.cursor;
        &&& finished.contains(cursor.returned) && cursor.entered.contains(entered)
        &&& cursor.updated(epoch, self.before_word, self.after_word, AcqRel)
        &&& cursor.event.failure_order == Some(Acquire) && cursor.event.weak == Some(false)
        &&& slot == self.before_word as u32 && slot < pop.0.domain().1
        &&& self.owner.write.value().successor == self.after_word as u32
        &&& (self.before_word >> 32) as u32 == (self.after_word >> 32) as u32
        &&& owns_write(lifo.link_directory(), slot as nat, self.owner, finished)
        &&& self.owner.attached_to(lifo.attachment(), slot as nat, head.actor_ordinal(), finished)
        &&& returning(lifo.slot_actor_id(), slot, self.actors)
        &&& self.actors.0.key() == actor.0.key() && self.actors.1 == actor.1
        &&& self.retired.is_some() == (id != FIRST_EPOCH)
        &&& self.retired.is_some() ==> {
            let retired = self.retired.unwrap();
            &&& retired.matches(lifetime.identity(), lifetime.charge().unwrap())
            &&& retired.origin() == lifetime.pin().unwrap().origin
            &&& retired.witnessed(lifetime.identity().key.refs.0, &lifo.free_epochs, id, cursor.returned, finished)
        }
    }
}

} // verus!
