// verus: proven
//! Caller authority for the sampled root's unpaid predecessor.

use crate::pool::banked_lifo::trusted::backings::{MemberHandle, MemberId};
use crate::pool::banked_lifo::trusted::debt_calls::DebtKey;
use crate::pool::banked_lifo::trusted::id_model::OccupationId;
use crate::pool::banked_lifo::trusted::root_records::{CohortMessage, RootDependency};
use crate::pool::banked_lifo::trusted::slot_actors::{ParkedActors, SlotActorCatalog};
use crate::pool::banked_lifo::trusted::{ActorPhase, SlotActor};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

use super::predecessors::PredecessorCensus;

verus! {

pub(in crate::pool::banked_lifo) ghost enum OutstandingLane {
    Rooted,
    Closing,
}

pub(in crate::pool::banked_lifo) ghost struct OutstandingPosition {
    pub key: DebtKey,
    pub position: (nat, nat),
    pub occupation: OccupationId,
    pub lane: OutstandingLane,
}

pub(in crate::pool::banked_lifo) tracked struct OutstandingSponsor<'a> {
    tracked actor: &'a SlotActor,
    tracked source: RootDependency<'a>,
    ghost view: ThreadView,
}

impl<'a> OutstandingSponsor<'a> {
    pub(in crate::pool::banked_lifo) closed spec fn actor(self) -> SlotActor { *self.actor }

    pub(in crate::pool::banked_lifo) closed spec fn source(self) -> RootDependency<'a> { self.source }

    pub(in crate::pool::banked_lifo) closed spec fn view(self) -> ThreadView { self.view }

    pub(in crate::pool::banked_lifo) open spec fn registered(self, records: InstanceId, backing: InstanceId, catalog: InstanceId) -> bool {
        &&& self.actor().instance_id() == catalog
        &&& self.actor().value().can_pay_debt()
        &&& self.source().count.backing_id() == backing
        &&& self.source().count.slot_catalog().0 == catalog
        &&& self.source().for_backing(backing)
        &&& self.source().acquired(records, self.source().count.key().index, self.view())
    }

    pub(in crate::pool::banked_lifo) proof fn borrow(
        tracked actor: &'a SlotActor, tracked source: RootDependency<'a>, view: ThreadView,
    ) -> (tracked authority: Self)
        ensures authority.actor() == *actor, authority.source() == source, authority.view() == view,
    {
        Self { actor, source, view }
    }

    pub(in crate::pool::banked_lifo) open spec fn closes(member: MemberHandle, actor: SlotActor, root: CohortMessage, amount: u64) -> bool {
        let closure = root.closure.unwrap();
        let key = member.key();
        &&& root.closure.is_some()
        &&& key.epoch == closure.epoch.identity && key.pending == closure.epoch.pending
        &&& actor.value() == ActorPhase::Admitted(key.pending, key.member)
        &&& match key.member {
            MemberId::Pop(_) => closure.cut == 0 && amount == 1,
            MemberId::Drain => closure.cut > 0 && amount == closure.cut as u64,
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn lane(self, root: CohortMessage) -> Option<OutstandingLane> {
        let source = self.source();
        let actor = self.actor();
        let supported = source.snapshot();
        if supported.is_some()
            && root.publication == Some(supported.unwrap().publication.value())
            && root.identity == Some((supported.unwrap().publication.instance_id(), supported.unwrap().birth))
        {
            if source.raw.is_some() && source.amount == 1 && root.closure.is_none()
                && matches!(actor.value(), ActorPhase::Reserved(_))
                && supported.unwrap().raw_actor() == Some(actor.key())
            {
                Some(OutstandingLane::Rooted)
            } else if source.member.is_some() && Self::closes(*source.member.unwrap(), actor, root, source.amount) {
                Some(OutstandingLane::Closing)
            } else { None }
        } else { None }
    }

    pub(super) proof fn project(
        tracked &self, snapshot: PredecessorCensus, root: CohortMessage,
        tracked catalog: &SlotActorCatalog, tracked parked: &ParkedActors,
    ) -> (position: Option<OutstandingPosition>)
        requires
            self.actor().instance_id() == catalog.id(), self.actor().value().can_pay_debt(),
            parked.instance_id() == catalog.id(),
        ensures
            position.is_some() == (snapshot.root_outstanding(root).is_some() && self.lane(root).is_some()),
            position.is_some() ==> {
                let charge = position.unwrap();
                &&& charge.position == (self.actor().key(), 0nat)
                &&& charge.position.0 < catalog.capacity()
                &&& !parked.value().dom().contains(charge.position.0)
                &&& Some((charge.key, charge.occupation)) == snapshot.root_outstanding(root)
                &&& Some(charge.lane) == self.lane(root)
            },
    {
        let pending = snapshot.root_outstanding(root);
        let lane = self.lane(root);
        if pending.is_some() && lane.is_some() {
            catalog.payer_unparked(self.actor().key(), self.actor().value(), self.actor, parked);
            let (key, occupation) = pending.unwrap();
            Some(OutstandingPosition { key, position: (self.actor().key(), 0nat), occupation, lane: lane.unwrap() })
        } else {
            None
        }
    }
}

} // verus!
