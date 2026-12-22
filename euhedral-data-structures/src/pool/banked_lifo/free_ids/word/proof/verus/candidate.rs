// verus: proven
//! Exclusive slot actor while its proposed record remains uninstalled.

use crate::pool::banked_lifo::free_ids::FreeIds;
use crate::pool::banked_lifo::tagged::TaggedHead;
use crate::pool::banked_lifo::trusted::backings::MemberId;
use crate::pool::banked_lifo::trusted::id_model::{IdLease, IdRelease, OccupationId};
use crate::pool::banked_lifo::trusted::inventory::bitmap_inventory;
use crate::pool::banked_lifo::trusted::root_records::CohortCas;
use crate::pool::banked_lifo::trusted::{ActorPhase, SlotActor};
use core::sync::atomic::Ordering::{AcqRel, Acquire};
use euhedral_weak_memory::atomic_weak::update_success;
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

use crate::pool::banked_lifo::trusted::refs_model::{RawRetainer, RecordDecrement};
use crate::pool::banked_lifo::trusted::rejected_records::{RejectedHandoff, covers_handoff};
use vstd::tokens::InstanceId;

verus! {

pub(in crate::pool::banked_lifo) tracked struct CandidateLoan {
    tracked actor: SlotActor,
    tracked claim: bitmap_inventory::samples,
    tracked authority: bitmap_inventory::proposal_claims,
    ghost occupation: OccupationId,
}

impl CandidateLoan {
    pub(in crate::pool::banked_lifo) closed spec fn actor(self) -> SlotActor { self.actor }

    pub(in crate::pool::banked_lifo) closed spec fn occupation(self) -> OccupationId { self.occupation }

    pub(in crate::pool::banked_lifo) closed spec fn claim(self) -> bitmap_inventory::samples { self.claim }

    pub(in crate::pool::banked_lifo) closed spec fn claim_right(self) -> bitmap_inventory::proposal_claims {
        self.authority
    }

    pub(in crate::pool::banked_lifo) open spec fn has_claim_right(self) -> bool {
        let occupation = self.occupation();
        let actor = self.actor();
        let authority = self.claim_right();
        &&& authority.instance_id() == occupation.inventory
        &&& authority.key() == occupation.birth
        &&& authority.value() == (occupation.index, actor.instance_id(), actor.key())
    }

    pub(in crate::pool::banked_lifo) open spec fn accepts(actor: SlotActor) -> bool {
        matches!(actor.value(), ActorPhase::Reserved(_) | ActorPhase::Admitted(_, MemberId::Pop(_)))
    }

    pub(in crate::pool::banked_lifo::free_ids) open spec fn sponsor_origin(actor: Option<SlotActor>) -> Option<(InstanceId, nat)> {
        if actor.is_some() {
            let sponsor = actor.unwrap();
            Some((sponsor.instance_id(), sponsor.key()))
        } else { None }
    }

    pub(in crate::pool::banked_lifo) open spec fn issued(
        self, actor: SlotActor, bit: IdLease, revision: bitmap_inventory::samples,
    ) -> bool {
        &&& self.actor() == actor && self.claim() == revision
        &&& self.occupation() == bit.occupation_id()
        &&& self.has_claim_right()
        &&& revision.value().change.is_some()
        &&& revision.value().change.unwrap().record_sponsor == Some((actor.instance_id(), actor.key()))
    }

    pub(in crate::pool::banked_lifo::free_ids::word) proof fn reserve(
        tracked actor: SlotActor, bit: IdLease, tracked sampled: bitmap_inventory::samples,
        tracked authority: bitmap_inventory::proposal_claims,
    ) -> (tracked loan: Self)
        requires
            Self::accepts(actor),
            sampled.instance_id() == bit.occupation_id().inventory,
            sampled.key() == bit.occupation_id().birth,
            sampled.value().valid(), sampled.value().occupations.get(bit.occupation_id().index) == Some(sampled.key()),
            sampled.value().change.is_some(),
            sampled.value().change.unwrap().record_sponsor == Some((actor.instance_id(), actor.key())),
            authority.instance_id() == bit.occupation_id().inventory && authority.key() == bit.occupation_id().birth,
            authority.value() == (bit.occupation_id().index, actor.instance_id(), actor.key()),
        ensures loan.issued(actor, bit, sampled),
    {
        Self { actor, occupation: bit.occupation_id(), claim: sampled, authority }
    }

    pub(in crate::pool::banked_lifo) open spec fn installed_occupation(
        occupation: OccupationId, head: &TaggedHead, cas: CohortCas, entered: ThreadView, returned: ThreadView,
    ) -> bool {
        &&& cas.roots.is_some()
        &&& {
            let (previous, next) = cas.roots.unwrap();
            let event = cas.event;
            &&& cas.before.loc() == head.cohort_loc() && cas.after.loc() == head.cohort_loc()
            &&& previous.instance_id() == head.record_log_id() && next.instance_id() == head.record_log_id()
            &&& next.value().publication.is_some()
            &&& next.value().publication.unwrap().binding.occupation == occupation
            &&& previous.key() == event.load_timestamp && next.key() == previous.key() + 1
            &&& previous.value().word != next.value().word
            &&& previous.value().view == event.load_message_view && next.value().view == event.store_message_view
            &&& event.success_order == AcqRel && event.failure_order == Some(Acquire) && event.weak == Some(false)
            &&& update_success(cas.before, cas.after, entered, returned,
                previous.value().word, next.value().word, AcqRel, event)
        }
    }

    pub(in crate::pool::banked_lifo) proof fn installed(
        tracked self, head: &TaggedHead, cas: CohortCas, entered: ThreadView, returned: ThreadView,
    ) -> (tracked actor: SlotActor)
        requires Self::installed_occupation(self.occupation(), head, cas, entered, returned),
        ensures actor == self.actor(),
    {
        self.actor
    }

    pub(in crate::pool::banked_lifo) proof fn transferred(
        tracked self, tracked handoff: &RejectedHandoff, registry: InstanceId,
        decrement: RecordDecrement, retained: RawRetainer,
    ) -> (tracked actor: SlotActor)
        requires
            covers_handoff(*handoff, registry, decrement, retained),
            decrement.subject.1.binding.occupation == self.occupation(),
        ensures actor == self.actor(),
    {
        self.actor
    }

    pub(in crate::pool::banked_lifo) proof fn retired(
        tracked self, ids: &FreeIds, returned: IdRelease, tracked revision: &bitmap_inventory::samples,
        invoked: ThreadView, finished: ThreadView,
    ) -> (tracked actor: SlotActor)
        requires
            returned.occupation == self.occupation(),
            ids.released_at_revision(self.occupation().index as usize, returned, *revision, invoked, finished),
        ensures actor == self.actor(),
            revision.value().changed_birth == Some(self.occupation().birth),
    {
        self.actor
    }
}

} // verus!
