// verus: proven
//! Proof state of the physical cohort sampler.

pub(in crate::pool::banked_lifo) mod census;
mod first_positions;
mod member_census;
pub(in crate::pool::banked_lifo) mod outstanding;
mod payment_history;
mod predecessors;
mod raw_lanes;
mod survivors;

use crate::pool::banked_lifo::tagged::cohort::verus::departure::{
    EpochDeparture, recover_departure,
};
use crate::pool::banked_lifo::tagged::cohort::verus::{
    CensusAnchor, cohort_valid, sampled_availability,
};
use crate::pool::banked_lifo::tagged::{CohortHeld, CohortState, TaggedHead, cohort_encoding};
use crate::pool::banked_lifo::trusted::debt_calls::DebtCommitted;
use crate::pool::banked_lifo::trusted::root_records::exact_debt;
use crate::pool::banked_lifo::trusted::slot_actor_roster::registered_roster;
use crate::pool::banked_lifo::trusted::{CohortRoots, HeldActors, SlotActor};
use crate::pool::banked_lifo::word::UNINITIALIZED;
use crate::pool::trusted::history::{contiguous, last_of};
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;

use census::{ActivePin, CensusSource, CohortCensus};

verus! {

impl TaggedHead {
    pub(in crate::pool::banked_lifo::tagged::cohort::sample) proof fn sample_departure(
        tracked &self, tracked state: &CohortHeld, tracked floor: Option<&CohortRoots::messages>,
        before: AtomicPointsTo<u64>, at: nat, returned: ThreadView,
    ) -> (tracked sampled: (CohortRoots::messages, Option<EpochDeparture>))
        requires
            self.wf(), cohort_valid(self.invariant@.constant(), (before, *state)),
            before.hist().is_max_timestamp(at),
            returned.contains(before.hist().thread_view(at)),
            floor.is_some() ==> floor.unwrap().instance_id() == self.record_log_id(),
        ensures
            sampled.0.instance_id() == self.record_log_id() && sampled.0.key() == at,
            sampled.0.value() == state.1.value().snapshot(before.hist().value(at), before.hist().thread_view(at)),
            floor.is_some() ==> {
                let lower = floor.unwrap();
                &&& lower.key() <= at
                &&& before.hist().get(lower.key()) == Some((lower.value().word, lower.value().view))
            },
            sampled.1.is_some() == (floor.is_some()
                && floor.unwrap().value().rooted_epoch(self.inline_registration()).is_some()
                && floor.unwrap().value().rooted_epoch(self.inline_registration())
                    != sampled.0.value().rooted_epoch(self.inline_registration())),
            sampled.1.is_some() ==> sampled.1.unwrap().witnessed(
                *floor.unwrap(), sampled.0, self.inline_registration(), before, returned),
    {
        broadcast use group_view_history;
        let key = self.invariant@.constant();
        let last = last_of(before, key.8);
        assert(before.hist().is_max_timestamp(last));
        assert(last == at);
        assert(contiguous(before.hist(), key.8, last));
        let tracked roots = self.record_roots.borrow();
        let tracked read = roots.read_message(at, &state.1);
        let tracked departure = if floor.is_some() {
            let tracked lower = floor.tracked_unwrap();
            roots.recorded_message(lower.key(), lower.value(), &state.1, lower);
            assert(before.hist().get(lower.key()) == Some((lower.value().word, lower.value().view)));
            let inline = self.inline_registration();
            let selected = lower.value().rooted_epoch(inline);
            if selected.is_some() && selected != read.value().rooted_epoch(inline) {
                assert(returned.contains(read.value().view));
                Some(recover_departure(roots, &state.1, lower, &read, inline, before, key.8, returned))
            } else {
                None
            }
        } else {
            None
        };
        (read, departure)
    }

    pub(in crate::pool::banked_lifo::tagged::cohort::sample) proof fn collect_census(
        &self, tracked source: CensusSource<'_>, tracked actors: HeldActors,
        state: CohortState, word: u64, tracked anchor: CensusAnchor, tracked debt: &Option<DebtCommitted>,
        tracked debt_credit: OpenInvariantCredit, tracked actor_credit: OpenInvariantCredit,
        tracked record_credit: OpenInvariantCredit, tracked epoch_credit: OpenInvariantCredit,
        tracked backing_credit: OpenInvariantCredit,
        tracked applicant: Option<SlotActor>, tracked pin: Option<ActivePin<'_>>,
    ) -> (tracked sampled: (HeldActors, CohortCensus, Option<SlotActor>))
        requires
            self.wf(),
            source.allows_pin(pin, self.actor_registration().0),
            pin.is_some() ==> pin.unwrap().0.namespace() != self.namespace(),
            applicant.is_some() ==> applicant.unwrap().instance_id() == self.actor_registration().0
                && applicant.unwrap().value().can_sponsor_record(),
            source.registered(self.record_registry(), self.registered_epochs(), self.actor_registration().0,
                self.capacity(), self.namespace(), self.backing_id(), self.debt_id()),
            cohort_valid(self.invariant@.constant(), state),
            state.0.hist().is_max_timestamp(anchor.root().key()),
            state.0.hist().value(anchor.root().key()) == word && word != UNINITIALIZED,
            actors.0.id() == actors.1.instance_id() && actors.1.roster().is_some(),
            actors.1.covers(self.backing_id(), self.actor_registration().1, anchor.root().value().identity, anchor.root().value().publication),
            {
                let held = actors.1.roster().unwrap();
                &&& held.0.id() == self.actor_registration().0 && held.0.capacity() == self.capacity()
                &&& registered_roster(held.0, self.actor_registration().1, self.history_id(), held.1, held.2)
                &&& state.1.0.0.value().is_some()
                &&& held.1.dom().len() == state.1.0.0.value().unwrap().unreserved()
            },
            exact_debt(*debt, anchor.root().value(), self.debt_id()),
        ensures
            sampled.2 == applicant, applicant.is_some() ==> sampled.1.requester_free(applicant.unwrap(), self.capacity()),
            sampled.0.0 == actors.0 && sampled.0.1.instance_id() == actors.1.instance_id(),
            sampled.0.1 == actors.1,
            {
                let encoding = cohort_encoding(self.capacity());
                let head = (self.actor_registration().0, self.actor_registration().1, self.history_id());
                exists|pair: (u32, usize)| encoding.valid(pair.0, pair.1)
                    && #[trigger] encoding.word(pair.0, pair.1) == word
                    && sampled.1.at(source, head, self.capacity(), pair.0, anchor.root())
            },
            sampled.1.observes_pin(pin),
            sampled.1.ready_to_allocate() ==> sampled.1.witnessed_roles(self.capacity()),
        opens_invariants source.pin_spaces(pin)
    {
        let pair = sampled_availability(self.invariant@.constant(), state, word, anchor.root().key());
        let head = (self.actor_registration().0, self.actor_registration().1, self.history_id());
        let tracked (storage, mut roster) = actors;
        let tracked commit = if debt.is_some() { Some(debt.tracked_borrow()) } else { None };
        let tracked census = source.sample(&storage, &mut roster, head, self.capacity(), pair.0, anchor,
            commit, debt_credit, actor_credit, record_credit, epoch_credit, backing_credit, applicant, pin);
        ((storage, roster), census.0, census.1)
    }
}

} // verus!
