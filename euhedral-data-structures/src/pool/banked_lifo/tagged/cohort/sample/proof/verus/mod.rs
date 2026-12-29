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

use crate::pool::banked_lifo::banks::selectors::changes;
use crate::pool::banked_lifo::cohort_admission::progress::{covers, edits_to, same_selector};
use crate::pool::banked_lifo::cohort_admission::{AdmissionLoss, recorded_losses};
use crate::pool::banked_lifo::tagged::cohort::verus::departure::{
    EpochDeparture, recover_departure,
};
use crate::pool::banked_lifo::tagged::cohort::verus::{
    CensusAnchor, cohort_valid, sampled_availability,
};
use crate::pool::banked_lifo::tagged::{CohortHeld, CohortState, TaggedHead, cohort_encoding};
use crate::pool::banked_lifo::trusted::debt_calls::DebtCommitted;
use crate::pool::banked_lifo::trusted::root_records::{CohortMessage, CohortSample, exact_debt};
use crate::pool::banked_lifo::trusted::slot_actor_roster::registered_roster;
use crate::pool::banked_lifo::trusted::slot_actors::{
    HeadRoster, RosterAccess, TransferCounts, slot_actors,
};
use crate::pool::banked_lifo::trusted::{CohortRoots, HeldActors, SlotActor};
use crate::pool::banked_lifo::word::UNINITIALIZED;
use crate::pool::trusted::history::{contiguous, last_of};
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, group_view_history, load_timestamp_in_view,
};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;

use census::{ActivePin, CensusSource, CohortCensus};

verus! {

/// Every comparison that changes the logical root changes the physical
/// word at the same timestamp. Reusing a position cannot hide a change.
proof fn count_root_changes(
    point: AtomicPointsTo<u64>, log: Map<nat, CohortMessage>, first: nat, last: nat, at: nat,
)
    requires
        at <= last, covers(log, first, last),
        forall|i: nat| #[trigger] log.dom().contains(i) ==> log[i].word == point.hist().value(i),
        forall|i: nat| first < i <= last && #[trigger] log[i].word == log[(i-1) as nat].word
            ==> same_selector(log[(i-1) as nat], log[i]),
    ensures edits_to(log, at) == changes(point.hist(), first, at).len(),
    decreases at,
{
    let current = changes(point.hist(), first, at);
    if at <= first { assert(current =~= Set::empty()); }
    if at > 0 {
        let prior = (at - 1) as nat;
        count_root_changes(point, log, first, last, prior);
        let old = changes(point.hist(), first, prior);
        if at <= first {
            assert(!log.dom().contains(prior));
            assert(old =~= Set::empty());
        } else {
            assert(log.dom().contains(prior) && log.dom().contains(at));
            if log[prior].word == log[at].word {
                assert(same_selector(log[prior], log[at]));
                assert(current =~= old);
            } else {
                assert(!old.contains(at));
                assert(current =~= old.insert(at));
            }
        }
    }
}

/// A later comparison on the same head cannot read an earlier record
/// than the one stored by the initial sample. Other callers may install
/// records between the two observations.
impl CohortSample {
    pub(in crate::pool::banked_lifo) proof fn before_validation(
        &self, point: AtomicPointsTo<u64>, sampled: ThreadView,
        entered: ThreadView, returned: ThreadView, stamp: nat,
    )
        requires
            self.after.loc() == point.loc(),
            self.after.get_timestamp(sampled).is_some(),
            self.after.get_timestamp(sampled).unwrap() >= self.stored.key(),
            entered.contains(sampled),
            load_timestamp_in_view(point, entered, returned, stamp),
        ensures self.stored.key() <= stamp,
    {
        self.after.get_timestamp_monotonic(entered, sampled);
        self.after.get_timestamp_loc(point, entered);
    }
}

impl TaggedHead {
    pub(in crate::pool::banked_lifo::tagged::cohort::sample) proof fn private_count(
        tracked &self, tracked access: &RosterAccess, tracked ticket: &HeadRoster,
        state: CohortState, word: u64, at: nat,
    )
        requires
            self.wf(), cohort_valid(self.invariant@.constant(), state),
            state.0.hist().is_max_timestamp(at), state.0.hist().value(at) == word, word != UNINITIALIZED,
            access.valid(), access.private(), access.id() == self.actor_registration().0,
            ticket.instance_id() == access.id(), ticket.key() == self.actor_registration().1,
            ticket.value().members.len() == state.1.0.0.value().unwrap().unreserved(),
        ensures
            forall|count: u32, id: usize| cohort_encoding(self.capacity()).valid(count, id)
                && #[trigger] cohort_encoding(self.capacity()).word(count, id) == word
                ==> access.count(self.actor_registration().1) == count,
            forall|id: usize| cohort_encoding(self.capacity()).valid(0, id)
                && #[trigger] cohort_encoding(self.capacity()).word(0, id) == word
                ==> access.count(self.actor_registration().1) == 0,
    {
        let encoding = cohort_encoding(self.capacity());
        let pair = sampled_availability(self.invariant@.constant(), state, word, at);
        access.observe_count(self.actor_registration().1, ticket);
        assert forall|count: u32, id: usize| encoding.valid(count, id)
            && #[trigger] encoding.word(count, id) == word
            implies access.count(self.actor_registration().1) == count by {
            encoding.same_word((count, id), pair);
        }
        if pair.0 == 0 {
            assert(ticket.value().members.is_empty());
            access.observe_empty(self.actor_registration().1, ticket);
        }
    }

    proof fn check_loss_endpoints(
        tracked &self, point: AtomicPointsTo<u64>, tracked state: &CohortHeld,
        tracked losses: &Map<nat, AdmissionLoss>, remaining: Set<nat>,
    )
        requires
            self.wf(), cohort_valid(self.invariant@.constant(), (point, *state)),
            remaining.subset_of(losses.dom()),
            forall|i: nat| #[trigger] losses.dom().contains(i) ==>
                losses[i].0.instance_id() == self.record_log_id()
                && losses[i].1.instance_id() == self.record_log_id(),
        ensures
            forall|i: nat| #[trigger] remaining.contains(i) ==> {
                let (a, b, _, _) = losses[i];
                let log = state.1.value().messages;
                &&& log.get(a.key()) == Some(a.value())
                &&& log.get(b.key()) == Some(b.value())
                &&& forall|at: nat| a.key() <= at <= b.key() ==> #[trigger] log.dom().contains(at)
            },
        decreases remaining.len(),
    {
        if !remaining.is_empty() {
            let i = remaining.choose();
            assert(losses.dom().contains(i));
            let tracked endpoints = losses.tracked_borrow(i);
            let tracked a = &endpoints.0;
            let tracked b = &endpoints.1;
            let tracked roots = self.record_roots.borrow();
            roots.recorded_message(a.key(), a.value(), &state.1, a);
            roots.recorded_message(b.key(), b.value(), &state.1, b);
            let key = self.invariant@.constant();
            let last = last_of(point, key.8);
            assert(point.hist().contains_timestamp(a.key()));
            assert(point.hist().contains_timestamp(b.key()));
            assert(key.8 <= a.key() && b.key() <= last);
            let log = state.1.value().messages;
            assert forall|at: nat| a.key() <= at <= b.key() implies #[trigger] log.dom().contains(at) by {
                assert(point.hist().contains_timestamp(at));
            }
            let rest = remaining.remove(i);
            self.check_loss_endpoints(point, state, losses, rest);
            assert forall|j: nat| #[trigger] remaining.contains(j) implies {
                let (x, y, _, _) = losses[j];
                &&& log.get(x.key()) == Some(x.value())
                &&& log.get(y.key()) == Some(y.value())
                &&& forall|at: nat| x.key() <= at <= y.key() ==> #[trigger] log.dom().contains(at)
            } by {
                if j != i { assert(rest.contains(j)); }
            }
        }
    }

    /// Read the actual selector timeline once for this prefix. Both
    /// endpoints come from the same head's persistent message ledger.
    pub(in crate::pool::banked_lifo) proof fn record_losses(
        tracked &self, tracked losses: &Map<nat, AdmissionLoss>, tracked credit: OpenInvariantCredit,
    ) -> (tracked pair: (Ghost<(Map<nat, CohortMessage>, nat, TransferCounts)>, slot_actors::observations))
        requires
            self.wf(),
            forall|i: nat| #[trigger] losses.dom().contains(i) ==>
                losses[i].0.instance_id() == self.record_log_id()
                && losses[i].1.instance_id() == self.record_log_id(),
        ensures
            pair.1.instance_id() == self.actor_registration().0,
            pair.1.element().0.len() == pair.0@.2.entered,
            pair.1.element().3 * (self.capacity() as nat) == pair.0@.2.startup,
            recorded_losses(*losses, pair.0@.0),
            forall|i: nat| #[trigger] pair.0@.0.dom().contains(i) ==> i <= pair.0@.1,
            pair.0@.2.bounded(), pair.0@.2.startup <= self.capacity() as nat,
            edits_to(pair.0@.0, pair.0@.1) <= self.capacity() as nat + 1 + 2 * (pair.0@.2.published + pair.0@.2.withdrawn),
        opens_invariants [self.namespace()]
    {
        let tracked invariant = self.invariant.borrow();
        let ghost result;
        let ghost through;
        let ghost counts;
        let tracked observed;
        open_atomic_invariant_in_proof!(credit => invariant.inner() => contents => {
            let tracked ((tagged, (point, held)), actors) = contents;
            self.check_loss_endpoints(point, &held, losses, losses.dom());
            result = held.1.value().messages;
            let first = self.invariant@.constant().8;
            let last = last_of(point, first);
            assert(crate::pool::banked_lifo::cohort_admission::progress::covers(result, first, last)) by {
                assert forall|at: nat| #[trigger] result.dom().contains(at) <==> first <= at <= last by {
                    assert(point.hist().contains_timestamp(at) == (first <= at <= last));
                }
            }
            let tracked roster = actors.0.read(&actors.1);
            observed = roster.0.at_retry(&roster.2);
            counts = observed.totals(roster.0);
            through = last;
            assert forall|i: nat| #[trigger] result.dom().contains(i) implies
                result[i].word == point.hist().value(i) by {
                assert(point.hist().contains_timestamp(i));
            }
            assert forall|i: nat| first < i <= last && #[trigger] result[i].word == result[(i-1) as nat].word
                implies same_selector(result[(i-1) as nat], result[i]) by {
                assert(result.dom().contains(i));
                assert(result.dom().contains((i-1) as nat));
            }
            count_root_changes(point, result, first, last, last);
            contents = ((tagged, (point, held)), actors);
        });
        (Ghost((result, through, counts)), observed)
    }


    pub(in crate::pool::banked_lifo::tagged::cohort::sample) proof fn sample_departure(
        tracked &self, tracked state: &CohortHeld, tracked floor: Option<&CohortRoots::messages>, tracked prior: Option<&CohortRoots::messages>,
        before: AtomicPointsTo<u64>, at: nat, returned: ThreadView,
    ) -> (tracked sampled: (CohortRoots::messages, Option<EpochDeparture>))
        requires
            self.wf(), cohort_valid(self.invariant@.constant(), (before, *state)),
            before.hist().is_max_timestamp(at),
            returned.contains(before.hist().thread_view(at)),
            floor.is_some() ==> floor.unwrap().instance_id() == self.record_log_id(),
            prior.is_some() ==> prior.unwrap().instance_id() == self.record_log_id(),
        ensures
            prior.is_some() ==> prior.unwrap().key() <= at,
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
        if prior.is_some() {
            let tracked lower = prior.tracked_unwrap();
            roots.recorded_message(lower.key(), lower.value(), &state.1, lower);
            assert(before.hist().get(lower.key()) == Some((lower.value().word, lower.value().view)));
        }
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
