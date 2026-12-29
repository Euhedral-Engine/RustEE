// verus: proven
//! Physical cohort observations and live record revalidation.

#[cfg(verus_keep_ghost)]
use super::super::super::references::{ReferenceCount, reference_state};
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::backings::{BackingInvariant, BackingPred};
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::create_open_invariant_credit;
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::refs_history::PinUpdate;
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::root_records::{
    CohortCas, CohortSample, RootDependency, RootPinSource, RootZeroProgress, debt_on_head,
    exact_debt, registered_epoch, registered_publication,
};
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::slot_actors::RosterAccess;
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::tags::CohortReady;
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::{
    CohortRoots, CountWrites, EpochRegistration, RefModel, SlotActor,
};
#[cfg(verus_keep_ghost)]
use super::super::super::word::UNINITIALIZED;
use super::super::TaggedHead;
#[cfg(verus_keep_ghost)]
use super::super::{CohortHeld, cohort_encoding};
#[cfg(verus_keep_ghost)]
use super::verus::{CensusAnchor, advance_cohort, cohort_valid, sampled_availability};
#[cfg(verus_keep_ghost)]
use crate::pool::trusted::history::last_of;
use core::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::*;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant;
#[cfg(verus_keep_ghost)]
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod proof;
#[cfg(verus_keep_ghost)]
use census::{ActivePin, CensusSource, CohortCensus};
#[cfg(verus_keep_ghost)]
pub(in crate::pool::banked_lifo) use proof::census;

verus! {

broadcast use group_view_history;

impl TaggedHead {
    /// A failed comparison observed a different head after the sample's own store.
    pub(in crate::pool::banked_lifo) proof fn retry_observed_progress(
        tracked &self, tracked sample: &CohortSample, tracked comparison: &CohortCas,
        sampled: ThreadView, entered: ThreadView, returned: ThreadView,
    )
        requires
            self.wf(),
            sample.after.loc() == self.cohort_loc(), comparison.before.loc() == self.cohort_loc(),
            sample.stored.instance_id() == self.record_log_id(),
            sample.stored.key() == sample.event.load_timestamp + 1,
            sample.after.get_timestamp(sampled).is_some(),
            sample.after.get_timestamp(sampled).unwrap() >= sample.stored.key(),
            entered.contains(sampled), comparison.failed.is_some(),
            {
                let failed = comparison.failed.unwrap();
                &&& failed.instance_id() == self.record_log_id()
                &&& failed.key() == comparison.event.load_timestamp
                &&& failed.value().word != sample.stored.value().word
                &&& update_fail(comparison.before, comparison.after, entered, returned,
                    failed.value().word, Ordering::Acquire, comparison.event)
            },
        ensures
            sample.event.load_timestamp + 1 < comparison.event.load_timestamp,
    {
        let tracked failed = comparison.failed.tracked_borrow();
        self.later_conflicting_root(sample, failed, comparison.before, sampled, entered, returned);
    }

    pub(in crate::pool::banked_lifo) proof fn later_conflicting_root(
        tracked &self, tracked sample: &CohortSample, tracked read: &CohortRoots::messages,
        point: AtomicPointsTo<u64>, sampled: ThreadView, entered: ThreadView, returned: ThreadView,
    )
        requires
            self.wf(),
            sample.after.loc() == self.cohort_loc(), point.loc() == self.cohort_loc(),
            sample.stored.instance_id() == self.record_log_id(), read.instance_id() == self.record_log_id(),
            sample.after.get_timestamp(sampled).is_some(),
            sample.after.get_timestamp(sampled).unwrap() >= sample.stored.key(),
            entered.contains(sampled),
            load_timestamp_in_view(point, entered, returned, read.key()),
            sample.stored.value().word != read.value().word,
        ensures sample.stored.key() < read.key(),
    {
        sample.after.get_timestamp_monotonic(entered, sampled);
        sample.after.get_timestamp_loc(point, entered);
        if sample.stored.key() == read.key() {
            self.record_roots.borrow().agree_message(
                read.key(), sample.stored.value(), read.value(), &sample.stored, read,
            );
        }
    }

    /// Sample the allocator after any predecessor settlement. The sampled
    /// head is from the same instant as all of the charged positions.
    pub(in crate::pool::banked_lifo) proof fn allocation_census(
        tracked &self, tracked source: CensusSource<'_>, tracked earlier: &CohortRoots::messages,
        tracked applicant: SlotActor, tracked pin: Option<ActivePin<'_>>,
        tracked root_credit: OpenInvariantCredit, tracked debt_credit: OpenInvariantCredit,
        tracked actor_credit: OpenInvariantCredit, tracked record_credit: OpenInvariantCredit,
        tracked epoch_credit: OpenInvariantCredit, tracked backing_credit: OpenInvariantCredit,
    ) -> (tracked snapshot: (CohortRoots::messages, CohortCensus, SlotActor))
        requires
            self.wf(),
            earlier.instance_id() == self.record_log_id(), earlier.value().word != UNINITIALIZED,
            source.allows_pin(pin, self.actor_registration().0),
            pin.is_some() ==> pin.unwrap().0.namespace() != self.namespace(),
            applicant.instance_id() == self.actor_registration().0, applicant.value().can_sponsor_record(),
            source.registered(self.record_registry(), self.registered_epochs(), self.actor_registration().0,
                self.capacity(), self.namespace(), self.backing_id(), self.debt_id()),
        ensures
            snapshot.0.instance_id() == self.record_log_id(),
            snapshot.2 == applicant, snapshot.1.requester_free(applicant, self.capacity()),
            earlier.key() <= snapshot.0.key(),
            earlier.key() == snapshot.0.key() ==> earlier.value() == snapshot.0.value(),
            snapshot.0.value().word != UNINITIALIZED,
            snapshot.0.value().describes_debt(self.cohort_loc()),
            {
                let encoding = cohort_encoding(self.capacity());
                let head = (self.actor_registration().0, self.actor_registration().1, self.history_id());
                exists|pair: (u32, usize)| encoding.valid(pair.0, pair.1)
                    && #[trigger] encoding.word(pair.0, pair.1) == snapshot.0.value().word
                    && snapshot.1.at(source, head, self.capacity(), pair.0, snapshot.0)
            },
            snapshot.1.observes_pin(pin),
            snapshot.1.ready_to_allocate() ==> snapshot.1.witnessed_roles(self.capacity()),
        opens_invariants iset![self.namespace()].union(source.pin_spaces(pin))
    {
        let tracked invariant = self.invariant.borrow();
        let tracked roots = self.record_roots.borrow();
        let tracked snapshot;
        open_atomic_invariant_in_proof!(root_credit => invariant.inner() => contents => {
            let tracked ((tagged, (point, held)), actors) = contents;
            let key = invariant.constant();
            let last = last_of(point, key.8);
            let word = point.hist().value(last);
            let tracked records = &held.1;
            roots.recorded_message(earlier.key(), earlier.value(), records, earlier);
            assert(point.hist().contains_timestamp(earlier.key()));
            assert(point.hist().value(earlier.key()) != UNINITIALIZED);
            assert(held.0.1.value().is_some());
            assert(point.hist().is_max_timestamp(last));
            let tracked later = roots.read_message(last, records);
            if earlier.key() == last {
                roots.agree_message(last, earlier.value(), later.value(), earlier, &later);
            }
            let tracked debt = roots.read_debt(records, &later);
            let tracked anchor = CensusAnchor::current(key, (point, held), &later);
            let tracked (restored, sampled, returned) = self.collect_census(
                source, actors, (point, held), word, anchor, &debt,
                debt_credit, actor_credit, record_credit, epoch_credit, backing_credit, Some(applicant), pin,
            );
            snapshot = (later, sampled, returned.tracked_unwrap());
            contents = ((tagged, (point, held)), restored);
        });
        snapshot
    }

    pub(in crate::pool::banked_lifo) proof fn zero_requires_root_change(
        tracked &self, tracked source: &RootPinSource, zero: PinUpdate,
        tracked count: &ReferenceCount, tracked ledger: &RefModel::state, tracked writes: &CountWrites,
        tracked root_credit: OpenInvariantCredit, tracked backing_credit: OpenInvariantCredit,
    ) -> (tracked evidence: RootZeroProgress)
        requires
            source.head == self, source.ready(count, zero.entered), zero.sampled(count.loc(), 0),
            reference_state((count.key(), count.backing_id(), count.history_id(), count.slot_catalog(), count.epoch_ids()),
                (zero.before, (*ledger, *writes))),
        ensures evidence.zero == zero,
            evidence.conflicts(*source.initial, count, self.cohort_loc()),
        opens_invariants [self.namespace(), source.backing.namespace()]
    {
        let tracked initial = source.initial;
        let tracked backing = source.backing;
        let pair = source.pair;
        let tracked evidence;
        let tracked invariant = self.invariant.borrow();
        let tracked roots = self.record_roots.borrow();
        open_atomic_invariant_in_proof!(root_credit => invariant.inner() => contents => {
            let tracked ((_, (point, (_, records))), _) = &contents;
            let key = invariant.constant();
            let last = last_of(*point, key.8);
            let word = point.hist().value(last);
            let published_view = point.hist().thread_view(last);
            let row = records.value();
            assert(point.hist().contains_timestamp(last));
            assert(row.messages.dom().contains(last));
            roots.recorded_message(initial.stored.key(), initial.stored.value(), records, &initial.stored);
            assert(point.hist().contains_timestamp(initial.stored.key()));
            let tracked later = roots.read_message(last, records);
            assert(initial.stored.key() <= last);
            if later.value().word == initial.stored.value().word
                && later.value().identity == initial.stored.value().identity
                && later.value().publication == initial.stored.value().publication {
                let encoding = cohort_encoding(self.capacity());
                let publication = row.publication().unwrap();
                let birth = row.root.unwrap().1;
                row.recover_budget(encoding, word, pair, published_view);
                let tracked budget = roots.live_budget(row.budget.unwrap(), records);
                open_atomic_invariant_in_proof!(backing_credit => backing.inner() => registered => {
                    BackingPred::opened(backing.constant(), &registered);
                    let tracked (live, Ghost(amount)) =
                        budget.live(&registered, publication, birth, self.backing_id(), pair.0, published_view);
                    count.exclude_visible_live_zero(ledger, writes, live, amount, published_view,
                        zero.before, zero.after, zero.event, zero.entered, zero.returned);
                });
            }
            if initial.stored.key() == last {
                roots.agree_message(last, initial.stored.value(), later.value(), &initial.stored, &later);
            }
            evidence = RootZeroProgress { later, root: *point, zero };
        });
        evidence
    }

    proof fn confirm_sample_pin(
        tracked &self, point: AtomicPointsTo<u64>, tracked state: &CohortHeld,
        word: u64, step: UpdateData, expected: (u32, usize), entered: ThreadView, viewed: ThreadView,
        tracked pin: RootDependency<'_>, tracked backing: &BackingInvariant,
        tracked backing_credit: OpenInvariantCredit, tracked pin_credit: OpenInvariantCredit,
    )
        requires
            self.wf(), word != UNINITIALIZED, cohort_valid(self.invariant@.constant(), (point, *state)),
            point.hist().is_max_timestamp(step.load_timestamp + 1),
            point.hist().get(step.load_timestamp + 1) == Some((word, step.store_message_view)),
            viewed.contains(entered), viewed.contains(step.store_message_view),
            cohort_encoding(self.capacity()).valid(expected.0, expected.1),
            cohort_encoding(self.capacity()).record_id(expected.1),
            word == cohort_encoding(self.capacity()).word(expected.0, expected.1),
            backing.constant().1 == self.backing_id(),
            backing.namespace() != self.namespace(),
            pin.count.namespace() != self.namespace() && pin.count.namespace() != backing.namespace(),
            pin.count.backing_id() == self.backing_id(), pin.for_backing(self.backing_id()),
            self.registered_records().dom().contains(expected.1 as nat),
            self.registered_records()[expected.1 as nat] == pin.count.key(),
            pin.acquired(self.record_registry(), expected.1, entered),
        ensures
            state.1.value().publication() == Some(pin.snapshot().unwrap().publication.value()),
            state.1.value().root == Some((pin.snapshot().unwrap().publication.instance_id(), pin.snapshot().unwrap().birth)),
            pin.snapshot().unwrap().acquired(pin.count, viewed, pin.amount),
        opens_invariants [backing.namespace(), pin.count.namespace()]
    {
        let key = self.invariant@.constant();
        let encoding = cohort_encoding(self.capacity());
        let row = state.1.value();
        let last = last_of(point, key.8);
        assert(point.hist().is_max_timestamp(last));
        assert(last == step.load_timestamp + 1);
        row.recover_match(encoding, self.record_registry(), word, expected);
        row.recover_budget(encoding, word, expected, step.store_message_view);
        let tracked budget = self.record_roots.borrow().live_budget(row.budget.unwrap(), &state.1);
        let publication = row.publication().unwrap();
        let birth = row.root.unwrap().1;
        open_atomic_invariant_in_proof!(backing_credit => backing.inner() => registered => {
            BackingPred::opened(backing.constant(), &registered);
            let tracked (units, Ghost(amount)) =
                budget.live(&registered, publication, birth, key.13, expected.0, step.store_message_view);
            let tracked selected = pin.borrow_units(&registered, self.backing_id());
            pin.count.agree_live(units, selected, pin_credit, viewed, (step.store_message_view, entered), amount, pin.amount);
            assert(publication == pin.snapshot().unwrap().publication.value());
        });
    }
}

} // verus!

#[verus_verify]
impl TaggedHead {
    #[inline]
    #[verus_spec(word =>
        with Tracked(vs): Tracked<&mut ViewSeen> -> ready: Tracked<Option<CohortReady>>
        requires self.wf(),
        ensures
            final(vs)@.contains(old(vs)@),
            word == UNINITIALIZED || cohort_encoding(self.capacity()).valid_word(word),
            ready@.is_some() == (word != UNINITIALIZED),
            ready@.is_some() ==> ready@.unwrap().instance_id() == self.history_id(),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(in crate::pool::banked_lifo) fn read_cohort(&self) -> u64 {
        proof_decl! { let tracked ready; }
        let word = verus_exec_expr! {{
            let result;
            open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                let tracked ((_, (point, ((_, started), _))), _) = &contents;
                let (word, Ghost(event)) = self.cohort.load(Ordering::Acquire, Tracked(vs), Tracked(point));
                result = word;
                proof {
                    if word == UNINITIALIZED {
                        ready = None;
                    } else {
                        assert(point.hist().contains_timestamp(event.timestamp));
                        assert(point.hist().value(event.timestamp) == word);
                        ready = Some(self.stamp_log.borrow().observe_cohort(started.value().unwrap(), started));
                    }
                }
            });
            result
        }};
        proof_with! { |= Tracked(ready) }
        word
    }

    #[inline]
    #[verus_spec(word =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&CohortReady>,
            Tracked(floor): Tracked<Option<&CohortRoots::messages>>,
            Tracked(recheck): Tracked<Option<(&BackingInvariant, RootDependency<'_>)>>,
            Ghost(expected): Ghost<(u32, usize)>, Tracked(census): Tracked<Option<CensusSource<'_>>>,
            Tracked(access): Tracked<Option<&RosterAccess>>, Tracked(prior): Tracked<Option<&CohortRoots::messages>>
            -> evidence: Tracked<CohortSample>
        requires self.wf(), ready.instance_id() == self.history_id(),
            access.is_some() ==> access.unwrap().valid() && access.unwrap().id() == self.actor_registration().0,
            floor.is_some() ==> floor.unwrap().instance_id() == self.record_log_id(),
            prior.is_some() ==> prior.unwrap().instance_id() == self.record_log_id(),
            census.is_some() ==> {
                &&& recheck.is_none()
                &&& census.unwrap().authority_visible(old(vs)@)
                &&& census.unwrap().registered(self.record_registry(), self.registered_epochs(),
                    self.actor_registration().0, self.capacity(), self.namespace(), self.backing_id(), self.debt_id())
            },
            recheck.is_some() ==> {
                let (backing, pin) = recheck.unwrap();
                let encoding = cohort_encoding(self.capacity());
                &&& encoding.valid(expected.0, expected.1) && encoding.record_id(expected.1)
                &&& backing.constant().1 == self.backing_id()
                &&& backing.namespace() != self.namespace()
                &&& pin.count.namespace() != self.namespace() && pin.count.namespace() != backing.namespace()
                &&& pin.count.backing_id() == self.backing_id() && pin.for_backing(self.backing_id())
                &&& self.registered_records().dom().contains(expected.1 as nat)
                &&& self.registered_records()[expected.1 as nat] == pin.count.key()
                &&& pin.acquired(self.record_registry(), expected.1, old(vs)@)
            },
        ensures
            recheck.is_some() && word == cohort_encoding(self.capacity()).word(expected.0, expected.1) ==> {
                let pin = recheck.unwrap().1;
                &&& evidence@.message.value().identity == Some((pin.snapshot().unwrap().publication.instance_id(), pin.snapshot().unwrap().birth))
                &&& evidence@.message.value().publication == Some(pin.snapshot().unwrap().publication.value())
                &&& pin.snapshot().unwrap().acquired(pin.count, final(vs)@, pin.amount)
            },
            evidence@.census.is_some() == census.is_some(),
            census.is_some() ==> {
                let encoding = cohort_encoding(self.capacity());
                let head = (self.actor_registration().0, self.actor_registration().1, self.history_id());
                exists|pair: (u32, usize)| encoding.valid(pair.0, pair.1)
                    && #[trigger] encoding.word(pair.0, pair.1) == word
                    && evidence@.census.unwrap().at(census.unwrap(), head, self.capacity(),
                        pair.0, evidence@.stored)
            },
            evidence@.departed.is_some() == (floor.is_some()
                && floor.unwrap().value().rooted_epoch(self.inline_registration()).is_some()
                && floor.unwrap().value().rooted_epoch(self.inline_registration())
                    != evidence@.message.value().rooted_epoch(self.inline_registration())),
            evidence@.departed.is_some() ==> evidence@.departed.unwrap().witnessed(
                *floor.unwrap(), evidence@.message, self.inline_registration(), evidence@.before, final(vs)@),
            evidence@.message.instance_id() == self.record_log_id(),
            evidence@.message.key() == evidence@.event.load_timestamp,
            evidence@.stored.instance_id() == self.record_log_id(),
            evidence@.stored.key() == evidence@.event.load_timestamp + 1,
            prior.is_some() ==> prior.unwrap().key() < evidence@.stored.key(),
            floor.is_some() ==> {
                let preceding = floor.unwrap();
                &&& preceding.key() <= evidence@.message.key()
                &&& preceding.key() < evidence@.stored.key()
                &&& evidence@.before.hist().get(preceding.key())
                    == Some((preceding.value().word, preceding.value().view))
            },
            evidence@.stored.value().word == word,
            evidence@.stored.value().identity == evidence@.message.value().identity,
            evidence@.stored.value().publication == evidence@.message.value().publication,
            evidence@.stored.value().debt == evidence@.message.value().debt,
            evidence@.stored.value().view == evidence@.event.store_message_view,
            evidence@.after.get_timestamp(final(vs)@).is_some(),
            evidence@.after.get_timestamp(final(vs)@).unwrap() >= evidence@.stored.key(),
            evidence@.message.value().view == evidence@.event.load_message_view,
            evidence@.message.value().word == word,
            evidence@.message.value().decoded(cohort_encoding(self.capacity()), self.record_registry()),
            evidence@.message.value().decoded_tip(cohort_encoding(self.capacity()), (self.directory(), self.capacity())),
            evidence@.message.value().decoded_closure(cohort_encoding(self.capacity()), self.inline_registration()),
            evidence@.message.value().publication.is_some() ==> {
                let publication = evidence@.message.value().publication.unwrap();
                &&& registered_publication(publication, self.registered_records())
                &&& registered_epoch(publication, self.registered_epochs(), self.inline_registration())
                &&& EpochRegistration::described_by(publication)
            },
            final(vs)@.contains(evidence@.message.value().view),
            evidence@.message.value().describes_debt(self.cohort_loc()),
            exact_debt(evidence@.debt, evidence@.message.value(), self.debt_id()),
            evidence@.debt.is_some() ==> debt_on_head(evidence@.debt.unwrap().value(),
                cohort_encoding(self.capacity()), self.registered_records(), self.backing_id(),
                self.registered_epochs(), self.inline_registration()),
            word != UNINITIALIZED && cohort_encoding(self.capacity()).valid_word(word),
            evidence@.before.loc() == self.cohort_loc(),
            evidence@.after.loc() == self.cohort_loc(),
            evidence@.event.success_order == Ordering::Acquire,
            evidence@.event.failure_order.is_none(), evidence@.event.weak.is_none(),
            evidence@.before.hist().is_max_timestamp(evidence@.event.load_timestamp),
            evidence@.after.hist().is_max_timestamp(evidence@.event.load_timestamp + 1),
            update_success(evidence@.before, evidence@.after, old(vs)@, final(vs)@, word, word, Ordering::Acquire, evidence@.event),
            access.is_some() && access.unwrap().private() ==> forall|count: u32, id: usize|
                cohort_encoding(self.capacity()).valid(count, id)
                && #[trigger] cohort_encoding(self.capacity()).word(count, id) == word
                ==> access.unwrap().count(self.actor_registration().1) == count,
            access.is_some() && access.unwrap().private() ==> forall|id: usize|
                cohort_encoding(self.capacity()).valid(0, id)
                && #[trigger] cohort_encoding(self.capacity()).word(0, id) == word
                ==> access.unwrap().count(self.actor_registration().1) == 0,
            final(vs)@.contains(old(vs)@),
        opens_invariants iset![self.namespace(),
            if recheck.is_some() { recheck.unwrap().0.namespace() } else { self.namespace() },
            if recheck.is_some() { recheck.unwrap().1.count.namespace() } else { self.namespace() }]
            .union(if census.is_some() { census.unwrap().namespaces() } else { iset![] })
        no_unwind
    )]
    pub(in crate::pool::banked_lifo) fn current(&self) -> u64 {
        proof_decl! { let tracked evidence; }
        let word = {
            proof_with! { Tracked(vs), Tracked(ready), Tracked(floor), Tracked(recheck), Ghost(expected), Tracked(census), Tracked(access), Tracked(prior) => Tracked(evidence) }
            self.sample_cohort(Ordering::Acquire)
        };
        proof_with! { |= Tracked(evidence) }
        word
    }
}

impl TaggedHead {
    #[inline]
    #[verus_verify(rlimit(20))]
    #[verus_spec(word =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&CohortReady>,
            Tracked(floor): Tracked<Option<&CohortRoots::messages>>,
            Tracked(recheck): Tracked<Option<(&BackingInvariant, RootDependency<'_>)>>,
            Ghost(expected): Ghost<(u32, usize)>, Tracked(census): Tracked<Option<CensusSource<'_>>>,
            Tracked(access): Tracked<Option<&RosterAccess>>, Tracked(prior): Tracked<Option<&CohortRoots::messages>>
            -> evidence: Tracked<CohortSample>
        requires self.wf(), ready.instance_id() == self.history_id(),
            access.is_some() ==> access.unwrap().valid() && access.unwrap().id() == self.actor_registration().0,
            floor.is_some() ==> floor.unwrap().instance_id() == self.record_log_id(),
            prior.is_some() ==> prior.unwrap().instance_id() == self.record_log_id(),
            census.is_some() ==> {
                &&& recheck.is_none()
                &&& census.unwrap().authority_visible(old(vs)@)
                &&& census.unwrap().registered(self.record_registry(), self.registered_epochs(),
                    self.actor_registration().0, self.capacity(), self.namespace(), self.backing_id(), self.debt_id())
            },
            order == Ordering::Acquire || order == Ordering::AcqRel,
            recheck.is_some() ==> {
                let (backing, pin) = recheck.unwrap();
                let encoding = cohort_encoding(self.capacity());
                &&& encoding.valid(expected.0, expected.1) && encoding.record_id(expected.1)
                &&& backing.constant().1 == self.backing_id()
                &&& backing.namespace() != self.namespace()
                &&& pin.count.namespace() != self.namespace() && pin.count.namespace() != backing.namespace()
                &&& pin.count.backing_id() == self.backing_id() && pin.for_backing(self.backing_id())
                &&& self.registered_records().dom().contains(expected.1 as nat)
                &&& self.registered_records()[expected.1 as nat] == pin.count.key()
                &&& pin.acquired(self.record_registry(), expected.1, old(vs)@)
            },
        ensures
            recheck.is_some() && word == cohort_encoding(self.capacity()).word(expected.0, expected.1) ==> {
                let pin = recheck.unwrap().1;
                &&& evidence@.message.value().identity == Some((pin.snapshot().unwrap().publication.instance_id(), pin.snapshot().unwrap().birth))
                &&& evidence@.message.value().publication == Some(pin.snapshot().unwrap().publication.value())
                &&& pin.snapshot().unwrap().acquired(pin.count, final(vs)@, pin.amount)
            },
            evidence@.census.is_some() == census.is_some(),
            census.is_some() ==> {
                let encoding = cohort_encoding(self.capacity());
                let head = (self.actor_registration().0, self.actor_registration().1, self.history_id());
                exists|pair: (u32, usize)| encoding.valid(pair.0, pair.1)
                    && #[trigger] encoding.word(pair.0, pair.1) == word
                    && evidence@.census.unwrap().at(census.unwrap(), head, self.capacity(),
                        pair.0, evidence@.stored)
            },
            evidence@.departed.is_some() == (floor.is_some()
                && floor.unwrap().value().rooted_epoch(self.inline_registration()).is_some()
                && floor.unwrap().value().rooted_epoch(self.inline_registration())
                    != evidence@.message.value().rooted_epoch(self.inline_registration())),
            evidence@.departed.is_some() ==> evidence@.departed.unwrap().witnessed(
                *floor.unwrap(), evidence@.message, self.inline_registration(), evidence@.before, final(vs)@),
            evidence@.message.instance_id() == self.record_log_id(),
            evidence@.message.key() == evidence@.event.load_timestamp,
            evidence@.stored.instance_id() == self.record_log_id(),
            evidence@.stored.key() == evidence@.event.load_timestamp + 1,
            prior.is_some() ==> prior.unwrap().key() < evidence@.stored.key(),
            floor.is_some() ==> {
                let preceding = floor.unwrap();
                &&& preceding.key() <= evidence@.message.key()
                &&& preceding.key() < evidence@.stored.key()
                &&& evidence@.before.hist().get(preceding.key())
                    == Some((preceding.value().word, preceding.value().view))
            },
            evidence@.stored.value().word == word,
            evidence@.stored.value().identity == evidence@.message.value().identity,
            evidence@.stored.value().publication == evidence@.message.value().publication,
            evidence@.stored.value().debt == evidence@.message.value().debt,
            evidence@.stored.value().view == evidence@.event.store_message_view,
            evidence@.after.get_timestamp(final(vs)@).is_some(),
            evidence@.after.get_timestamp(final(vs)@).unwrap() >= evidence@.stored.key(),
            evidence@.message.value().view == evidence@.event.load_message_view,
            evidence@.message.value().word == word,
            evidence@.message.value().decoded(cohort_encoding(self.capacity()), self.record_registry()),
            evidence@.message.value().decoded_tip(cohort_encoding(self.capacity()), (self.directory(), self.capacity())),
            evidence@.message.value().decoded_closure(cohort_encoding(self.capacity()), self.inline_registration()),
            evidence@.message.value().publication.is_some() ==> {
                let publication = evidence@.message.value().publication.unwrap();
                &&& registered_publication(publication, self.registered_records())
                &&& registered_epoch(publication, self.registered_epochs(), self.inline_registration())
                &&& EpochRegistration::described_by(publication)
            },
            final(vs)@.contains(evidence@.message.value().view),
            evidence@.message.value().describes_debt(self.cohort_loc()),
            exact_debt(evidence@.debt, evidence@.message.value(), self.debt_id()),
            evidence@.debt.is_some() ==> debt_on_head(evidence@.debt.unwrap().value(),
                cohort_encoding(self.capacity()), self.registered_records(), self.backing_id(),
                self.registered_epochs(), self.inline_registration()),
            evidence@.before.loc() == self.cohort_loc(),
            evidence@.after.loc() == self.cohort_loc(),
            evidence@.event.success_order == order, evidence@.event.failure_order.is_none(), evidence@.event.weak.is_none(),
            evidence@.before.hist().is_max_timestamp(evidence@.event.load_timestamp),
            evidence@.after.hist().is_max_timestamp(evidence@.event.load_timestamp + 1),
            update_success(evidence@.before, evidence@.after, old(vs)@, final(vs)@, word, word, order, evidence@.event),
            word != UNINITIALIZED && cohort_encoding(self.capacity()).valid_word(word),
            access.is_some() && access.unwrap().private() ==> forall|count: u32, id: usize|
                cohort_encoding(self.capacity()).valid(count, id)
                && #[trigger] cohort_encoding(self.capacity()).word(count, id) == word
                ==> access.unwrap().count(self.actor_registration().1) == count,
            access.is_some() && access.unwrap().private() ==> forall|id: usize|
                cohort_encoding(self.capacity()).valid(0, id)
                && #[trigger] cohort_encoding(self.capacity()).word(0, id) == word
                ==> access.unwrap().count(self.actor_registration().1) == 0,
            final(vs)@.contains(old(vs)@),
        opens_invariants iset![self.namespace(),
            if recheck.is_some() { recheck.unwrap().0.namespace() } else { self.namespace() },
            if recheck.is_some() { recheck.unwrap().1.count.namespace() } else { self.namespace() }]
            .union(if census.is_some() { census.unwrap().namespaces() } else { iset![] })
        no_unwind
    )]
    pub(in crate::pool::banked_lifo) fn sample_cohort(&self, order: Ordering) -> u64 {
        proof_decl! { let tracked evidence; }
        let word = verus_exec_expr! {{
            let tracked backing_credit = create_open_invariant_credit();
            let tracked census_backing_credit = create_open_invariant_credit();
            let tracked debt_credit = create_open_invariant_credit();
            let tracked pin_credit = create_open_invariant_credit();
            let tracked actor_credit = create_open_invariant_credit();
            let tracked record_credit = create_open_invariant_credit();
            let tracked epoch_credit = create_open_invariant_credit();
            let result;
            open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                let ghost previous_contents = contents;
                let tracked ((tagged, (mut point, mut held)), mut actors) = contents;
                let ghost original_actors = actors;
                let ghost before = point;
                let ghost entered = vs@;
                let (word, Ghost(step)) = self.cohort.fetch_or(0, order, Tracked(vs), Tracked(&mut point));
                result = word;
                proof {
                    assert(word | 0u64 == word) by (bit_vector);
                    assert(before.hist().contains_timestamp(step.load_timestamp));
                    assert(before.hist().value(step.load_timestamp) == word);
                    self.stamp_log.borrow().cohort_is_ready(ready.element(), &held.0.1, ready);
                    let tracked roots = self.record_roots.borrow();
                    ThreadView::contains_strict_contains(step.store_message_view, step.load_message_view);
                    assert(vs@.contains(before.hist().thread_view(step.load_timestamp))) by {};
                    let tracked (read, departure) = self.sample_departure(&held, floor, prior, before, step.load_timestamp, vs@);
                    let ghost preceding = held;
                    let tracked messages = advance_cohort(roots, self.invariant@.constant(),
                        before, &point, &mut held, preceding, word, word, step);
                    assert(messages.0.value() == read.value()) by {};
                    assert(messages.1.value().debt == messages.0.value().debt) by {};
                    let tracked debt = self.record_roots.borrow().read_debt(&held.1, &messages.0);
                    let encoding = cohort_encoding(self.capacity());
                    if recheck.is_some() && word == encoding.word(expected.0, expected.1) {
                        let tracked (backing, pin) = recheck.tracked_unwrap();
                        self.confirm_sample_pin(point, &held, word, step, expected, entered, vs@,
                            pin, backing, backing_credit, pin_credit);
                        assert(messages.0.value().publication == held.1.value().publication());
                        assert(messages.0.value().identity == held.1.value().root);
                    }
                    let tracked census = if census.is_some() {
                        let tracked source = census.tracked_unwrap();
                        let tracked (restored, sampled, _) = self.collect_census(
                            source, actors, (point, held), word, messages.2, &debt,
                            debt_credit, actor_credit, record_credit, epoch_credit, census_backing_credit, None, None);
                        actors = restored;
                        Some(sampled)
                    } else { None };
                    if let Some(acc) = access {
                        if acc.private() {
                            let pair = sampled_availability(self.invariant@.constant(), (point, held), word, step.load_timestamp + 1);
                            let tracked held_actors = actors.0.read(&actors.1);
                            acc.observe_count(self.actor_registration().1, &held_actors.2);
                            assert forall|count: u32, id: usize| encoding.valid(count, id)
                                && #[trigger] encoding.word(count, id) == word
                                implies acc.count(self.actor_registration().1) == count by {
                                encoding.same_word((count, id), pair);
                            };
                            if pair.0 == 0 {
                                assert(held_actors.1.actors().dom().is_empty());
                                acc.observe_empty(self.actor_registration().1, &held_actors.2);
                            }
                            assert forall|id: usize| encoding.valid(0, id) && #[trigger] encoding.word(0, id) == word
                                implies acc.count(self.actor_registration().1) == 0 by {
                                encoding.same_word((0, id), pair);
                            };
                        }
                    }
                    assert(actors.0 == original_actors.0);
                    assert(actors.1.instance_id() == original_actors.1.instance_id());
                    assert(actors.1.value() == original_actors.1.value());
                    assert(actors.1 == original_actors.1);
                    actors.1.forward_closure(before, point, encoding, step.load_timestamp, step.store_message_view);
                    assert(actors.1.closing_at(point, encoding, last_of(point, self.invariant@.constant().8)));
                    evidence = CohortSample {
                        message: messages.0, stored: messages.1, debt, census, departed: departure, before, after: point, event: step,
                    };
                    contents = ((tagged, (point, held)), actors);
                    super::verus::comparison_history::preserve_selector(
                        self.invariant@.constant(), previous_contents, contents);
                }
            });
            result
        }};
        proof_with! { |= Tracked(evidence) }
        word
    }
}
