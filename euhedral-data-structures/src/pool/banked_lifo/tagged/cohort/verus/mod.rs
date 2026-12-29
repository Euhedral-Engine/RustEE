// verus: proven
//! Cohort root history and linked-chain invariants.

#[cfg(verus_keep_ghost)]
use super::super::super::encoding::FIRST_EPOCH;
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::active_chain::{RootChain, root_epoch};
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::root_records::{
    CohortRecords, registered_epoch, registered_publication,
};
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::{CohortRoots, EpochRegistration};
#[cfg(verus_keep_ghost)]
use super::super::super::word::{END, UNINITIALIZED};
use super::super::{CohortHeld, CohortState, Key, cohort_encoding};
#[cfg(verus_keep_ghost)]
use crate::pool::trusted::history::{advance, contiguous, last_is_unique, last_of};
use euhedral_weak_memory::atomic_weak::*;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(super) mod candidate_install;
pub(super) mod chain_edits;
pub(super) mod comparison_history;
pub(super) mod departure;
pub(super) mod predecessor_debt;
pub(super) mod reference_support;

use departure::{departure_history, follows_root};

verus! {

broadcast use group_view_history;

pub(in crate::pool::banked_lifo::tagged) open spec fn observed_message(
    records: CohortRecords, point: AtomicPointsTo<u64>, at: nat,
) -> bool {
    &&& records.messages.dom().contains(at)
    &&& records.messages[at].word == point.hist().value(at)
    &&& records.messages[at].view == point.hist().thread_view(at)
    &&& records.messages[at].describes_debt(point.loc())
}

pub(in crate::pool::banked_lifo::tagged) open spec fn cohort_record_history(
    point: AtomicPointsTo<u64>, records: CohortRecords, last: nat, inline: EpochRegistration,
) -> bool {
    &&& records.messages.dom() == point.hist().dom()
    &&& departure_history(records.messages, inline)
    &&& forall|at: nat| #[trigger] point.hist().contains_timestamp(at) ==> observed_message(records, point, at)
    &&& records.messages[last] == records.snapshot(point.hist().value(last), point.hist().thread_view(last))
}

pub(in crate::pool::banked_lifo::tagged) proof fn append_cohort_record(
    before: AtomicPointsTo<u64>, after: AtomicPointsTo<u64>, previous: CohortRecords,
    current: CohortRecords, last: nat, next: u64, step: UpdateData, inline: EpochRegistration,
)
    requires
        cohort_record_history(before, previous, last, inline),
        before.hist().is_max_timestamp(last),
        follows_root(previous.messages[last], current.snapshot(next, step.store_message_view), inline),
        store_insert_history(before, after, next, last + 1, step.store_message_view),
        current.messages == previous.messages.insert(last + 1, current.snapshot(next, step.store_message_view)),
        current.snapshot(next, step.store_message_view).describes_debt(after.loc()),
    ensures cohort_record_history(after, current, last + 1, inline),
{
    assert(current.messages.dom() =~= after.hist().dom());
    assert forall|at: nat| at > 0 && #[trigger] current.messages.dom().contains(at)
        && current.messages.dom().contains((at - 1) as nat) implies
        follows_root(current.messages[(at - 1) as nat], current.messages[at], inline) by {
        if at == last + 1 {
            assert((at - 1) as nat == last);
        } else {
            assert(previous.messages.dom().contains(at));
            assert(before.hist().contains_timestamp(at));
            assert(at <= last);
            assert((at - 1) as nat != last + 1);
            assert(previous.messages.dom().contains((at - 1) as nat));
        }
    }

    assert forall|at: nat| #[trigger] after.hist().contains_timestamp(at) implies
        observed_message(current, after, at) by {
        if at != last + 1 {
            assert(before.hist().contains_timestamp(at));
        }
    }
}

pub(in crate::pool::banked_lifo::tagged) open spec fn chain_at_word(
    key: Key, chain: RootChain, records: CohortRecords, word: u64, view: ThreadView,
) -> bool {
    let encoding = cohort_encoding(key.2);
    if word == UNINITIALIZED {
        chain.dormant(key.9) && records.closure.is_none()
    } else {
        exists|pair: (u32, usize)| encoding.valid(pair.0, pair.1)
            && #[trigger] encoding.word(pair.0, pair.1) == word && chain_at_pair(key, chain, records, pair, view)
    }
}

pub(in crate::pool::banked_lifo::tagged) open spec fn chain_at_pair(
    key: Key, chain: RootChain, records: CohortRecords, pair: (u32, usize), view: ThreadView,
) -> bool {
    let encoding = cohort_encoding(key.2);
    let publication = records.publication();
    let epoch = root_epoch(key.9, publication);
    &&& publication.is_some() == encoding.record_id(pair.1)
    &&& publication.is_some() ==> {
        let record = publication.unwrap();
        &&& EpochRegistration::described_by(record)
        &&& record.fields.slot.point.hist().contains_timestamp(record.fields.slot.last)
        &&& chain.tip().0 == record.fields.slot.point.hist().value(record.fields.slot.last)
    }
    &&& chain.tip() == records.current_tip()
    &&& records.closure.is_some() == (pair.0 == 0 && pair.1 != encoding.empty_id())
    &&& if pair.1 == encoding.empty_id() {
        chain.vacant()
    } else {
        &&& epoch.domain == key.9.domain
        &&& chain.ready(epoch, pair.0, view)
        &&& chain.active.is_some() ==> {
            let active = chain.active.unwrap();
            &&& active.pending.covered(key.13)
            &&& active.chain.attached(key.16.3, key.16.1, view)
        }
        &&& chain.detached.is_some() == records.adoptions.dom().contains(epoch)
        &&& records.closure.is_some() ==> {
            let closure = records.closure.unwrap();
            &&& closure.epoch == epoch
            &&& closure.tip == chain.tip()
            &&& view.contains(closure.view)
            &&& chain.active.is_some() ==> {
                let active = chain.active.unwrap();
                &&& active.pending.cut() == Some(closure.cut)
                &&& active.chain.valid(epoch.domain.0, closure.view)
                &&& active.chain.attached(key.16.3, key.16.1, closure.view)
            }
        }
    }
}

pub(in crate::pool::banked_lifo::tagged) proof fn project_unreserved(
    key: Key, chain: RootChain, records: CohortRecords, pair: (u32, usize), view: ThreadView,
)
    requires cohort_encoding(key.2).wf(), cohort_encoding(key.2).valid(pair.0, pair.1),
        chain_at_pair(key, chain, records, pair, view),
    ensures chain.unreserved() == pair.0,
{
    let encoding = cohort_encoding(key.2);
    if pair.1 == encoding.empty_id() {
        assert(pair.0 == 0);
    } else {
        chain.project_unreserved(root_epoch(key.9, records.publication()), pair.0, view);
    }
}

pub(in crate::pool::banked_lifo::tagged) proof fn recover_chain(
    key: Key, chain: RootChain, records: CohortRecords, word: u64, pair: (u32, usize), view: ThreadView,
)
    requires
        cohort_encoding(key.2).wf(), word != UNINITIALIZED, chain_at_word(key, chain, records, word, view),
        cohort_encoding(key.2).valid(pair.0, pair.1), cohort_encoding(key.2).word(pair.0, pair.1) == word,
    ensures chain_at_pair(key, chain, records, pair, view),
{
    let encoding = cohort_encoding(key.2);
    let known = choose|known: (u32, usize)| encoding.valid(known.0, known.1)
        && #[trigger] encoding.word(known.0, known.1) == word && chain_at_pair(key, chain, records, known, view);
    encoding.same_word(known, pair);
}

proof fn describe_chain_tip(
    key: Key, chain: RootChain, records: CohortRecords, word: u64, view: ThreadView,
)
    requires
        key.9.domain == (key.5, key.2), cohort_encoding(key.2).wf(),
        word != UNINITIALIZED, chain_at_word(key, chain, records, word, view),
    ensures
        records.publication().is_some() ==> EpochRegistration::described_by(records.publication().unwrap()),
        records.snapshot(word, view).decoded_tip(cohort_encoding(key.2), key.9.domain),
        records.snapshot(word, view).decoded_closure(cohort_encoding(key.2), key.9),
{
    let encoding = cohort_encoding(key.2);
    let pair = choose|pair: (u32, usize)| encoding.valid(pair.0, pair.1)
        && #[trigger] encoding.word(pair.0, pair.1) == word && chain_at_pair(key, chain, records, pair, view);
    let snapshot = records.snapshot(word, view);
    assert(snapshot.tip == chain.tip());
    if pair.1 == encoding.empty_id() {
        assert(chain.vacant());
        assert(snapshot.tip == (END, None));
    } else if chain.active.is_some() {
        let active = chain.active.unwrap();
        let domain = key.9.domain;
        active.chain.publish_top(domain.0, view);
        let slot = chain.tip().0;
        assert(domain.0.dom().contains(slot as nat));
        assert(slot < domain.1);
    } else {
        assert(chain.detached.is_some());
        assert(chain.tip().1.unwrap().witnessed());
    }
    if snapshot.publication.is_some() {
        let record = snapshot.publication.unwrap();
        assert(pair.1 != encoding.empty_id());
        assert(root_epoch(key.9, snapshot.publication).domain == key.9.domain);
        assert(record.epoch_reset.domain == Some(key.9.domain));
    }
    assert(snapshot.tip_describes(encoding, key.9.domain, pair));
    assert(snapshot.closure_describes(encoding, key.9, pair));
}

proof fn forward_chain(
    key: Key, chain: RootChain, records: CohortRecords, word: u64, before: ThreadView, after: ThreadView,
)
    requires chain_at_word(key, chain, records, word, before), after.contains(before),
    ensures chain_at_word(key, chain, records, word, after),
{
    let encoding = cohort_encoding(key.2);
    if word != UNINITIALIZED {
        let pair = choose|pair: (u32, usize)| encoding.valid(pair.0, pair.1)
            && #[trigger] encoding.word(pair.0, pair.1) == word && chain_at_pair(key, chain, records, pair, before);
        if pair.1 != encoding.empty_id() {
            chain.forward(root_epoch(key.9, records.publication()), pair.0, before, after);
            if chain.active.is_some() {
                chain.active.unwrap().chain.preserve_attached(key.16.3, key.16.1, before, after);
            }
        }
        assert(chain_at_pair(key, chain, records, pair, after));
    }
}

pub(in crate::pool::banked_lifo::tagged) open spec fn cohort_valid(key: Key, state: CohortState) -> bool {
    let (point, ((stored, started), records)) = state;
    let held = stored.value().unwrap();
    let last = last_of(point, key.8);
    let history = point.hist();
    &&& stored.instance_id() == key.12 && stored.value().is_some()
    &&& point.loc() == key.7 && key.9.domain == (key.5, key.2)
    &&& key.9.identity.birth.is_none()
    &&& cohort_encoding(key.2).wf()
    &&& started.instance_id() == key.4
    &&& chain_at_word(key, held, records.value(), history.value(last), history.thread_view(last))
    &&& (forall|slot: nat| #[trigger] key.5.dom().contains(slot) ==> slot < key.2)
    &&& contiguous(history, key.8, last)
    &&& records.instance_id() == key.11
    &&& records.value().backing == key.13
    &&& records.value().debt_registry == key.14
    &&& records.value().cohort_location == key.7
    &&& records.value().debts_on_head(cohort_encoding(key.2), key.10.1, key.13, key.15, key.9)
    &&& records.value().publication().is_some() ==>
        registered_epoch(records.value().publication().unwrap(), key.15, key.9)
    &&& records.value().matches_word(cohort_encoding(key.2), key.10.0, history.value(last))
    &&& records.value().seen(history.thread_view(last))
    &&& history.value(last) == UNINITIALIZED ==> records.value().inline_tip.is_none() && records.value().adoptions.dom().is_empty()
    &&& records.value().registered(key.10.1)
    &&& held.dormant.is_some() ==> held.dormant.unwrap().covered(key.13)
    &&& cohort_record_history(point, records.value(), last, key.9)
    &&& records.value().budget_matches(cohort_encoding(key.2), history.value(last), history.thread_view(last))
    &&& started.value().is_some() == (history.value(last) != UNINITIALIZED)
    &&& forall|at: nat| #[trigger] history.contains_timestamp(at) && history.value(at) != UNINITIALIZED
        ==> started.value().is_some() && cohort_encoding(key.2).valid_word(history.value(at))
    &&& started.value().is_some() ==> {
        let origin = started.value().unwrap();
        let initial = cohort_encoding(key.2);
        let record = if origin.count == 0 { (2 * key.2) as usize } else { FIRST_EPOCH };
        &&& history.contains_timestamp(origin.at)
        &&& history.value(origin.at) == origin.word
        &&& initial.valid(origin.count, record)
        &&& origin.word == initial.word(origin.count, record)
        &&& origin.order.len() == origin.count
    }
}

pub(in crate::pool::banked_lifo::tagged) proof fn sampled_availability(
    key: Key, state: CohortState, word: u64, at: nat,
) -> (pair: (u32, usize))
    requires
        cohort_valid(key, state),
        state.0.hist().is_max_timestamp(at),
        state.0.hist().value(at) == word,
        word != UNINITIALIZED,
    ensures
        cohort_encoding(key.2).valid(pair.0, pair.1),
        cohort_encoding(key.2).word(pair.0, pair.1) == word,
        state.1.0.0.value().unwrap().unreserved() == pair.0,
{
    let last = last_of(state.0, key.8);
    assert(state.0.hist().is_max_timestamp(last));
    assert(at == last);
    let encoding = cohort_encoding(key.2);
    let chain = state.1.0.0.value().unwrap();
    let records = state.1.1.value();
    let view = state.0.hist().thread_view(at);
    let pair = choose|p: (u32, usize)| encoding.valid(p.0, p.1)
        && #[trigger] encoding.word(p.0, p.1) == word && chain_at_pair(key, chain, records, p, view);
    project_unreserved(key, chain, records, pair, view);
    pair
}

pub(in crate::pool::banked_lifo::tagged) tracked struct CensusAnchor {
    ghost root: CohortRoots::messages,
}

impl CensusAnchor {
    /// Seal a census against the current message while the same head
    /// invariant is open, without another read of the executable head.
    pub(in crate::pool::banked_lifo::tagged) proof fn current(
        key: Key, state: CohortState, tracked message: &CohortRoots::messages,
    ) -> (tracked anchor: Self)
        requires
            cohort_valid(key, state),
            message.instance_id() == key.11,
            message.key() == last_of(state.0, key.8),
            state.1.1.value().messages.get(message.key()) == Some(message.value()),
            message.value().word != UNINITIALIZED,
        ensures anchor.root() == *message,
    {
        Self { root: *message }
    }

    pub(in crate::pool::banked_lifo::tagged) closed spec fn root(self) -> CohortRoots::messages {
        self.root
    }
}

pub(in crate::pool::banked_lifo::tagged) proof fn advance_cohort(
    tracked roots: &CohortRoots::Instance, key: Key, before: AtomicPointsTo<u64>,
    after: &AtomicPointsTo<u64>, tracked held: &mut CohortHeld,
    preceding: CohortHeld, current: u64, next: u64, step: UpdateData,
) -> (tracked observed: (CohortRoots::messages, CohortRoots::messages, CensusAnchor))
    requires
        cohort_valid(key, (before, preceding)),
        old(held).0.1 == preceding.0.1,
        old(held).0.0.instance_id() == key.12 && old(held).0.0.value().is_some(),
        *old(held) == preceding && current == next
            || chain_at_word(key, old(held).0.0.value().unwrap(), old(held).1.value(), next, step.store_message_view),
        old(held).1.value().matches_word(cohort_encoding(key.2), key.10.0, next),
        old(held).1.instance_id() == preceding.1.instance_id(),
        roots.id() == key.11,
        old(held).1.value().registered(key.10.1), old(held).1.value().backing == key.13,
        old(held).1.value().debt_registry == key.14 && old(held).1.value().cohort_location == key.7,
        old(held).1.value().debts_on_head(cohort_encoding(key.2), key.10.1, key.13, key.15, key.9),
        old(held).1.value().publication().is_some() ==>
            registered_epoch(old(held).1.value().publication().unwrap(), key.15, key.9),
        *old(held) == preceding && current == next
            || old(held).1.value().snapshot(next, step.store_message_view).describes_debt(key.7),
        old(held).0.0.value().unwrap().dormant.is_some() ==>
            old(held).0.0.value().unwrap().dormant.unwrap().covered(key.13),
        old(held).1.value().messages == preceding.1.value().messages,
        follows_root(preceding.1.value().snapshot(current, step.load_message_view),
            old(held).1.value().snapshot(next, step.store_message_view), key.9),
        old(held).1 == preceding.1 || old(held).1.value().seen(step.store_message_view),
        old(held).1 == preceding.1 && current == next
            || old(held).1.value().budget_matches(cohort_encoding(key.2), next, step.store_message_view),
        (current == UNINITIALIZED) == (next == UNINITIALIZED),
        next == UNINITIALIZED ==> old(held).1.value().inline_tip.is_none() && old(held).1.value().adoptions.dom().is_empty(),
        next != UNINITIALIZED ==> cohort_encoding(key.2).valid_word(next),
        before.hist().contains_timestamp(step.load_timestamp),
        before.hist().get(step.load_timestamp) == Some((current, step.load_message_view)),
        store_insert_history(before, *after, next, step.load_timestamp + 1, step.store_message_view),
        step.store_message_view.contains_strict(step.load_message_view),
    ensures
        cohort_valid(key, (*after, *final(held))),
        last_of(before, key.8) == step.load_timestamp,
        last_of(*after, key.8) == step.load_timestamp + 1,
        super::super::cohort_changes(key.8, *after) == super::super::cohort_changes(key.8, before)
            + if current != next { 1nat } else { 0nat },
        final(held).0 == old(held).0,
        observed.0.instance_id() == roots.id() && observed.0.key() == step.load_timestamp,
        observed.1.instance_id() == roots.id() && observed.1.key() == step.load_timestamp + 1,
        observed.2.root() == observed.1,
        observed.0.value() == preceding.1.value().snapshot(current, step.load_message_view),
        current != UNINITIALIZED ==> {
            &&& observed.0.value().decoded(cohort_encoding(key.2), key.10.0)
            &&& observed.0.value().decoded_tip(cohort_encoding(key.2), key.9.domain)
            &&& observed.0.value().decoded_closure(cohort_encoding(key.2), key.9)
        },
        next != UNINITIALIZED ==> {
            &&& observed.1.value().decoded(cohort_encoding(key.2), key.10.0)
            &&& observed.1.value().decoded_tip(cohort_encoding(key.2), key.9.domain)
            &&& observed.1.value().decoded_closure(cohort_encoding(key.2), key.9)
        },
        observed.0.value().publication.is_some() ==> registered_publication(observed.0.value().publication.unwrap(), key.10.1),
        observed.1.value() == old(held).1.value().snapshot(next, step.store_message_view),
        *old(held) == preceding && current == next ==> observed.0.value().debt == observed.1.value().debt,
        observed.0.value().publication.is_some() ==>
            registered_epoch(observed.0.value().publication.unwrap(), key.15, key.9)
            && EpochRegistration::described_by(observed.0.value().publication.unwrap()),
        observed.1.value().publication.is_some() ==>
            registered_epoch(observed.1.value().publication.unwrap(), key.15, key.9)
            && EpochRegistration::described_by(observed.1.value().publication.unwrap()),
        observed.0.value().describes_debt(key.7), observed.1.value().describes_debt(key.7),
        final(held).1.value() == (CohortRecords { messages: final(held).1.value().messages, ..old(held).1.value() }),
        before.hist().is_max_timestamp(step.load_timestamp),
        after.hist().is_max_timestamp(step.load_timestamp + 1),
{
    let first = key.8;
    let last = last_of(before, first);
    advance(before, *after, first, last, current, next, step);
    last_is_unique(*after, first, last + 1);
    super::super::turns::extend_history(before, *after, first, last);
    ThreadView::contains_strict_contains(step.store_message_view, step.load_message_view);
    if held.1 == preceding.1 {
        held.1.value().forward(step.load_message_view, step.store_message_view);
        if current == next {
            held.1.value().forward_budget(cohort_encoding(key.2), current, step.load_message_view, step.store_message_view);
        }
    }
    if *held == preceding && current == next {
        forward_chain(key, held.0.0.value().unwrap(), preceding.1.value(), next, step.load_message_view, step.store_message_view);
    }
    assert(chain_at_word(key, held.0.0.value().unwrap(), held.1.value(), next, step.store_message_view));
    assert forall|at: nat| #[trigger] after.hist().contains_timestamp(at)
        && after.hist().value(at) != UNINITIALIZED implies held.0.1.value().is_some()
            && cohort_encoding(key.2).valid_word(after.hist().value(at)) by {
        if at != last + 1 {
            assert(before.hist().contains_timestamp(at));
            assert(before.hist().value(at) == after.hist().value(at));
        }
    }
    let prior = preceding.1.value();
    assert(prior.messages[last] == prior.snapshot(current, step.load_message_view));
    assert(prior.snapshot(current, step.load_message_view).describes_debt(key.7));
    if *held == preceding && current == next {
        assert(held.1.value().snapshot(next, step.store_message_view).debt == prior.snapshot(current, step.load_message_view).debt);
    }
    if current != UNINITIALIZED {
        prior.describe_word(cohort_encoding(key.2), key.10.0, current, step.load_message_view);
        describe_chain_tip(key, preceding.0.0.value().unwrap(), prior, current, step.load_message_view);
    } else {
        prior.before_initialization(cohort_encoding(key.2), key.10.0, step.load_message_view);
    }
    let tracked previous = roots.read_message(last, &held.1);
    let unlogged = held.1.value();
    if next != UNINITIALIZED {
        unlogged.describe_word(cohort_encoding(key.2), key.10.0, next, step.store_message_view);
        describe_chain_tip(key, held.0.0.value().unwrap(), unlogged, next, step.store_message_view);
    } else {
        unlogged.before_initialization(cohort_encoding(key.2), key.10.0, step.store_message_view);
    }
    let tracked updated = roots.write_message(last + 1, next, step.store_message_view, &mut held.1);
    held.1.value().preserve_after_message(unlogged, cohort_encoding(key.2), key.10.0, next, step.store_message_view);
    append_cohort_record(before, *after, prior, held.1.value(), last, next, step, key.9);
    assert(previous.value().publication == prior.publication());
    assert(updated.value().publication == unlogged.publication());
    (previous, updated, CensusAnchor { root: updated })
}

} // verus!
