// verus: proven
//! Observations and mutations of a tagged head word.

use core::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant;
#[cfg(verus_keep_ghost)]
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

#[cfg(verus_keep_ghost)]
use crate::pool::trusted::history::{advance, contiguous, last_is_unique, last_of};

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};

use super::encoding::{Encoding, FIRST_EPOCH};
use super::epoch::Epoch;
#[cfg(verus_keep_ghost)]
use super::epoch::FieldsPred;
use super::link::NextLink;
#[cfg(verus_keep_ghost)]
use super::references::ReferenceCount;
#[cfg(verus_keep_ghost)]
use super::trusted::DebtInvariant;
use super::trusted::MetadataKey;
#[cfg(verus_keep_ghost)]
use super::trusted::active_chain::{
    RootChain, RootEdit, RootEffect, member_support, pristine, root_epoch,
};
#[cfg(verus_keep_ghost)]
use super::trusted::backings::{
    BackingInvariant, BackingPred, BackingState, MemberHandle, MemberId, MemberKey, MemberMode,
    RootHold, released_for,
};
#[cfg(verus_keep_ghost)]
use super::trusted::chain::{
    ChainEdit, ChainEditResult, OwnedChain, owns_write, publication_in, top,
};
#[cfg(verus_keep_ghost)]
use super::trusted::create_open_invariant_credit;
#[cfg(verus_keep_ghost)]
use super::trusted::debt_calls::{DebtCommitted, DebtInstall};
#[cfg(verus_keep_ghost)]
use super::trusted::epoch_word::{
    EpochAccess, EpochBinding, EpochRegion, advance_epoch_word, epoch_last,
};
#[cfg(verus_keep_ghost)]
use super::trusted::gate_model::publish_bank;
#[cfg(verus_keep_ghost)]
use super::trusted::link_model::{ChainWalk, describes_links};
#[cfg(verus_keep_ghost)]
use super::trusted::pending::PendingEpoch;
#[cfg(verus_keep_ghost)]
use super::trusted::refs_model::ReferenceUnits;
#[cfg(verus_keep_ghost)]
use super::trusted::refs_model::carries_raw;
#[cfg(verus_keep_ghost)]
use super::trusted::root_records::{
    CohortAction, CohortCas, CohortMessage, CohortRecords, CohortSample, RootClosure,
    RootDependency, RootProposal, candidate_key, commit_predecessor, debt_on_head, exact_debt,
    registered_epoch, registered_publication,
};
#[cfg(verus_keep_ghost)]
use super::trusted::tags::{
    self, CohortOrigin, CohortReady, DependentRead, FrozenObservation, Generations, HeadInit,
    HeadMark, LatestSample, MarkObservation, ReadGuard, TagHistory, TaggedMutation,
};
use super::trusted::{
    Activation, ChainStorage, CohortRoots, EpochRegistration, GateModel, LinkDirectory, Published,
    RootChainStorage, StampLog,
};
#[cfg(verus_keep_ghost)]
use super::trusted::{EpochFieldKey, EpochFields, EpochReset};
#[cfg(verus_keep_ghost)]
use super::trusted::{RawActorRight, SlotActorCatalog};
#[cfg(verus_keep_ghost)]
use super::word::{COHORT, FROZEN};
use super::word::{END, INIT, UNINITIALIZED, cursor, low_index};

verus! {

type BankIds = (InstanceId, InstanceId);
type Key = (CellId, nat, u32, BankIds, InstanceId, LinkDirectory, InstanceId, CellId, nat, EpochRegistration, (InstanceId, Map<nat, MetadataKey>), InstanceId, InstanceId, InstanceId, InstanceId, Map<nat, MetadataKey>);
type BankModels = (GateModel::Instance, GateModel::Instance);
type BankHistory = (Option<Published>, Option<Published>);
type Recent = (BankHistory, BankHistory);
type Design = (Option<Activation>, Recent);
type TaggedState = (AtomicPointsTo<u64>, ((Design, StampLog::ledger), ChainStorage::state));
type CohortHeld = ((RootChainStorage::state, StampLog::cohort_started), CohortRoots::state);
type CohortState = (AtomicPointsTo<u64>, CohortHeld);
type Contents = (TaggedState, CohortState);
type Inv = ObjectiveInvariant<Key, Contents, TagPred>;

pub(super) open spec fn cohort_encoding(capacity: u32) -> Encoding {
    Encoding { capacity }
}

pub(super) struct TaggedHead {
    atomic: PAtomicWeakU64,
    cohort: PAtomicWeakU64,
    #[allow(dead_code, reason = "points-to ownership is used only in proofs")]
    invariant: Tracked<Inv>,
    #[allow(dead_code, reason = "bank state machines are used only in proofs")]
    models: Tracked<BankModels>,
    #[allow(dead_code, reason = "physical head stamps are recorded only in proofs")]
    stamp_log: Tracked<StampLog::Instance>,
    #[allow(dead_code, reason = "only proofs move the stored link permissions")]
    chain_storage: Tracked<ChainStorage::Instance>,
    #[allow(dead_code, reason = "only proofs track cohort root publication rights")]
    record_roots: Tracked<CohortRoots::Instance>,
    #[allow(dead_code, reason = "only proofs move the rooted chain")]
    rooted_chain: Tracked<RootChainStorage::Instance>,
}

spec fn published_generation(published: Option<Published>) -> Option<nat> {
    if published.is_some() { Some(published.unwrap().element()) } else { None }
}

spec fn generations(recent: Recent) -> Generations {
    (
        (published_generation(recent.0.0), published_generation(recent.0.1)),
        (published_generation(recent.1.0), published_generation(recent.1.1)),
    )
}

spec fn known_bank(history: BankHistory, id: InstanceId) -> bool {
    &&& history.0.is_some() ==> history.0.unwrap().instance_id() == id
    &&& history.1.is_some() ==> history.0.is_some() && history.1.unwrap().instance_id() == id
        && history.1.unwrap().element() < history.0.unwrap().element()
}

spec fn linked_publications(directory: LinkDirectory, log: TagHistory) -> bool {
    forall|time: nat| #[trigger] log.marks.dom().contains(time) ==>
        publication_in(directory, log.marks[time].word as u32, log.marks[time].successor)
}

proof fn register_top(
    directory: LinkDirectory, previous: TagHistory, at: nat, mark: HeadMark, publish: bool,
)
    requires
        linked_publications(directory, previous),
        publication_in(directory, mark.word as u32, mark.successor),
    ensures linked_publications(directory, tags::append(previous, at, mark, publish)),
{
    let log = tags::append(previous, at, mark, publish);
    assert forall|time: nat| #[trigger] log.marks.dom().contains(time) implies
        publication_in(directory, log.marks[time].word as u32, log.marks[time].successor) by {
        if time != at {
            assert(previous.marks.dom().contains(time));
        }
    }
}

spec fn observed_message(
    records: CohortRecords, point: AtomicPointsTo<u64>, at: nat,
) -> bool {
    &&& records.messages.dom().contains(at)
    &&& records.messages[at].word == point.hist().value(at)
    &&& records.messages[at].view == point.hist().thread_view(at)
    &&& records.messages[at].describes_debt(point.loc())
}

spec fn cohort_record_history(point: AtomicPointsTo<u64>, records: CohortRecords, last: nat) -> bool {
    &&& records.messages.dom() == point.hist().dom()
    &&& forall|at: nat| #[trigger] point.hist().contains_timestamp(at) ==> observed_message(records, point, at)
    &&& records.messages[last] == records.snapshot(point.hist().value(last), point.hist().thread_view(last))
}

proof fn append_cohort_record(
    before: AtomicPointsTo<u64>, after: AtomicPointsTo<u64>, previous: CohortRecords,
    current: CohortRecords, last: nat, next: u64, step: UpdateData,
)
    requires
        cohort_record_history(before, previous, last),
        store_insert_history(before, after, next, last + 1, step.store_message_view),
        current.messages == previous.messages.insert(last + 1, current.snapshot(next, step.store_message_view)),
        current.snapshot(next, step.store_message_view).describes_debt(after.loc()),
    ensures cohort_record_history(after, current, last + 1),
{
    assert(current.messages.dom() =~= after.hist().dom());
    assert forall|at: nat| #[trigger] after.hist().contains_timestamp(at) implies
        observed_message(current, after, at) by {
        if at != last + 1 {
            assert(before.hist().contains_timestamp(at));
        }
    }
}

spec fn chain_at_word(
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

spec fn chain_at_pair(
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
        &&& chain.active.is_some() ==> chain.active.unwrap().pending.covered(key.13)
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
            }
        }
    }
}

proof fn recover_chain(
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
        }
        assert(chain_at_pair(key, chain, records, pair, after));
    }
}

spec fn cohort_valid(key: Key, state: CohortState) -> bool {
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
    &&& cohort_record_history(point, records.value(), last)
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

pub(super) open spec fn matches_admission(handle: MemberHandle, prior: CohortMessage, view: ThreadView, amount: u64) -> bool {
    if prior.publication.is_some() {
        let published = prior.publication.unwrap();
        let held = handle.value().record().unwrap();
        &&& handle.value().record().is_some()
        &&& held.acquired_for(published.binding.key, view, amount) && held.ordinary()
        &&& held.publication.value() == published
        &&& prior.identity == Some((held.publication.instance_id(), held.birth))
    } else {
        handle.value() == MemberMode::Direct(None)
    }
}

proof fn apply_root_chain(
    key: Key, tracked roots: &CohortRoots::Instance, tracked ledger: &CohortRoots::state,
    tracked chain: RootChain, tracked edit: RootEdit, proposal: Option<RootProposal>,
    action: CohortAction, previous: (u32, usize), next: (u32, usize),
    before: ThreadView, caller: ThreadView, after: ThreadView,
    tracked backing: &mut BackingState, tracked member_unit: Option<ReferenceUnits>, tracked root_hold: Option<&RootHold>,
) -> (tracked updated: (RootChain, RootEffect))
    requires
        roots.id() == key.11, ledger.instance_id() == key.11,
        BackingPred::well_formed(*old(backing), key.13),
        edit.fresh.is_some() ==> edit.fresh.unwrap().covered(key.13),
        edit.ticket.is_some() ==> {
            let (pop, handle) = edit.ticket.unwrap();
            &&& handle.instance_id() == key.13
            &&& handle.key() == (MemberKey { epoch: pop.epoch(), pending: pop.instance(), member: MemberId::Pop(pop.id()) })
        },
        action == CohortAction::Admit || action == CohortAction::Drain ==> {
            let epoch = root_epoch(key.9, ledger.value().publication());
            member_support(epoch.identity, epoch.pending, key.13, member_unit, root_hold)
        },
        key.9.domain == (key.5, key.2),
        forall|slot: nat| #[trigger] key.5.dom().contains(slot) ==> slot < key.2,
        cohort_encoding(key.2).wf(), cohort_encoding(key.2).valid(previous.0, previous.1),
        cohort_encoding(key.2).valid(next.0, next.1),
        proposal.is_some() == (cohort_encoding(key.2).record_id(next.1) && previous.1 != next.1),
        action.allows(cohort_encoding(key.2), previous, next),
        chain_at_pair(key, chain, ledger.value(), previous, before),
        ledger.value().matches(cohort_encoding(key.2), key.10.0, previous.1),
        after.contains(before), after.contains(caller),
        edit.offered(action, key.9, previous, cohort_encoding(key.2), key.11, key.10.0, proposal, caller),
        edit.observed.is_some() ==> {
            &&& edit.observed.unwrap().value().identity == ledger.value().root
            &&& edit.observed.unwrap().value().publication == ledger.value().publication()
        },
    ensures
        BackingPred::well_formed(*final(backing), key.13), old(backing).0 == final(backing).0,
        updated.0.active.is_some() ==> updated.0.active.unwrap().pending.covered(key.13),
        edit.observed.is_some() ==> edit.observed.unwrap().value().tip == chain.tip(),
        action == CohortAction::Push ==> updated.0.tip().1 == Some(edit.owner.unwrap().publication()),
        updated.1.pop.is_some() == (action == CohortAction::Admit),
        updated.1.drain.is_some() == (action == CohortAction::Drain),
        updated.1.owner.is_some() == (action == CohortAction::Remove),
        updated.1.released.is_some() == (action == CohortAction::Remove),
        updated.1.released.is_some() ==> released_for(updated.1.released.unwrap(), edit.ticket.unwrap().1),
        updated.1.pop.is_some() ==> {
            let (ticket, handle) = updated.1.pop.unwrap();
            let epoch = root_epoch(key.9, ledger.value().publication());
            &&& updated.0.active.unwrap().pending.owns_pop(ticket)
            &&& handle.instance_id() == key.13
            &&& handle.key() == (MemberKey { epoch: ticket.epoch(), pending: ticket.instance(), member: MemberId::Pop(ticket.id()) })
            &&& handle.value() == if member_unit.is_some() { MemberMode::Record(member_unit.unwrap()) } else { MemberMode::Direct(None) }
            &&& ticket.epoch() == epoch.identity && ticket.instance() == epoch.pending && ticket.domain() == epoch.domain
            &&& updated.0.active.unwrap().pending.cut() == if previous.0 == 1 { Some(0u32) } else { None }
        },
        updated.1.drain.is_some() ==> {
            let (right, handle) = updated.1.drain.unwrap();
            let epoch = root_epoch(key.9, ledger.value().publication());
            &&& updated.0.active.unwrap().pending.owns_drain(right)
            &&& handle.instance_id() == key.13
            &&& handle.key() == (MemberKey { epoch: right.epoch(), pending: right.instance(), member: MemberId::Drain })
            &&& handle.value() == if member_unit.is_some() { MemberMode::Record(member_unit.unwrap()) } else { MemberMode::Direct(None) }
            &&& right.epoch() == epoch.identity && right.instance() == epoch.pending && right.domain() == epoch.domain
            &&& right.cut() == previous.0
            &&& updated.0.active.unwrap().pending.cut() == Some(previous.0)
        },
        updated.1.owner.is_some() ==> {
            &&& owns_write(key.5, chain.tip().0 as nat, updated.1.owner.unwrap(), after)
            &&& chain.tip().1 == Some(updated.1.owner.unwrap().publication())
            &&& updated.1.owner.unwrap().write.value().at == edit.link.unwrap().load.timestamp
            &&& updated.1.owner.unwrap().write.value().successor == updated.0.tip().0
        },
        if next.1 == cohort_encoding(key.2).empty_id() { updated.0.vacant() } else {
            let registration = if proposal.is_some() {
                EpochRegistration::from_record(proposal.unwrap().0.value())
            } else {
                root_epoch(key.9, ledger.value().publication())
            };
            &&& updated.0.ready(registration, next.0, after)
            &&& updated.0.active.is_some()
            &&& registration.domain == key.9.domain
            &&& !ledger.value().adoptions.dom().contains(registration)
        },
        action == CohortAction::Admit && next.0 == 0 ==> updated.0.active.unwrap().pending.cut() == Some(0u32),
        action == CohortAction::Drain ==> updated.0.active.unwrap().pending.cut() == Some(previous.0),
        if proposal.is_some() {
            let record = proposal.unwrap().0.value();
            updated.0.tip().0 == record.fields.slot.point.hist().value(record.fields.slot.last)
        } else if action != CohortAction::Clear { updated.0.tip() == chain.tip() }
        else { updated.0.tip() == (END, None) },
{
    let encoding = cohort_encoding(key.2);
    let current = ledger.value();
    let prior_epoch = root_epoch(key.9, current.publication());
    let new_record = proposal.unwrap().0.value();
    let new_epoch = if proposal.is_some() { EpochRegistration::from_record(new_record) } else { prior_epoch };
    let slot = if proposal.is_some() { new_record.fields.slot.point.hist().value(new_record.fields.slot.last) }
        else { chain.tip().0 };
    let empty = previous.1 == encoding.empty_id();
    assert(prior_epoch.domain == new_epoch.domain);
    if edit.observed.is_some() {
        let tracked receipt = edit.observed.tracked_borrow();
        roots.observed_tip(receipt.key(), receipt.value(), ledger, receipt);
        assert(receipt.value().inline == current.inline);
        assert(receipt.value().tip == current.current_tip());
    }
    if edit.adopted.is_some() {
        let tracked seen = edit.adopted.tracked_borrow();
        roots.observed_adoption(seen.key(), seen.value(), ledger, seen);
        assert(chain.detached.is_some());
    }
    if edit.fresh.is_some() && current.adoptions.dom().contains(new_epoch) {
        let binding = current.adoptions[new_epoch].1;
        let tracked recorded = roots.adopted_binding(new_epoch, binding, ledger);
        let tracked fresh = edit.fresh.tracked_borrow();
        fresh.agree_binding(&recorded.binding);
        assert(false);
    }
    if action == CohortAction::Push {
        assert(proposal.is_some());
        assert(edit.owner.is_some());
        assert(edit.owner.unwrap().write.value().successor == chain.tip().0);
        assert(ChainEdit::Push(edit.owner.unwrap()).valid(prior_epoch.domain.0, caller, chain.tip().0, slot, chain.tip().1));
        if empty {
            assert(edit.fresh.is_some());
            assert(new_epoch.registered(edit.fresh.unwrap()) && pristine(edit.fresh.unwrap()));
        } else {
            assert(new_epoch == prior_epoch);
        }
    }
    if action == CohortAction::Remove {
        assert(proposal.is_some() && !empty && previous.0 > 0);
        assert(prior_epoch == new_epoch);
        assert(ChainEdit::Pop(edit.link.unwrap(), edit.read_view).valid(
            prior_epoch.domain.0, caller, chain.tip().0, slot, chain.tip().1));
    }
    if empty {
        assert(previous.0 == 0);
        assert(chain.vacant());
    } else {
        assert(chain.ready(prior_epoch, previous.0, before));
    }
    if action == CohortAction::Clear {
        assert(edit.adopted.is_some());
        assert(!empty && previous.0 == 0 && chain.detached.is_some());
    }
    if action == CohortAction::Admit || action == CohortAction::Drain {
        assert(proposal.is_none());
        assert(!empty && previous.0 > 0 && new_epoch == prior_epoch);
    }
    let tracked (updated, effect) = chain.edit(edit, action, prior_epoch, new_epoch, slot, previous.0, empty, before, caller, after, backing, key.13, member_unit, root_hold);
    if action == CohortAction::Admit {
        assert(updated.ready(prior_epoch, (previous.0 - 1) as u32, after));
        let active = updated.active.unwrap();
        assert(prior_epoch.registered(active.pending));
        assert(active.pending.owns_pop(effect.pop.unwrap().0));
    }
    if action == CohortAction::Drain {
        assert(updated.ready(prior_epoch, 0, after));
        let active = updated.active.unwrap();
        assert(prior_epoch.registered(active.pending));
        assert(active.pending.owns_drain(effect.drain.unwrap().0));
    }
    (updated, effect)
}

proof fn advance_cohort(
    tracked roots: &CohortRoots::Instance, key: Key, before: AtomicPointsTo<u64>,
    after: &AtomicPointsTo<u64>, tracked held: &mut CohortHeld,
    preceding: CohortHeld, current: u64, next: u64, step: UpdateData,
) -> (tracked observed: (CohortRoots::messages, CohortRoots::messages))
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
        observed.0.instance_id() == roots.id() && observed.0.key() == step.load_timestamp,
        observed.1.instance_id() == roots.id() && observed.1.key() == step.load_timestamp + 1,
        observed.0.value() == preceding.1.value().snapshot(current, step.load_message_view),
        current != UNINITIALIZED ==> {
            &&& observed.0.value().decoded(cohort_encoding(key.2), key.10.0)
            &&& observed.0.value().decoded_tip(cohort_encoding(key.2), key.9.domain)
            &&& observed.0.value().decoded_closure(cohort_encoding(key.2), key.9)
        },
        next != UNINITIALIZED ==> {
            &&& observed.1.value().decoded_tip(cohort_encoding(key.2), key.9.domain)
            &&& observed.1.value().decoded_closure(cohort_encoding(key.2), key.9)
        },
        observed.0.value().publication.is_some() ==> registered_publication(observed.0.value().publication.unwrap(), key.10.1),
        observed.1.value() == old(held).1.value().snapshot(next, step.store_message_view),
        observed.0.value().describes_debt(key.7), observed.1.value().describes_debt(key.7),
        final(held).1.value() == (CohortRecords { messages: final(held).1.value().messages, ..old(held).1.value() }),
        before.hist().is_max_timestamp(step.load_timestamp),
        after.hist().is_max_timestamp(step.load_timestamp + 1),
{
    let first = key.8;
    let last = last_of(before, first);
    advance(before, *after, first, last, current, next, step);
    last_is_unique(*after, first, last + 1);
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
    }
    let tracked previous = roots.read_message(last, &held.1);
    let unlogged = held.1.value();
    if next != UNINITIALIZED {
        describe_chain_tip(key, held.0.0.value().unwrap(), unlogged, next, step.store_message_view);
    }
    let tracked updated = roots.write_message(last + 1, next, step.store_message_view, &mut held.1);
    held.1.value().preserve_after_message(unlogged, cohort_encoding(key.2), key.10.0, next, step.store_message_view);
    append_cohort_record(before, *after, prior, held.1.value(), last, next, step);
    (previous, updated)
}

proof fn closed_root(
    key: Key, chain: RootChain, state: CohortRecords, word: u64, view: ThreadView, closure: RootClosure,
)
    requires
        chain_at_word(key, chain, state, word, view), state.closure == Some(closure),
        !state.adoptions.dom().contains(closure.epoch),
    ensures
        chain.active.is_some(), chain.ready(closure.epoch, 0, view),
        chain.active.unwrap().pending.covered(key.13),
        view.contains(closure.view), closure.tip == chain.tip(),
        chain.active.unwrap().pending.cut() == Some(closure.cut),
        chain.active.unwrap().chain.valid(closure.epoch.domain.0, closure.view),
{
    let encoding = cohort_encoding(key.2);
    let pair = choose|pair: (u32, usize)| encoding.valid(pair.0, pair.1)
        && #[trigger] encoding.word(pair.0, pair.1) == word && chain_at_pair(key, chain, state, pair, view);
    assert(chain_at_pair(key, chain, state, pair, view));
}

spec fn closure_matches(closure: RootClosure, key: EpochFieldKey, reset: EpochReset) -> bool {
    &&& closure.epoch.identity.key == key.3
    &&& closure.epoch.identity.birth == reset.birth
    &&& closure.epoch.identity.birth.is_some() == !key.6
    &&& closure.epoch.presence == key.4 && reset.presence == key.4
    &&& closure.epoch.reset_at == reset.cursor.last
    &&& Some(closure.epoch.pending) == reset.pending
    &&& Some(closure.epoch.domain) == reset.domain
    &&& reset.live()
}

#[verifier::rlimit(15)]
proof fn finish_handoff(
    key: Key, tracked roots: &CohortRoots::Instance, tracked custody: &RootChainStorage::Instance,
    point: AtomicPointsTo<u64>, tracked held: CohortHeld,
    tracked observed: &CohortRoots::messages,
    field_key: EpochFieldKey, tracked fields: EpochFields, before: AtomicPointsTo<u64>,
    result: Result<u64, u64>, next: u64, event: UpdateData, caller: ThreadView, view: ThreadView,
) -> (tracked output: (CohortHeld, EpochFields, CohortRoots::adopted))
    requires
        cohort_valid(key, (point, held)), roots.id() == key.11, custody.id() == key.12,
        observed.instance_id() == key.11, observed.value().closure.is_some(),
        closure_matches(observed.value().closure.unwrap(), field_key, FieldsPred::writer(fields)),
        caller.contains(observed.value().closure.unwrap().view), field_key.5 == key.13,
        field_key.0 == before.loc(),
        before.get_timestamp(caller).is_some(),
        before.get_timestamp(caller).unwrap() >= FieldsPred::writer(fields).cursor.last,
        FieldsPred::inv(field_key, ((before, fields.0.1), fields.1)),
        next == observed.value().closure.unwrap().tip.0 as u64,
        if result.is_ok() {
            &&& result.unwrap() == INIT as u64
            &&& update_success(before, fields.0.0, caller, view, INIT as u64, next, Ordering::AcqRel, event)
        } else {
            &&& fields.0.0 == before
            &&& result.unwrap_err() != INIT as u64
            &&& update_fail(before, fields.0.0, caller, view, result.unwrap_err(), Ordering::Acquire, event)
        },
    ensures
        cohort_valid(key, (point, output.0)),
        FieldsPred::inv(field_key, output.1),
        output.1.0.0 == fields.0.0,
        FieldsPred::writer(output.1) == FieldsPred::writer(fields),
        output.2.instance_id() == key.11 && output.2.key() == observed.value().closure.unwrap().epoch,
        output.2.value() == FieldsPred::writer(fields).cursor.last + 1,
        if result.is_ok() {
            &&& event.load_timestamp == FieldsPred::writer(fields).cursor.last
            &&& before.hist().is_max_timestamp(event.load_timestamp)
            &&& fields.0.0.hist().is_max_timestamp(event.load_timestamp + 1)
        } else {
            event.load_timestamp >= output.2.value()
        },
        before.get_timestamp(view).is_some(),
        before.get_timestamp(view).unwrap() > FieldsPred::writer(fields).cursor.last,
{
    let tracked ((mut holder, started), mut records) = held;
    let tracked mut fields = fields;
    let closure = observed.value().closure.unwrap();
    let reset = FieldsPred::writer(fields);
    let class_word = point.hist().value(last_of(point, key.8));
    let root_view = point.hist().thread_view(last_of(point, key.8));
    roots.observed_closure(observed.key(), observed.value(), &records, observed);
    let read = if result.is_ok() { INIT as u64 } else { result.unwrap_err() };
    FieldsPred::expose_fields(field_key, ((before, fields.0.1), fields.1));
    FieldsPred::locate_init(field_key, ((before, fields.0.1), fields.1), event.load_timestamp, read);
    let tracked adopted;
    if result.is_ok() {
        let after = fields.0.0;
        let region = EpochRegion { first: reset.cursor.last, last: epoch_last(before) };
        advance_epoch_word(before, after, region, next, event);
        assert(epoch_last(before) == reset.cursor.last);
        if records.value().adoptions.dom().contains(closure.epoch) {
            let alias = records.value().adoptions[closure.epoch].1;
            let tracked prior = roots.adopted_binding(closure.epoch, alias, &records);
            FieldsPred::present_before(field_key, &fields, before, &prior.present);
            let active = FieldsPred::active(fields).unwrap();
            active.facts(before, fields.0.1, reset);
            assert(false);
        }
        let rooted = holder.value().unwrap();
        closed_root(key, rooted, records.value(), class_word, root_view, closure);
        rooted.active.unwrap().chain.publish_top(closure.epoch.domain.0, root_view);
        let tracked old = custody.take(rooted, &mut holder);
        let tracked active = old.active.tracked_unwrap();
        let binding = EpochBinding {
            identity: closure.epoch.identity, pending: closure.epoch.pending, cut: closure.cut,
            directory: closure.epoch.domain.0, limit: closure.epoch.domain.1, origin: closure.view,
        };
        let slot = closure.tip.0;
        assert((next >> 32) as u32 == 0) by (bit_vector) requires next == slot as u64,;
        let tracked receipt = FieldsPred::adopt(field_key, &mut fields, binding, active.chain, active.pending, before, event, next);
        let ghost prior_records = records.value();
        adopted = roots.adopt(closure.epoch, event.load_timestamp + 1, receipt, &mut records, receipt);
        let tracked updated = RootChain { dormant: None, active: None, detached: Some((closure.epoch, closure.tip)) };
        custody.put(updated, &mut holder, updated);
        assert(chain_at_word(key, updated, records.value(), class_word, root_view));
        assert(records.value() == (CohortRecords { adoptions: records.value().adoptions, ..prior_records }));
        let last = last_of(point, key.8);
        let encoding = cohort_encoding(key.2);
        assert(class_word != UNINITIALIZED);
        assert(cohort_record_history(point, records.value(), last));
        records.value().preserve_after_adoption(prior_records, encoding, key.10.0, class_word, root_view);
        assert(records.value().seen(root_view));
        assert(records.value().registered(key.10.1));
        assert(records.value().budget_matches(encoding, class_word, root_view));
        assert(holder.instance_id() == key.12 && holder.value() == Some(updated));
        assert(cohort_valid(key, (point, ((holder, started), records))));
        assert(before.get_timestamp(view).unwrap() > reset.cursor.last);
    } else {
        assert(FieldsPred::active(fields).is_some());
        if !records.value().adoptions.dom().contains(closure.epoch) {
            let rooted = holder.value().unwrap();
            closed_root(key, rooted, records.value(), class_word, root_view, closure);
            let tracked old = custody.take(rooted, &mut holder);
            let tracked active = old.active.tracked_borrow();
            let tracked receipt = FieldsPred::adoption_receipt(field_key, &fields);
            active.pending.agree_binding(&receipt.binding);
            assert(false);
        }
        let at = records.value().adoptions[closure.epoch].0;
        adopted = roots.acknowledge_adoption(closure.epoch, at, &records);
    }
    roots.observed_adoption(adopted.key(), adopted.value(), &records, &adopted);
    (((holder, started), records), fields, adopted)
}

struct TagPred;

impl InvariantPredicate<Key, Contents> for TagPred {
    closed spec fn inv(key: Key, contents: Contents) -> bool {
        let ((pt, (((permit, recent), ledger), stored)), cohort) = contents;
        let history = pt.hist();
        let last = last_of(pt, key.1);
        &&& pt.loc() == key.0
        &&& contiguous(history, key.1, last)
        &&& ledger.instance_id() == key.4
        &&& stored.instance_id() == key.6
        &&& cohort_valid(key, cohort)
        &&& stored.value().is_some() == cohort.1.0.1.value().is_none()
        &&& cohort.1.0.1.value().is_some() ==> tag(history.value(last)) == COHORT
        &&& tags::valid(ledger.value(), history, last, generations(recent))
        &&& linked_publications(key.5, ledger.value())
        &&& stored.value().is_some() ==> {
            let chain = stored.value().unwrap();
            &&& chain.valid(key.5, history.thread_view(last))
            &&& top(chain.order) == history.value(last) as u32
            &&& chain.top_publication() == ledger.value().marks[last].successor
            &&& tag(history.value(last)) == COHORT ==> {
                let frozen_view = ledger.value().marks[last].cohort_view;
                frozen_view.is_some() && chain.valid(key.5, frozen_view.unwrap())
            }
        }
        &&& known_bank(recent.0, key.3.0)
        &&& known_bank(recent.1, key.3.1)
        &&& tag(history.value(last)) < FROZEN ==> {
            let current = history.value(last);
            let published = if tag(current) & 1 == 0 { recent.0.0 } else { recent.1.0 };
            &&& permit.is_some()
            &&& permit.unwrap().instance_id() == bank_of(key.3, current)
            &&& published.is_some()
            &&& permit.unwrap().value() == (published.unwrap().element(), true)
            &&& ledger.value().marks[last].generation == Some(permit.unwrap().value().0)
        }
        &&& tag(history.value(last)) == FROZEN ==> permit.is_none()
        &&& forall|at: nat| #[trigger] history.contains_timestamp(at) ==>
            in_range(history.value(at), key.2)
    }
}

pub(super) open spec fn tag(word: u64) -> u32 {
    (word >> 32) as u32
}

pub(super) open spec fn bank_of(ids: BankIds, word: u64) -> InstanceId {
    if tag(word) & 1 == 0 { ids.0 } else { ids.1 }
}

pub(super) open spec fn same_bank(word: u64, updated: u64) -> bool {
    tag(word) & 1 == tag(updated) & 1
}

pub(super) open spec fn valid_step(ids: BankIds, old: u64, new: u64, input: Option<Activation>) -> bool {
    if tag(old) == FROZEN {
        &&& old as u32 == new as u32
        &&& if tag(new) == COHORT {
            input.is_none()
        } else {
            tag(new) < 2 && input.is_some()
                && input.unwrap().instance_id() == bank_of(ids, new)
                && !input.unwrap().value().1
        }
    } else {
        &&& tag(old) < FROZEN
        &&& input.is_none()
        &&& if tag(new) == COHORT {
            old as u32 == new as u32
        } else if tag(new) == FROZEN {
            tag(old) >= FROZEN - 2
        } else {
            tag(old) < FROZEN - 2
                && tag(new) == (tag(old) + 2) as u32
                && same_bank(old, new)
        }
    }
}

pub(super) open spec fn in_range(word: u64, capacity: u32) -> bool {
    (word as u32) < capacity || word as u32 == END
}

impl TaggedHead {
    pub(super) closed spec fn wf(&self) -> bool {
        &&& self.invariant@.constant().0 == self.atomic.loc()
        &&& self.invariant@.constant().3 == (self.models@.0.id(), self.models@.1.id())
        &&& self.invariant@.constant().4 == self.stamp_log@.id()
        &&& self.invariant@.constant().6 == self.chain_storage@.id()
        &&& self.invariant@.constant().7 == self.cohort.loc()
        &&& self.invariant@.constant().11 == self.record_roots@.id()
        &&& self.invariant@.constant().12 == self.rooted_chain@.id()
        &&& cohort_encoding(self.capacity()).wf()
    }

    pub(super) closed spec fn backing_id(&self) -> InstanceId {
        self.invariant@.constant().13
    }

    pub(super) closed spec fn registered_epochs(&self) -> Map<nat, MetadataKey> {
        self.invariant@.constant().15
    }

    pub(super) closed spec fn debt_id(&self) -> InstanceId {
        self.invariant@.constant().14
    }

    pub(super) closed spec fn capacity(&self) -> u32 {
        self.invariant@.constant().2
    }

    pub(super) closed spec fn namespace(&self) -> int {
        self.invariant@.namespace()
    }

    pub(super) closed spec fn banks(&self) -> BankIds {
        self.invariant@.constant().3
    }

    pub(super) closed spec fn history_id(&self) -> InstanceId {
        self.stamp_log@.id()
    }

    pub(super) closed spec fn initial_chain(&self) -> OwnedChain {
        self.chain_storage@.initial()
    }

    pub(super) closed spec fn directory(&self) -> LinkDirectory {
        self.invariant@.constant().5
    }

    pub(super) closed spec fn inline_registration(&self) -> EpochRegistration { self.invariant@.constant().9 }

    pub(super) closed spec fn record_log_id(&self) -> InstanceId { self.record_roots@.id() }

    pub(super) closed spec fn record_registry(&self) -> InstanceId { self.invariant@.constant().10.0 }

    pub(super) closed spec fn registered_records(&self) -> Map<nat, MetadataKey> { self.invariant@.constant().10.1 }

    pub(super) closed spec fn cohort_loc(&self) -> CellId {
        self.cohort.loc()
    }

    pub(super) closed spec fn loc(&self) -> CellId {
        self.atomic.loc()
    }

    pub(super) open spec fn observes(&self, word: u64, stamp: MarkObservation, view: ThreadView) -> bool {
        &&& stamp.instance_id() == self.history_id()
        &&& stamp.element().1.word == word
        &&& stamp.element().1.carries_links(view)
        &&& stamp.element().1.cohort_view.is_some() == (tag(word) == COHORT)
        &&& publication_in(self.directory(), word as u32, stamp.element().1.successor)
    }

    pub(super) open spec fn valid_dependency(&self, expected: u64, dependency: DependentRead<'_>) -> bool {
        &&& tag(expected) < FROZEN
        &&& dependency.lease.instance_id() == bank_of(self.banks(), expected)
        &&& dependency.observation.instance_id() == self.history_id()
        &&& dependency.observation.element().1.word == expected
        &&& dependency.observation.element().1.generation == Some(dependency.lease.element().0)
    }

    pub(super) open spec fn valid_guard(&self, guard: ReadGuard<'_>, before: ThreadView) -> bool {
        let retirement = *guard.retired;
        &&& guard.bank < 2
        &&& guard.lease.instance_id() == if guard.bank == 0 { self.banks().0 } else { self.banks().1 }
        &&& retirement.is_some() == guard.lease.element().1.is_some()
        &&& retirement.is_some() ==> {
            let seal = retirement.unwrap();
            &&& seal.matches_head((self.loc(), self.history_id(), guard.bank))
            &&& Some(seal.mark().retirement.unwrap().1) == guard.lease.element().1
            &&& seal.seen(before)
        }
    }

    proof fn guarded_generation(
        tracked &self,
        tracked guard: &ReadGuard<'_>,
        tracked recent: &Recent,
        tracked ledger: &StampLog::ledger,
        point: AtomicPointsTo<u64>,
        before: ThreadView,
        after: ThreadView,
        at: nat,
        last: nat,
    )
        requires
            self.wf(),
            self.valid_guard(*guard, before),
            point.loc() == self.loc(),
            tags::valid(ledger.value(), point.hist(), last, generations(*recent)),
            ledger.instance_id() == self.history_id(),
            known_bank(recent.0, self.banks().0),
            known_bank(recent.1, self.banks().1),
            point.hist().contains_timestamp(at),
            load_timestamp_in_view(point, before, after, at),
            ledger.value().marks[at].generation.is_some(),
            tags::active_key(ledger.value().marks[at]).0 == guard.bank,
        ensures
            ledger.value().marks[at].generation == Some(guard.lease.element().0),
    {
        let bank = guard.bank;
        let mark = ledger.value().marks[at];
        let key = tags::active_key(mark);
        let held = guard.lease.element();
        let tracked model = if bank == 0 { &self.models.borrow().0 } else { &self.models.borrow().1 };
        let tracked publications = if bank == 0 { &recent.0 } else { &recent.1 };
        let tracked latest = publications.0.tracked_borrow();
        let known = generations(*recent);
        assert(ledger.value().marks.dom().contains(at));
        assert(ledger.value().issued.dom().contains(key));
        assert(tags::bounded_stamp(key, ledger.value().marks[last], known));
        model.reader_publication(held, latest.element(), guard.lease, latest);
        if key.1 < held.0 {
            if latest.element() == held.0 {
                let tracked previous = publications.1.tracked_borrow();
                assert(key.1 <= previous.element() < held.0);
                model.reader_publication(held, previous.element(), guard.lease, previous);
            }
            assert(held.1.is_some() && key.1 <= held.1.unwrap());
            let tracked sealed = guard.retired.tracked_borrow();
            point.get_timestamp_loc(sealed.point, before);
            assert(sealed.time() <= at);
            self.stamp_log.borrow().observed(sealed.time(), sealed.mark(), ledger, &sealed.stamp);
            assert(tags::after_retirement(sealed.mark(), mark));
        }
    }

    proof fn matches_dependent_read(
        tracked &self,
        tracked dependency: &DependentRead<'_>,
        tracked permit: &Activation,
        tracked ledger: &StampLog::ledger,
        before: AtomicPointsTo<u64>,
        last: nat,
        known: Generations,
    )
        requires
            self.wf(),
            self.valid_dependency(before.hist().value(last), *dependency),
            permit.instance_id() == bank_of(self.banks(), before.hist().value(last)),
            permit.value().1,
            ledger.instance_id() == self.history_id(),
            tags::valid(ledger.value(), before.hist(), last, known),
            ledger.value().marks[last].generation == Some(permit.value().0),
        ensures
            ledger.value().marks[last] == dependency.observation.element().1,
    {
        let (time, read) = dependency.observation.element();
        let current = ledger.value().marks[last];
        self.stamp_log.borrow().observed(time, read, ledger, &dependency.observation);
        let bank = tag(current.word) & 1;
        let tracked model = if bank == 0 { &self.models.borrow().0 } else { &self.models.borrow().1 };
        model.reader_incarnation(dependency.lease.element(), permit.value().0, dependency.lease, permit);
        tags::reuse_same_stamp(ledger.value(), before.hist(), last, known, time, last);
    }


    proof fn take_frozen_chain(
        tracked &self, tracked stored: &mut ChainStorage::state, tracked ledger: &StampLog::ledger,
        tracked stamp: &MarkObservation, tracked trace: &ChainWalk,
        point: AtomicPointsTo<u64>, known: Generations, links: Seq<NextLink>, frozen: u64,
        before: ThreadView, result: Option<u32>,
    ) -> (tracked chain: OwnedChain)
        requires
            self.wf(),
            old(stored).instance_id() == self.chain_storage@.id(), old(stored).value().is_some(),
            ledger.instance_id() == self.history_id(),
            point.loc() == self.loc(),
            tags::valid(ledger.value(), point.hist(), last_of(point, self.invariant@.constant().1), known),
            self.observes(frozen, *stamp, before), tag(frozen) == COHORT,
            ledger.value().marks[last_of(point, self.invariant@.constant().1)].cohort_view.is_some() ==>
                old(stored).value().unwrap().valid(self.directory(),
                    ledger.value().marks[last_of(point, self.invariant@.constant().1)].cohort_view.unwrap()),
            top(old(stored).value().unwrap().order) == point.hist().value(last_of(point, self.invariant@.constant().1)) as u32,
            trace.from_links(links, frozen as u32, before), trace.length_result(links.len(), result),
            describes_links(self.directory(), links),
            links.len() == self.capacity() < END,
            forall|slot: nat| #[trigger] self.directory().dom().contains(slot) ==> slot < links.len(),
        ensures
            final(stored).instance_id() == old(stored).instance_id(),
            final(stored).value().is_none(),
            chain.valid(self.directory(), before),
            chain.order == old(stored).value().unwrap().order,
            top(chain.order) == frozen as u32,
            point.hist().value(last_of(point, self.invariant@.constant().1)) == frozen,
            result == Some(chain.order.len() as u32),
            trace.slots == chain.order.push(END),
    {
        let log = ledger.value();
        let last = last_of(point, self.invariant@.constant().1);
        let (time, seen) = stamp.element();
        self.stamp_log.borrow().observed(time, seen, ledger, stamp);
        assert(point.hist().contains_timestamp(time));
        assert(time <= last);
        assert(log.marks[time].word == frozen);
        assert(log.marks[time] == log.marks[last]);
        assert(point.hist().value(last) == frozen);
        let published = seen.cohort_view.unwrap();
        assert(before.contains(published));
        let shape = stored.value().unwrap();
        shape.preserve_view(self.directory(), published, before);
        let tracked owners = self.chain_storage.borrow().take(shape, stored);
        let tracked chain = OwnedChain { owners, order: shape.order };
        chain.bound_to_directory(self.directory(), before, self.capacity());
        trace.authenticates(&chain, links, self.directory(), before, result);
        chain
    }
}

broadcast use group_view_history;

impl TaggedHead {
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
            pin.count.backing_id() == self.backing_id(),
            self.registered_records().dom().contains(expected.1 as nat),
            self.registered_records()[expected.1 as nat] == pin.count.key(),
            pin.acquired(self.record_registry(), expected.1, entered),
        ensures
            state.1.value().publication() == Some(pin.units.publication.value()),
            state.1.value().root == Some((pin.units.publication.instance_id(), pin.units.birth)),
            pin.units.acquired(pin.count, viewed, pin.amount),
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
            pin.units.forward(pin.count, entered, viewed, pin.amount);
            units.forward_for(pin.count.key(), step.store_message_view, viewed, amount);
            pin.count.agree_live(units, pin.units, pin_credit, viewed, amount, pin.amount);
            assert(publication == pin.units.publication.value());
        });
    }
}

} // verus!

#[verus_verify]
impl TaggedHead {
    #[verus_spec(atomic =>
        with Ghost(capacity): Ghost<u32>, Ghost(directory): Ghost<LinkDirectory>,
            Tracked(chain): Tracked<OwnedChain>, Tracked(initial): Tracked<ViewSeen> -> init: Tracked<(HeadInit, ViewSeen)>
        requires
            slot < capacity || slot == END,
            cohort_encoding(capacity).wf(),
            chain.valid(directory, initial@),
            top(chain.order) == slot,
        ensures
            init@.0.matches(atomic, capacity), init@.0.directory == directory,
            init@.0.chain == chain, init@.1@.contains(initial@),
    )]
    pub(super) fn start(slot: u32) -> (PAtomicWeakU64, PAtomicWeakU64) {
        proof_decl! { let tracked init; }
        let atomic = verus_exec_expr! {{
            let word = cursor(slot, 0);
            let (atomic, Tracked(pt), Tracked(view), Ghost(time)) =
                PAtomicWeakU64::new_incl(word, Tracked(initial));
            let (cohort, Tracked(cohort_point), _, Ghost(cohort_first)) = PAtomicWeakU64::new(UNINITIALIZED);
            let ghost successor = chain.top_publication();
            proof {
                assert forall|at: nat| #[trigger] pt.hist().contains_timestamp(at)
                    <==> at == time by {}
                assert(pt.hist().dom() =~= set![time]);
                assert(pt.hist().get(time) == Some((word, view@)));
                chain.preserve_view(directory, initial@, view@);
                chain.publish_top(directory, view@);
                tags::initialize(pt.hist(), time, word, view@, successor);
            }
            let tracked (Tracked(log), Tracked(ledger), _, Tracked(cohort_started), _) =
                StampLog::Instance::new(tags::initial(word, time, successor));
            proof { init = (HeadInit { point: pt, log, ledger, chain, directory, time, word, cohort_point, cohort_first, cohort_started }, view); }
            (atomic, cohort)
        }};
        proof_with! { |= Tracked(init) }
        atomic
    }

    #[verus_spec(head =>
        with Ghost(registry): Ghost<(InstanceId, Map<nat, MetadataKey>)>, Ghost(ns): Ghost<int>, Ghost(capacity): Ghost<u32>,
            Ghost(inline): Ghost<EpochRegistration>, Ghost(backing): Ghost<InstanceId>, Ghost(debt): Ghost<InstanceId>, Ghost(epochs): Ghost<Map<nat, MetadataKey>>, Tracked(pending): Tracked<PendingEpoch>, Tracked(init): Tracked<HeadInit>,
            Tracked(models): Tracked<BankModels>, Tracked(activation): Tracked<Activation>
        requires
            init.matches(atomic, capacity),
            forall|slot: nat| #[trigger] init.directory.dom().contains(slot) ==> slot < capacity,
            inline.registered(pending), pristine(pending), inline.identity.birth.is_none(), pending.covered(backing),
            inline.domain == (init.directory, capacity),
            cohort_encoding(capacity).wf(),
            activation.instance_id() == models.0.id(),
            activation.value() == (0nat, false),
        ensures
            head.wf(), head.record_registry() == registry.0, head.registered_records() == registry.1,
            head.capacity() == capacity, head.backing_id() == backing, head.debt_id() == debt,
            head.registered_epochs() == epochs,
            head.namespace() == ns,
            head.banks() == (models.0.id(), models.1.id()),
            head.history_id() == init.identity(),
            head.loc() == atomic.0.loc(),
            head.directory() == init.directory,
            head.initial_chain() == init.chain, head.inline_registration() == inline,
    )]
    pub(super) fn finish(atomic: (PAtomicWeakU64, PAtomicWeakU64)) -> Self {
        verus_exec_expr! {{
            let (atomic, cohort) = atomic;
            let tracked HeadInit { point: pt, log: stamp_log, ledger, chain, directory, time, word, cohort_point, cohort_first, cohort_started } = init;
            let ghost banks = (models.0.id(), models.1.id());
            proof {
                assert forall|at: nat| #[trigger] pt.hist().contains_timestamp(at)
                    <==> time <= at <= time by {}
                last_is_unique(pt, time, time);
                assert(contiguous(cohort_point.hist(), cohort_first, cohort_first));
                last_is_unique(cohort_point, cohort_first, cohort_first);
                chain.publish_top(directory, pt.hist().thread_view(time));
                assert forall|at: nat| #[trigger] ledger.value().marks.dom().contains(at) implies
                    publication_in(directory, ledger.value().marks[at].word as u32, ledger.value().marks[at].successor) by {
                    assert(pt.hist().contains_timestamp(at));
                    assert(at == time);
                }
                let initial_tag = tag(word);
                assert(initial_tag & 1 == 0) by (bit_vector) requires initial_tag == 0,;
                assert(bank_of(banks, word) == banks.0);
                assert forall|at: nat| #[trigger] pt.hist().contains_timestamp(at)
                    implies in_range(pt.hist().value(at), capacity) by {
                    assert(at == time);
                }
            }
            let tracked (Tracked(active), Tracked(published)) = models.0.publish(0, activation);
            let tracked (Tracked(chain_storage), Tracked(stored)) = ChainStorage::Instance::initialize(chain, chain.owners);
            let tracked pending_root = RootChain { dormant: Some(pending), active: None, detached: None };
            let tracked (Tracked(rooted_chain), Tracked(cohort_held)) = RootChainStorage::Instance::initialize(pending_root, Some(pending_root));
            let tracked (Tracked(record_roots), Tracked(mut records), _, _) = CohortRoots::Instance::start(backing, debt, cohort.loc(), Map::tracked_empty(), None, Map::tracked_empty(), Map::tracked_empty());
            proof {
                let view = cohort_point.hist().thread_view(cohort_first);
                let tracked _first = record_roots.write_message(cohort_first, UNINITIALIZED, view, &mut records);
                records.value().begin(cohort_encoding(capacity), registry.0, view);
                assert(cohort_point.hist().dom() =~= set![cohort_first]) by {
                    assert forall|at: nat| #[trigger] cohort_point.hist().dom().contains(at)
                        <==> set![cohort_first].contains(at) by {
                        assert(cohort_point.hist().contains_timestamp(at) <==> at == cohort_first);
                    }
                }
                assert(records.value().messages.dom() =~= set![cohort_first]);
                assert forall|at: nat| #[trigger] cohort_point.hist().contains_timestamp(at)
                    implies observed_message(records.value(), cohort_point, at) by {
                    assert(at == cohort_first);
                }
                assert(cohort_record_history(cohort_point, records.value(), cohort_first));
            }
            let tracked invariant = Inv::new(
                (atomic.loc(), time, capacity, banks, stamp_log.id(), directory, chain_storage.id(), cohort.loc(), cohort_first, inline, registry, record_roots.id(), rooted_chain.id(), backing, debt, epochs),
                ((pt, (((Some(active), ((Some(published), None), (None, None))), ledger), stored)),
                    (cohort_point, ((cohort_held, cohort_started), records))),
                ns,
            );
            Self {
                atomic,
                cohort,
                invariant: Tracked(invariant),
                models: Tracked(models),
                stamp_log: Tracked(stamp_log),
                chain_storage: Tracked(chain_storage),
                record_roots: Tracked(record_roots),
                rooted_chain: Tracked(rooted_chain),
            }
        }}
    }

    #[inline]
    #[verus_spec(word =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(guard): Tracked<Option<ReadGuard<'_>>>
            -> receipt: Tracked<(Ghost<(AtomicPointsTo<u64>, LoadData)>, MarkObservation)>
        requires self.wf(), guard.is_some() ==> self.valid_guard(guard.unwrap(), old(vs)@),
        ensures ({
            let observation = receipt@.0;
            let mark = receipt@.1.element().1;
            &&& in_range(word, self.capacity())
            &&& final(vs)@.contains(old(vs)@)
            &&& observation@.0.loc() == self.loc()
            &&& observation@.1.order == Ordering::Acquire
            &&& load_acquire(observation@.0, old(vs)@, final(vs)@, word, observation@.1.timestamp, observation@.1.message_view)
            &&& receipt@.1.instance_id() == self.history_id()
            &&& receipt@.1.element().0 == observation@.1.timestamp
            &&& mark.word == word
            &&& mark.revision <= observation@.1.timestamp
            &&& mark.generation.is_some() == (tag(word) < FROZEN)
            &&& mark.cohort_view.is_some() == (tag(word) == COHORT)
            &&& mark.carries_links(final(vs)@)
            &&& publication_in(self.directory(), word as u32, mark.successor)
            &&& guard.is_some() && tag(word) < FROZEN && tag(word) & 1 == guard.unwrap().bank
                ==> mark.generation == Some(guard.unwrap().lease.element().0)
        }),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn load(&self) -> u64 {
        proof_decl! {
            let ghost point;
            let ghost sample;
            let tracked stamp;
        }
        let word = verus_exec_expr! {{
            let result;
            open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                let tracked ((pt, (((_, recent), ledger), _)), _) = &contents;
                let ghost before = vs@;
                let (word, Ghost(event)) = self.atomic.load(
                    Ordering::Acquire, Tracked(vs), Tracked(pt),
                );
                result = word;
                proof {
                    point = *pt;
                    sample = event;
                    let mark = ledger.value().marks[event.timestamp];
                    mark.preserve_links(event.message_view, vs@);
                    stamp = self.stamp_log.borrow().observe(event.timestamp, mark, ledger);
                    if let Some(guard) = &guard {
                        if mark.generation.is_some() && tags::active_key(mark).0 == guard.bank {
                            let last = last_of(*pt, self.invariant@.constant().1);
                            self.guarded_generation(guard, recent, ledger, *pt, before, vs@, event.timestamp, last);
                        }
                    }
                }
            });
            result
        }};
        proof_with! { |= Tracked((Ghost((point, sample)), stamp)) }
        word
    }

    #[inline]
    #[verus_spec(word =>
        with Tracked(vs): Tracked<&mut ViewSeen>
            -> observation: Tracked<LatestSample>
        requires self.wf(),
        ensures
            in_range(word, self.capacity()),
            final(vs)@.contains(old(vs)@),
            observation@.witnessed(self.loc(), self.history_id(), word, old(vs)@, final(vs)@),
            self.observes(word, observation@.stamp, final(vs)@),
            observation@.stamp.element().1.cohort_view.is_some() == (tag(word) == COHORT),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn sample(&self) -> u64 {
        proof_decl! {
            let tracked observation;
        }
        let word = verus_exec_expr! {{
            let result;
            open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                let tracked ((mut pt, ((design, mut ledger), stored)), cohort) = contents;
                let ghost before = pt;
                let (word, Ghost(step)) = self.atomic.fetch_or(
                    0, Ordering::Acquire, Tracked(vs), Tracked(&mut pt),
                );
                result = word;
                proof {
                    let first = self.invariant@.constant().1;
                    let last = last_of(before, first);
                    assert(word | 0u64 == word) by (bit_vector);
                    advance(before, pt, first, last, word, word, step);
                    last_is_unique(pt, first, last + 1);
                    let previous = ledger.value();
                    let mark = previous.marks[last];
                    let known = generations(design.1);
                    ThreadView::contains_strict_contains(step.store_message_view, step.load_message_view);
                    mark.preserve_links(step.load_message_view, step.store_message_view);
                    if stored.value().is_some() {
                        stored.value().unwrap().preserve_view(self.directory(), step.load_message_view, step.store_message_view);
                    }
                    tags::append_valid(previous, before.hist(), last, known, mark, step.store_message_view, known, false);
                    register_top(self.directory(), previous, last + 1, mark, false);
                    self.stamp_log.borrow().append(tags::append(previous, last + 1, mark, false), &mut ledger);
                    let tracked stamp = self.stamp_log.borrow().observe(last + 1, mark, &ledger);
                    mark.preserve_links(step.store_message_view, vs@);
                    observation = LatestSample { stamp, before, after: pt, update: step };
                    contents = ((pt, ((design, ledger), stored)), cohort);
                }
            });
            result
        }};
        proof_with! { |= Tracked(observation) }
        word
    }

    #[inline]
    #[verus_spec(result =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(input): Tracked<Option<Activation>>,
            Tracked(dependency): Tracked<Option<DependentRead<'_>>>, Tracked(edit): Tracked<ChainEdit>
            -> receipt: Tracked<(Ghost<(AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData, HeadMark)>, Option<Activation>, Option<FrozenObservation>, ChainEditResult, Option<TaggedMutation>)>
        requires
            self.wf(),
            in_range(new, self.capacity()),
            valid_step(self.banks(), expected, new, input),
            dependency.is_some() ==> self.valid_dependency(expected, dependency.unwrap()),
            edit.valid(self.directory(), old(vs)@, expected as u32, new as u32,
                if dependency.is_some() { dependency.unwrap().observation.element().1.successor } else { None }),
        ensures ({
            let observation = receipt@.0;
            let returned = receipt@.1;
            let frozen = receipt@.2;
            let edited = receipt@.3;
            let mutation = receipt@.4;
            &&& mutation.is_some() == result.is_ok()
            &&& frozen.is_some() == (result.is_ok() && tag(new) == FROZEN)
            &&& observation@.0.loc() == self.loc()
            &&& observation@.1.loc() == self.loc()
            &&& final(vs)@.contains(old(vs)@)
            &&& match result {
                Ok(loaded) => {
                    let change = mutation.unwrap();
                    &&& change.during(self.loc(), self.history_id(), old(vs)@, final(vs)@)
                    &&& change.event == observation@.2
                    &&& change.previous.element().1 == observation@.3
                    &&& change.published.element().1.word == new
                    &&& (match edit {
                        ChainEdit::Push(owner) => change.published.element().1.successor == Some(owner.publication()),
                        _ => true,
                    })
                    &&& edited.describes(edit, true, expected as u32, self.directory(), observation@.2.store_message_view)
                    &&& loaded == expected
                    &&& observation@.3.word == expected
                    &&& dependency.is_some() ==> observation@.3 == dependency.unwrap().observation.element().1
                    &&& observation@.0.hist().is_max_timestamp(observation@.2.load_timestamp)
                    &&& observation@.1.hist().is_max_timestamp(observation@.2.load_timestamp + 1)
                    &&& update_success(observation@.0, observation@.1, old(vs)@, final(vs)@, expected, new, Ordering::AcqRel, observation@.2)
                    &&& (returned.is_some() <==> tag(new) == FROZEN)
                    &&& returned.is_some() ==> returned.unwrap().instance_id() == bank_of(self.banks(), expected)
                        && returned.unwrap().value().1
                    &&& frozen.is_some() ==> {
                        let frozen = frozen.unwrap();
                        &&& frozen.stamp.instance_id() == self.history_id()
                        &&& frozen.point.loc() == self.loc()
                        &&& frozen.seen(final(vs)@)
                        &&& frozen.time() == observation@.2.load_timestamp + 1
                        &&& frozen.mark().retirement == Some((tag(expected) & 1, returned.unwrap().value().0))
                    }
                },
                Err(actual) => {
                    &&& edited.describes(edit, false, expected as u32, self.directory(), final(vs)@)
                    &&& actual != expected
                    &&& in_range(actual, self.capacity())
                    &&& update_fail(observation@.0, observation@.1, old(vs)@, final(vs)@, actual, Ordering::Acquire, observation@.2)
                    &&& returned == input
                },
            }
        }),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn replace(&self, expected: u64, new: u64) -> Result<u64, u64> {
        proof_decl! {
            let ghost prior;
            let ghost post;
            let ghost event;
            let ghost previous_mark;
            let tracked returned;
            let tracked frozen;
            let tracked edited;
            let tracked mutation;
        }
        let result = verus_exec_expr! {{
            let result;
            open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                let tracked ((mut pt, (((mut permit, mut recent), mut ledger), mut stored)), cohort) = contents;
                let ghost before = pt;
                let ghost caller = vs@;
                let (out, Ghost(step)) = self.atomic.compare_exchange(
                    expected, new, Ordering::AcqRel, Ordering::Acquire, Tracked(vs), Tracked(&mut pt),
                );
                result = out;
                proof {
                    let first = self.invariant@.constant().1;
                    let last = last_of(before, first);
                    previous_mark = ledger.value().marks[last];
                    if out.is_ok() {
                        if let Some(dependency) = &dependency {
                            self.matches_dependent_read(dependency, permit.tracked_borrow(),
                                &ledger, before, last, generations(recent));
                        }
                        advance(before, pt, first, last, expected, new, step);
                        last_is_unique(pt, first, last + 1);
                        let old_known = generations(recent);
                        let previous = ledger.value();
                        if tag(new) == FROZEN {
                            returned = permit;
                            permit = None;
                        } else if tag(expected) == FROZEN && tag(new) < FROZEN {
                            let tracked activation = input.tracked_unwrap();
                            let new_tag = tag(new);
                            assert(new_tag < 2);
                            assert(new_tag & 1 == new_tag) by (bit_vector) requires new_tag < 2,;
                            if new_tag == 0 {
                                let tracked (active, published) = publish_bank(
                                    &self.models.borrow().0, &recent.0.0, activation,
                                );
                                permit = Some(active);
                                recent.0 = (Some(published), recent.0.0);
                            } else {
                                let tracked (active, published) = publish_bank(
                                    &self.models.borrow().1, &recent.1.0, activation,
                                );
                                permit = Some(active);
                                recent.1 = (Some(published), recent.1.0);
                            }
                            returned = None;
                        } else {
                            returned = None;
                        }
                        ThreadView::contains_strict_contains(step.store_message_view, step.load_message_view);
                        let shape = stored.value().unwrap();
                        shape.preserve_view(self.directory(), step.load_message_view, step.store_message_view);
                        let tracked owners = self.chain_storage.borrow().take(shape, &mut stored);
                        let tracked chain = OwnedChain { order: shape.order, owners };
                        let tracked (applied, effect) = chain.apply(
                            edit, self.directory(), caller, step.store_message_view, new as u32,
                        );
                        let successor = applied.top_publication();
                        applied.publish_top(self.directory(), step.store_message_view);
                        self.chain_storage.borrow().put(applied, &mut stored, applied.owners);
                        edited = effect;
                        let mark = HeadMark {
                            word: new,
                            generation: if tag(new) < FROZEN { Some(permit.unwrap().value().0) } else { None },
                            revision: last + 1,
                            successor,
                            cohort_view: if tag(new) == COHORT { Some(step.store_message_view) } else { None },
                            retirement: if tag(new) == FROZEN {
                                Some((tag(expected) & 1, previous_mark.generation.unwrap()))
                            } else {
                                None
                            },
                        };
                        ThreadView::contains_refl(step.store_message_view);
                        let known = generations(recent);
                        tags::new_stamp(previous, before.hist(), last, old_known, mark, known);
                        tags::append_valid(previous, before.hist(), last, old_known, mark, step.store_message_view, known, true);
                        register_top(self.directory(), previous, last + 1, mark, true);
                        let tracked observed = self.stamp_log.borrow().observe(last, previous_mark, &ledger);
                        self.stamp_log.borrow().append(tags::append(previous, last + 1, mark, true), &mut ledger);
                        let tracked published = self.stamp_log.borrow().observe(last + 1, mark, &ledger);
                        mutation = Some(TaggedMutation {
                            previous: observed, published: published.clone(), before, after: pt,
                            event: step, entered: caller, exited: vs@,
                        });
                        if tag(new) == FROZEN {
                            frozen = Some(FrozenObservation { stamp: published, point: pt });
                        } else {
                            frozen = None;
                        }
                    } else {
                        returned = input;
                        frozen = None;
                        edited = ChainEditResult::lost(edit);
                        mutation = None;
                    }
                    prior = before;
                    post = pt;
                    event = step;
                    contents = ((pt, (((permit, recent), ledger), stored)), cohort);
                }
            });
            result
        }};
        proof_with! { |= Tracked((Ghost((prior, post, event, previous_mark)), returned, frozen, edited, mutation)) }
        result
    }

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
    pub(super) fn read_cohort(&self) -> u64 {
        proof_decl! { let tracked ready; }
        let word = verus_exec_expr! {{
            let result;
            open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                let tracked (_, (point, ((_, started), _))) = &contents;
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
}

impl TaggedHead {
    #[inline]
    #[verus_verify(rlimit(20))]
    #[verus_spec(word =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&CohortReady>,
            Tracked(recheck): Tracked<Option<(&BackingInvariant, RootDependency<'_>)>>,
            Ghost(expected): Ghost<(u32, usize)>
            -> evidence: Tracked<CohortSample>
        requires self.wf(), ready.instance_id() == self.history_id(),
            order == Ordering::Acquire || order == Ordering::AcqRel,
            recheck.is_some() ==> {
                let (backing, pin) = recheck.unwrap();
                let encoding = cohort_encoding(self.capacity());
                &&& encoding.valid(expected.0, expected.1) && encoding.record_id(expected.1)
                &&& backing.constant().1 == self.backing_id()
                &&& backing.namespace() != self.namespace()
                &&& pin.count.namespace() != self.namespace() && pin.count.namespace() != backing.namespace()
                &&& pin.count.backing_id() == self.backing_id()
                &&& self.registered_records().dom().contains(expected.1 as nat)
                &&& self.registered_records()[expected.1 as nat] == pin.count.key()
                &&& pin.acquired(self.record_registry(), expected.1, old(vs)@)
            },
        ensures
            recheck.is_some() && word == cohort_encoding(self.capacity()).word(expected.0, expected.1) ==> {
                let pin = recheck.unwrap().1;
                &&& evidence@.message.value().identity == Some((pin.units.publication.instance_id(), pin.units.birth))
                &&& evidence@.message.value().publication == Some(pin.units.publication.value())
                &&& pin.units.acquired(pin.count, final(vs)@, pin.amount)
            },
            evidence@.message.instance_id() == self.record_log_id(),
            evidence@.message.key() == evidence@.event.load_timestamp,
            evidence@.message.value().view == evidence@.event.load_message_view,
            evidence@.message.value().word == word,
            evidence@.message.value().decoded(cohort_encoding(self.capacity()), self.record_registry()),
            evidence@.message.value().decoded_tip(cohort_encoding(self.capacity()), (self.directory(), self.capacity())),
            evidence@.message.value().decoded_closure(cohort_encoding(self.capacity()), self.inline_registration()),
            evidence@.message.value().publication.is_some() ==>
                registered_publication(evidence@.message.value().publication.unwrap(), self.registered_records()),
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
            final(vs)@.contains(old(vs)@),
        opens_invariants [self.namespace(),
            if recheck.is_some() { recheck.unwrap().0.namespace() } else { self.namespace() },
            if recheck.is_some() { recheck.unwrap().1.count.namespace() } else { self.namespace() }]
        no_unwind
    )]
    pub(super) fn sample_cohort(&self, order: Ordering) -> u64 {
        proof_decl! { let tracked evidence; }
        let word = verus_exec_expr! {{
            let tracked backing_credit = create_open_invariant_credit();
            let tracked pin_credit = create_open_invariant_credit();
            let result;
            open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                let tracked (tagged, (mut point, mut held)) = contents;
                let ghost before = point;
                let ghost entered = vs@;
                let (word, Ghost(step)) = self.cohort.fetch_or(0, order, Tracked(vs), Tracked(&mut point));
                result = word;
                proof {
                    assert(word | 0u64 == word) by (bit_vector);
                    assert(before.hist().contains_timestamp(step.load_timestamp));
                    assert(before.hist().value(step.load_timestamp) == word);
                    self.stamp_log.borrow().cohort_is_ready(ready.element(), &held.0.1, ready);
                    let ghost preceding = held;
                    let tracked messages = advance_cohort(self.record_roots.borrow(), self.invariant@.constant(),
                        before, &point, &mut held, preceding, word, word, step);
                    let tracked debt = self.record_roots.borrow().read_debt(&held.1, &messages.0);
                    let encoding = cohort_encoding(self.capacity());
                    if recheck.is_some() && word == encoding.word(expected.0, expected.1) {
                        let tracked (backing, pin) = recheck.tracked_unwrap();
                        self.confirm_sample_pin(point, &held, word, step, expected, entered, vs@,
                            pin, backing, backing_credit, pin_credit);
                        assert(messages.0.value().publication == held.1.value().publication());
                        assert(messages.0.value().identity == held.1.value().root);
                    }
                    evidence = CohortSample { message: messages.0, debt, before, after: point, event: step };
                    contents = (tagged, (point, held));
                }
            });
            result
        }};
        proof_with! { |= Tracked(evidence) }
        word
    }
}

impl TaggedHead {
    #[inline]
    #[verus_verify(rlimit(30))]
    #[verus_spec(result =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(proposal): Tracked<Option<RootProposal>>,
            Tracked(dependency): Tracked<Option<RootDependency<'_>>>,
            Ghost(previous): Ghost<(u32, usize)>, Ghost(next): Ghost<(u32, usize)>, Ghost(action): Ghost<CohortAction>,
            Tracked(edit): Tracked<RootEdit>, Tracked(backing): Tracked<&BackingInvariant>,
            Tracked(debts): Tracked<&DebtInvariant>,
            Tracked(push_pin): Tracked<Option<(&ReferenceCount, ReferenceUnits)>>,
            Tracked(catalog): Tracked<Option<&SlotActorCatalog>>
            -> evidence: Tracked<(CohortCas, Option<RootProposal>, Option<ReferenceUnits>, Option<RootEdit>,
                Option<RootEffect>, Option<ReferenceUnits>, Option<DebtCommitted>, Option<RawActorRight>)>
        requires
            self.wf(), expected != UNINITIALIZED, new != UNINITIALIZED,
            backing.constant().1 == self.backing_id(), backing.namespace() != self.namespace(),
            debts.constant() == (self.record_registry(), self.debt_id()),
            debts.namespace() != self.namespace() && debts.namespace() != backing.namespace(),
            edit.fresh.is_some() ==> edit.fresh.unwrap().covered(self.backing_id()),
            edit.ticket.is_some() ==> {
                let (pop, handle) = edit.ticket.unwrap();
                &&& handle.instance_id() == self.backing_id()
                &&& handle.key() == (MemberKey { epoch: pop.epoch(), pending: pop.instance(), member: MemberId::Pop(pop.id()) })
            },
            ({
                let encoding = cohort_encoding(self.capacity());
                &&& encoding.valid(previous.0, previous.1) && encoding.word(previous.0, previous.1) == expected
                &&& encoding.valid(next.0, next.1) && encoding.word(next.0, next.1) == new
                &&& CohortRecords::proposed_root(encoding, previous, next, self.record_registry(), action, proposal, old(vs)@, self.backing_id())
                &&& edit.offered(action, self.inline_registration(), previous, encoding, self.record_log_id(), self.record_registry(), proposal, old(vs)@)
                &&& proposal.is_some() ==> {
                    &&& registered_publication(proposal.unwrap().0.value(), self.registered_records())
                    &&& registered_epoch(proposal.unwrap().0.value(), self.registered_epochs(), self.inline_registration())
                }
                &&& dependency.is_some() == (action != CohortAction::Push && action.dependent(encoding, previous.1))
                &&& push_pin.is_some() == (action == CohortAction::Push && encoding.record_id(previous.1))
                &&& catalog.is_some() == push_pin.is_some()
                &&& push_pin.is_some() ==> {
                    let (count, units) = push_pin.unwrap();
                    &&& count.wf() && count.backing_id() == self.backing_id()
                    &&& count.namespace() != self.namespace() && count.namespace() != backing.namespace()
                    &&& self.registered_records().dom().contains(previous.1 as nat)
                    &&& self.registered_records()[previous.1 as nat] == count.key()
                    &&& count.key().index == previous.1 && count.key().registry == self.record_registry()
                    &&& units.acquired(count, old(vs)@, 1)
                    &&& units.raw_actor().is_some() && carries_raw(units.token.multiset(), units.raw_actor())
                    &&& count.slot_catalog() == (catalog.unwrap().id(), catalog.unwrap().capacity())
                    &&& edit.observed.is_some()
                    &&& edit.observed.unwrap().value().identity == Some((units.publication.instance_id(), units.birth))
                    &&& edit.observed.unwrap().value().publication == Some(units.publication.value())
                }
                &&& dependency.is_some() ==> {
                    let guarded = dependency.unwrap();
                    &&& guarded.acquired(self.record_registry(), previous.1, old(vs)@)
                    &&& guarded.count.namespace() != self.namespace() && guarded.count.namespace() != backing.namespace()
                    &&& guarded.count.backing_id() == self.backing_id()
                    &&& self.registered_records().dom().contains(previous.1 as nat)
                    &&& self.registered_records()[previous.1 as nat] == guarded.count.key()
                    &&& edit.observed.is_some()
                    &&& edit.observed.unwrap().value().identity == Some((guarded.units.publication.instance_id(), guarded.units.birth))
                    &&& edit.observed.unwrap().value().publication == Some(guarded.units.publication.value())
                }
            }),
        ensures
            final(vs)@.contains(old(vs)@),
            evidence@.0.before.loc() == self.cohort_loc(), evidence@.0.after.loc() == self.cohort_loc(),
            evidence@.0.event.success_order == Ordering::AcqRel,
            evidence@.0.event.failure_order == Some(Ordering::Acquire), evidence@.0.event.weak == Some(false),
            evidence@.0.before.get_timestamp(old(vs)@).is_some() ==>
                evidence@.0.before.get_timestamp(old(vs)@).unwrap() <= evidence@.0.event.load_timestamp,
            if result.is_ok() {
                evidence@.1.is_none() && evidence@.3.is_none() && evidence@.4.is_some() && evidence@.5.is_none()
            } else {
                evidence@.1 == proposal && evidence@.2.is_none() && evidence@.3 == Some(edit) && evidence@.4.is_none()
                    && evidence@.5 == if push_pin.is_some() { Some(push_pin.unwrap().1) } else { None }
                    && evidence@.6.is_none() && evidence@.0.prior_debt.is_none()
            },
            evidence@.7.is_some() == (result.is_ok() && push_pin.is_some()),
            evidence@.7.is_some() ==> {
                let permit = evidence@.7.unwrap();
                permit.instance_id() == catalog.unwrap().id()
                    && permit.key() == push_pin.unwrap().1.raw_actor().unwrap()
                    && permit.value().is_none()
            },
            evidence@.0.roots.is_some() == result.is_ok(),
            result.is_ok() ==> {
                let (prior, following) = evidence@.0.roots.unwrap();
                let roots = (prior.value().publication, following.value().publication);
                let timestamp = evidence@.0.event.load_timestamp;
                let record_log = self.record_log_id();
                let encoding = cohort_encoding(self.capacity());
                &&& prior.instance_id() == record_log && prior.key() == timestamp
                &&& following.instance_id() == record_log && following.key() == timestamp + 1
                &&& prior.value().view == evidence@.0.event.load_message_view
                &&& following.value().view == evidence@.0.event.store_message_view
                &&& prior.value().describes(encoding, self.record_registry(), previous)
                &&& prior.value().publication.is_some() ==> {
                    &&& registered_publication(prior.value().publication.unwrap(), self.registered_records())
                    &&& prior.value().publication.unwrap().backed_by(self.backing_id())
                }
                &&& following.value().publication.is_some() ==> {
                    &&& registered_publication(following.value().publication.unwrap(), self.registered_records())
                    &&& following.value().publication.unwrap().backed_by(self.backing_id())
                }
                &&& (dependency.is_some() || push_pin.is_some()) ==> {
                    let held = if dependency.is_some() { *dependency.unwrap().units } else { push_pin.unwrap().1 };
                    &&& prior.value().identity == Some((held.publication.instance_id(), held.birth))
                    &&& prior.value().publication == Some(held.publication.value())
                }
                &&& following.value().describes(encoding, self.record_registry(), next)
                &&& prior.value().closure_describes(encoding, self.inline_registration(), previous)
                &&& following.value().closure_describes(encoding, self.inline_registration(), next)
                &&& following.value().closure.is_some() ==> {
                    following.value().closure.unwrap().cut == if action == CohortAction::Drain { previous.0 } else { 0 }
                }
                &&& prior.value().tip_describes(encoding, (self.directory(), self.capacity()), previous)
                &&& following.value().tip_describes(encoding, (self.directory(), self.capacity()), next)
                &&& edit.observed.is_some() ==> edit.observed.unwrap().value().tip == prior.value().tip
                &&& action == CohortAction::Push ==> following.value().tip.1 == Some(edit.owner.unwrap().publication())
                &&& (action == CohortAction::Admit || action == CohortAction::Drain) ==>
                    following.value().tip == prior.value().tip
                &&& action == CohortAction::Clear ==> following.value().tip == (END, None)
                &&& {
                    let effect = evidence@.4.unwrap();
                    let epoch = root_epoch(self.inline_registration(), prior.value().publication);
                    &&& effect.pop.is_some() == (action == CohortAction::Admit)
                    &&& effect.drain.is_some() == (action == CohortAction::Drain)
                    &&& effect.owner.is_some() == (action == CohortAction::Remove)
                    &&& effect.released.is_some() == (action == CohortAction::Remove)
                    &&& effect.released.is_some() ==> released_for(effect.released.unwrap(), edit.ticket.unwrap().1)
                    &&& effect.pop.is_some() ==> {
                        let (ticket, handle) = effect.pop.unwrap();
                        &&& ticket.epoch() == epoch.identity && ticket.domain() == epoch.domain && ticket.instance() == epoch.pending
                        &&& handle.instance_id() == self.backing_id()
                        &&& handle.key() == (MemberKey { epoch: epoch.identity, pending: epoch.pending, member: MemberId::Pop(ticket.id()) })
                        &&& matches_admission(handle, prior.value(), final(vs)@, 1)
                    }
                    &&& effect.drain.is_some() ==> {
                        let (right, handle) = effect.drain.unwrap();
                        &&& right.epoch() == epoch.identity && right.domain() == epoch.domain && right.instance() == epoch.pending
                        &&& right.cut() == previous.0 && handle.instance_id() == self.backing_id()
                        &&& handle.key() == (MemberKey { epoch: epoch.identity, pending: epoch.pending, member: MemberId::Drain })
                        &&& matches_admission(handle, prior.value(), final(vs)@, previous.0 as u64)
                    }
                    &&& effect.owner.is_some() ==> {
                        &&& owns_write(self.directory(), prior.value().tip.0 as nat, effect.owner.unwrap(), final(vs)@)
                        &&& prior.value().tip.1 == Some(effect.owner.unwrap().publication())
                        &&& effect.owner.unwrap().write.value().at == edit.link.unwrap().load.timestamp
                        &&& effect.owner.unwrap().write.value().successor == following.value().tip.0
                        &&& effect.owner.unwrap().write.value().successor == edit.link.unwrap().receipt.element().1
                    }
                }
                &&& proposal.is_some() ==> {
                    &&& roots.1 == Some(proposal.unwrap().0.value())
                    &&& following.value().identity == Some(candidate_key(proposal.unwrap().0))
                }
                &&& proposal.is_none() && encoding.record_id(next.1) ==>
                    roots.1 == roots.0 && following.value().identity == prior.value().identity
                &&& !encoding.record_id(next.1) ==> roots.1.is_none()
                &&& prior.value().describes_debt(self.cohort_loc()) && following.value().describes_debt(self.cohort_loc())
                &&& exact_debt(evidence@.0.prior_debt, prior.value(), self.debt_id())
                &&& evidence@.0.prior_debt.is_some() ==> debt_on_head(evidence@.0.prior_debt.unwrap().value(),
                    encoding, self.registered_records(), self.backing_id(), self.registered_epochs(), self.inline_registration())
                &&& evidence@.6.is_some() == (action == CohortAction::Push && previous.1 != encoding.empty_id())
                &&& evidence@.6.is_some() ==> {
                    let receipt = evidence@.6.unwrap();
                    &&& receipt.instance_id() == self.debt_id()
                    &&& Some(receipt.key()) == following.value().identity
                    &&& Some(receipt.value()) == following.value().debt
                    &&& receipt.value().install.before == evidence@.0.before
                    &&& receipt.value().install.after == evidence@.0.after
                    &&& receipt.value().install.event == evidence@.0.event
                    &&& debt_on_head(receipt.value(), encoding, self.registered_records(), self.backing_id(), self.registered_epochs(), self.inline_registration())
                    &&& receipt.value().install.entered == old(vs)@
                    &&& receipt.value().install.finished == final(vs)@
                    &&& receipt.value().install.previous_origin == if prior.value().identity.is_some() {
                        Some((prior.value().identity.unwrap(), prior.value().publication.unwrap()))
                    } else { None }
                }
                &&& evidence@.2.is_some() == (action != CohortAction::Push && encoding.record_id(previous.1) && previous.1 != next.1)
                &&& evidence@.2.is_some() ==> {
                    let retired = evidence@.2.unwrap();
                    let start = roots.0.unwrap();
                    let amount = previous.0 as u64 + 1;
                    &&& roots.0.is_some()
                    &&& retired.publication.value() == start
                    &&& prior.value().identity == Some((retired.publication.instance_id(), retired.birth))
                    &&& retired.acquired_for(start.binding.key, final(vs)@, amount as u64) && retired.ordinary()
                }
            },
            match result {
                Ok(word) => {
                    &&& word == expected
                    &&& evidence@.0.before.hist().is_max_timestamp(evidence@.0.event.load_timestamp)
                    &&& evidence@.0.after.hist().is_max_timestamp(evidence@.0.event.load_timestamp + 1)
                    &&& update_success(evidence@.0.before, evidence@.0.after, old(vs)@, final(vs)@,
                        expected, new, Ordering::AcqRel, evidence@.0.event)
                    &&& cohort_encoding(self.capacity()).valid_word(word)
                },
                Err(actual) => actual != expected && evidence@.0.before == evidence@.0.after
                    && (actual == UNINITIALIZED || cohort_encoding(self.capacity()).valid_word(actual))
                    && update_fail(evidence@.0.before, evidence@.0.after, old(vs)@, final(vs)@, actual, Ordering::Acquire, evidence@.0.event),
            },
        opens_invariants [self.namespace(), backing.namespace(), debts.namespace(),
            if dependency.is_some() { dependency.unwrap().count.namespace() }
                else if push_pin.is_some() { push_pin.unwrap().0.namespace() } else { self.namespace() }]
        no_unwind
    )]
    pub(super) fn compare_cohort(&self, expected: u64, new: u64) -> Result<u64, u64> {
        proof_decl! { let tracked evidence; }
        let out = verus_exec_expr! {{
            let tracked credit = create_open_invariant_credit();
            let tracked debt_credit = create_open_invariant_credit();
            let tracked escrow_credit = create_open_invariant_credit();
            let result;
            open_atomic_invariant!(backing.inner() => registered => {
            open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                let tracked (tagged, (mut point, ((mut chain, started), mut records))) = contents;
                let ghost before = point;
                let ghost caller = vs@;
                let (word, Ghost(step)) = self.cohort.compare_exchange(
                    expected, new, Ordering::AcqRel, Ordering::Acquire, Tracked(vs), Tracked(&mut point),
                );
                result = word;
                proof {
                    let observed = if word.is_ok() { expected } else { word.unwrap_err() };
                    assert(before.hist().contains_timestamp(step.load_timestamp));
                    assert(before.hist().value(step.load_timestamp) == observed);
                    if word.is_ok() {
                        let encoding = cohort_encoding(self.capacity());
                        let registry = self.record_registry();
                        let key = self.invariant@.constant();
                        let last = last_of(before, key.8);
                        advance(before, point, key.8, last, expected, new, step);
                        let ghost preceding = ((chain, started), records);
                        records.value().recover_match(encoding, registry, expected, previous);
                        ThreadView::contains_strict_contains(step.store_message_view, step.load_message_view);
                        assert(step.store_message_view.contains(caller));
                        records.value().recover_budget(encoding, expected, previous, step.load_message_view);
                        if proposal.is_some() {
                            let (right, budget, _) = proposal.unwrap();
                            budget.forward(right.value(), right.key(), key.13, next.0, caller, step.store_message_view);
                        }
                        if dependency.is_some() || push_pin.is_some() {
                            let tracked count;
                            let tracked pin;
                            let ghost amount;
                            if dependency.is_some() {
                                let tracked pinned = dependency.tracked_unwrap();
                                count = pinned.count;
                                pin = pinned.units;
                                amount = pinned.amount;
                            } else {
                                let tracked pinned = push_pin.tracked_borrow();
                                count = pinned.0;
                                pin = &pinned.1;
                                amount = 1;
                            }
                            let tracked budget = self.record_roots.borrow().live_budget(records.value().budget.unwrap(), &records);
                            let published = records.value().publication().unwrap();
                            let birth = records.value().root.unwrap().1;
                            let tracked (held, Ghost(weight)) = budget.live(&registered, published, birth, key.13, previous.0, step.load_message_view);
                            assert(held.publication.value().binding.key == count.key());
                            pin.forward(count, caller, vs@, amount);
                            held.forward_for(count.key(), step.load_message_view, vs@, weight);
                            count.agree_live(held, pin, credit, vs@, weight, amount);
                        }
                        let ghost previous_chain = chain.value().unwrap();
                        recover_chain(key, previous_chain, records.value(), expected, previous, step.load_message_view);
                        let tracked current_chain = self.rooted_chain.borrow().take(previous_chain, &mut chain);
                        if action == CohortAction::Clear {
                            let epoch = root_epoch(key.9, records.value().publication());
                            let tracked adopted = edit.adopted.tracked_borrow();
                            self.record_roots.borrow().observed_adoption(adopted.key(), adopted.value(), &records, adopted);
                            assert(records.value().adoptions.dom().contains(epoch));
                        }
                        let retained = previous.1 == next.1;
                        let tracked member_unit = if retained {
                            self.record_roots.borrow().withdraw_members(&mut records, encoding, previous,
                                (previous.0 - next.0) as u32, step.load_message_view, step.store_message_view)
                        } else { None };
                        let tracked hold;
                        if retained && member_unit.is_some() {
                            let tracked current = self.record_roots.borrow().live_budget(records.value().budget.unwrap(), &records);
                            hold = if current.hold.is_some() { Some(current.hold.tracked_borrow()) } else { None };
                        } else {
                            hold = None;
                        }
                        if retained {
                            let row = records.value();
                            let epoch = root_epoch(key.9, row.publication());
                            if row.publication().is_some() {
                                let publication = row.publication().unwrap();
                                assert(EpochRegistration::described_by(publication));
                                assert(member_unit.unwrap().publication.value() == publication);
                                assert(row.budget.unwrap().describes(publication, row.root.unwrap().1, key.13, next.0, step.store_message_view));
                                if epoch.identity.birth.is_some() {
                                    assert(hold.is_some());
                                    assert(*hold.unwrap() == row.budget.unwrap().hold.unwrap());
                                    assert(hold.unwrap().element().birth == member_unit.unwrap().birth);
                                }
                            } else {
                                assert(epoch.identity.birth.is_none());
                            }
                            assert(member_support(epoch.identity, epoch.pending, key.13, member_unit, hold));
                        }
                        let tracked (updated, effect) = apply_root_chain(key, self.record_roots.borrow(), &records,
                            current_chain, edit, proposal, action, previous, next,
                            step.load_message_view, caller, step.store_message_view, &mut registered, member_unit, hold);
                        let ghost tip = updated.tip();
                        self.rooted_chain.borrow().put(updated, &mut chain, updated);
                        let tracked (mut retired, draft, escrow) = self.record_roots.borrow().edit_root(&mut records, encoding, registry,
                            previous, next, action, proposal, tip, step.load_message_view, step.store_message_view, &mut registered);
                        let tracked mut committed = None;
                        let tracked mut ready_actor = None;
                        if action == CohortAction::Push && previous.1 != encoding.empty_id() {
                            let tracked proposal = draft.tracked_unwrap();
                            let prior = preceding.1.value();
                            let ghost previous_origin = if prior.root.is_some() {
                                Some((prior.root.unwrap(), prior.publication().unwrap()))
                            } else { None };
                            let tracked pin;
                            if push_pin.is_some() {
                                let tracked (count, units) = push_pin.tracked_unwrap();
                                let tracked bundle = retired.tracked_borrow();
                                let amount = (previous.0 + 1) as u64;
                                units.forward(count, caller, vs@, 1);
                                bundle.forward_for(count.key(), step.store_message_view, vs@, amount);
                                let tracked right = escrow.tracked_unwrap();
                                let tracked catalog = catalog.tracked_unwrap();
                                let tracked reference = count.proof_invariant();
                                let tracked settled;
                                open_atomic_invariant_in_proof!(escrow_credit => reference.inner() => temporary => {
                                    settled = count.escrow_unit(&mut temporary, units, right, catalog, vs@);
                                });
                                ready_actor = Some(settled.1);
                                pin = Some(settled.0);
                            } else {
                                pin = None;
                            }
                            let install = DebtInstall {
                                encoding, available: previous.0, previous: previous.1, previous_origin,
                                before, after: point, event: step, entered: caller, finished: vs@,
                            };
                            let tracked receipt = commit_predecessor(debt_credit, debts, self.record_roots.borrow(),
                                &mut records, proposal, retired, pin, install);
                            retired = None;
                            if prior.publication().is_some() {
                                let publication = prior.publication().unwrap();
                                assert(registered_publication(publication, key.10.1));
                                assert(registered_epoch(publication, key.15, key.9));
                                assert(publication.backed_by(key.13));
                            }
                            records.value().preserve_debts_on_head(prior, receipt, encoding, key.10.1, key.13, key.15, key.9);
                            assert(records.value().snapshot(new, step.store_message_view).describes_debt(key.7));
                            committed = Some(receipt);
                        }
                        if next.0 == 0 && next.1 != encoding.empty_id() {
                            let epoch = root_epoch(key.9, records.value().publication());
                            let cut = if action == CohortAction::Drain { previous.0 } else { 0 };
                            let view = step.store_message_view;
                            let closure = RootClosure { epoch, tip, cut, view };
                            self.record_roots.borrow().close(closure, &mut records);
                        }
                        records.value().record_match(encoding, registry, new, next);
                        records.value().record_budget(encoding, new, next, step.store_message_view);
                        let following = records.value();
                        assert(following.current_tip() == tip);
                        assert(following.snapshot(new, step.store_message_view).describes_debt(key.7));
                        if next.1 != encoding.empty_id() {
                            let epoch = root_epoch(key.9, following.publication());
                            assert(updated.ready(epoch, next.0, step.store_message_view));
                            assert(updated.active.is_some());
                            assert(!following.adoptions.dom().contains(epoch));
                        }
                        assert(chain_at_pair(key, updated, following, next, step.store_message_view));
                        if retired.is_some() {
                            let units = retired.unwrap();
                            let amount = previous.0 as u64 + 1;
                            assert(vs@.contains(step.store_message_view));
                            units.forward_for(units.publication.value().binding.key, step.store_message_view, vs@, amount as u64);
                        }
                        if effect.owner.is_some() {
                            let owner = effect.owner.unwrap();
                            owner.point.get_timestamp_monotonic(vs@, step.store_message_view);
                        }
                        preceding.1.value().describe_snapshot(encoding, registry, previous, step.load_message_view);
                        records.value().describe_snapshot(encoding, registry, next, step.store_message_view);
                        let tracked mut held = ((chain, started), records);
                        let tracked roots = advance_cohort(self.record_roots.borrow(), key,
                            before, &point, &mut held, preceding, expected, new, step);
                        roots.0.value().decode_closure(encoding, key.9, previous);
                        roots.1.value().decode_closure(encoding, key.9, next);
                        roots.0.value().decode_tip(encoding, key.9.domain, previous);
                        roots.1.value().decode_tip(encoding, key.9.domain, next);
                        assert(roots.0.value().describes(encoding, registry, previous));
                        assert(roots.1.value().describes(encoding, registry, next));
                        assert(roots.1.value().publication == held.1.value().publication());
                        let tracked prior_debt = self.record_roots.borrow().read_debt(&held.1, &roots.0);
                        evidence = (CohortCas { before, after: point, event: step, roots: Some(roots), prior_debt }, None, retired, None, Some(effect), None, committed, ready_actor);
                        contents = (tagged, (point, held));
                    } else {
                        evidence = (CohortCas { before, after: point, event: step, roots: None, prior_debt: None }, proposal, None, Some(edit), None, if push_pin.is_some() { Some(push_pin.tracked_unwrap().1) } else { None }, None, None);
                        contents = (tagged, (point, ((chain, started), records)));
                    }
                }
            });
            });
            result
        }};
        proof_with! { |= Tracked(evidence) }
        out
    }
}
#[verus_verify]
impl TaggedHead {
    #[inline]
    #[verus_spec(result =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(access): Tracked<&EpochAccess>,
            Tracked(closed): Tracked<&CohortRoots::messages>
            -> receipt: Tracked<(CohortRoots::adopted, Ghost<(AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData)>)>
        requires
            self.wf(), epoch.wf(), epoch.can_access(*access, old(vs)@),
            epoch.namespace() != self.namespace(), epoch.ref_count().namespace() != self.namespace(),
            epoch.namespace() != epoch.ref_count().namespace(),
            epoch.ref_count().key().3 == self.backing_id(),
            closed.instance_id() == self.record_log_id(), closed.value().closure.is_some(),
            {
                let closure = closed.value().closure.unwrap();
                let reset = epoch.access_reset(*access);
                &&& closure.tip.0 == top_slot
                &&& closure.epoch.identity == epoch.access_identity(*access)
                &&& closure.epoch.presence == epoch.presence_id()
                &&& closure.epoch.reset_at == reset.cursor.last
                &&& Some(closure.epoch.pending) == reset.pending
                &&& Some(closure.epoch.domain) == reset.domain
                &&& old(vs)@.contains(closure.view)
            },
        ensures
            final(vs)@.contains(old(vs)@),
            receipt@.0.instance_id() == self.record_log_id(),
            receipt@.0.key() == closed.value().closure.unwrap().epoch,
            receipt@.0.value() == epoch.access_reset(*access).cursor.last + 1,
            epoch.cursor_published(*access, final(vs)@),
            {
                let (before, after, event) = receipt@.1@;
                &&& before.loc() == epoch.cursor_loc() && after.loc() == epoch.cursor_loc()
                &&& event.success_order == Ordering::AcqRel && event.failure_order == Some(Ordering::Acquire)
                &&& event.weak == Some(false)
                &&& if result.is_ok() {
                    &&& result.unwrap() == INIT as u64
                    &&& event.load_timestamp + 1 == receipt@.0.value()
                    &&& before.hist().is_max_timestamp(event.load_timestamp)
                    &&& after.hist().is_max_timestamp(event.load_timestamp + 1)
                    &&& update_success(before, after, old(vs)@, final(vs)@, INIT as u64, top_slot as u64,
                        Ordering::AcqRel, event)
                } else {
                    &&& result.unwrap_err() != INIT as u64
                    &&& before == after
                    &&& event.load_timestamp >= receipt@.0.value()
                    &&& update_fail(before, after, old(vs)@, final(vs)@, result.unwrap_err(), Ordering::Acquire, event)
                }
            },
        opens_invariants iset![self.namespace(), epoch.namespace(), epoch.ref_count().namespace()].union(access.namespaces())
        no_unwind
    )]
    pub(super) fn adopt_epoch_cursor(&self, epoch: &Epoch, top_slot: u32) -> Result<u64, u64> {
        let next = top_slot as u64;
        let _count = epoch.count();
        let cursor_cell = epoch.cursor_cell();
        proof_decl! { let tracked receipt; }
        let result = verus_exec_expr! {{
            let result;
            let tracked backing_credit = create_open_invariant_credit();
            let tracked record_credit = create_open_invariant_credit();
            let tracked count_invariant = _count.proof_invariant();
            let tracked fields_invariant = epoch.fields_invariant();
            open_atomic_invariant!(count_invariant.inner() => count_state => {
                let ghost caller = vs@;
                let tracked writer = epoch.live_writer(&count_state, access, caller, backing_credit, record_credit);
                open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                    let tracked (tagged, (root, held)) = contents;
                    open_atomic_invariant!(fields_invariant.inner() => fields => {
                        let ghost before = fields.0.0;
                        proof { FieldsPred::expose_fields(fields_invariant.constant(), fields); }
                        let (exchanged, Ghost(event)) = cursor_cell.compare_exchange(
                            INIT as u64, next, Ordering::AcqRel, Ordering::Acquire,
                            Tracked(vs), Tracked(&mut fields.0.0),
                        );
                        result = exchanged;
                        proof {
                            fields.1.0.agree(writer);
                            let reset = epoch.access_reset(*access);
                            epoch.access_is_counted(*access, caller);
                            let physical_after = fields.0.0;
                            assert(before.loc() == epoch.cursor_loc() && physical_after.loc() == epoch.cursor_loc());
                            if exchanged.is_ok() {
                                assert(update_success(before, physical_after, caller, vs@, INIT as u64, next,
                                    Ordering::AcqRel, event));
                            } else {
                                assert(update_fail(before, physical_after, caller, vs@, exchanged.unwrap_err(), Ordering::Acquire, event));
                            }
                            reset.cursor.point.get_timestamp_loc(before, caller);
                            let tracked (updated, field_state, adopted) = finish_handoff(
                                self.invariant@.constant(), self.record_roots.borrow(), self.rooted_chain.borrow(),
                                root, held, closed, fields_invariant.constant(), fields, before, exchanged, next,
                                event, caller, vs@,
                            );
                            fields = field_state;
                            contents = (tagged, (root, updated));
                            if exchanged.is_ok() {
                                assert(event.load_timestamp == reset.cursor.last);
                                assert(event.load_timestamp + 1 == adopted.value());
                            }
                            receipt = (adopted, Ghost((before, physical_after, event)));
                        }
                    });
                });
            });
            result
        }};
        proof_with! { |= Tracked(receipt) }
        result
    }

    #[inline]
    #[verus_spec(outcome =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(stamp): Tracked<MarkObservation>,
            Tracked(trace): Tracked<ChainWalk>, Ghost(links): Ghost<Seq<NextLink>>,
            Ghost(frozen): Ghost<u64>, Ghost(walk_view): Ghost<ThreadView>, Ghost(length): Ghost<u32>,
            Ghost(encoding): Ghost<Encoding> -> created: Tracked<(CohortReady, Ghost<Option<Seq<u32>>>)>
        requires
            self.wf(), self.observes(frozen, stamp, walk_view), tag(frozen) == COHORT,
            old(vs)@.contains(walk_view),
            trace.from_links(links, frozen as u32, walk_view), trace.length_result(links.len(), Some(length)),
            describes_links(self.directory(), links), links.len() == self.capacity() < END,
            forall|slot: nat| #[trigger] self.directory().dom().contains(slot) ==> slot < links.len(),
            encoding.wf(), encoding.capacity() == self.capacity(),
            word == encoding.word(length, if length == 0 { (2 * self.capacity()) as usize } else { FIRST_EPOCH }),
            word != UNINITIALIZED,
        ensures
            final(vs)@.contains(old(vs)@),
            created@.0.instance_id() == self.history_id(),
            outcome.is_ok() == created@.1@.is_some(),
            outcome.is_ok() ==> created@.1@.unwrap().len() == length && top(created@.1@.unwrap()) == frozen as u32,
            outcome.is_ok() ==> trace.slots == created@.1@.unwrap().push(END),
            outcome.is_ok() ==> created@.0.element().order == created@.1@.unwrap()
                && created@.0.element().word == word,
        opens_invariants [self.namespace()]
        no_unwind
    )]
    fn initialize_cohort(&self, word: u64) -> Result<u64, u64> {
        proof_decl! { let ghost initial_order; let tracked ready; }
        let result = verus_exec_expr! {{
            let result;
            open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                let tracked ((tagged, ((design, ledger), mut stored)), (mut point, ((mut held, mut started), mut records))) = contents;
                let ghost before = point;
                let ghost caller = vs@;
                let (replaced, Ghost(step)) = self.cohort.compare_exchange(
                    UNINITIALIZED, word, Ordering::AcqRel, Ordering::Acquire, Tracked(vs), Tracked(&mut point),
                );
                result = replaced;
                proof {
                    if replaced.is_ok() {
                        let first = self.invariant@.constant().8;
                        let last = last_of(before, first);
                        advance(before, point, first, last, UNINITIALIZED, word, step);
                        last_is_unique(point, first, last + 1);
                        let tracked chain = self.take_frozen_chain(&mut stored, &ledger, &stamp, &trace,
                            tagged, generations(design.1), links, frozen, walk_view, Some(length));
                        initial_order = Some(chain.order);
                        assert(length <= self.capacity());
                        let record = if length == 0 { (2 * self.capacity()) as usize } else { FIRST_EPOCH };
                        assert(encoding.valid(length, record));
                        assert(encoding.word(length, record) == word);
                        assert(encoding.valid_word(word)) by {
                            let entry = (length, record);
                            assert(encoding.valid(entry.0, entry.1));
                            assert(encoding.word(entry.0, entry.1) == word);
                        }
                        assert(encoding == cohort_encoding(self.capacity()));
                        assert(cohort_encoding(self.capacity()).valid_word(word));
                        assert(step.store_message_view.contains(walk_view));
                        chain.preserve_view(self.directory(), walk_view, step.store_message_view);
                        let origin = CohortOrigin { at: last + 1, word, count: length, order: chain.order };
                        let preceding = records.value();
                        assert(preceding.matches_word(encoding, self.record_registry(), UNINITIALIZED));
                        preceding.before_initialization(encoding, self.record_registry(), step.load_message_view);
                        assert(preceding.closure.is_none());
                        if length != 0 {
                            self.record_roots.borrow().begin_inline((top(chain.order), chain.top_publication()), &mut records);
                        }
                        records.value().record_match(encoding, self.record_registry(), word, (length, record));
                        records.value().record_budget(encoding, word, (length, record), step.store_message_view);
                        let prior = records.value();
                        let tracked _publication = self.record_roots.borrow().write_message(
                            last + 1, word, step.store_message_view, &mut records);
                        records.value().preserve_after_message(prior, encoding, self.record_registry(),
                            word, step.store_message_view);
                        assert(prior.messages == preceding.messages);
                        append_cohort_record(before, point, preceding, records.value(), last, word, step);
                        let tracked dormant = self.rooted_chain.borrow().take(held.value().unwrap(), &mut held);
                        let tracked initialized = dormant.initialize(chain, self.inline_registration(), length, step.store_message_view);
                        self.rooted_chain.borrow().put(initialized, &mut held, initialized);
                        assert(records.value().closure.is_none());
                        assert(chain_at_pair(self.invariant@.constant(), initialized, records.value(), (length, record), step.store_message_view));
                        ready = self.stamp_log.borrow().start_cohort(origin, &mut started);
                        let key = self.invariant@.constant();
                        let now = records.value();
                        assert(last_of(point, key.8) == last + 1);
                        assert(chain_at_word(key, held.value().unwrap(), now, word, step.store_message_view));
                        assert(cohort_record_history(point, now, last + 1));
                        assert(now.registered(key.10.1));
                        assert(now.matches_word(encoding, key.10.0, word));
                        assert(now.budget_matches(encoding, word, step.store_message_view));
                        assert(now.seen(step.store_message_view));
                        assert(cohort_valid(key, (point, ((held, started), records))));

                    } else {
                        initial_order = None;
                        let observed = replaced.unwrap_err();
                        assert(before.hist().contains_timestamp(step.load_timestamp));
                        assert(before.hist().value(step.load_timestamp) == observed);
                        assert(observed != UNINITIALIZED);
                        ready = self.stamp_log.borrow().observe_cohort(started.value().unwrap(), &started);
                    }
                    contents = ((tagged, ((design, ledger), stored)), (point, ((held, started), records)));
                }
            });
            result
        }};
        proof_with! { |= Tracked((ready, Ghost(initial_order))) }
        result
    }

    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches readiness to the unit return"
    )]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(stamp): Tracked<MarkObservation>,
            Tracked(trace): Tracked<ChainWalk>, Ghost(links): Ghost<Seq<NextLink>>,
            Ghost(frozen): Ghost<u64>, Ghost(walk_view): Ghost<ThreadView> -> ready: Tracked<CohortReady>
        requires
            self.wf(), self.observes(frozen, stamp, walk_view), tag(frozen) == COHORT,
            old(vs)@.contains(walk_view),
            trace.from_links(links, frozen as u32, walk_view), trace.length_result(links.len(), None),
            describes_links(self.directory(), links), links.len() == self.capacity() < END,
            forall|slot: nat| #[trigger] self.directory().dom().contains(slot) ==> slot < links.len(),
        ensures
            final(vs)@.contains(old(vs)@),
            ready@.instance_id() == self.history_id(),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    fn confirm_failed_walk(&self) {
        proof_decl! { let tracked ready; }
        let observed = verus_exec_expr! {{
            let observed;
            open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                let tracked ((tagged, ((design, ledger), mut stored)), (mut point, mut held)) = contents;
                let ghost before = point;
                let (word, Ghost(step)) = self.cohort.fetch_or(0, Ordering::AcqRel, Tracked(vs), Tracked(&mut point));
                observed = word;
                proof {
                    assert(word | 0u64 == word) by (bit_vector);
                    assert(before.hist().contains_timestamp(step.load_timestamp));
                    assert(before.hist().value(step.load_timestamp) == word);
                    let ghost preceding = held;
                    let tracked _messages = advance_cohort(self.record_roots.borrow(), self.invariant@.constant(),
                        before, &point, &mut held, preceding, word, word, step);
                    if word == UNINITIALIZED {
                        let tracked _chain = self.take_frozen_chain(&mut stored, &ledger, &stamp, &trace,
                            tagged, generations(design.1), links, frozen, walk_view, None);
                        assert(false);
                    }
                    ready = self.stamp_log.borrow().observe_cohort(held.0.1.value().unwrap(), &held.0.1);
                    contents = ((tagged, ((design, ledger), stored)), (point, held));
                }
            });
            observed
        }};
        assert_ne!(observed, UNINITIALIZED);
        proof_with! { |= Tracked(ready) }
        ()
    }

    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches readiness to the unit return"
    )]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(stamp): Tracked<MarkObservation>,
            Ghost(links_ns): Ghost<int> -> ready: Tracked<CohortReady>
        requires
            self.wf(), self.observes(frozen, stamp, old(vs)@), tag(frozen) == COHORT,
            encoding.wf(), encoding.capacity() == self.capacity(), self.capacity() < END,
            describes_links(self.directory(), links@), links@.len() == self.capacity(),
            forall|slot: nat| #[trigger] self.directory().dom().contains(slot) ==> slot < links@.len(),
            forall|i: int| 0 <= i < links@.len() ==> {
                let link = #[trigger] links@[i];
                link.wf() && link.namespace() == links_ns
            },
        ensures
            final(vs)@.contains(old(vs)@),
            ready@.instance_id() == self.history_id(),
    )]
    pub(super) fn prepare_cohort(&self, encoding: &Encoding, links: &[NextLink], frozen: u64) {
        proof_decl! { let ghost prior = vs@; let tracked existing; }
        let current = {
            proof_with! { Tracked(&mut *vs) => Tracked(existing) }
            self.read_cohort()
        };
        if current != UNINITIALIZED {
            proof_decl! { let tracked ready = existing.tracked_unwrap(); }
            return {
                proof_with! { |= Tracked(ready) }
                ()
            };
        }
        let slot = low_index(frozen);
        proof_decl! { let ghost walk_view = vs@; let tracked trace; let ghost length; }
        proof! { stamp.element().1.preserve_links(prior, walk_view); }
        let initial = if slot == END {
            proof! {
                trace = ChainWalk::start(slot, links@, walk_view);
                length = 0u32;
            }
            let empty = encoding.bound(0);
            encoding.pack(0, empty)
        } else {
            proof_decl! { let tracked walked; }
            let count = {
                proof_with! { Tracked(&mut *vs), Ghost(links_ns) => Tracked(walked) }
                NextLink::chain_length(links, slot)
            };
            let Some(count) = count else {
                proof_decl! { let tracked ready; }
                proof_with! {
                    Tracked(&mut *vs), Tracked(stamp), Tracked(walked), Ghost(links@),
                    Ghost(frozen), Ghost(walk_view) => Tracked(ready)
                }
                self.confirm_failed_walk();
                return {
                    proof_with! { |= Tracked(ready) }
                    ()
                };
            };
            proof! { trace = walked; length = count; }
            encoding.pack(count, FIRST_EPOCH)
        };
        proof_decl! { let tracked created; }
        let _ = {
            proof_with! {
                Tracked(&mut *vs), Tracked(stamp), Tracked(trace), Ghost(links@),
                Ghost(frozen), Ghost(walk_view), Ghost(length), Ghost(*encoding) => Tracked(created)
            }
            self.initialize_cohort(initial)
        };
        proof_decl! { let tracked ready = created.0; }
        proof_with! { |= Tracked(ready) }
        ()
    }
}

#[verus_verify]
impl TaggedHead {
    #[inline]
    #[verus_spec(word =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&CohortReady>,
            Tracked(recheck): Tracked<Option<(&BackingInvariant, RootDependency<'_>)>>,
            Ghost(expected): Ghost<(u32, usize)>
            -> evidence: Tracked<CohortSample>
        requires self.wf(), ready.instance_id() == self.history_id(),
            recheck.is_some() ==> {
                let (backing, pin) = recheck.unwrap();
                let encoding = cohort_encoding(self.capacity());
                &&& encoding.valid(expected.0, expected.1) && encoding.record_id(expected.1)
                &&& backing.constant().1 == self.backing_id()
                &&& backing.namespace() != self.namespace()
                &&& pin.count.namespace() != self.namespace() && pin.count.namespace() != backing.namespace()
                &&& pin.count.backing_id() == self.backing_id()
                &&& self.registered_records().dom().contains(expected.1 as nat)
                &&& self.registered_records()[expected.1 as nat] == pin.count.key()
                &&& pin.acquired(self.record_registry(), expected.1, old(vs)@)
            },
        ensures
            recheck.is_some() && word == cohort_encoding(self.capacity()).word(expected.0, expected.1) ==> {
                let pin = recheck.unwrap().1;
                &&& evidence@.message.value().identity == Some((pin.units.publication.instance_id(), pin.units.birth))
                &&& evidence@.message.value().publication == Some(pin.units.publication.value())
                &&& pin.units.acquired(pin.count, final(vs)@, pin.amount)
            },
            evidence@.message.instance_id() == self.record_log_id(),
            evidence@.message.key() == evidence@.event.load_timestamp,
            evidence@.message.value().view == evidence@.event.load_message_view,
            evidence@.message.value().word == word,
            evidence@.message.value().decoded(cohort_encoding(self.capacity()), self.record_registry()),
            evidence@.message.value().decoded_tip(cohort_encoding(self.capacity()), (self.directory(), self.capacity())),
            evidence@.message.value().decoded_closure(cohort_encoding(self.capacity()), self.inline_registration()),
            evidence@.message.value().publication.is_some() ==>
                registered_publication(evidence@.message.value().publication.unwrap(), self.registered_records()),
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
            final(vs)@.contains(old(vs)@),
        opens_invariants [self.namespace(),
            if recheck.is_some() { recheck.unwrap().0.namespace() } else { self.namespace() },
            if recheck.is_some() { recheck.unwrap().1.count.namespace() } else { self.namespace() }]
        no_unwind
    )]
    pub(super) fn current(&self) -> u64 {
        proof_decl! { let tracked evidence; }
        let word = {
            proof_with! { Tracked(vs), Tracked(ready), Tracked(recheck), Ghost(expected) => Tracked(evidence) }
            self.sample_cohort(Ordering::Acquire)
        };
        proof_with! { |= Tracked(evidence) }
        word
    }
}
