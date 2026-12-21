// verus: proven
//! Reusable cursor and suffix fields of a detached epoch.

use core::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::ghost_var::GhostVarAuth;
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

use super::epoch_count::EpochCount;
#[cfg(verus_keep_ghost)]
use super::epoch_count::{EpochPred, State as CountState};
use super::free_ids::{FreeIds, StorageError};
#[cfg(verus_keep_ghost)]
use super::trusted::epoch_charges::epoch_charges;
#[cfg(verus_keep_ghost)]
use super::trusted::id_model::{IdLease, IdRelease};
#[cfg(verus_keep_ghost)]
use super::trusted::metadata::{EpochSlot, MetadataVacancy, VacantEpoch};
use super::trusted::{EpochFieldKey as FieldKey, EpochFields as Fields, EpochWriter};
#[cfg(verus_keep_ghost)]
use super::trusted::{EpochReset, IdStart, MetadataKey};
#[cfg(verus_keep_ghost)]
use super::word::END;
use super::word::INIT;

#[cfg(verus_keep_ghost)]
pub(super) use super::trusted::epoch_retirement::EpochRetirement;
#[cfg(verus_keep_ghost)]
pub(super) use super::trusted::epoch_word::{CursorObservation, CursorUser};

#[cfg(verus_keep_ghost)]
use super::link::NextLink;
#[cfg(verus_keep_ghost)]
use super::trusted::backings::{
    BackingInvariant, BackingPred, BackingState, MemberId, MemberKey, ReleasedBacking, released_for,
};
#[cfg(verus_keep_ghost)]
use super::trusted::chain::{LinkDirectory, OwnedChain, owns_write, top};
#[cfg(verus_keep_ghost)]
use super::trusted::epoch_refs::{
    EpochIdentity, EpochLease, EpochPublication, EpochStartPublication, EpochZero,
};
#[cfg(verus_keep_ghost)]
use super::trusted::epoch_word::{
    EpochAccess, EpochAdoption, EpochBinding, EpochLinks, EpochRegion, EpochSegments, SuffixWalk,
    advance_epoch_word, epoch_last, epoch_presence, reset_epoch_word, start_epoch_word,
};
#[cfg(verus_keep_ghost)]
use super::trusted::link_model::{LinkOwner, SeenLink, describes_links};
#[cfg(verus_keep_ghost)]
use super::trusted::pending::{
    BackedDrain, BackedPop, PendingBinding, PendingEpoch, PendingSeal, PendingSuffix,
};
#[cfg(verus_keep_ghost)]
use super::trusted::record_fields::FieldStamp;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub(super) type FieldInvariant = ObjectiveInvariant<FieldKey, Fields, FieldsPred>;

pub(super) struct Epoch {
    refs: EpochCount,
    pub(super) cursor: PAtomicWeakU64,
    suffix: PAtomicWeakU32,
    #[allow(dead_code, reason = "only proofs open the reset and field history invariant")]
    fields: Tracked<FieldInvariant>,
    #[allow(dead_code, reason = "only proofs borrow the first epoch's permanent writer")]
    permanent: Tracked<Option<EpochWriter>>,
}

pub(super) struct FieldsPred;

impl InvariantPredicate<FieldKey, Fields> for FieldsPred {
    closed spec fn inv(key: FieldKey, fields: Fields) -> bool {
        let ((cursor, suffix), (writer, (events, (live, present)))) = fields;
        let segments = live.value().active;
        let reset = writer@;
        &&& cursor.loc() == key.0 && suffix.loc() == key.1 && writer.id() == key.2
        &&& reset.initialized()
        &&& reset.presence == key.4
        &&& events.id() == key.4 && live.instance_id() == key.4
        &&& live.value().generation == reset.cursor.last
        &&& live.value().present == segments.is_some()
        &&& present.is_some() == segments.is_some()
        &&& present.is_some() ==> present.unwrap().instance_id() == key.4
            && present.unwrap().element() == reset.cursor.last
        &&& reset.cursor_fresh ==> reset.cursor.last == epoch_last(cursor)
        &&& reset.suffix_fresh ==> reset.suffix.last == epoch_last(suffix)
        &&& reset.cursor.point.loc() == key.0 && reset.suffix.point.loc() == key.1
        &&& (EpochRegion { first: reset.cursor.last, last: epoch_last(cursor) }).covers(cursor.hist())
        &&& (EpochRegion { first: reset.suffix.last, last: epoch_last(suffix) }).covers(suffix.hist())
        &&& cursor.hist().get(reset.cursor.last) == reset.cursor.point.hist().get(reset.cursor.last)
        &&& suffix.hist().get(reset.suffix.last) == reset.suffix.point.hist().get(reset.suffix.last)
        &&& match segments {
            None => {
                &&& epoch_last(cursor) == reset.cursor.last
                &&& (reset.live() || reset.suffix_fresh) ==> {
                    forall|at: nat| reset.suffix.last <= at <= epoch_last(suffix) ==>
                        #[trigger] suffix.hist().value(at) == INIT
                }
            },
            Some(state) => {
                &&& state.valid(cursor, suffix, reset)
                &&& state.pending.covered(key.5)
                &&& reset.birth.is_some() == !key.6
                &&& reset.live()
                &&& state.binding.identity == (EpochIdentity { key: key.3, birth: reset.birth })
            },
        }
    }
}

impl FieldsPred {
    pub(super) open spec fn writer(fields: Fields) -> EpochReset { fields.1.0@ }

    pub(super) open spec fn active(fields: Fields) -> Option<EpochSegments> { fields.1.1.1.0.value().active }

    pub(super) open spec fn retirable(fields: Fields) -> bool {
        let active = Self::active(fields);
        active.is_some() ==> {
            let pending = active.unwrap().pending;
            pending.pending() == 0 && pending.suffix().is_none()
        }
    }

    pub(super) proof fn project_retirement(key: FieldKey, fields: Fields)
        requires Self::inv(key, fields),
        ensures
            Self::active(fields).is_none() ==> Self::retirable(fields),
            Self::active(fields).is_some() ==> {
                let state = Self::active(fields).unwrap();
                let pending = state.pending;
                let reset = Self::writer(fields);
                &&& pending.wf()
                &&& pending.epoch() == (EpochIdentity { key: key.3, birth: reset.birth })
                &&& reset.pending == Some(pending.instance())
                &&& reset.domain == Some(pending.domain())
                &&& state.published == reset.cursor.last + 1
                &&& EpochSegments::accounts_for(state.binding, state.links, pending)
                &&& Self::retirable(fields) ==> {
                    &&& state.empty_for_retirement()
                    &&& state.drained()
                    &&& state.links.owns_no_links()
                }
            },
    {
        if Self::active(fields).is_some() {
            let state = Self::active(fields).unwrap();
            let reset = Self::writer(fields);
            let (cursor, suffix) = fields.0;
            state.facts(cursor, suffix, reset);
            if Self::retirable(fields) {
                state.prove_drained(cursor, suffix, reset);
            }
        }
    }

    pub(super) proof fn retiring_pending<'a>(key: FieldKey, tracked fields: &'a Fields)
        -> (tracked pending: &'a PendingEpoch)
        requires Self::inv(key, *fields), Self::active(*fields).is_some(),
        ensures
            pending == Self::active(*fields).unwrap().pending,
            pending.epoch() == (EpochIdentity { key: key.3, birth: Self::writer(*fields).birth }),
            pending.wf(), pending.covered(key.5), pending.epoch().birth.is_some() == !key.6,
    {
        let tracked (events, (ledger, _)) = &fields.1.1;
        let tracked state = events.borrow_state(ledger.value().active.unwrap(), ledger);
        Self::project_retirement(key, *fields);
        &state.pending
    }

    pub(super) proof fn agree_retiring_writer(
        key: FieldKey, tracked fields: &Fields, tracked writer: &EpochWriter,
    )
        requires Self::inv(key, *fields), key.2 == writer.id(),
        ensures Self::writer(*fields) == writer@,
    {
        fields.1.0.agree(writer);
    }

    pub(super) proof fn present(key: FieldKey, tracked fields: &Fields, tracked at: &epoch_presence::published)
        requires
            Self::inv(key, *fields), at.instance_id() == key.4,
            at.element() == fields.1.0@.cursor.last,
        ensures Self::active(*fields).is_some(),
    {
        fields.1.1.0.observed(at.element(), &fields.1.1.1.0, at);
    }

    pub(super) proof fn expose_fields(key: FieldKey, fields: Fields)
        requires Self::inv(key, fields),
        ensures
            fields.0.0.loc() == key.0, fields.1.0.id() == key.2,
            Self::writer(fields).presence == key.4,
            Self::writer(fields).cursor.point.loc() == key.0,
            (EpochRegion { first: Self::writer(fields).cursor.last,
                last: epoch_last(fields.0.0) }).covers(fields.0.0.hist()),
            Self::active(fields).is_some() ==> Self::active(fields).unwrap().valid(
                fields.0.0, fields.0.1, Self::writer(fields)),
    {
    }

    pub(super) proof fn present_before(
        key: FieldKey, tracked fields: &Fields, before: AtomicPointsTo<u64>, tracked marker: &epoch_presence::published,
    )
        requires
            Self::inv(key, ((before, fields.0.1), fields.1)),
            marker.instance_id() == key.4, marker.element() == fields.1.0@.cursor.last,
        ensures Self::active(*fields).is_some(),
    {
        fields.1.1.0.observed(marker.element(), &fields.1.1.1.0, marker);
    }

    pub(super) proof fn adoption_receipt(key: FieldKey, tracked fields: &Fields) -> (tracked receipt: EpochAdoption)
        requires Self::inv(key, *fields), Self::active(*fields).is_some(),
        ensures
            receipt.present.instance_id() == key.4,
            receipt.present.element() == fields.1.0@.cursor.last,
            receipt.binding.instance_id() == fields.1.0@.pending.unwrap(),
            fields.1.0@.pending.is_some(),
    {
        let tracked (events, (ledger, present)) = &fields.1.1;
        let tracked state = events.borrow_state(ledger.value().active.unwrap(), ledger);
        state.facts(fields.0.0, fields.0.1, fields.1.0@);
        EpochAdoption { present: present.tracked_borrow().clone(), binding: state.notices.binding.clone() }
    }

    pub(super) proof fn locate_init(
        key: FieldKey, fields: Fields, at: nat, value: u64,
    )
        requires
            Self::inv(key, fields), fields.0.0.hist().contains_timestamp(at),
            fields.1.0@.cursor.last <= at, fields.0.0.hist().value(at) == value,
        ensures value == INIT as u64 <==> at == fields.1.0@.cursor.last,
            at > fields.1.0@.cursor.last ==> Self::active(fields).is_some(),
    {
        let reset = fields.1.0@;
        if at == reset.cursor.last {
            assert(reset.cursor.point.hist().value(at) == INIT as u64);
        } else {
            let state = Self::active(fields).unwrap();
            state.facts(fields.0.0, fields.0.1, reset);
            state.read_cursor(fields.0.0, fields.0.1, reset, at);
        }
    }

    #[verifier::rlimit(5)]
    proof fn observe_cursor(
        key: FieldKey, tracked fields: &Fields, epoch: &Epoch, tracked access: &EpochAccess,
        time: nat, view: ThreadView,
    ) -> (tracked read: CursorObservation)
        requires
            Self::inv(key, *fields), epoch.wf(),
            key.4 == epoch.presence_id(), key.3 == epoch.key(),
            fields.1.0@ == epoch.access_reset(*access),
            epoch.access_reset(*access).birth == epoch.access_identity(*access).birth,
            Self::active(*fields).is_some(),
            Self::active(*fields).unwrap().published <= time <= epoch_last(fields.0.0),
            fields.0.0.hist().contains_timestamp(time),
            fields.0.0.hist().value(time) as u32 != END,
            view.contains(Self::active(*fields).unwrap().binding.origin),
        ensures
            read.ready(epoch, *access, view), read.word == fields.0.0.hist().value(time),
            read.binding.value() == Self::active(*fields).unwrap().binding.data(),
    {
        let tracked (events, (ledger, _)) = &fields.1.1;
        let tracked state = events.borrow_state(ledger.value().active.unwrap(), ledger);
        state.facts(fields.0.0, fields.0.1, fields.1.0@);
        state.read_cursor(fields.0.0, fields.0.1, fields.1.0@, time);
        let tracked present = fields.1.1.1.1.tracked_borrow().clone();
        let tracked binding = state.notices.binding.clone();
        let tracked seal = match &state.notices.seal {
            Some(token) => Some(token.clone()),
            None => None,
        };
        let tracked suffix = match &state.notices.suffix {
            Some(token) => Some(token.clone()),
            None => None,
        };
        let word = fields.0.0.hist().value(time);
        assert((word as u32) < state.binding.limit);
        assert(present.instance_id() == epoch.presence_id());
        assert(present.element() == epoch.access_reset(*access).cursor.last);
        assert(binding.value() == state.binding.data());
        assert(binding.instance_id() == epoch.access_reset(*access).pending.unwrap());
        assert(binding.value().identity == epoch.access_identity(*access));
        assert(seal == state.notices.seal && suffix == state.notices.suffix);
        assert((word >> 32) as u32 > 0 ==> state.seal.is_some() && state.seal.unwrap().0 <= time);
        if (word >> 32) as u32 > 0 && suffix.is_none() {
            assert(word as u32 == state.seal.unwrap().1);
        }
        CursorObservation { present, binding, seal, suffix, word }
    }

    proof fn authenticate_walk(
        tracked state: &EpochSegments, tracked observed: &CursorObservation,
        links: Seq<NextLink>, view: ThreadView, tracked walk: &SuffixWalk,
    ) -> (slot: u32)
        requires
            state.links.valid(state.binding), state.binding.bounded(),
            state.notices.valid(state.binding, state.pending, state.seal, state.links.installed()),
            state.pending.wf(),
            observed.binding.instance_id() == state.binding.pending,
            state.pending.instance() == state.binding.pending,
            observed.seal.is_some(), observed.seal.unwrap().instance_id() == state.binding.pending,
            observed.suffix.is_some() ==> observed.suffix.unwrap().instance_id() == state.binding.pending,
            observed.suffix.is_none() ==> observed.word as u32 == observed.seal.unwrap().value().1,
            (observed.word >> 32) as u32 == observed.binding.value().cut > 0,
            state.seal.is_some() ==> state.links.front() == state.seal.unwrap().1,
            state.links.installed().is_none(), view.contains(observed.binding.value().origin),
            describes_links(observed.binding.value().directory, links), observed.binding.value().limit == links.len(),
            walk.valid(links, observed.word as u32, observed.binding.value().cut, view),
        ensures
            slot == walk.slot(), slot < links.len(), state.seal.is_some(),
            state.links.whole.is_some(),
            slot == state.links.whole.unwrap().order[(state.links.whole.unwrap().order.len() - state.binding.cut) as int],
    {
        state.pending.agree_binding(&observed.binding);
        state.pending.agree_seal(observed.seal.tracked_borrow());
        if observed.suffix.is_some() {
            state.pending.agree_suffix(observed.suffix.tracked_borrow());
            assert(false);
        }
        state.links.authenticate_suffix(state.binding, links, view, walk);
        walk.slot()
    }

    #[verifier::rlimit(10)]
    pub(super) proof fn adopt(
        key: FieldKey, tracked fields: &mut Fields, binding: EpochBinding,
        tracked chain: OwnedChain, tracked pending: PendingEpoch, before: AtomicPointsTo<u64>,
        event: UpdateData, next: u64,
    ) -> (tracked receipt: EpochAdoption)
        requires
            Self::inv(key, ((before, old(fields).0.1), old(fields).1)),
            old(fields).0.0.loc() == before.loc(),
            before.hist().contains_timestamp(event.load_timestamp),
            before.hist().value(event.load_timestamp) == INIT as u64,
            old(fields).1.0@.cursor.last <= event.load_timestamp,
            store_insert_history(before, old(fields).0.0, next, event.load_timestamp + 1, event.store_message_view),
            old(fields).1.0@.pending == Some(binding.pending), old(fields).1.0@.live(),
            old(fields).1.0@.domain == Some((binding.directory, binding.limit)),
            binding.identity == (EpochIdentity { key: key.3, birth: old(fields).1.0@.birth }),
            binding.bounded(), chain.valid(binding.directory, binding.origin), binding.cut <= chain.order.len(),
            EpochSegments::accounts_for(binding, EpochLinks::unsplit(chain), pending),
            pending.binding().is_none(), pending.sealed().is_none(), pending.installed().is_none(),
            pending.covered(key.5), binding.identity.birth.is_some() == !key.6,
            next as u32 == top(chain.order), (next >> 32) as u32 == 0,
            event.store_message_view.contains(binding.origin),
        ensures
            Self::inv(key, *final(fields)),
            final(fields).1.0@ == old(fields).1.0@,
            final(fields).0 == old(fields).0,
            receipt.binding.instance_id() == binding.pending,
            receipt.binding.value() == binding.data(),
            receipt.present.instance_id() == key.4,
            receipt.present.element() == old(fields).1.0@.cursor.last,
    {
        let reset = fields.1.0@;
        let region = EpochRegion { first: reset.cursor.last, last: epoch_last(before) };
        let after = fields.0.0;
        advance_epoch_word(before, after, region, next, event);
        assert(Self::active(*fields).is_none()) by {
            if Self::active(*fields).is_some() {
                let state = Self::active(*fields).unwrap();
                state.facts(before, fields.0.1, reset);
                assert(state.published <= event.load_timestamp);
                state.read_cursor(before, fields.0.1, reset, event.load_timestamp);
                assert((before.hist().value(event.load_timestamp) as u32) < state.binding.limit
                    || before.hist().value(event.load_timestamp) as u32 == END);
                assert(false);
            }
        }
        let tracked state = EpochSegments::publish(chain, pending, binding, reset, before, after, fields.0.1, event, next);
        state.facts(after, fields.0.1, reset);
        let tracked bound = state.notices.binding.clone();
        let tracked present = fields.1.1.0.publish(state, &mut fields.1.1.1.0, state);
        let tracked receipt = EpochAdoption { present: present.clone(), binding: bound };
        fields.1.1.1.1 = Some(present);
        receipt
    }

    #[verifier::rlimit(8)]
    proof fn sample_suffix_effect(
        key: FieldKey, tracked fields: &mut Fields, prior: AtomicPointsTo<u32>, word: u32, event: UpdateData,
        tracked registered: &mut BackingState, tracked observed: &CursorObservation, tracked drain: Option<BackedDrain>,
        tracked invalid: Option<SuffixWalk>, links: Seq<NextLink>, read_view: ThreadView, view: ThreadView,
    ) -> (tracked output: (Option<PendingSuffix>, Option<OwnedChain>, Option<BackedDrain>, Option<ReleasedBacking>))
        requires
            BackingPred::well_formed(*old(registered), key.5),
            Self::inv(key, ((old(fields).0.0, prior), old(fields).1)),
            Self::active(*old(fields)).is_some(),
            event.load_timestamp == epoch_last(prior),
            epoch_last(old(fields).0.1) == event.load_timestamp + 1,
            prior.hist().contains_timestamp(event.load_timestamp),
            prior.hist().value(event.load_timestamp) == word,
            store_insert_history(prior, old(fields).0.1, word, event.load_timestamp + 1, event.store_message_view),
            old(fields).0.1.loc() == prior.loc(),
            (EpochRegion { first: old(fields).1.0@.suffix.last, last: epoch_last(old(fields).0.1) }).covers(old(fields).0.1.hist()),
            observed.binding.instance_id() == old(fields).1.0@.pending.unwrap(), old(fields).1.0@.pending.is_some(),
            (observed.word >> 32) as u32 == observed.binding.value().cut > 0,
            observed.seal.is_some(), observed.seal.unwrap().instance_id() == observed.binding.instance_id(),
            observed.suffix.is_some() ==> observed.suffix.unwrap().instance_id() == observed.binding.instance_id(),
            observed.suffix.is_none() ==> observed.word as u32 == observed.seal.unwrap().value().1,
            read_view.contains(observed.binding.value().origin), view.contains(read_view),
            describes_links(observed.binding.value().directory, links), observed.binding.value().limit == links.len(),
            drain.is_some() ==> {
                let (ticket, handle) = drain.unwrap();
                &&& ticket.epoch() == (EpochIdentity { key: key.3, birth: old(fields).1.0@.birth })
                &&& ticket.instance() == observed.binding.instance_id()
                &&& handle.instance_id() == key.5
                &&& handle.key() == (MemberKey { epoch: ticket.epoch(), pending: ticket.instance(), member: MemberId::Drain })
                &&& Some(ticket.domain()) == old(fields).1.0@.domain
            },
            invalid.is_some() ==> {
                let walk = invalid.unwrap();
                &&& walk.valid(links, observed.word as u32, observed.binding.value().cut, read_view)
                &&& walk.slot() >= links.len()
            },
        ensures
            BackingPred::well_formed(*final(registered), key.5), final(registered).0 == old(registered).0,
            output.3.is_some() == output.1.is_some(),
            output.3.is_some() ==> released_for(output.3.unwrap(), drain.unwrap().1),
            Self::inv(key, *final(fields)),
            invalid.is_some() ==> word != INIT,
            output.0.is_some() == (word != INIT),
            output.0.is_some() ==> {
                let notice = output.0.unwrap();
                &&& notice.value().1 == word
                &&& notice.value().0 <= event.load_timestamp
                &&& notice.instance_id() == observed.binding.instance_id()
            },
            output.1.is_some() == (word != INIT && drain.is_some()),
            output.1.is_some() ==> {
                let chain = output.1.unwrap();
                &&& top(chain.order) == word
                &&& chain.order.len() == drain.unwrap().0.cut()
                &&& chain.valid(observed.binding.value().directory, view)
            },
            output.2 == if word == INIT { drain } else { None },
    {
        let reset = fields.1.0@;
        let (cursor, after) = fields.0;
        let tracked (events, (ledger, _)) = &mut fields.1.1;
        let tracked state = events.take(ledger.value().active.unwrap(), ledger);
        let old = state;
        old.facts(cursor, prior, reset);
        old.read_suffix(cursor, prior, reset, event.load_timestamp);
        state.pending.agree_binding(&observed.binding);
        if invalid.is_some() && word == INIT {
            Self::authenticate_walk(&state, observed, links, read_view, invalid.tracked_borrow());
        }
        let tracked EpochSegments { links, pending, notices, .. } = state;
        let tracked state = EpochSegments::advance_suffix(
            old, links, pending, notices, reset, cursor, prior, after, word, event,
        );
        let tracked (state, witness, owner, entitlement, released) =
            state.checkout_suffix(drain, view, registered, key.5, cursor, after, reset);
        events.put(state, ledger, state);
        (witness, owner, entitlement, released)
    }

    #[verifier::rlimit(7)]
    proof fn publish_suffix(
        key: FieldKey, tracked fields: &mut Fields, before: AtomicPointsTo<u32>, next: u32,
        event: UpdateData, tracked observed: &CursorObservation, tracked walk: SuffixWalk,
        links: Seq<NextLink>, read_view: ThreadView,
    )
        requires
            Self::inv(key, ((old(fields).0.0, before), old(fields).1)),
            Self::active(*old(fields)).is_some(),
            old(fields).0.1.loc() == before.loc(),
            old(fields).1.0@.suffix.last <= event.load_timestamp, event.load_timestamp == epoch_last(before),
            before.hist().contains_timestamp(event.load_timestamp),
            before.hist().value(event.load_timestamp) == INIT,
            epoch_last(old(fields).0.1) == event.load_timestamp + 1,
            (EpochRegion { first: old(fields).1.0@.suffix.last, last: epoch_last(old(fields).0.1) }).covers(old(fields).0.1.hist()),
            store_insert_history(before, old(fields).0.1, next, event.load_timestamp + 1, event.store_message_view),
            observed.binding.instance_id() == old(fields).1.0@.pending.unwrap(), old(fields).1.0@.pending.is_some(),
            (observed.word >> 32) as u32 == observed.binding.value().cut > 0,
            observed.seal.is_some(), observed.seal.unwrap().instance_id() == observed.binding.instance_id(),
            observed.suffix.is_some() ==> observed.suffix.unwrap().instance_id() == observed.binding.instance_id(),
            observed.suffix.is_none() ==> observed.word as u32 == observed.seal.unwrap().value().1,
            read_view.contains(observed.binding.value().origin),
            describes_links(observed.binding.value().directory, links), observed.binding.value().limit == links.len(),
            walk.slot() == next,
            walk.valid(links, observed.word as u32, observed.binding.value().cut, read_view),
        ensures
            Self::inv(key, *final(fields)),
            final(fields).1.0@ == old(fields).1.0@,
            Self::suffix_known(*final(fields), *observed, next),
            Self::active(*final(fields)).unwrap().links.installed().unwrap().timestamp == event.load_timestamp + 1,
    {
        let reset = fields.1.0@;
        let (cursor, after) = fields.0;
        let tracked (events, (ledger, _)) = &mut fields.1.1;
        let tracked state = events.take(ledger.value().active.unwrap(), ledger);
        state.facts(cursor, before, reset);
        state.read_suffix(cursor, before, reset, event.load_timestamp);
        state.pending.agree_binding(&observed.binding);
        assert(state.links.installed().is_none());
        let authenticated = Self::authenticate_walk(&state, observed, links, read_view, &walk);
        assert(state.binding.data() == observed.binding.value());
        assert(authenticated == next && next < state.binding.limit);
        let tracked installed = state.install_cut(reset, cursor, before, after, next, event);
        events.put(installed, ledger, installed);
        assert(after.hist().get(reset.suffix.last) == before.hist().get(reset.suffix.last));
        assert(Self::suffix_known(*fields, *observed, next));
    }

    spec fn suffix_known(fields: Fields, observed: CursorObservation, slot: u32) -> bool {
        let segments = Self::active(fields);
        let state = segments.unwrap();
        &&& segments.is_some()
        &&& state.binding.pending == observed.binding.instance_id()
        &&& state.binding.data() == observed.binding.value()
        &&& state.links.installed().is_some()
        &&& state.links.installed().unwrap().slot == slot
    }

    proof fn observe_suffix(
        key: FieldKey, tracked fields: &Fields, tracked observed: &CursorObservation, at: nat, actual: u32,
    )
        requires
            Self::inv(key, *fields), Self::active(*fields).is_some(),
            fields.1.0@.suffix.last <= at <= epoch_last(fields.0.1),
            fields.0.1.hist().contains_timestamp(at),
            fields.0.1.hist().value(at) == actual, actual != INIT,
            fields.1.0@.pending == Some(observed.binding.instance_id()),
        ensures
            Self::suffix_known(*fields, *observed, actual),
            Self::active(*fields).unwrap().links.installed().unwrap().timestamp <= at,
    {
        let tracked (events, (ledger, _)) = &fields.1.1;
        let tracked state = events.borrow_state(ledger.value().active.unwrap(), ledger);
        let (cursor, suffix) = fields.0;
        let reset = fields.1.0@;
        state.facts(cursor, suffix, reset);
        state.pending.agree_binding(&observed.binding);
        state.read_suffix(cursor, suffix, reset, at);
    }

    #[verifier::rlimit(8)]
    proof fn checkout_suffix(
        key: FieldKey, tracked fields: &mut Fields, tracked observed: &CursorObservation,
        tracked registered: &mut BackingState,
        tracked drain: Option<BackedDrain>, slot: u32, view: ThreadView,
    ) -> (tracked output: (PendingSuffix, Option<OwnedChain>, Option<ReleasedBacking>))
        requires
            BackingPred::well_formed(*old(registered), key.5),
            Self::inv(key, *old(fields)), Self::suffix_known(*old(fields), *observed, slot),
            view.contains(observed.binding.value().origin),
            drain.is_some() ==> {
                let (ticket, handle) = drain.unwrap();
                &&& ticket.epoch() == (EpochIdentity { key: key.3, birth: old(fields).1.0@.birth })
                &&& ticket.instance() == observed.binding.instance_id()
                &&& handle.instance_id() == key.5
                &&& handle.key() == (MemberKey { epoch: ticket.epoch(), pending: ticket.instance(), member: MemberId::Drain })
                &&& Some(ticket.domain()) == old(fields).1.0@.domain
            },
        ensures
            BackingPred::well_formed(*final(registered), key.5), final(registered).0 == old(registered).0,
            output.2.is_some() == output.1.is_some(),
            output.2.is_some() ==> released_for(output.2.unwrap(), drain.unwrap().1),
            Self::inv(key, *final(fields)),
            output.0.value().1 == slot,
            output.0.value().0 == Self::active(*old(fields)).unwrap().links.installed().unwrap().timestamp,
            output.0.instance_id() == observed.binding.instance_id(),
            output.1.is_some() == drain.is_some(),
            output.1.is_some() ==> {
                let chain = output.1.unwrap();
                &&& top(chain.order) == slot
                &&& chain.order.len() == drain.unwrap().0.cut()
                &&& chain.valid(observed.binding.value().directory, view)
            },
    {
        let reset = fields.1.0@;
        let (cursor, suffix) = fields.0;
        let tracked (events, (ledger, _)) = &mut fields.1.1;
        let tracked state = events.take(ledger.value().active.unwrap(), ledger);
        state.facts(cursor, suffix, reset);
        let tracked (state, witness, owners, _, released) =
            state.checkout_suffix(drain, view, registered, key.5, cursor, suffix, reset);
        events.put(state, ledger, state);
        (witness.tracked_unwrap(), owners, released)
    }

    pub(super) proof fn publish_reset(
        key: FieldKey, tracked fields: &mut Fields, tracked slot: &mut EpochSlot,
        reset: EpochReset, prior: ThreadView, later: ThreadView, pending: InstanceId, birth: nat,
        domain: (LinkDirectory, u32),
    )
        requires
            Self::inv(key, *old(fields)), key.2 == old(slot).key().writer,
            old(slot).ready(prior), old(slot).reset() == reset, reset.fresh(),
            later.contains(prior),
        ensures
            Self::inv(key, *final(fields)), final(slot).ready(later),
            final(slot).binding() == old(slot).binding(),
            final(slot).reset() == reset.published(pending, Some(birth), domain),
            final(slot).reset().initialized(), final(slot).reset().seen(later),
            reset.cursor.last == epoch_last(final(fields).0.0),
            reset.suffix.last == epoch_last(final(fields).0.1),
    {
        let tracked writer = slot.writer(prior);
        fields.1.0.agree(writer);
        slot.publish_reset(&mut fields.1.0, prior, later, pending, birth, domain);
    }
}

impl Epoch {
    pub(super) closed spec fn wf(&self) -> bool {
        let key = self.fields@.constant();
        &&& self.refs.wf() && self.key().is_epoch
        &&& self.ref_count().namespace() != self.namespace()
        &&& key.0 == self.cursor.loc() && key.1 == self.suffix.loc()
        &&& key.2 == self.key().writer && key.3 == self.key() && key.5 == self.ref_count().key().3
        &&& key.6 == self.permanent()
        &&& self.permanent@.is_some() ==> self.permanent@.unwrap().id() == key.2
    }

    pub(super) closed spec fn namespace(&self) -> int { self.fields@.namespace() }

    pub(super) open spec fn key(&self) -> MetadataKey { self.ref_count().key().0 }

    pub(super) closed spec fn ref_count(&self) -> &EpochCount { &self.refs }

    pub(super) closed spec fn permanent(&self) -> bool { self.permanent@.is_some() }

    pub(super) closed spec fn initial_seen(&self, view: ThreadView) -> bool {
        &&& self.permanent@.is_some()
        &&& self.permanent@.unwrap()@.seen(view)
        &&& self.permanent@.unwrap()@.initialized()
        &&& self.permanent@.unwrap()@.live()
        &&& self.permanent@.unwrap()@.pending.is_some() && self.permanent@.unwrap()@.birth.is_none()
        &&& self.permanent@.unwrap()@.domain.is_some()
    }

    pub(super) proof fn forward_initial(&self, before: ThreadView, after: ThreadView)
        requires self.initial_seen(before), after.contains(before),
        ensures self.initial_seen(after),
    {
        self.permanent@.unwrap()@.forward(before, after);
    }

    pub(super) proof fn inline_publication(&self, view: ThreadView) -> (publication: EpochPublication)
        requires self.wf(), self.initial_seen(view),
        ensures
            publication.key == self.key(), publication.key.is_epoch,
            publication.reset.initialized(), publication.reset.live(), publication.reset.seen(view),
            publication.view == view, publication.reset == self.access_reset(EpochAccess::Permanent),
            publication.reset.pending.is_some(), publication.reset.domain.is_some(), publication.reset.birth.is_none(),
    {
        EpochPublication { key: self.key(), binding: None, reset: self.permanent@.unwrap()@, view }
    }

    pub(super) open spec fn vacant(&self, zero: EpochZero, writer: EpochWriter, view: ThreadView) -> bool {
        &&& !self.permanent()
        &&& zero.acquired(self.key().refs, view)
        &&& writer.id() == self.key().writer && writer@.seen(view) && writer@.initialized()
    }
    pub(super) open spec fn can_access(&self, access: EpochAccess, view: ThreadView) -> bool {
        match access {
            EpochAccess::Permanent => self.initial_seen(view),
            EpochAccess::Counted(lease) => !self.permanent() && lease.acquired(self.key(), view),
        }
    }

    pub(super) closed spec fn owns_fields(&self, fields: FieldInvariant) -> bool {
        self.fields@ == fields
    }

    pub(super) closed spec fn cursor_loc(&self) -> CellId { self.cursor.loc() }

    pub(super) closed spec fn suffix_loc(&self) -> CellId { self.suffix.loc() }

    pub(super) proof fn fields_invariant(tracked &self) -> (tracked fields: &FieldInvariant)
        requires self.wf(),
        ensures self.owns_fields(*fields), fields.namespace() == self.namespace(),
            fields.constant().0 == self.cursor_loc(), fields.constant().1 == self.suffix_loc(),
            fields.constant().2 == self.key().writer, fields.constant().3 == self.key(),
            fields.constant().4 == self.presence_id(),
            fields.constant().5 == self.ref_count().key().3, fields.constant().6 == self.permanent(),
    {
        self.fields.borrow()
    }

    pub(super) proof fn access_is_counted(&self, access: EpochAccess, view: ThreadView)
        requires self.can_access(access, view),
        ensures self.access_identity(access).birth.is_some() == !self.permanent(),
    {
        match access {
            EpochAccess::Permanent => { assert(self.permanent@.is_some()); },
            EpochAccess::Counted(_) => {},
        }
    }

    pub(super) open spec fn access_identity(&self, access: EpochAccess) -> EpochIdentity {
        EpochIdentity {
            key: self.key(),
            birth: match access {
                EpochAccess::Permanent => None,
                EpochAccess::Counted(lease) => Some(lease.pin.element().1),
            },
        }
    }

    pub(super) closed spec fn presence_id(&self) -> InstanceId { self.fields@.constant().4 }

    pub(super) closed spec fn access_reset(&self, access: EpochAccess) -> EpochReset {
        match access {
            EpochAccess::Permanent => self.permanent@.unwrap()@,
            EpochAccess::Counted(lease) => lease.origin.value().reset,
        }
    }

    pub(super) open spec fn access_pending_id(&self, access: EpochAccess) -> Option<InstanceId> {
        self.access_reset(access).pending
    }

    pub(super) open spec fn access_domain(&self, access: EpochAccess) -> Option<(LinkDirectory, u32)> {
        self.access_reset(access).domain
    }

    pub(super) open spec fn cursor_published(&self, access: EpochAccess, view: ThreadView) -> bool {
        let reset = self.access_reset(access);
        &&& reset.cursor.point.loc() == self.cursor_loc()
        &&& reset.cursor.point.get_timestamp(view).is_some()
        &&& reset.cursor.point.get_timestamp(view).unwrap() > reset.cursor.last
    }

    pub(super) proof fn keep_cursor_publication(
        &self, access: EpochAccess, before: ThreadView, after: ThreadView,
    )
        requires self.cursor_published(access, before), after.contains(before),
        ensures self.cursor_published(access, after),
    {
        self.access_reset(access).cursor.point.get_timestamp_monotonic(after, before);
    }

    pub(super) proof fn live_writer<'a>(
        tracked &'a self, tracked count: &'a CountState, tracked access: &EpochAccess, view: ThreadView,
    ) -> (tracked writer: &'a EpochWriter)
        requires self.wf(), self.can_access(*access, view), EpochPred::inv(self.ref_count().key(), *count),
        ensures writer.id() == self.key().writer, writer@.seen(view), writer@.live(),
            writer@ == self.access_reset(*access), writer@.birth == self.access_identity(*access).birth,
            writer@.pending.is_some(), writer@.domain.is_some(),
    {
        match access {
            EpochAccess::Permanent => self.permanent.borrow().tracked_borrow(),
            EpochAccess::Counted(lease) => self.refs.writer(count, *lease, view),
        }
    }

}

pub(super) closed spec fn directory(
    epochs: Seq<Epoch>, keys: Map<nat, MetadataKey>, ns: int, refs_ns: int, budget: InstanceId, limit: int, backing: InstanceId,
) -> bool {
    &&& forall|id: nat| #[trigger] keys.dom().contains(id) <==> id < epochs.len()
    &&& forall|id: nat| #[trigger] keys.dom().contains(id) ==> {
        let epoch = epochs[id as int];
        &&& epoch.wf() && !epoch.permanent()
        &&& epoch.namespace() == ns && epoch.ref_count().namespace() == refs_ns
        &&& epoch.ref_count().key().1 == budget && epoch.ref_count().key().2 == limit && epoch.ref_count().key().3 == backing
        &&& keys[id] == epoch.key()
    }
}

pub(super) proof fn directory_entry(
    epochs: Seq<Epoch>, keys: Map<nat, MetadataKey>, ns: int, refs_ns: int,
    budget: InstanceId, limit: int, backing: InstanceId, id: usize,
)
    requires
        directory(epochs, keys, ns, refs_ns, budget, limit, backing),
        id < epochs.len() || keys.dom().contains(id as nat),
    ensures
        id < epochs.len(), keys.dom().contains(id as nat), keys[id as nat] == epochs[id as int].key(),
        epochs[id as int].wf(), !epochs[id as int].permanent(), epochs[id as int].key().is_epoch,
        epochs[id as int].namespace() == ns, epochs[id as int].ref_count().namespace() == refs_ns,
        epochs[id as int].ref_count().key().1 == budget, epochs[id as int].ref_count().key().2 == limit,
        epochs[id as int].ref_count().key().3 == backing,
        epochs[id as int].key().budget == (budget, limit),
{
    assert(keys.dom().contains(id as nat));
    epochs[id as int].ref_count().expose_budget();
}

} // verus!

#[verus_verify]
impl Epoch {
    #[inline]
    #[verus_spec(cell =>
        ensures cell.loc() == self.cursor_loc(),
        opens_invariants none
        no_unwind
    )]
    pub(super) fn cursor_cell(&self) -> &PAtomicWeakU64 {
        &self.cursor
    }

    #[inline]
    #[verus_spec(count =>
        ensures count == self.ref_count(), self.wf() ==> count.wf(),
        opens_invariants none
        no_unwind
    )]
    pub(super) fn count(&self) -> &EpochCount {
        &self.refs
    }

    #[inline]
    #[verus_spec(epoch =>
        with Ghost(ns): Ghost<int>, Ghost(refs_ns): Ghost<int>, Ghost(budget): Ghost<InstanceId>,
            Ghost(limit): Ghost<int>, Ghost(backing): Ghost<InstanceId>, Ghost(permanent): Ghost<bool>, Ghost(registry): Ghost<InstanceId>,
            Ghost(index): Ghost<usize>, Ghost(domain): Ghost<(LinkDirectory, u32)>, Tracked(initial): Tracked<ViewSeen>
            -> created: Tracked<(Option<VacantEpoch>, ViewSeen, Option<PendingEpoch>)>
        requires ns != refs_ns, 0 <= limit <= u64::MAX,
        ensures
            epoch.wf(), epoch.namespace() == ns, epoch.ref_count().namespace() == refs_ns,
            epoch.ref_count().key().1 == budget, epoch.ref_count().key().2 == limit, epoch.ref_count().key().3 == backing, epoch.permanent() == permanent,
            epoch.key().registry == registry, epoch.key().index == index, epoch.key().is_epoch,
            created@.1@.contains(initial@),
            created@.0.is_some() == !permanent, created@.2.is_some() == permanent,
            if permanent {
                let pending = created@.2.unwrap();
                &&& epoch.initial_seen(created@.1@)
                &&& pending.wf() && pending.epoch() == (EpochIdentity { key: epoch.key(), birth: None })
                &&& pending.instance() == epoch.access_pending_id(EpochAccess::Permanent).unwrap()
                &&& pending.domain() == domain && epoch.access_domain(EpochAccess::Permanent) == Some(domain)
                &&& pending.covered(backing)
                &&& pending.pending() == 0 && pending.cut().is_none() && pending.suffix().is_none()
                &&& pending.binding().is_none() && pending.sealed().is_none() && pending.installed().is_none()
            } else {
                let vacancy = created@.0.unwrap();
                epoch.vacant(vacancy.zero, vacancy.writer, created@.1@)
                    && vacancy.ready_at(epoch.key(), created@.1@)
            },
    )]
    pub(super) fn new() -> Self {
        proof_decl! {
            let tracked created;
            let tracked counted;
            let tracked (mut authority, mut writer) = GhostVarAuth::<EpochReset>::new(arbitrary());
        }
        let refs = {
            proof_with! { Ghost(refs_ns), Ghost(budget), Ghost(limit), Ghost(backing), Ghost(writer.id()), Ghost(registry), Ghost(index), Tracked(initial) => Tracked(counted) }
            EpochCount::new()
        };
        let epoch = verus_exec_expr! {{
            let tracked (zero, view) = counted;
            let ghost counted_view = view@;
            let value = INIT as u64;
            let (cursor, Tracked(cursor_point), Tracked(view), Ghost(cursor_at)) = PAtomicWeakU64::new_incl(value, Tracked(view));
            let ghost cursor_view = view@;
            let (suffix, Tracked(suffix_point), Tracked(view), Ghost(suffix_at)) = PAtomicWeakU32::new_incl(INIT, Tracked(view));
            let tracked mut pending = None;
            let ghost mut pending_id = None;
            proof {
                if permanent {
                    let tracked initialized = PendingEpoch::start(EpochIdentity { key: refs.key().0, birth: None }, domain);
                    pending_id = Some(initialized.instance());
                    pending = Some(initialized);
                }
            }
            let tracked (Tracked(events), Tracked(live), _) = epoch_presence::Instance::initialize(cursor_at, Map::tracked_empty());
            let ghost reset = EpochReset {
                presence: events.id(),
                cursor: FieldStamp { point: cursor_point, last: cursor_at },
                suffix: FieldStamp { point: suffix_point, last: suffix_at },
                cursor_fresh: false,
                suffix_fresh: false,
                pending: pending_id, birth: None, domain: if permanent { Some(domain) } else { None },
            };
            proof {
                start_epoch_word(cursor_point, cursor_at, value, cursor_view);
                start_epoch_word(suffix_point, suffix_at, INIT, view@);
                authority.update(&mut writer, reset);
                cursor_point.get_timestamp_monotonic(view@, cursor_view);
                zero.point.get_timestamp_monotonic(view@, counted_view);
            }
            let tracked tracked_presence = (events, (live, None));
            let tracked fields = FieldInvariant::new(
                (cursor.loc(), suffix.loc(), writer.id(), refs.key().0, events.id(), backing, permanent),
                ((cursor_point, suffix_point), (authority, tracked_presence)),
                ns,
            );
            let tracked stored;
            proof {
                if permanent {
                    stored = Some(writer);
                    created = (None, view, pending);
                } else {
                    stored = None;
                    created = (Some(VacantEpoch { zero, writer }), view, None);
                }
            }
            Self { refs, cursor, suffix, fields: Tracked(fields), permanent: Tracked(stored) }
        }};
        proof_with! { |= Tracked(created) }
        epoch
    }

    #[verus_spec(result =>
        with Ghost(ns): Ghost<int>, Ghost(refs_ns): Ghost<int>, Ghost(budget): Ghost<InstanceId>, Ghost(bitmap_ns): Ghost<int>, Ghost(backing): Ghost<InstanceId>, Tracked(initial): Tracked<ViewSeen>,
            Tracked(startup): Tracked<IdStart::Instance>, Tracked(permit): Tracked<IdStart::unstarted>
            -> installed: Tracked<(ViewSeen, Option<IdStart::unstarted>)>
        requires ns != refs_ns, permit.instance_id() == startup.id(),
        ensures
            installed@.0@.contains(initial@),
            installed@.1.is_some() == result.is_ok(),
            result.is_ok() ==> {
                let (epochs, ids) = result.unwrap();
                &&& epochs@.len() == count
                &&& ids.wf() && ids.capacity() == count && ids.namespace() == bitmap_ns
                &&& ids.inventory_namespace() == {
                    let after_refs = if refs_ns > ns { refs_ns } else { ns };
                    1 + if bitmap_ns > after_refs { bitmap_ns } else { after_refs }
                }
                &&& directory(epochs@, ids.keys(), ns, refs_ns, budget, count as int, backing)
                &&& installed@.1.unwrap().instance_id() == ids.start_id()
                &&& ids.start_id() == startup.id()
            },
    )]
    pub(super) fn allocate(count: usize) -> Result<(Vec<Self>, FreeIds), StorageError> {
        let mut epochs = Vec::new();
        if epochs.try_reserve_exact(count).is_err() {
            return {
                proof_with! { |= Tracked((initial, None)) }
                Err(StorageError)
            };
        }
        proof_decl! {
            let tracked mut view = initial;
            let tracked mut zeroes = Map::tracked_empty();
            let ghost mut keys = Map::empty();
        }
        let mut index = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                index <= count, epochs@.len() == index, directory(epochs@, keys, ns, refs_ns, budget, count as int, backing),
                ns != refs_ns,
                super::free_ids::pending_zeroes(keys, zeroes, 0, count, view@),
                view@.contains(initial@),
                super::free_ids::registered_keys(keys, startup.id(), count), permit.instance_id() == startup.id(),
            decreases count - index,
        ))]
        while index < count {
            proof_decl! { let ghost old_epochs = epochs@; let tracked created; }
            let epoch = {
                proof_with! { Ghost(ns), Ghost(refs_ns), Ghost(budget), Ghost(count as int), Ghost(backing), Ghost(false), Ghost(startup.id()), Ghost(index), Ghost(arbitrary::<(LinkDirectory, u32)>()), Tracked(view) => Tracked(created) }
                Self::new()
            };
            proof_decl! { let ghost key = epoch.key(); }
            epochs.push(epoch);
            proof! {
                let ghost previous_keys = keys;
                let ghost previous_zeroes = zeroes;
                let ghost previous_view = view@;
                let tracked (zero, updated, _) = created;
                keys = keys.insert(index as nat, key);
                zeroes.tracked_insert(index as nat, MetadataVacancy::for_epoch(zero.tracked_unwrap()));
                view = updated;
                assert forall|id: nat| #[trigger] keys.dom().contains(id) <==> id < epochs@.len() by {
                    if id != index { assert(previous_keys.dom().contains(id) == (id < old_epochs.len())); }
                }
                assert forall|id: nat| #[trigger] keys.dom().contains(id) implies {
                    let epoch = epochs@[id as int];
                    &&& epoch.wf() && !epoch.permanent()
                    &&& epoch.namespace() == ns
                    &&& epoch.ref_count().namespace() == refs_ns
                    &&& epoch.ref_count().key().1 == budget && epoch.ref_count().key().2 == count as int && epoch.ref_count().key().3 == backing
                    &&& keys[id] == epoch.key()
                } by {
                    if id != index {
                        assert(previous_keys.dom().contains(id));
                        assert(epochs@[id as int] == old_epochs[id as int]);
                    }
                }
                assert forall|id: nat| #[trigger] keys.dom().contains(id) implies
                    id < count && keys[id].registry == startup.id() && keys[id].index == id by {}
                assert forall|id: nat| #[trigger] zeroes.dom().contains(id) <==> keys.dom().contains(id) by {
                    if id != index { assert(previous_zeroes.dom().contains(id) == previous_keys.dom().contains(id)); }
                }
                assert forall|id: nat| #[trigger] zeroes.dom().contains(id) implies
                    id < count && zeroes[id].ready_at(keys[id], view@) by {
                    if id != index {
                        assert(previous_zeroes.dom().contains(id));
                        assert(previous_zeroes[id] == zeroes[id]);
                        zeroes[id].forward(keys[id], previous_view, view@);
                    }
                }
            }
            index += 1;
        }
        proof_decl! {
            let ghost after_refs = if refs_ns > ns { refs_ns } else { ns };
            let ghost inventory_ns = 1 + if bitmap_ns > after_refs { bitmap_ns } else { after_refs };
            let tracked installed;
        }
        let ids = {
            proof_with! { Ghost(bitmap_ns), Tracked(view), Ghost(keys), Tracked(zeroes),
            Tracked(startup), Tracked(permit), Ghost(inventory_ns) => Tracked(installed) }
            FreeIds::new(count)
        };
        if ids.is_err() {
            return {
                proof_with! { |= Tracked(installed) }
                Err(StorageError)
            };
        }
        let ids = ids.unwrap();
        proof_with! { |= Tracked(installed) }
        Ok((epochs, ids))
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(vacancy): Tracked<VacantEpoch>,
            Tracked(bit): Tracked<IdLease>, Tracked(ready): Tracked<&IdStart::ready>,
            Tracked(charge): Tracked<epoch_charges::slots>, Ghost(ids): Ghost<&FreeIds>, Ghost(id): Ghost<usize>,
            Ghost(domain): Ghost<(LinkDirectory, u32)>, Tracked(backing): Tracked<&BackingInvariant>
            -> published: Tracked<(EpochLease, PendingEpoch, Ghost<EpochStartPublication>)>
        requires
            self.wf(), self.ref_count().owns_backing(*backing), backing.namespace() != self.namespace(), self.vacant(vacancy.zero, vacancy.writer, old(vs)@), vacancy.ready_at(self.key(), old(vs)@),
            ids.wf(), ids.started(*ready), ids.owns(id, bit), ids.keys().dom().contains(id as nat),
            ids.keys()[id as nat] == self.key(), self.key().is_epoch, self.ref_count().accepts(charge),
        ensures
            final(vs)@.contains(old(vs)@),
            published@.0.acquired(self.key(), final(vs)@), published@.0.idle(),
            published@.0.backing == self.ref_count().key().3,
            published@.0.pin.element().0 == charge.element(),
            published@.0.written() == final(vs)@,
            published@.0.origin.value().reset.initialized(),
            published@.0.origin.value().reset.cursor.last > vacancy.writer@.cursor.last,
            published@.0.origin.value().reset.suffix.last > vacancy.writer@.suffix.last,
            published@.1.wf(), published@.1.domain() == domain, published@.1.covered(self.ref_count().key().3),
            published@.1.epoch() == (EpochIdentity { key: self.key(), birth: Some(published@.0.pin.element().1) }),
            published@.0.origin.value().reset.pending == Some(published@.1.instance()),
            published@.0.origin.value().reset.domain == Some(domain),
            published@.1.pending() == 0 && published@.1.cut().is_none() && published@.1.suffix().is_none(),
            published@.1.binding().is_none(), published@.1.sealed().is_none(), published@.1.installed().is_none(),
            published@.0.origin.value().binding.is_some(),
            published@.0.origin.value().binding.unwrap().matches(ids, id),
            published@.0.origin.value().binding.unwrap().registered_by(*ready),
            published@.0.origin.value().binding.unwrap().instance == bit.instance_id(),
            published@.0.origin.value().binding.unwrap().bit == bit.bit(),
            published@.2@.witnessed(self.key(), vacancy.zero.zero.value(), old(vs)@, final(vs)@),
            published@.0.point == published@.2@.after,
            published@.0.pin.element().1 == published@.2@.event.timestamp,
        opens_invariants [self.namespace(), self.ref_count().namespace(), backing.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the published epoch pin to the unit result"
    )]
    pub(super) fn start(&self) {
        proof_decl! {
            let tracked VacantEpoch { zero, mut writer } = vacancy;
            let tracked counts;
            let ghost reset;
        }
        proof_with! { Tracked(&mut *vs), Tracked(&zero), Tracked(&mut writer), Tracked(backing) => Ghost(reset) }
        self.reset();
        proof_decl! {
            let tracked slot = EpochSlot::claim(ids, id, bit, writer, ready.clone(), self.key(), vs@);
            let ghost entered = vs@;
        }
        proof_with! { Tracked(vs), Tracked(zero), Tracked(charge), Tracked(slot),
        Tracked(self.fields.borrow()), Tracked(backing), Ghost(reset), Ghost(domain) => Tracked(counts) }
        self.refs.publish();
        proof_decl! {
            let tracked (pin, pending, write) = counts;
            let ghost (before, after, event) = write@;
            let ghost publication = EpochStartPublication { entered, before, after, event };
        }
        proof_with! { |= Tracked((pin, pending, Ghost(publication))) }
        ()
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(lease): Tracked<EpochLease>,
            Tracked(ready): Tracked<&IdStart::ready>, Tracked(backing): Tracked<&BackingInvariant> -> retired: Tracked<EpochRetirement>
        requires
            self.wf(), !self.permanent(), lease.acquired(self.key(), old(vs)@), lease.idle(),
            self.ref_count().owns_backing(*backing), lease.backing == self.ref_count().key().3,
            backing.namespace() != self.namespace(),
            ids.wf(), ids.started(*ready), ids.keys().dom().contains(id as nat),
            ids.keys()[id as nat] == self.key(), self.key().index == id, self.key().registry == ids.start_id(),
        ensures
            final(vs)@.contains(old(vs)@),
            retired@.origin() == lease.origin,
            retired@.charge().element() == lease.pin.element().0, self.ref_count().accepts(retired@.charge()),
            retired@.witnessed(self.key().refs.0, ids, id, old(vs)@, final(vs)@),
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the retirement to the unit result"
    )]
    pub(super) fn release_pin(&self, ids: &FreeIds, id: usize) {
        proof_decl! {
            let tracked origin = lease.origin.clone();
            let tracked dropped;
            let ghost entered = vs@;
            let ghost mut returned = None;
        }
        let before = {
            proof_with! { Tracked(&mut *vs), Tracked(lease), Tracked(backing), Tracked(self.fields.borrow()) => Tracked(dropped) }
            self.refs.release()
        };
        debug_assert!(before > 0);
        if before == 1 {
            proof_decl! {
                let tracked (zero, slot) = dropped.1.tracked_unwrap();
                let ghost cleaned = vs@;
                let ghost released;
            }
            proof_with! { Tracked(&mut *vs), Tracked(zero), Tracked(slot), Tracked(ready) => Ghost(released) }
            self.return_slot(ids, id);
            proof! { returned = Some((released, cleaned)); }
        }
        proof_decl! {
            let tracked retired = EpochRetirement::new(
                self, self.fields.borrow(), dropped.0, origin, ids, id, entered, vs@, before, dropped.2@, returned,
            );
        }
        proof_with! { |= Tracked(retired) }
        ()
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(zero): Tracked<EpochZero>,
            Tracked(slot): Tracked<EpochSlot>, Tracked(ready): Tracked<&IdStart::ready>
            -> released: Ghost<IdRelease>
        requires
            self.wf(), !self.permanent(), slot.key() == self.key(), slot.ready(old(vs)@), slot.reset().live(),
            zero.acquired(self.key().refs, old(vs)@),
            zero.retired.is_some(), zero.retired.unwrap().value().associates(slot),
            ids.wf(), ids.started(*ready), ids.keys().dom().contains(id as nat),
            ids.keys()[id as nat] == self.key(), self.key().index == id, self.key().registry == ids.start_id(),
        ensures final(vs)@.contains(old(vs)@), ids.released(id, released@, old(vs)@, final(vs)@),
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the epoch ID return to the unit result"
    )]
    fn return_slot(&self, ids: &FreeIds, id: usize) {
        proof_decl! {
            let tracked (bit, vacancy) = slot.for_return(ids, id, ready, zero, vs@);
            let tracked released;
        }
        proof_with! { Tracked(vs), Tracked(bit), Tracked(Some(vacancy)) => Tracked(released) }
        ids.release(id);
        proof_decl! { let ghost physical = released.0@; }
        proof_with! { |= Ghost(physical) }
        ()
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(zero): Tracked<&EpochZero>,
            Tracked(writer): Tracked<&mut EpochWriter>, Tracked(backing): Tracked<&BackingInvariant> -> reset: Ghost<EpochReset>
        requires self.wf(), self.vacant(*zero, *old(writer), old(vs)@), old(writer)@.live(),
            self.ref_count().owns_backing(*backing), backing.namespace() != self.namespace(),
        ensures
            final(vs)@.contains(old(vs)@), self.vacant(*zero, *final(writer), final(vs)@),
            final(writer)@.cursor.point.hist().value(final(writer)@.cursor.last) == INIT as u64,
            final(writer)@.suffix.point.hist().value(final(writer)@.suffix.last) == INIT,
            final(writer)@.cursor.last > old(writer)@.cursor.last,
            final(writer)@.suffix.last > old(writer)@.suffix.last,
            final(writer)@.fresh(), final(writer)@ == reset@,
        opens_invariants [self.namespace(), self.ref_count().namespace(), backing.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the fresh reset to the unit result"
    )]
    pub(super) fn reset(&self) {
        let initial_cursor = INIT as u64;
        proof_decl! { let ghost incoming = vs@; let ghost reset; }
        verus_exec_expr! {{
            let tracked count_inv = self.refs.proof_invariant();
            open_atomic_invariant!(backing.inner() => registered => {
                open_atomic_invariant!(count_inv.inner() => count => {
                    open_atomic_invariant!(self.fields.borrow().inner() => state => {
                        proof {
                            self.refs.vacant_state(&count, zero);
                            self.refs.prove_retirable(&count.1, &registered, self.fields@.constant(), &state);
                        }
                        let ghost departing = state;
                        let tracked ((mut cursor, other), (mut authority, (events, (mut live, _)))) = state;
                        let ghost entered = vs@;
                        let ghost before = cursor;
                        let Ghost(step) = self.cursor.store(initial_cursor, Ordering::Relaxed, Tracked(vs), Tracked(&mut cursor));
                        proof {
                            authority.agree(writer);
                            let previous = writer@;
                            let region = EpochRegion { first: previous.cursor.last, last: epoch_last(before) };
                            previous.cursor.point.get_timestamp_loc(before, entered);
                            let next = reset_epoch_word(before, cursor, region, initial_cursor, step.timestamp, entered, step.message_view);
                            let reset = EpochReset { cursor: FieldStamp { point: cursor, last: next.first },
                                cursor_fresh: true, pending: None, birth: None, domain: None, ..previous };
                            previous.forward(entered, vs@);
                            authority.update(writer, reset);
                            assert(writer@.cursor.point.hist().value(writer@.cursor.last) == INIT as u64);
                            if live.value().active.is_some() {
                                FieldsPred::project_retirement(self.fields@.constant(), departing);
                                let tracked _empty = events.retire_empty(next.first, live.value().active.unwrap(), &mut live);
                            } else {
                                events.reset(next.first, &mut live);
                            }
                            state = ((cursor, other), (authority, (events, (live, None))));
                        }
                    });
                });
            });
            let ghost initialized_cursor = writer@.cursor;
            open_atomic_invariant!(self.fields.borrow().inner() => state => {
                let tracked ((other, mut suffix), (mut authority, presence)) = state;
                let ghost entered = vs@;
                let ghost before = suffix;
                let Ghost(step) = self.suffix.store(INIT, Ordering::Relaxed, Tracked(vs), Tracked(&mut suffix));
                proof {
                    authority.agree(writer);
                    let previous = writer@;
                    let region = EpochRegion { first: previous.suffix.last, last: epoch_last(before) };
                    previous.suffix.point.get_timestamp_loc(before, entered);
                    let next = reset_epoch_word(before, suffix, region, INIT, step.timestamp, entered, step.message_view);
                    reset = EpochReset { suffix: FieldStamp { point: suffix, last: next.first },
                        suffix_fresh: true, ..previous };
                    previous.forward(entered, vs@);
                    authority.update(writer, reset);
                    assert(writer@.cursor == initialized_cursor);
                    state = ((other, suffix), (authority, presence));
                }
            });
            proof {
                zero.point.get_timestamp_monotonic(vs@, incoming);
            }
        }};
        proof_with! { |= Ghost(reset) }
        ()
    }

    #[inline]
    #[verus_spec(result =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(access): Tracked<&EpochAccess>,
            Tracked(user): Tracked<&CursorUser>
            -> observed: Tracked<(Ghost<(AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData)>, CursorObservation)>
        requires
            self.wf(), self.can_access(*access, old(vs)@), self.cursor_published(*access, old(vs)@),
            user.permits(self.access_identity(*access), self.access_pending_id(*access),
                self.access_domain(*access), mask, order),
        ensures
            final(vs)@.contains(old(vs)@),
            observed@.0@.0.loc() == self.cursor_loc() && observed@.0@.1.loc() == self.cursor_loc(),
            observed@.0@.0.hist().is_max_timestamp(observed@.0@.2.load_timestamp),
            observed@.0@.1.hist().is_max_timestamp(observed@.0@.2.load_timestamp + 1),
            observed@.0@.2.success_order == order,
            observed@.0@.2.failure_order.is_none(), observed@.0@.2.weak.is_none(),
            update_success(observed@.0@.0, observed@.0@.1, old(vs)@, final(vs)@,
                result, result | mask, order, observed@.0@.2),
            observed@.1.ready(self, *access, final(vs)@), observed@.1.word == result | mask,
            self.cursor_published(*access, final(vs)@),
            (observed@.1.binding.value().directory, observed@.1.binding.value().limit) == user.domain(),
        opens_invariants [self.namespace(), self.ref_count().namespace()]
        no_unwind
    )]
    pub(super) fn fetch_or_cursor(&self, mask: u64, order: Ordering) -> u64 {
        proof_decl! { let tracked observed; }
        let value = verus_exec_expr! {{
            let value;
            let tracked count = self.refs.proof_invariant();
            open_atomic_invariant!(count.inner() => refs => {
                let ghost caller = vs@;
                let tracked writer = self.live_writer(&refs, access, caller);
                let tracked field_inv = self.fields_invariant();
                open_atomic_invariant!(field_inv.inner() => fields => {
                    let tracked (mut words, (authority, (events, (mut ledger, present)))) = fields;
                    let ghost before = words.0;
                    let (word, Ghost(event)) =
                        self.cursor.fetch_or(mask, order, Tracked(vs), Tracked(&mut words.0));
                    value = word;
                    proof {
                        authority.agree(writer);
                        assert(event.success_order == order && event.failure_order.is_none() && event.weak.is_none());
                        let reset = writer@;
                        self.keep_cursor_publication(*access, caller, vs@);
                        let at = event.load_timestamp + 1;
                        let region = EpochRegion { first: reset.cursor.last, last: epoch_last(before) };
                        reset.cursor.point.get_timestamp_loc(before, caller);
                        assert(before.hist().contains_timestamp(event.load_timestamp));
                        advance_epoch_word(before, words.0, region, word | mask, event);
                        assert(ledger.value().active.is_some());
                        let tracked state = events.take(ledger.value().active.unwrap(), &mut ledger);
                        state.facts(before, words.1, reset);
                        assert(state.binding.identity == self.access_identity(*access));
                        assert(Some(state.binding.pending) == self.access_pending_id(*access));
                        assert(Some((state.binding.directory, state.binding.limit)) == self.access_domain(*access));
                        let tracked state = state.apply_cursor_mask(
                            user, field_inv.constant().5, reset, before, words.0, words.1, word, mask, order, event,
                        );
                        events.put(state, &mut ledger, state);
                        fields = (words, (authority, (events, (ledger, present))));
                        let tracked sampled = FieldsPred::observe_cursor(field_inv.constant(), &fields, self, access, at, vs@);
                        observed = (Ghost((before, words.0, event)), sampled);
                    }
                });
            });
            value
        }};
        proof_with! { |= Tracked(observed) }
        value
    }

    #[inline]
    #[verus_spec(result =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(access): Tracked<&EpochAccess>,
            Tracked(pop): Tracked<BackedPop>, Tracked(observed): Tracked<&CursorObservation>,
            Tracked(successor): Tracked<SeenLink>, Ghost(read_view): Ghost<ThreadView>,
            Tracked(installed): Tracked<Option<&PendingSuffix>>, Tracked(backing): Tracked<&BackingInvariant>
            -> effect: Tracked<(Option<BackedPop>, Option<LinkOwner>, Option<CursorObservation>,
                Ghost<(AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData)>, Option<ReleasedBacking>)>
        requires
            self.ref_count().owns_backing(*backing), backing.namespace() != self.namespace(),
            self.wf(), self.can_access(*access, old(vs)@), self.cursor_published(*access, old(vs)@),
            observed.ready(self, *access, read_view), observed.word == expected, old(vs)@.contains(read_view),
            pop.0.epoch() == self.access_identity(*access), Some(pop.0.instance()) == self.access_pending_id(*access),
            Some(pop.0.domain()) == self.access_domain(*access),
            pop.1.instance_id() == backing.constant().1,
            pop.1.key() == (MemberKey { epoch: pop.0.epoch(), pending: pop.0.instance(), member: MemberId::Pop(pop.0.id()) }),
            installed.is_some() == ((expected >> 32) as u32 > 0),
            installed.is_some() ==> installed.unwrap().instance_id() == observed.binding.instance_id(),
            observed.binding.value().directory.dom().contains(expected as u32 as nat),
            successor.point.loc() == observed.binding.value().directory[expected as u32 as nat].0,
            successor.receipt.instance_id() == observed.binding.value().directory[expected as u32 as nat].1,
            successor.witnessed(),
            successor.point.get_timestamp(read_view).is_some() ==>
                successor.point.get_timestamp(read_view).unwrap() <= successor.load.timestamp,
            next as u32 == successor.receipt.element().1,
            (next >> 32) as u32 == (expected >> 32) as u32,
        ensures
            final(vs)@.contains(old(vs)@), self.cursor_published(*access, final(vs)@),
            {
                let (before, after, event) = effect@.3@;
                &&& before.loc() == self.cursor_loc() && after.loc() == self.cursor_loc()
                &&& event.success_order == Ordering::AcqRel && event.failure_order == Some(Ordering::Acquire)
                &&& event.weak == Some(false)
                &&& match result {
                    Ok(value) => {
                        &&& value == expected
                        &&& before.hist().is_max_timestamp(event.load_timestamp)
                        &&& after.hist().is_max_timestamp(event.load_timestamp + 1)
                        &&& update_success(before, after, old(vs)@, final(vs)@, expected, next, Ordering::AcqRel, event)
                        &&& effect@.0.is_none() && effect@.1.is_some() && effect@.2.is_none() && effect@.4.is_some()
                        &&& released_for(effect@.4.unwrap(), pop.1)
                        &&& effect@.1.unwrap().write.value().at == successor.load.timestamp
                        &&& effect@.1.unwrap().write.value().successor == successor.receipt.element().1
                        &&& effect@.1.unwrap().write.value().successor == next as u32
                        &&& owns_write(observed.binding.value().directory, expected as u32 as nat,
                            effect@.1.unwrap(), final(vs)@)
                    },
                    Err(actual) => {
                        &&& actual != expected && before == after
                        &&& update_fail(before, after, old(vs)@, final(vs)@, actual, Ordering::Acquire, event)
                        &&& effect@.0 == Some(pop) && effect@.1.is_none() && effect@.2.is_some() && effect@.4.is_none()
                        &&& effect@.2.unwrap().ready(self, *access, final(vs)@)
                        &&& effect@.2.unwrap().word == actual
                        &&& effect@.2.unwrap().binding.value() == observed.binding.value()
                    },
                }
            },
        opens_invariants [self.namespace(), self.ref_count().namespace(), backing.namespace()]
        no_unwind
    )]
    pub(super) fn compare_cursor(&self, expected: u64, next: u64) -> Result<u64, u64> {
        proof_decl! { let tracked effect; }
        let value = verus_exec_expr! {{
            let value;
            open_atomic_invariant!(backing.inner() => registered => {
                let tracked count = self.refs.proof_invariant();
                open_atomic_invariant!(count.inner() => refs => {
                    let ghost caller = vs@;
                    let tracked writer = self.live_writer(&refs, access, caller);
                    let tracked field_inv = self.fields_invariant();
                    open_atomic_invariant!(field_inv.inner() => fields => {
                        proof {
                            fields.1.0.agree(writer);
                            FieldsPred::present(field_inv.constant(), &fields, &observed.present);
                        }
                        let tracked (mut words, (authority, (events, (mut ledger, present)))) = fields;
                        let ghost before = words.0;
                        let (result, Ghost(event)) = self.cursor.compare_exchange(
                            expected, next, Ordering::AcqRel, Ordering::Acquire, Tracked(vs), Tracked(&mut words.0),
                        );
                        value = result;
                        proof {
                            let reset = writer@;
                            let old = ledger.value().active.unwrap();
                            old.facts(before, words.1, reset);
                            let region = EpochRegion { first: reset.cursor.last, last: epoch_last(before) };
                            reset.cursor.point.get_timestamp_loc(before, caller);
                            self.keep_cursor_publication(*access, caller, vs@);
                            assert(before.hist().contains_timestamp(event.load_timestamp));
                            assert(old.published <= event.load_timestamp);
                            old.read_cursor(before, words.1, reset, event.load_timestamp);
                            if result.is_ok() {
                                advance_epoch_word(before, words.0, region, next, event);
                                let tracked state = events.take(ledger.value().active.unwrap(), &mut ledger);
                                BackingPred::opened(backing.constant(), &registered);
                                let tracked (state, owned, released) = state.complete_pop(
                                    observed, pop.0, &mut registered, backing.constant().1, pop.1, successor, installed, read_view, vs@, reset,
                                    before, words.0, words.1, event, next,
                                );
                                events.put(state, &mut ledger, state);
                                fields = (words, (authority, (events, (ledger, present))));
                                effect = (None, Some(owned), None, Ghost((before, words.0, event)), Some(released));
                            } else {
                                let tracked state = events.borrow_state(ledger.value().active.unwrap(), &ledger);
                                state.pending.observe_pop(&pop.0);
                                state.pending.agree_binding(&observed.binding);
                                fields = (words, (authority, (events, (ledger, present))));
                                let tracked read = FieldsPred::observe_cursor(
                                    field_inv.constant(), &fields, self, access, event.load_timestamp, vs@,
                                );
                                effect = (Some(pop), None, Some(read), Ghost((before, words.0, event)), None);
                            }
                        }
                    });
                });
            });
            value
        }};
        proof_with! { |= Tracked(effect) }
        value
    }

    #[inline]
    #[verus_spec(result =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(access): Tracked<&EpochAccess>,
            Tracked(observed): Tracked<&CursorObservation>, Tracked(drain): Tracked<Option<BackedDrain>>,
            Tracked(invalid): Tracked<Option<SuffixWalk>>, Ghost(links): Ghost<Seq<NextLink>>,
            Ghost(read_view): Ghost<ThreadView>, Tracked(backing): Tracked<&BackingInvariant>
            -> output: Tracked<(Option<PendingSuffix>, Option<OwnedChain>, Option<BackedDrain>,
                Ghost<(AtomicPointsTo<u32>, AtomicPointsTo<u32>, UpdateData)>, Option<ReleasedBacking>)>
        requires
            self.ref_count().owns_backing(*backing), backing.namespace() != self.namespace(),
            self.wf(), self.can_access(*access, old(vs)@),
            observed.ready(self, *access, read_view), old(vs)@.contains(read_view),
            (observed.word >> 32) as u32 > 0,
            order == Ordering::Acquire || order == Ordering::AcqRel,
            describes_links(observed.binding.value().directory, links), observed.binding.value().limit == links.len(),
            drain.is_some() ==> {
                let (ticket, handle) = drain.unwrap();
                &&& ticket.epoch() == self.access_identity(*access)
                &&& ticket.instance() == observed.binding.instance_id()
                &&& handle.instance_id() == backing.constant().1
                &&& handle.key() == (MemberKey { epoch: ticket.epoch(), pending: ticket.instance(), member: MemberId::Drain })
                &&& Some(ticket.domain()) == self.access_domain(*access)
            },
            invalid.is_some() ==> {
                let walk = invalid.unwrap();
                &&& walk.valid(links, observed.word as u32, observed.binding.value().cut, read_view)
                &&& walk.slot() >= links.len()
            },
        ensures
            final(vs)@.contains(old(vs)@),
            {
                let (before, after, event) = output@.3@;
                &&& before.loc() == self.suffix_loc() && after.loc() == self.suffix_loc()
                &&& event.success_order == order && event.failure_order.is_none() && event.weak.is_none()
                &&& before.hist().is_max_timestamp(event.load_timestamp)
                &&& after.hist().is_max_timestamp(event.load_timestamp + 1)
                &&& update_success(before, after, old(vs)@, final(vs)@, result, result | 0, order, event)
            },
            invalid.is_some() ==> result != INIT,
            output@.0.is_some() == (result != INIT),
            output@.0.is_some() ==> {
                let notice = output@.0.unwrap();
                &&& notice.value().1 == result
                &&& notice.value().0 <= output@.3@.2.load_timestamp
                &&& notice.instance_id() == observed.binding.instance_id()
            },
            output@.1.is_some() == (result != INIT && drain.is_some()),
            output@.4.is_some() == output@.1.is_some(),
            output@.4.is_some() ==> released_for(output@.4.unwrap(), drain.unwrap().1),
            output@.1.is_some() ==> {
                let chain = output@.1.unwrap();
                &&& top(chain.order) == result
                &&& chain.order.len() == drain.unwrap().0.cut()
                &&& chain.valid(observed.binding.value().directory, final(vs)@)
            },
            output@.2 == if result == INIT { drain } else { None },
        opens_invariants [self.namespace(), self.ref_count().namespace(), backing.namespace()]
        no_unwind
    )]
    pub(super) fn sample_suffix(&self, order: Ordering) -> u32 {
        proof_decl! { let tracked output; }
        let value = verus_exec_expr! {{
            let value;
            open_atomic_invariant!(backing.inner() => registered => {
                let tracked count = self.refs.proof_invariant();
                open_atomic_invariant!(count.inner() => refs => {
                    let ghost caller = vs@;
                    let tracked writer = self.live_writer(&refs, access, caller);
                    let tracked field_inv = self.fields_invariant();
                    open_atomic_invariant!(field_inv.inner() => fields => {
                        proof {
                            fields.1.0.agree(writer);
                            FieldsPred::present(field_inv.constant(), &fields, &observed.present);
                        }
                        let ghost prior = fields.0.1;
                        let (word, Ghost(event)) =
                            self.suffix.fetch_or(0, order, Tracked(vs), Tracked(&mut fields.0.1));
                        value = word;
                        proof {
                            let reset = writer@;
                            let first = reset.suffix;
                            let region = EpochRegion { first: first.last, last: epoch_last(prior) };
                            first.point.get_timestamp_loc(prior, caller);
                            assert(prior.hist().contains_timestamp(event.load_timestamp));
                            assert(word | 0 == word) by (bit_vector);
                            advance_epoch_word(prior, fields.0.1, region, word, event);
                            let after = fields.0.1;
                            BackingPred::opened(backing.constant(), &registered);
                            let tracked (witness, chain, entitlement, released) = FieldsPred::sample_suffix_effect(
                                field_inv.constant(), &mut fields, prior, word, event, &mut registered, observed, drain, invalid,
                                links, read_view, vs@,
                            );
                            output = (witness, chain, entitlement, Ghost((prior, after, event)), released);
                        }
                    });
                });
            });
            value
        }};
        proof_with! { |= Tracked(output) }
        value
    }

    #[inline]
    #[verus_spec(result =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(access): Tracked<&EpochAccess>,
            Tracked(observed): Tracked<&CursorObservation>, Tracked(drain): Tracked<Option<BackedDrain>>,
            Tracked(walk): Tracked<SuffixWalk>, Ghost(links): Ghost<Seq<NextLink>>, Ghost(read_view): Ghost<ThreadView>, Tracked(backing): Tracked<&BackingInvariant>
            -> output: Tracked<(PendingSuffix, Option<OwnedChain>, Ghost<(AtomicPointsTo<u32>, AtomicPointsTo<u32>, UpdateData)>, Option<ReleasedBacking>)>
        requires
            self.ref_count().owns_backing(*backing), backing.namespace() != self.namespace(),
            self.wf(), self.can_access(*access, old(vs)@),
            observed.ready(self, *access, read_view), old(vs)@.contains(read_view),
            (observed.word >> 32) as u32 > 0,
            describes_links(observed.binding.value().directory, links), observed.binding.value().limit == links.len(),
            drain.is_some() ==> {
                let (ticket, handle) = drain.unwrap();
                &&& ticket.epoch() == self.access_identity(*access)
                &&& ticket.instance() == observed.binding.instance_id()
                &&& handle.instance_id() == backing.constant().1
                &&& handle.key() == (MemberKey { epoch: ticket.epoch(), pending: ticket.instance(), member: MemberId::Drain })
                &&& Some(ticket.domain()) == self.access_domain(*access)
            },
            expected == INIT, walk.slot() == next,
            walk.valid(links, observed.word as u32, observed.binding.value().cut, read_view),
        ensures
            final(vs)@.contains(old(vs)@),
            {
                let (before, after, event) = output@.2@;
                let (installed_at, slot) = output@.0.value();
                &&& before.loc() == self.suffix_loc() && after.loc() == self.suffix_loc()
                &&& event.success_order == Ordering::AcqRel && event.failure_order == Some(Ordering::Acquire)
                &&& event.weak == Some(false)
                &&& match result {
                    Ok(value) => {
                        &&& value == expected
                        &&& before.hist().is_max_timestamp(event.load_timestamp)
                        &&& after.hist().is_max_timestamp(event.load_timestamp + 1)
                        &&& update_success(before, after, old(vs)@, final(vs)@, expected, next, Ordering::AcqRel, event)
                        &&& installed_at == event.load_timestamp + 1 && slot == next
                    },
                    Err(actual) => {
                        &&& actual != expected && before == after
                        &&& update_fail(before, after, old(vs)@, final(vs)@, actual, Ordering::Acquire, event)
                        &&& installed_at <= event.load_timestamp && slot == actual
                    },
                }
            },
            output@.0.instance_id() == observed.binding.instance_id(),
            output@.1.is_some() == drain.is_some(),
            output@.3.is_some() == output@.1.is_some(),
            output@.3.is_some() ==> released_for(output@.3.unwrap(), drain.unwrap().1),
            output@.1.is_some() ==> {
                let chain = output@.1.unwrap();
                &&& top(chain.order) == output@.0.value().1
                &&& chain.order.len() == drain.unwrap().0.cut()
                &&& chain.valid(observed.binding.value().directory, final(vs)@)
            },
        opens_invariants [self.namespace(), self.ref_count().namespace(), backing.namespace()]
        no_unwind
    )]
    pub(super) fn compare_suffix(&self, expected: u32, next: u32) -> Result<u32, u32> {
        proof_decl! { let tracked output; }
        let value = verus_exec_expr! {{
            let value;
            open_atomic_invariant!(backing.inner() => registered => {
                let tracked count = self.refs.proof_invariant();
                open_atomic_invariant!(count.inner() => refs => {
                    let ghost caller = vs@;
                    let tracked writer = self.live_writer(&refs, access, caller);
                    let tracked field_inv = self.fields_invariant();
                    open_atomic_invariant!(field_inv.inner() => fields => {
                        proof {
                            fields.1.0.agree(writer);
                            FieldsPred::present(field_inv.constant(), &fields, &observed.present);
                        }
                        let ghost before = fields.0.1;
                        let (result, Ghost(event)) = self.suffix.compare_exchange(
                            expected, next, Ordering::AcqRel, Ordering::Acquire, Tracked(vs), Tracked(&mut fields.0.1),
                        );
                        value = result;
                        proof {
                            let after = fields.0.1;
                            let reset = writer@;
                            let first = reset.suffix;
                            let region = EpochRegion { first: first.last, last: epoch_last(before) };
                            first.point.get_timestamp_loc(before, caller);
                            assert(before.hist().contains_timestamp(event.load_timestamp));
                            let known = if result.is_ok() {
                                advance_epoch_word(before, fields.0.1, region, next, event);
                                FieldsPred::publish_suffix(
                                    field_inv.constant(), &mut fields, before, next, event,
                                    observed, walk, links, read_view,
                                );
                                next
                            } else {
                                let actual = result.unwrap_err();
                                FieldsPred::observe_suffix(
                                    field_inv.constant(), &fields, observed, event.load_timestamp, actual,
                                );
                                actual
                            };
                            BackingPred::opened(backing.constant(), &registered);
                            let tracked (witness, chain, released) = FieldsPred::checkout_suffix(
                                field_inv.constant(), &mut fields, observed, &mut registered, drain, known, vs@,
                            );
                            output = (witness, chain, Ghost((before, after, event)), released);
                        }
                    });
                });
            });
            value
        }};
        proof_with! { |= Tracked(output) }
        value
    }
}
