// verus: proven
//! Epoch field custody and transitions between publications.

use crate::pool::banked_lifo::epoch::{Epoch, FieldKey, Fields, FieldsPred};
use crate::pool::banked_lifo::link::NextLink;
use crate::pool::banked_lifo::trusted::backings::{
    BackingPred, BackingState, MemberId, MemberKey, ReleasedBacking, released_for,
};
use crate::pool::banked_lifo::trusted::chain::{LinkDirectory, OwnedChain, top};
use crate::pool::banked_lifo::trusted::epoch_refs::EpochIdentity;
use crate::pool::banked_lifo::trusted::epoch_word::{
    CursorObservation, EpochAccess, EpochAdoption, EpochBinding, EpochLinks, EpochRegion,
    EpochSegments, SuffixWalk, advance_epoch_word, epoch_last, epoch_presence,
};
use crate::pool::banked_lifo::trusted::link_model::describes_links;
use crate::pool::banked_lifo::trusted::metadata::EpochSlot;
use crate::pool::banked_lifo::trusted::pending::{BackedDrain, PendingEpoch, PendingSuffix};
use crate::pool::banked_lifo::trusted::{EpochReset, EpochWriter};
use crate::pool::banked_lifo::word::{END, INIT};
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, UpdateData, group_view_history, store_insert_history,
};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

impl FieldsPred {
    pub(in crate::pool::banked_lifo) open spec fn writer(fields: Fields) -> EpochReset { fields.1.0@ }

    pub(in crate::pool::banked_lifo) open spec fn active(fields: Fields) -> Option<EpochSegments> { fields.1.1.1.0.value().active }

    pub(in crate::pool::banked_lifo) open spec fn retirable(fields: Fields) -> bool {
        let active = Self::active(fields);
        active.is_some() ==> {
            let pending = active.unwrap().pending;
            pending.pending() == 0 && pending.suffix().is_none()
        }
    }

    pub(in crate::pool::banked_lifo) proof fn project_retirement(key: FieldKey, fields: Fields)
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

    pub(in crate::pool::banked_lifo) proof fn retiring_pending<'a>(key: FieldKey, tracked fields: &'a Fields)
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

    pub(in crate::pool::banked_lifo) proof fn agree_retiring_writer(
        key: FieldKey, tracked fields: &Fields, tracked writer: &EpochWriter,
    )
        requires Self::inv(key, *fields), key.2 == writer.id(),
        ensures Self::writer(*fields) == writer@,
    {
        fields.1.0.agree(writer);
    }

    pub(in crate::pool::banked_lifo) proof fn present(key: FieldKey, tracked fields: &Fields, tracked at: &epoch_presence::published)
        requires
            Self::inv(key, *fields), at.instance_id() == key.4,
            at.element() == fields.1.0@.cursor.last,
        ensures Self::active(*fields).is_some(),
    {
        fields.1.1.0.observed(at.element(), &fields.1.1.1.0, at);
    }

    pub(in crate::pool::banked_lifo) proof fn expose_fields(key: FieldKey, fields: Fields)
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

    pub(in crate::pool::banked_lifo) proof fn present_before(
        key: FieldKey, tracked fields: &Fields, before: AtomicPointsTo<u64>, tracked marker: &epoch_presence::published,
    )
        requires
            Self::inv(key, ((before, fields.0.1), fields.1)),
            marker.instance_id() == key.4, marker.element() == fields.1.0@.cursor.last,
        ensures Self::active(*fields).is_some(),
    {
        fields.1.1.0.observed(marker.element(), &fields.1.1.1.0, marker);
    }

    pub(in crate::pool::banked_lifo) proof fn adoption_receipt(key: FieldKey, tracked fields: &Fields) -> (tracked receipt: EpochAdoption)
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

    pub(in crate::pool::banked_lifo) proof fn locate_init(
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
    pub(in crate::pool::banked_lifo::epoch) proof fn observe_cursor(
        key: FieldKey, tracked fields: &Fields, epoch: &Epoch, tracked access: &EpochAccess,
        time: nat, view: ThreadView,
    ) -> (tracked read: CursorObservation)
        requires
            Self::inv(key, *fields), epoch.wf(),
            key.4 == epoch.presence_id(), key.3 == epoch.key(), key.0 == epoch.cursor_loc(),
            fields.1.0@ == epoch.access_reset(*access),
            epoch.access_reset(*access).birth == epoch.access_identity(*access).birth,
            Self::active(*fields).is_some(),
            Self::active(*fields).unwrap().published <= time <= epoch_last(fields.0.0),
            fields.0.0.hist().contains_timestamp(time),
            fields.0.0.get_timestamp(view).is_some(), time <= fields.0.0.get_timestamp(view).unwrap(),
            fields.0.0.hist().value(time) as u32 != END,
            view.contains(Self::active(*fields).unwrap().binding.origin),
        ensures
            read.ready(epoch, *access, view), read.word == fields.0.0.hist().value(time),
            read.binding.value() == Self::active(*fields).unwrap().binding.data(),
            read.point == fields.0.0, read.at() == time,
            read.rank() == Self::active(*fields).unwrap().rank_at(time),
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
        state.progress_at(fields.0.0, fields.0.1, fields.1.0@, time);
        events.exposes_progress(ledger.value().active.unwrap(), ledger);
        let tracked read = events.read_cursor(time, (word, state.rank_at(time)), ledger);
        assert(read.element().0 == epoch.access_reset(*access).cursor.last);
        assert(fields.0.0.loc() == epoch.cursor_loc());
        CursorObservation { present, binding, seal, suffix, word, point: fields.0.0, read }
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
    pub(in crate::pool::banked_lifo) proof fn adopt(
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
            binding.bounded(), chain.valid(binding.directory, binding.origin),
            chain.attached(binding.attachment, binding.ordinal, binding.origin),
            binding.cut <= chain.order.len(),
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
    pub(in crate::pool::banked_lifo::epoch) proof fn sample_suffix_effect(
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
                &&& Self::writer(*old(fields)).suffix.last < notice.value().0 <= event.load_timestamp
                &&& word < observed.binding.value().limit
                &&& old(fields).0.1.hist().contains_timestamp(notice.value().0)
                &&& old(fields).0.1.hist().value(notice.value().0) == word
                &&& notice.instance_id() == observed.binding.instance_id()
            },
            output.1.is_some() == (word != INIT && drain.is_some()),
            output.1.is_some() ==> {
                let chain = output.1.unwrap();
                &&& top(chain.order) == word
                &&& chain.order == drain.unwrap().0.order()
                &&& chain.order.len() == drain.unwrap().0.cut()
                &&& chain.order.len() == observed.binding.value().cut
                &&& chain.valid(observed.binding.value().directory, view)
                &&& chain.attached(observed.binding.value().attachment, observed.binding.value().ordinal, view)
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
        if witness.is_some() {
            let at = witness.unwrap().value().0;
            assert(prior.hist().contains_timestamp(at));
            old.read_suffix(cursor, prior, reset, at);
        }
        events.put(state, ledger, state);
        (witness, owner, entitlement, released)
    }

    #[verifier::rlimit(7)]
    pub(in crate::pool::banked_lifo::epoch) proof fn publish_suffix(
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

    pub(in crate::pool::banked_lifo::epoch) closed spec fn suffix_known(fields: Fields, observed: CursorObservation, slot: u32) -> bool {
        let segments = Self::active(fields);
        let state = segments.unwrap();
        &&& segments.is_some()
        &&& state.binding.pending == observed.binding.instance_id()
        &&& state.binding.data() == observed.binding.value()
        &&& state.links.installed().is_some()
        &&& state.links.installed().unwrap().slot == slot
    }

    pub(in crate::pool::banked_lifo::epoch) proof fn observe_suffix(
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
    pub(in crate::pool::banked_lifo::epoch) proof fn checkout_suffix(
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
            Self::writer(*old(fields)).suffix.last < output.0.value().0,
            slot < observed.binding.value().limit,
            old(fields).0.1.hist().contains_timestamp(output.0.value().0),
            old(fields).0.1.hist().value(output.0.value().0) == slot,
            output.0.instance_id() == observed.binding.instance_id(),
            output.1.is_some() == drain.is_some(),
            output.1.is_some() ==> {
                let chain = output.1.unwrap();
                &&& top(chain.order) == slot
                &&& chain.order == drain.unwrap().0.order()
                &&& chain.order.len() == drain.unwrap().0.cut()
                &&& chain.order.len() == observed.binding.value().cut
                &&& chain.valid(observed.binding.value().directory, view)
                &&& chain.attached(observed.binding.value().attachment, observed.binding.value().ordinal, view)
            },
    {
        let reset = fields.1.0@;
        let (cursor, suffix) = fields.0;
        let tracked (events, (ledger, _)) = &mut fields.1.1;
        let tracked state = events.take(ledger.value().active.unwrap(), ledger);
        state.facts(cursor, suffix, reset);
        let at = state.links.installed().unwrap().timestamp;
        assert(suffix.hist().contains_timestamp(at));
        state.read_suffix(cursor, suffix, reset, at);
        let tracked (state, witness, owners, _, released) =
            state.checkout_suffix(drain, view, registered, key.5, cursor, suffix, reset);
        events.put(state, ledger, state);
        (witness.tracked_unwrap(), owners, released)
    }

    pub(in crate::pool::banked_lifo) proof fn publish_reset(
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
            final(slot).bit_lease() == old(slot).bit_lease(),
            final(slot).anchor_registration() == old(slot).anchor_registration(),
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

} // verus!
