// verus: proven
//! A successful reservation owns its allocation through the Release of the corresponding item,
//! whether its chunk generation is still active or has been superseded by a peer resize.

#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::cycle_budget::CyclePermits;
#[cfg(verus_keep_ghost)]
pub(in crate::queues) mod proof;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::boxed_storage::link_types::{LinkPublication, StagedLink};
use crate::queues::chunk::boxed_storage::live_window_types;
pub(in crate::queues) use crate::queues::chunk::boxed_storage::{
    BatchProgress, ClaimWindow, MpLinkRequest, Pending, Published,
};
use crate::queues::chunk::front_selection::FrontWord;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::front_selection::Marker;
use crate::queues::chunk::raw_owner::ChunkLease;
use crate::queues::chunk::sealed::Sealed;
use crate::queues::chunk::successor::native;
use crate::queues::chunk::{
    Chunk, CompactPointer, LINK_ADDRESS, PointerSlot, SlotStorage, TaggedSlot,
};
use crate::queues::core::Core;
use euhedral_weak_memory::thread_view::{Objective, ViewSeen};
use std::ptr;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::chunk::compact_allocation::{compact_payload_word, split_vacant_compact};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::compact_payload::physical::{packed_item, records as compact_records};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::empty_slots::{
    compact_physical_cell_matches, compact_vacant_matches, tagged_physical_cell_matches,
    tagged_vacancy_but_matches, tagged_vacant_matches,
};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::link_clear::{expose_compact_link_words, expose_tagged_link_words};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::retirement::verus::tagged_key;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::tagged_allocation::{
    split_vacant_tagged, tagged_payload_word, tagged_vacancy_later, take_tagged_vacancy,
};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::tagged_payload::PublishedValue;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::{EMPTY, FULL, LINK};
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::MAX_SIZE;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::TailReservation;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::{live, live_transitions, observations};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_access::SuccessorWrite;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::life::{
    Hold, Life, LifeKey, PosState, Reader, SlotRight,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::loan::{self, Loan, Released};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::shares::{Guarded, distribute, guarded_key, remaining};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::tickets::{TicketInstance, empty_tickets};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::{represents, sees_latest};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history, store_release};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use proof::{Key, Record, Slots, Vacancy};
#[cfg(verus_keep_ghost)]
use std::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
#[cfg(verus_keep_ghost)]
use vstd::resource::frac_opt::Frac;
#[cfg(verus_keep_ghost)]
use vstd::resource::ghost_var::GhostVar;
#[cfg(verus_keep_ghost)]
use vstd::resource::ghost_var::GhostVarAuth;
#[cfg(verus_keep_ghost)]
use vstd::tokens::ElementToken;

verus! {
broadcast use {group_view_history, group_thread_view_axioms};

/// A typed chunk borrow and generation-opening protocol independent of the sealed slot dispatch.
pub(in crate::queues) trait Allocation<S: FrontWord>: Sized {
    type Queue;
    type Lease;
    type OwnedLease;
    type WindowKey;
    type WindowState: Objective;
    type WindowPred: InvariantPredicate<Self::WindowKey, Self::WindowState>;
    type WindowRest;
    type GenReceipt;
    type PubAuth;
    type LinkPayload;
    type LinkRest;
    type LinkOut;

    spec fn size(core: &Self::Queue) -> int;
    spec fn index(core: &Self::Queue, position: i64) -> int;
    spec fn binds(core: &Self::Queue, lease: Self::Lease, pointer: *mut Self) -> bool;
    spec fn slots(lease: Self::Lease) -> Seq<S>;
    spec fn initialized(lease: Self::Lease) -> ThreadView;
    spec fn binds_owned(lease: Self::OwnedLease, pointer: *mut Self) -> bool;
    spec fn owned_slots(lease: Self::OwnedLease) -> Seq<S>;
    spec fn owned_initialized(lease: Self::OwnedLease) -> ThreadView;

    spec fn pub_auth_valid(
        key: Self::WindowKey,
        auth: Self::PubAuth,
        generation: nat,
        position: int,
        mark_id: vstd::resource::Loc,
        record: S::Record,
        pub_view: ThreadView,
    ) -> bool;

    spec fn paid(key: Self::WindowKey, payment: CyclePermits) -> bool;

    spec fn window_ready(
        key: Self::WindowKey,
        generation: nat,
        life_key: LifeKey<Record<S, Self>, Vacancy<S, Self>, Marker<S>>,
        instance: TicketInstance,
        receipt: Self::GenReceipt,
    ) -> bool;

    spec fn window_rest(
        key: Self::WindowKey,
        generation: nat,
        life: Slots<S, Self>,
        link_point: Option<AtomicPointsTo<Marker<S>>>,
        rest: Self::WindowRest,
    ) -> bool;

    proof fn open_generation(
        key: Self::WindowKey,
        tracked state: Self::WindowState,
        generation: nat,
        life_key: LifeKey<Record<S, Self>, Vacancy<S, Self>, Marker<S>>,
        tracked instance: TicketInstance,
        tracked receipt: &Self::GenReceipt,
        tracked right: &SlotRight,
    ) -> (tracked out: (Slots<S, Self>, Ghost<Option<AtomicPointsTo<Marker<S>>>>, Self::WindowRest))
        requires
            Self::WindowPred::inv(key, state),
            Self::window_ready(key, generation, life_key, instance, *receipt),
            right.ticket.instance_id() == life_key.registry,
        ensures
            out.0.valid_with_link(out.1@),
            out.0.key == life_key,
            out.0.instance == instance,
            Self::window_rest(key, generation, out.0, out.1@, out.2);

    proof fn close_generation(
        key: Self::WindowKey,
        generation: nat,
        position: int,
        mark_id: vstd::resource::Loc,
        record: S::Record,
        pub_view: ThreadView,
        tracked life: Slots<S, Self>,
        link_point: Option<AtomicPointsTo<Marker<S>>>,
        before: Slots<S, Self>,
        tracked rest: Self::WindowRest, tracked payment: CyclePermits,
    ) -> (tracked out: (Self::WindowState, Self::PubAuth))
        requires
            Self::window_rest(key, generation, before, link_point, rest),
            Self::paid(key, payment),
            life.valid_with_link(link_point),
            life.loaned_word == before.loaned_word,
            life.key == before.key,
            life.instance == before.instance,
            life.consumed == before.consumed,
            life.end == before.end,
            life.frozen == before.frozen,
            life.floor == before.floor,
            life.vacated == before.vacated,
            life.empties == before.empties,
            life.link_view == before.link_view,
            life.reader@ == before.reader@,
            before.key.first <= position < before.end,
            before.marks.contains_key(position),
            before.state(position) is Claimed,
            Some(position) != before.frozen,
            life.marks.contains_key(position),
            life.marks[position].id() == mark_id,
            life.marks[position]@.granted == before.marks[position]@.granted,
            life.state(position) is Published,
            life.records.contains_key(position),
            life.records[position].0 == record,
            pub_view.contains(before.marks[position]@.granted),
            ({
                let full = life.with_link_word(link_point);
                let slot = before.key.index(position);
                &&& full.messages[slot] matches Some(msg)
                &&& msg.message == pub_view
                &&& full.all_points()[slot].get_timestamp(pub_view) matches Some(f) && msg.stamp <= f
            }),
            forall |i: usize| i < before.key.slots() && i != before.key.index(position) ==>
                #[trigger] life.with_link_word(link_point).all_points()[i]
                    == before.with_link_word(link_point).all_points()[i]
                && life.with_link_word(link_point).messages[i]
                    == before.with_link_word(link_point).messages[i],
            forall |p: int| before.marks.contains_key(p) && p != position ==> #[trigger] life.marks[p] == before.marks[p],
            forall |p: int| p != position && #[trigger] life.records.contains_key(p) ==>
                before.records.contains_key(p) && life.records[p] == before.records[p],
            forall |p: int| before.records.contains_key(p) && p != position ==>
                #[trigger] life.records.contains_key(p) && life.records[p] == before.records[p],
            forall |i: usize| i < before.key.slots() ==>
                #[trigger] life.with_link_word(link_point).all_points()[i].loc()
                    == before.with_link_word(link_point).all_points()[i].loc()
                && life.with_link_word(link_point).all_points()[i].hist().get(life.empties[i])
                    == before.with_link_word(link_point).all_points()[i].hist().get(before.empties[i]),
        ensures
            Self::WindowPred::inv(key, out.0),
            Self::pub_auth_valid(key, out.1, generation, position, mark_id, record, pub_view);

    spec fn mp_link_ready(
        key: Self::WindowKey,
        share: Frac<Self::Lease>,
        payload: Self::LinkPayload,
        slot_idx: int,
        seen: ThreadView,
    ) -> bool;

    spec fn mp_link_rest(
        key: Self::WindowKey,
        payload: Self::LinkPayload,
        link_point: AtomicPointsTo<Marker<S>>,
        write: SuccessorWrite<Self>,
        share: Frac<Self::Lease>,
        orig_seen: ThreadView,
        before: ThreadView,
        rest: Self::LinkRest,
    ) -> bool;

    spec fn mp_link_done(
        key: Self::WindowKey,
        payload: Self::LinkPayload,
        out: Self::LinkOut,
        orig_seen: ThreadView,
        after: ThreadView,
    ) -> bool;

    proof fn open_mp_link(
        key: Self::WindowKey,
        tracked state: Self::WindowState,
        tracked payload: Self::LinkPayload,
        share: Frac<Self::Lease>,
        slot_idx: int,
        slot_loc: CellId,
        orig_seen: ThreadView,
        before: ThreadView,
    ) -> (tracked out: (
        AtomicPointsTo<Marker<S>>,
        StagedLink<Self>,
        Ghost<nat>,
        Ghost<AtomicPointsTo<*mut Self>>,
        Self::LinkRest,
    ))
        requires
            Self::WindowPred::inv(key, state),
            Self::mp_link_ready(key, share, payload, slot_idx, orig_seen),
            0 <= slot_idx < Self::slots(share.resource()).len(),
            before.contains(orig_seen),
            slot_loc == Self::slots(share.resource())[slot_idx].link_location(),
        ensures
            out.0.loc() == slot_loc,
            out.0.loc() == out.1.write().slot,
            out.1.write().cell.matches(out.3@),
            out.1.source().is_none(),
            before.contains(out.1.write().cell.stored_at()),
            sees_latest(out.0, before, out.2@),
            before.contains(out.0.hist().thread_view(out.2@)),
            out.0.hist().get_value(out.2@) == Some(S::link_vacancy()),
            Self::mp_link_rest(key, payload, out.0, out.1.write(), share, orig_seen, before, out.4);

    proof fn close_mp_link(
        key: Self::WindowKey,
        payload: Self::LinkPayload,
        prior_link_word: AtomicPointsTo<Marker<S>>,
        write: SuccessorWrite<Self>,
        share: Frac<Self::Lease>,
        orig_seen: ThreadView,
        before: ThreadView,
        after: ThreadView,
        tracked link_word: AtomicPointsTo<Marker<S>>,
        tracked link_share: Released<Frac<Self::Lease>>,
        tracked publication: LinkPublication<Self, Marker<S>>,
        tracked rest: Self::LinkRest,
    ) -> (tracked out: (Self::WindowState, Self::LinkOut))
        requires
            Self::mp_link_rest(key, payload, prior_link_word, write, share, orig_seen, before, rest),
            loan::valid(link_share),
            loan::value(link_share) == share,
            before.contains(link_share.0.thread_view()),
            publication.successor() == write,
            S::is_link(publication.marker()),
            publication.recorded_by(link_word),
            publication.receipt().order == Ordering::Release,
            sees_latest(link_word, after, publication.receipt().timestamp),
            store_release(
                prior_link_word, link_word, before, after,
                publication.marker(), publication.receipt().timestamp, publication.receipt().message_view,
            ),
        ensures
            Self::WindowPred::inv(key, out.0),
            Self::mp_link_done(key, payload, out.1, orig_seen, after);

    /// # Safety
    /// The caller holds this allocation's lease (or the queue retains the stationary chunk)
    /// and the index is in range.
    unsafe fn borrow_slot<'a>(
        core: &'a Self::Queue,
        pointer: *mut Self,
        position: i64,
        Tracked(lease): Tracked<&'a Self::Lease>,
        Tracked(seen): Tracked<&ViewSeen>,
    ) -> (slot: &'a S)
        requires
            Self::binds(core, *lease, pointer),
            seen@.contains(Self::initialized(*lease)),
            Self::size(core) == Self::slots(*lease).len(),
        ensures
            *slot == Self::slots(*lease)[Self::index(core, position)],
        opens_invariants any
        no_unwind;

    /// # Safety
    /// The caller holds an owned allocation lease and the index is in range.
    unsafe fn borrow_owned_slot<'a>(
        core: &'a Self::Queue,
        pointer: *mut Self,
        position: i64,
        Tracked(lease): Tracked<&'a Self::OwnedLease>,
        Tracked(seen): Tracked<&ViewSeen>,
    ) -> (slot: &'a S)
        requires
            Self::binds_owned(*lease, pointer),
            seen@.contains(Self::owned_initialized(*lease)),
            Self::size(core) == Self::owned_slots(*lease).len(),
        ensures
            *slot == Self::owned_slots(*lease)[Self::index(core, position)],
        opens_invariants any;
}

pub(in crate::queues) trait Payload<T>: Sealed + FrontWord {
    spec fn accepts(key: Key<Self>, slots: Seq<Self>) -> bool;
    spec fn item(record: Self::Record) -> T;

    /// Recover the uninitialized link-slot payload permission from a claimed vacancy.
    proof fn link_cell_from_vacancy(
        slots: Seq<Self>,
        key: Key<Self>,
        index: usize,
        tracked vac: Self::Vacancy,
        floor: ThreadView,
        tracked seen: ViewSeen,
    ) -> (tracked cell: Self::LinkCell)
        requires
            index < slots.len(),
            Self::accepts(key, slots),
            (key.vacant)(index, vac, floor),
            seen@.contains(floor),
        ensures
            Self::link_cell_vacant(slots, index, cell);

    /// Convert a vacant chunk's slot permissions and allocation owner into a fresh `Life`
    /// and consumer share/reader pair.
    proof fn begin_vacant_life<A>(
        slots: Seq<Self>,
        tracked init: Self::Initialization,
        tracked owner: A,
        first: int,
        tracked seen: &mut ViewSeen,
    ) -> (tracked out: (
        Life<Guarded<Self::Record, A>, Guarded<Self::Vacancy, A>, Marker<Self>>,
        Frac<A>,
        GhostVar<Reader<Guarded<Self::Record, A>, Guarded<Self::Vacancy, A>>>,
        Ghost<Key<Self>>,
    ))
        requires
            2 <= slots.len() <= MAX_SIZE,
            Self::slots_vacant(slots, init),
            old(seen)@.contains(Self::vacancy_view(init)),
        ensures
            final(seen)@.contains(old(seen)@),
            out.3@.first == first,
            out.3@.initial == final(seen)@,
            out.3@.slots() == slots.len(),
            out.3@.registry == out.0.instance.id(),
            out.3@.reader == out.2.id(),
            Self::accepts(out.3@, slots),
            forall |i: int| 0 <= i < slots.len() ==> #[trigger] out.3@.cells[i] == Self::physical_cell(slots[i]),
            out.3@.empty == Self::link_vacancy(),
            Self::is_link(out.3@.link),
            out.1.resource() == owner,
            out.1.frac() == remaining(slots.len()),
            out.0.valid(),
            out.0.key == guarded_key(out.3@, owner, out.1.id()),
            out.0.consumed == first,
            out.0.end == first,
            out.0.frozen.is_none(),
            out.0.floor == final(seen)@,
            forall |i: usize| #[trigger] out.0.vacated.contains_key(i) ==> out.0.vacated[i].seen == final(seen)@,
            out.2@ == (Reader { consumed: first, floor: final(seen)@, hold: Hold::Free, taken: None, lent: None });
}

pub(in crate::queues::chunk) proof fn tagged_accepts<T>(key: Key<TaggedSlot<T>>, slots: Seq<TaggedSlot<T>>)
    requires key == tagged_key(slots, key.first, key.initial, key.registry, key.reader),
    ensures TaggedSlot::<T>::accepts(key, slots),
{}

pub(in crate::queues::chunk) proof fn expose_tagged_accepts<T>(key: Key<TaggedSlot<T>>, slots: Seq<TaggedSlot<T>>)
    requires TaggedSlot::<T>::accepts(key, slots),
    ensures key == tagged_key(slots, key.first, key.initial, key.registry, key.reader),
{}

pub(in crate::queues::chunk) proof fn expose_tagged_item<T>(record: <TaggedSlot<T> as FrontWord>::Record)
    ensures TaggedSlot::<T>::item(record) == record.0.value().value(),
{}

pub(in crate::queues::chunk) proof fn expose_compact_accepts<T: CompactPointer>(key: Key<PointerSlot<T>>, slots: Seq<PointerSlot<T>>)
    requires PointerSlot::<T>::accepts(key, slots),
    ensures
        key.cells == Seq::new(slots.len(), |i: int| slots[i].ptr.loc()),
        key.empty == ptr::null_mut::<u8>(),
        key.full == compact_payload_word(),
        key.link == ptr::null_mut::<u8>().with_addr(LINK_ADDRESS),
        key.vacant == (|_: usize, _: (), _: ThreadView| true),
        key.records == (|i, r, point, message| compact_records(slots, i, r, point, message)),
{}

pub(in crate::queues::chunk) proof fn expose_compact_item<T: CompactPointer>(record: <PointerSlot<T> as FrontWord>::Record)
    ensures PointerSlot::<T>::item(record) == packed_item(record),
{}

pub(in crate::queues) trait Publisher<T>: Payload<T> {
    /// # Safety
    /// The caller holds the claim on this vacant index in the original allocation.
    unsafe fn publish_reserved<C: Allocation<Self>>(
        core: &C::Queue,
        pointer: *mut C,
        position: i64,
        value: T,
        Tracked(shared): Tracked<&ClaimWindow<Self, C>>,
        Tracked(pending): Tracked<Pending<Self, C>>,
        Tracked(seen): Tracked<&mut ViewSeen>,
    ) -> (sent: Tracked<Published<Self, C>>)
        requires ready::<T, Self, C>(shared, pending, core, pointer, position, old(seen)@),
        ensures
            delivered(sent@, pending, value, old(seen)@, final(seen)@),
            authenticated::<T, Self, C>(
                shared.constant(), sent@, pending.generation, pending.grant.0.right().position,
                pending.grant.0.right().mark.id(), value, final(seen)@,
            ),
            final(seen)@.contains(old(seen)@),
        opens_invariants any
        no_unwind;

    /// # Safety
    /// The caller holds exclusive freeze custody on `pointer`'s LINK slot at `position`
    /// and its staged successor chunk.
    unsafe fn publish_mp_link<C: Allocation<Self>>(
        core: &C::Queue,
        pointer: *mut C,
        position: i64,
        Tracked(shared): Tracked<&ClaimWindow<Self, C>>,
        Tracked(request): Tracked<MpLinkRequest<Self, C>>,
        Tracked(seen): Tracked<&mut ViewSeen>,
    ) -> (out: Tracked<C::LinkOut>)
        requires mp_link_call_ready::<T, Self, C>(shared, request, core, pointer, position, old(seen)@),
        ensures
            C::mp_link_done(shared.constant(), request.payload, out@, old(seen)@, final(seen)@),
            final(seen)@.contains(old(seen)@),
        opens_invariants any;
}

pub(in crate::queues) open spec fn mp_link_call_ready<T, S: Payload<T>, C: Allocation<S>>(
    shared: &ClaimWindow<S, C>,
    request: MpLinkRequest<S, C>,
    core: &C::Queue,
    pointer: *mut C,
    position: i64,
    seen: ThreadView,
) -> bool {
    let owner = request.share.resource();
    let slots = C::slots(owner);
    let slot_idx = C::index(core, position);
    &&& 0 <= slot_idx < slots.len()
    &&& C::size(core) == slots.len()
    &&& C::binds(core, owner, pointer)
    &&& seen.contains(C::initialized(owner))
    &&& C::mp_link_ready(shared.constant(), request.share, request.payload, slot_idx, seen)
}

pub(in crate::queues) open spec fn ready_for_key<T, S: Payload<T>, C: Allocation<S>>(
    key: C::WindowKey, pending: Pending<S, C>, core: &C::Queue, pointer: *mut C, position: i64, seen: ThreadView,
) -> bool {
    let k = pending.key;
    let (grant, cell) = pending.grant;
    let p = grant.right().position;
    let owner = grant.share().resource();
    let slots = C::slots(owner);
    let index = k.index(p);
    &&& C::paid(key, pending.payment)
    &&& C::window_ready(key, pending.generation, guarded_key(k, owner, pending.id), pending.instance, pending.receipt)
    &&& S::accepts(k, slots)
    &&& index < k.slots() && k.slots() == slots.len()
    &&& C::size(core) == slots.len()
    &&& C::index(core, position) == index
    &&& represents(position, 2 * p)
    &&& C::binds(core, owner, pointer)
    &&& seen.contains(C::initialized(owner))
    &&& seen.contains(grant.right().mark@.seen)
    &&& seen.contains(grant.right().mark@.granted)
    &&& grant.issued_for(pending.winner, pending.generation)
    &&& grant.right().ticket.instance_id() == k.registry
    &&& grant.share().valid(pending.id, remaining((index + 1) as nat))
    &&& (k.vacant)(index, cell, grant.right().mark@.seen)
    &&& 0 <= pending.offset && pending.winner.interval().2 + 2 * pending.offset == 2 * p < pending.winner.interval().3
}

pub(in crate::queues) open spec fn ready<T, S: Payload<T>, C: Allocation<S>>(
    shared: &ClaimWindow<S, C>, pending: Pending<S, C>, core: &C::Queue, pointer: *mut C, position: i64, seen: ThreadView,
) -> bool {
    ready_for_key::<T, S, C>(shared.constant(), pending, core, pointer, position, seen)
}

pub(in crate::queues) closed spec fn delivered<T, S: Payload<T>, C: Allocation<S>>(
    sent: Published<S, C>, pending: Pending<S, C>, value: T, before: ThreadView, after: ThreadView,
) -> bool {
    let owner = pending.grant.0.share().resource();
    let right = pending.grant.0.right();
    let p = right.position;
    let i = pending.key.index(p);
    &&& sent.winner.interval().2 + 2 * sent.offset == 2 * p
    &&& sent.winner == pending.winner && sent.offset == pending.offset && sent.generation == pending.generation
    &&& sent.life.valid() && sent.life.key == guarded_key(pending.key, owner, pending.id)
    &&& sent.life.state(p) == PosState::Published && sent.life.marks[p].id() == right.mark.id()
    &&& sent.life.records.contains_key(p) && S::item(sent.life.records[p].0) == value
    &&& loan::value(sent.life.records[p].1) == pending.grant.0.share()
    &&& sent.life.stamp(p) == sent.release.timestamp
    &&& sent.life.points[i].loc() == pending.key.cells[i as int]
    &&& (pending.key.full)(sent.word)
    &&& sent.start.contains(before)
    &&& store_release(sent.before, sent.life.points[i], sent.start, after, sent.word,
        sent.release.timestamp, sent.release.message_view)
}

pub(in crate::queues) open spec fn authenticated<T, S: Payload<T>, C: Allocation<S>>(
    key: C::WindowKey, sent: Published<S, C>, generation: nat, position: int, mark_id: vstd::resource::Loc,
    value: T, pub_view: ThreadView,
) -> bool {
    &&& sent.life.records.contains_key(position)
    &&& S::item(sent.life.records[position].0) == value
    &&& C::pub_auth_valid(key, sent.auth, generation, position, mark_id, sent.life.records[position].0, pub_view)
}

/// The consumer may already have removed this occurrence by the time the producer returns.
pub(in crate::queues) closed spec fn publication_id<S: FrontWord, C: Allocation<S>>(
    sent: Published<S, C>,
) -> (TailReservation, nat, int) {
    (sent.winner, sent.generation, sent.offset)
}

pub(in crate::queues) closed spec fn stored<T, S: Payload<T>, C: Allocation<S>>(
    sent: Published<S, C>, position: int,
) -> (vstd::resource::Loc, T) {
    (sent.life.marks[position].id(), S::item(sent.life.records[position].0))
}

pub(in crate::queues) open spec fn occurrence<T, S: Payload<T>, C: Allocation<S>>(
    sent: Published<S, C>, winner: TailReservation, generation: nat,
    offset: int, position: int, mark: vstd::resource::Loc, value: T,
) -> bool {
    &&& publication_id(sent) == (winner, generation, offset)
    &&& winner.interval().2 + 2 * offset == 2 * position
    &&& stored(sent, position) == (mark, value)
}

pub(in crate::queues) proof fn publication<T, S: Payload<T>, C: Allocation<S>>(
    sent: Published<S, C>, pending: Pending<S, C>, value: T, before: ThreadView, after: ThreadView,
)
    requires delivered(sent, pending, value, before, after),
    ensures occurrence(sent, pending.winner, pending.generation, pending.offset,
        pending.grant.0.right().position, pending.grant.0.right().mark.id(), value),
{}

impl<T, S: SlotStorage<T>> Allocation<S> for Chunk<T, S> {
    type Queue = Core<T, S>;
    type Lease = live_window_types::Lease<T, S>;
    type OwnedLease = ChunkLease<T, S>;
    type WindowKey = live_window_types::WindowKey<T, S>;
    type WindowState = live_window_types::WindowState<T, S>;
    type WindowPred = live_window_types::WindowPred;
    type WindowRest = live_window_types::WindowRest<T, S>;
    type GenReceipt = live_window_types::GenReceipt<T, S>;
    type PubAuth = live_window_types::PubAuth<T>;
    type LinkPayload = live_window_types::MpLinkPayload<T, S>;
    type LinkRest = live_window_types::MpLinkRest<T, S>;
    type LinkOut = live_window_types::MpLinkOut<T, S>;

    open spec fn size(core: &Self::Queue) -> int { core.ring_layout().slots() as int }
    open spec fn index(core: &Self::Queue, position: i64) -> int { core.slot_index(position) }
    open spec fn binds(core: &Self::Queue, lease: Self::Lease, pointer: *mut Self) -> bool {
        &&& lease.1@.binds(pointer)
        &&& match lease.0 {
            Some(owned) => owned == lease.1@,
            None => core.has_bounded_chunk() && core.bounded_lease() == lease.1@,
        }
    }
    open spec fn slots(lease: Self::Lease) -> Seq<S> { lease.1@.chunk_value().slot_values() }
    open spec fn initialized(lease: Self::Lease) -> ThreadView { lease.1@.initialized_at() }
    open spec fn binds_owned(lease: Self::OwnedLease, pointer: *mut Self) -> bool { lease.binds(pointer) }
    open spec fn owned_slots(lease: Self::OwnedLease) -> Seq<S> { lease.chunk_value().slot_values() }
    open spec fn owned_initialized(lease: Self::OwnedLease) -> ThreadView { lease.initialized_at() }

    open spec fn pub_auth_valid(
        opt_key: Self::WindowKey,
        auth: Self::PubAuth,
        generation: nat,
        position: int,
        mark_id: vstd::resource::Loc,
        record: S::Record,
        pub_view: ThreadView,
    ) -> bool {
        opt_key matches Some(key) && {
            &&& 0 <= position
            &&& observations::pub_issued(auth.0, key.pub_log)
            &&& auth.0.1@ == (position, generation, mark_id, S::item(record), pub_view)
            &&& auth.1.instance_id() == key.pub_slots.id()
            &&& auth.1.element() == position
        }
    }

    open spec fn paid(key: Self::WindowKey, payment: CyclePermits) -> bool {
        key matches Some(k) && payment.instance_id() == k.cycle.id() && payment.count() == 2
    }

    open spec fn window_ready(
        opt_key: Self::WindowKey,
        generation: nat,
        life_key: LifeKey<Record<S, Self>, Vacancy<S, Self>, Marker<S>>,
        instance: TicketInstance,
        receipt: Self::GenReceipt,
    ) -> bool {
        opt_key matches Some(key) && {
            &&& key.observer.is_none() || key.cursor_only
            &&& observations::gen_issued(receipt, key.gen_log)
            &&& receipt.1@.0 == generation
            &&& life_key == guarded_key(receipt.1@.1.key, receipt.1@.1.owner, receipt.1@.1.share_id)
            &&& instance == receipt.1@.1.instance
        }
    }

    open spec fn window_rest(
        opt_key: Self::WindowKey,
        generation: nat,
        life: Slots<S, Self>,
        link_point: Option<AtomicPointsTo<Marker<S>>>,
        rest: Self::WindowRest,
    ) -> bool {
        opt_key matches Some(key) && {
            &&& key.observer.is_none() || key.cursor_only
            &&& live::rest_matches_gen(key, generation, life, link_point, rest)
        }
    }

    proof fn open_generation(
        opt_key: Self::WindowKey,
        tracked state: Self::WindowState,
        generation: nat,
        life_key: LifeKey<Record<S, Self>, Vacancy<S, Self>, Marker<S>>,
        tracked instance: TicketInstance,
        tracked receipt: &Self::GenReceipt,
        tracked right: &SlotRight,
    ) -> (tracked out: (Slots<S, Self>, Ghost<Option<AtomicPointsTo<Marker<S>>>>, Self::WindowRest)) {
        let ghost key = opt_key.unwrap();
        live::live_mp_inv_iff(key, state);
        live::open_generation(key, live::LiveState::unpack(state), generation, life_key, instance, receipt, right)
    }

    proof fn close_generation(
        opt_key: Self::WindowKey,
        generation: nat,
        position: int,
        mark_id: vstd::resource::Loc,
        record: S::Record,
        pub_view: ThreadView,
        tracked life: Slots<S, Self>,
        link_point: Option<AtomicPointsTo<Marker<S>>>,
        before: Slots<S, Self>,
        tracked rest: Self::WindowRest, tracked payment: CyclePermits,
    ) -> (tracked out: (Self::WindowState, Self::PubAuth)) {
        let ghost key = opt_key.unwrap();
        let tracked (next_state, pub_auth) = live::close_generation(
            key, generation, position, mark_id, S::item(record), pub_view, life, link_point, before, rest, payment,
        );
        let tracked packed = next_state.pack();
        live::live_mp_inv_iff(key, packed);
        (packed, pub_auth)
    }

    open spec fn mp_link_ready(
        opt_key: Self::WindowKey,
        share: Frac<Self::Lease>,
        payload: Self::LinkPayload,
        slot_idx: int,
        seen: ThreadView,
    ) -> bool {
        opt_key matches Some(key) && live_transitions::mp_link_payload_ready(key, share, payload, slot_idx, seen)
    }

    open spec fn mp_link_rest(
        opt_key: Self::WindowKey,
        payload: Self::LinkPayload,
        link_point: AtomicPointsTo<Marker<S>>,
        write: SuccessorWrite<Self>,
        share: Frac<Self::Lease>,
        orig_seen: ThreadView,
        before: ThreadView,
        rest: Self::LinkRest,
    ) -> bool {
        opt_key matches Some(key)
            && live_transitions::mp_link_rest_valid(key, payload, link_point, write, share, orig_seen, before, rest)
    }

    open spec fn mp_link_done(
        opt_key: Self::WindowKey,
        payload: Self::LinkPayload,
        out: Self::LinkOut,
        orig_seen: ThreadView,
        after: ThreadView,
    ) -> bool {
        opt_key matches Some(key)
            && live_transitions::mp_link_out_valid(key, payload, out, orig_seen, after)
    }

    proof fn open_mp_link(
        opt_key: Self::WindowKey,
        tracked state: Self::WindowState,
        tracked payload: Self::LinkPayload,
        share: Frac<Self::Lease>,
        slot_idx: int,
        slot_loc: CellId,
        orig_seen: ThreadView,
        before: ThreadView,
    ) -> (tracked out: (
        AtomicPointsTo<Marker<S>>,
        StagedLink<Self>,
        Ghost<nat>,
        Ghost<AtomicPointsTo<*mut Self>>,
        Self::LinkRest,
    )) {
        let ghost key = opt_key.unwrap();
        live::live_mp_inv_iff(key, state);
        live_transitions::open_mp_link_state(
            key, live::LiveState::unpack(state), payload, share, slot_idx, slot_loc, orig_seen, before,
        )
    }

    proof fn close_mp_link(
        opt_key: Self::WindowKey,
        payload: Self::LinkPayload,
        prior_link_word: AtomicPointsTo<Marker<S>>,
        write: SuccessorWrite<Self>,
        share: Frac<Self::Lease>,
        orig_seen: ThreadView,
        before: ThreadView,
        after: ThreadView,
        tracked link_word: AtomicPointsTo<Marker<S>>,
        tracked link_share: Released<Frac<Self::Lease>>,
        tracked publication: LinkPublication<Self, Marker<S>>,
        tracked rest: Self::LinkRest,
    ) -> (tracked out: (Self::WindowState, Self::LinkOut)) {
        let ghost key = opt_key.unwrap();
        let tracked (next_state, link_out) = live_transitions::commit_publish_mp_link(
            key, payload, prior_link_word, write, share, orig_seen, before, after,
            link_word, link_share, publication, rest,
        );
        let tracked packed = next_state.pack();
        live::live_mp_inv_iff(key, packed);
        (packed, link_out)
    }

    #[inline(always)]
    #[allow(unused_variables, reason = "lease is only referenced by the proof")]
    unsafe fn borrow_slot<'a>(
        core: &'a Self::Queue,
        pointer: *mut Self,
        position: i64,
        lease: Tracked<&'a Self::Lease>,
        seen: Tracked<&ViewSeen>,
    ) -> &'a S {
        proof_decl! {
            let tracked lease_ref: &'a Self::Lease = lease.get();
            let tracked raw_lease: &'a ChunkLease<T, S> = match &lease_ref.0 {
                Some(owned) => owned,
                None => core.borrow_bounded_lease_ref(),
            };
        }
        // SAFETY: The slot grant holds the exact allocation (or Core retains the stationary chunk) through this borrow.
        let chunk = verus_exec_expr! { unsafe {
            crate::queues::chunk::raw_owner::borrow_raw(pointer, Tracked(raw_lease), seen)
        } };
        // SAFETY: The index is in the slot array of that allocation.
        unsafe { core.slot_at(chunk, position) }
    }

    #[inline(always)]
    #[allow(unused_variables, reason = "lease is only referenced by the proof")]
    unsafe fn borrow_owned_slot<'a>(
        core: &'a Self::Queue,
        pointer: *mut Self,
        position: i64,
        lease: Tracked<&'a Self::OwnedLease>,
        seen: Tracked<&ViewSeen>,
    ) -> &'a S {
        // SAFETY: The caller's owned chunk lease keeps this allocation live through the borrow.
        let chunk = verus_exec_expr! { unsafe {
            crate::queues::chunk::raw_owner::borrow_raw(pointer, lease, seen)
        } };
        // SAFETY: The index is in the slot array of that allocation.
        unsafe { core.slot_at(chunk, position) }
    }
}

impl<T> Payload<T> for TaggedSlot<T> {
    closed spec fn accepts(key: Key<Self>, slots: Seq<Self>) -> bool {
        key == tagged_key(slots, key.first, key.initial, key.registry, key.reader)
    }

    closed spec fn item(record: Self::Record) -> T { record.0.value().value() }

    proof fn link_cell_from_vacancy(
        slots: Seq<Self>,
        key: Key<Self>,
        index: usize,
        tracked vac: Self::Vacancy,
        floor: ThreadView,
        tracked seen: ViewSeen,
    ) -> (tracked cell: Self::LinkCell) {
        let tracked perm = take_tagged_vacancy(slots, index, vac, floor, seen);
        tagged_vacancy_but_matches(slots, empty_dummy_tagged_init(slots, seen), index, perm);
        perm
    }

    proof fn begin_vacant_life<A>(
        slots: Seq<Self>,
        tracked init: Self::Initialization,
        tracked owner: A,
        first: int,
        tracked seen: &mut ViewSeen,
    ) -> (tracked out: (
        Life<Guarded<Self::Record, A>, Guarded<Self::Vacancy, A>, Marker<Self>>,
        Frac<A>,
        GhostVar<Reader<Guarded<Self::Record, A>, Guarded<Self::Vacancy, A>>>,
        Ghost<Key<Self>>,
    )) {
        tagged_vacant_matches(slots, init);
        assert(MAX_SIZE <= usize::MAX) by (compute);
        let tracked (values, points, Ghost(empties)) = split_vacant_tagged(slots, init, seen);
        let ghost after_split = seen@;
        let tracked (share, guarded_vacant) = distribute(owner, values, slots.len(), seen);
        let ghost initial = seen@;
        let tracked (inst, next) = empty_tickets(first);
        let tracked (reader_auth, reader) = GhostVarAuth::new(Reader {
            consumed: first, floor: initial, hold: Hold::Free, taken: None, lent: None,
        });
        let ghost key = tagged_key(slots, first, initial, inst.id(), reader_auth.id());
        let ghost gkey = guarded_key(key, owner, share.id());
        assert(gkey.sound()) by {
            assert(2 <= key.slots() <= usize::MAX);
            assert(EMPTY != LINK && !(tagged_payload_word())(EMPTY) && !(tagged_payload_word())(LINK)) by (compute);
            assert forall |i: usize, e: Guarded<Self::Vacancy, A>, a: ThreadView, b: ThreadView|
                #![trigger (gkey.vacant)(i, e, a), b.contains(a)]
                (gkey.vacant)(i, e, a) && b.contains(a) implies (gkey.vacant)(i, e, b) by {
                tagged_vacancy_later(slots, i, e.0, a, b);
                ThreadView::contains_trans(b, a, e.1.0.thread_view());
            };
        };
        assert forall |i: usize| #[trigger] guarded_vacant.contains_key(i) implies
            (gkey.vacant)(i, guarded_vacant[i], gkey.initial) by {
            tagged_vacancy_later(slots, i, values[i], after_split, initial);
        };
        assert forall |i: usize| #[trigger] points.contains_key(i) implies {
            &&& points[i].loc() == gkey.cells[i as int]
            &&& crate::queues::verus::front_history::front_history(points[i], empties[i], gkey.empty, None)
            &&& crate::queues::verus::growing_physical::life::seen_at(points[i], gkey.initial, empties[i])
            &&& gkey.initial.contains(points[i].hist().thread_view(empties[i]))
            &&& points[i].covers_writes(empties[i], gkey.initial)
        } by {
            assert(values.contains_key(i));
            let _ = values[i];
            points[i].get_timestamp_monotonic(initial, after_split);
            points[i].covers_later(empties[i], after_split, initial);
            ThreadView::contains_trans(initial, after_split, points[i].hist().thread_view(empties[i]));
        };
        let tracked life = Life::begin(gkey, inst, next, reader_auth, guarded_vacant, points, empties);
        assert forall |i: int| 0 <= i < slots.len() implies #[trigger] key.cells[i] == Self::physical_cell(slots[i]) by {
            tagged_physical_cell_matches(slots[i]);
            slots[i].bounded_word_is_tag();
        };
        expose_tagged_link_words(&slots[0], LINK);
        (life, share, reader, Ghost(key))
    }
}

spec fn empty_dummy_tagged_init<T>(
    slots: Seq<TaggedSlot<T>>, seen: ViewSeen,
) -> <TaggedSlot<T> as Sealed>::Initialization {
    (Map::empty(), seen)
}
}

#[verus_verify]
impl<T> Publisher<T> for TaggedSlot<T> {
    #[inline(always)]
    unsafe fn publish_reserved<C: Allocation<Self>>(
        core: &C::Queue,
        pointer: *mut C,
        position: i64,
        value: T,
        _shared: Tracked<&ClaimWindow<Self, C>>,
        _pending: Tracked<Pending<Self, C>>,
        _seen: Tracked<&mut ViewSeen>,
    ) -> Tracked<Published<Self, C>> {
        proof_decl! {
            let tracked pending = _pending.get();
            let tracked seen = _seen.get();
            let tracked shared = _shared.get();
            let tracked instance = pending.instance;
            let tracked receipt = pending.receipt;
            let tracked payment = pending.payment;
            let tracked (grant, cell) = pending.grant;
            let tracked (right, share) = grant.into_parts();
            let ghost slots = C::slots(share.resource());
            let ghost p = right.position;
            let ghost i = pending.key.index(p);
            let ghost base = seen@;
            let ghost mark_seen = right.mark@.seen;
            assert(C::index(core, position) == i);
            let tracked mut permission = take_tagged_vacancy(slots, i, cell, mark_seen, *seen);
            let tracked loan = Loan::start(share, seen);
            ThreadView::contains_trans(seen@, base, C::initialized(share.resource()));
        }
        // SAFETY: This reservation holds its slot's share until the Release.
        let slot = verus_exec_expr! { unsafe {
            C::borrow_slot(core, pointer, position, Tracked(loan.borrow().borrow()), Tracked(&*seen))
        } };
        {
            proof_with! { Tracked(&mut permission) }
            slot.value.put(value);
        }
        proof_decl! {
            let tracked (staged, written) = ViewAt::new_incl(permission, *seen);
            *seen = written;
        }
        proof_decl! {
            let ghost start = seen@;
            let ghost target = *slot;
            let tracked sent;
        }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.inner() => state => {
                let ghost key = shared.constant();
                let tracked (mut live, Ghost(link_point), rest) = C::open_generation(
                    key, state, pending.generation,
                    guarded_key(pending.key, loan.value().resource(), pending.id),
                    instance, &receipt, &right,
                );
                let ghost before = live;
                let tracked mut point = live.extract_claimed_word(&right, link_point);
                let Tracked(seal) = slot.state.publish_tag(Tracked(&mut point), Tracked(&mut *seen));
                proof {
                    let tracked returned = loan.finish();
                    let tracked filled = PublishedValue::from_tag_release(&target, point, staged, seal);
                    let tracked parts = filled.pack_recorded(slots, i, point);
                    let ghost release = filled.receipt();
                    ThreadView::contains_trans(start, returned.0.thread_view(), base);
                    ThreadView::contains_trans(start, base, mark_seen);
                    ThreadView::contains_trans(start, base, right.mark@.granted);
                    ThreadView::contains_trans(release.message_view, start, returned.0.thread_view());
                    let ghost mark_id = right.mark.id();
                    let ghost rec_val = parts;
                    live.publish_claimed_word(before, link_point, right, (parts, returned), point, FULL, release, start, seen@);
                    ThreadView::contains_trans(seen@, start, base);
                    ThreadView::contains_trans(seen@, start, right.mark@.granted);
                    assert forall |idx: usize| idx < before.key.slots() && idx != i implies
                        #[trigger] live.with_link_word(link_point).all_points()[idx]
                            == before.with_link_word(link_point).all_points()[idx]
                        && live.with_link_word(link_point).messages[idx]
                            == before.with_link_word(link_point).messages[idx] by {};
                    assert forall |idx: usize| idx < before.key.slots() implies
                        #[trigger] live.with_link_word(link_point).all_points()[idx].loc()
                            == before.with_link_word(link_point).all_points()[idx].loc()
                        && live.with_link_word(link_point).all_points()[idx].hist().get(live.empties[idx])
                            == before.with_link_word(link_point).all_points()[idx].hist().get(before.empties[idx]) by {
                        if idx != i {
                            assert(live.with_link_word(link_point).all_points()[idx]
                                == before.with_link_word(link_point).all_points()[idx]);
                        }
                    };
                    let tracked (next_state, pub_auth) = C::close_generation(
                        key, pending.generation, p, mark_id, rec_val, seen@, live, link_point, before, rest, payment,
                    );
                    sent = Published {
                        winner: pending.winner, offset: pending.offset, generation: pending.generation,
                        life: live.with_link_word(link_point),
                        before: before.with_link_word(link_point).points[i],
                        start, release, word: FULL,
                        auth: pub_auth,
                    };
                    state = next_state;
                }
            });
            Tracked(sent)
        }}
    }

    #[inline(always)]
    unsafe fn publish_mp_link<C: Allocation<Self>>(
        core: &C::Queue,
        pointer: *mut C,
        position: i64,
        _shared: Tracked<&ClaimWindow<Self, C>>,
        _request: Tracked<MpLinkRequest<Self, C>>,
        _seen: Tracked<&mut ViewSeen>,
    ) -> Tracked<C::LinkOut> {
        proof_decl! {
            let tracked shared = _shared.get();
            let tracked MpLinkRequest { share, payload } = _request.get();
            let tracked seen = _seen.get();
            let ghost orig_seen = seen@;
            let ghost orig_payload = payload;
            let ghost orig_share = share;
            let ghost slot_idx = C::index(core, position);
            let tracked loan = Loan::start(share, seen);
            let ghost before_store = seen@;
            ThreadView::contains_trans(before_store, orig_seen, C::initialized(orig_share.resource()));
        }
        // SAFETY: The frozen resizer holds this LINK slot's share through the Release store.
        let slot = verus_exec_expr! { unsafe {
            C::borrow_slot(core, pointer, position, Tracked(loan.borrow().borrow()), Tracked(&*seen))
        } };
        proof_decl! {
            expose_tagged_link_words(slot, EMPTY);
            expose_tagged_link_words(slot, LINK);
            let ghost slot_loc = slot.state.atomic.loc();
            let tracked out;
        }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.inner() => state => {
                let ghost key = shared.constant();
                let tracked (mut link_word, staged_link, Ghost(vacant_stamp), Ghost(successor), rest) =
                    C::open_mp_link(key, state, payload, orig_share, slot_idx, slot_loc, orig_seen, before_store);
                let ghost prior_link_word = link_word;
                let ghost write = staged_link.write();
                let (Tracked(publication), Tracked(_released_succ)) = native::publish_byte_link::<C>(
                    &slot.state.atomic, Tracked(&mut link_word), Tracked(&mut *seen),
                    Tracked(staged_link), Ghost(successor), Ghost(vacant_stamp),
                );
                proof {
                    let tracked link_share = loan.finish();
                    ThreadView::contains_trans(seen@, before_store, orig_seen);
                    let tracked (next_state, link_out) = C::close_mp_link(
                        key, orig_payload, prior_link_word, write, orig_share,
                        orig_seen, before_store, seen@, link_word, link_share, publication, rest,
                    );
                    state = next_state;
                    out = link_out;
                }
            });
            Tracked(out)
        }}
    }
}

verus! {
pub(in crate::queues::chunk) open spec fn compact_life_key<T: CompactPointer>(
    slots: Seq<PointerSlot<T>>, first: int, initial: ThreadView, registry: vstd::tokens::InstanceId, reader: vstd::resource::Loc,
) -> Key<PointerSlot<T>> {
    LifeKey {
        cells: Seq::new(slots.len(), |i: int| slots[i].ptr.loc()),
        first, initial, registry, reader,
        empty: ptr::null_mut::<u8>(),
        full: compact_payload_word(),
        link: ptr::null_mut::<u8>().with_addr(LINK_ADDRESS),
        vacant: |_, _, _| true,
        records: |i, r, point, message| compact_records(slots, i, r, point, message),
        link_records: |i, _r, point: AtomicPointsTo<*mut u8>, message: crate::queues::verus::front_history::FrontMessage<*mut u8>| {
            &&& point.loc() == slots[i as int].ptr.loc()
            &&& message.word.addr() == LINK_ADDRESS
        },
    }
}

impl<T: CompactPointer> Payload<T> for PointerSlot<T> {
    closed spec fn accepts(key: Key<Self>, slots: Seq<Self>) -> bool {
        &&& key.cells == Seq::new(slots.len(), |i: int| slots[i].ptr.loc())
        &&& key.empty == ptr::null_mut::<u8>()
        &&& key.full == compact_payload_word()
        &&& key.link == ptr::null_mut::<u8>().with_addr(LINK_ADDRESS)
        &&& key.vacant == (|_: usize, _: (), _: ThreadView| true)
        &&& key.records == (|i, r, point, message| compact_records(slots, i, r, point, message))
    }

    closed spec fn item(record: Self::Record) -> T { packed_item(record) }

    proof fn link_cell_from_vacancy(
        slots: Seq<Self>,
        key: Key<Self>,
        index: usize,
        tracked vac: Self::Vacancy,
        floor: ThreadView,
        tracked seen: ViewSeen,
    ) -> (tracked cell: Self::LinkCell) {
        compact_vacant_matches(slots, (Map::empty(), seen), index);
        ()
    }

    proof fn begin_vacant_life<A>(
        slots: Seq<Self>,
        tracked init: Self::Initialization,
        tracked owner: A,
        first: int,
        tracked seen: &mut ViewSeen,
    ) -> (tracked out: (
        Life<Guarded<Self::Record, A>, Guarded<Self::Vacancy, A>, Marker<Self>>,
        Frac<A>,
        GhostVar<Reader<Guarded<Self::Record, A>, Guarded<Self::Vacancy, A>>>,
        Ghost<Key<Self>>,
    )) {
        compact_vacant_matches(slots, init, 0);
        let ghost before_dist = seen@;
        assert(MAX_SIZE <= usize::MAX) by (compute);
        let tracked (values, points, Ghost(empties)) = split_vacant_compact(slots, init, before_dist);
        let tracked (share, guarded_vacant) = distribute(owner, values, slots.len(), seen);
        let ghost initial = seen@;
        let tracked (inst, next) = empty_tickets(first);
        let tracked (reader_auth, reader) = GhostVarAuth::new(Reader {
            consumed: first, floor: initial, hold: Hold::Free, taken: None, lent: None,
        });
        let ghost key = compact_life_key(slots, first, initial, inst.id(), reader_auth.id());
        let ghost gkey = guarded_key(key, owner, share.id());
        assert(key.empty.addr() == 0);
        assert(key.link.addr() == LINK_ADDRESS);
        assert(gkey.sound()) by {
            assert(2 <= key.slots() <= usize::MAX);
            assert(key.empty != key.link);
            assert(!(key.full)(key.empty) && !(key.full)(key.link));
        };
        assert forall |i: usize| #[trigger] points.contains_key(i) implies {
            &&& points[i].loc() == gkey.cells[i as int]
            &&& crate::queues::verus::front_history::front_history(points[i], empties[i], gkey.empty, None)
            &&& crate::queues::verus::growing_physical::life::seen_at(points[i], gkey.initial, empties[i])
            &&& gkey.initial.contains(points[i].hist().thread_view(empties[i]))
            &&& points[i].covers_writes(empties[i], gkey.initial)
        } by {
            assert(points[i].loc() == slots[i as int].ptr.loc());
            points[i].get_timestamp_monotonic(initial, before_dist);
            points[i].covers_later(empties[i], before_dist, initial);
            ThreadView::contains_trans(initial, before_dist, points[i].hist().thread_view(empties[i]));
        };
        let tracked life = Life::begin(gkey, inst, next, reader_auth, guarded_vacant, points, empties);
        assert forall |i: int| 0 <= i < slots.len() implies #[trigger] key.cells[i] == Self::physical_cell(slots[i]) by {
            compact_physical_cell_matches(slots[i]);
            slots[i].bounded_word_is_tag();
        };
        expose_compact_link_words(&slots[0], key.link);
        (life, share, reader, Ghost(key))
    }
}
}

#[verus_verify]
impl<T: CompactPointer> Publisher<T> for PointerSlot<T> {
    #[inline(always)]
    unsafe fn publish_reserved<C: Allocation<Self>>(
        core: &C::Queue,
        pointer: *mut C,
        position: i64,
        value: T,
        _shared: Tracked<&ClaimWindow<Self, C>>,
        _pending: Tracked<Pending<Self, C>>,
        _seen: Tracked<&mut ViewSeen>,
    ) -> Tracked<Published<Self, C>> {
        proof_decl! {
            let tracked pending = _pending.get();
            let tracked seen = _seen.get();
            let tracked shared = _shared.get();
            let tracked instance = pending.instance;
            let tracked receipt = pending.receipt;
            let tracked payment = pending.payment;
            let tracked (grant, _cell) = pending.grant;
            let tracked (right, share) = grant.into_parts();
            let ghost slots = C::slots(share.resource());
            let ghost p = right.position;
            let ghost i = pending.key.index(p);
            let ghost base = seen@;
            let ghost mark_seen = right.mark@.seen;
            assert(C::index(core, position) == i);
            let tracked staged;
            let tracked loan = Loan::start(share, seen);
            ThreadView::contains_trans(seen@, base, C::initialized(share.resource()));
        }
        // SAFETY: This reservation holds its slot's share until the Release.
        let slot = verus_exec_expr! { unsafe {
            C::borrow_slot(core, pointer, position, Tracked(loan.borrow().borrow()), Tracked(&*seen))
        } };
        let raw = {
            proof_with! { Tracked(&mut *seen) => Tracked(staged) }
            Self::stage_payload(value)
        };
        proof_decl! {
            let ghost start = seen@;
            let ghost target = *slot;
            let tracked sent;
        }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.inner() => state => {
                let ghost key = shared.constant();
                let tracked (mut live, Ghost(link_point), rest) = C::open_generation(
                    key, state, pending.generation,
                    guarded_key(pending.key, loan.value().resource(), pending.id),
                    instance, &receipt, &right,
                );
                let ghost before = live;
                let tracked mut point = live.extract_claimed_word(&right, link_point);
                let Tracked(seal) = slot.ptr.atomic.store_for_peek(raw, Tracked(&mut point), Tracked(&mut *seen));
                proof {
                    let tracked returned = loan.finish();
                    let ghost release = seal.receipt();
                    let tracked parts = crate::queues::chunk::compact_payload::pack_release(
                        slots, i, point, staged, seal, raw, value);
                    assert(packed_item(parts) == value);
                    ThreadView::contains_trans(start, returned.0.thread_view(), base);
                    ThreadView::contains_trans(start, base, mark_seen);
                    ThreadView::contains_trans(start, base, right.mark@.granted);
                    ThreadView::contains_trans(release.message_view, start, returned.0.thread_view());
                    let ghost mark_id = right.mark.id();
                    let ghost rec_val = parts;
                    live.publish_claimed_word(before, link_point, right, (parts, returned), point, raw, release, start, seen@);
                    ThreadView::contains_trans(seen@, start, base);
                    ThreadView::contains_trans(seen@, start, right.mark@.granted);
                    assert forall |idx: usize| idx < before.key.slots() && idx != i implies
                        #[trigger] live.with_link_word(link_point).all_points()[idx]
                            == before.with_link_word(link_point).all_points()[idx]
                        && live.with_link_word(link_point).messages[idx]
                            == before.with_link_word(link_point).messages[idx] by {};
                    assert forall |idx: usize| idx < before.key.slots() implies
                        #[trigger] live.with_link_word(link_point).all_points()[idx].loc()
                            == before.with_link_word(link_point).all_points()[idx].loc()
                        && live.with_link_word(link_point).all_points()[idx].hist().get(live.empties[idx])
                            == before.with_link_word(link_point).all_points()[idx].hist().get(before.empties[idx]) by {
                        if idx != i {
                            assert(live.with_link_word(link_point).all_points()[idx]
                                == before.with_link_word(link_point).all_points()[idx]);
                        }
                    };
                    let tracked (next_state, pub_auth) = C::close_generation(
                        key, pending.generation, p, mark_id, rec_val, seen@, live, link_point, before, rest, payment,
                    );
                    sent = Published {
                        winner: pending.winner, offset: pending.offset, generation: pending.generation,
                        life: live.with_link_word(link_point),
                        before: before.with_link_word(link_point).points[i],
                        start, release, word: raw,
                        auth: pub_auth,
                    };
                    state = next_state;
                }
            });
            Tracked(sent)
        }}
    }

    #[inline(always)]
    unsafe fn publish_mp_link<C: Allocation<Self>>(
        core: &C::Queue,
        pointer: *mut C,
        position: i64,
        _shared: Tracked<&ClaimWindow<Self, C>>,
        _request: Tracked<MpLinkRequest<Self, C>>,
        _seen: Tracked<&mut ViewSeen>,
    ) -> Tracked<C::LinkOut> {
        proof_decl! {
            let tracked shared = _shared.get();
            let tracked MpLinkRequest { share, payload } = _request.get();
            let tracked seen = _seen.get();
            let ghost orig_seen = seen@;
            let ghost orig_payload = payload;
            let ghost orig_share = share;
            let ghost slot_idx = C::index(core, position);
            let tracked loan = Loan::start(share, seen);
            let ghost before_store = seen@;
            ThreadView::contains_trans(before_store, orig_seen, C::initialized(orig_share.resource()));
        }
        // SAFETY: The frozen resizer holds this LINK slot's share through the Release store.
        let slot = verus_exec_expr! { unsafe {
            C::borrow_slot(core, pointer, position, Tracked(loan.borrow().borrow()), Tracked(&*seen))
        } };
        // Strict provenance: the marker is the null pointer moved to the LINK address.
        let marker = ptr::null_mut::<u8>().with_addr(LINK_ADDRESS);
        proof_decl! {
            expose_compact_link_words(slot, ptr::null_mut::<u8>());
            expose_compact_link_words(slot, marker);
            let ghost slot_loc = slot.ptr.atomic.loc();
            let tracked out;
        }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.inner() => state => {
                let ghost key = shared.constant();
                let tracked (mut link_word, staged_link, Ghost(vacant_stamp), Ghost(successor), rest) =
                    C::open_mp_link(key, state, payload, orig_share, slot_idx, slot_loc, orig_seen, before_store);
                let ghost prior_link_word = link_word;
                let ghost write = staged_link.write();
                let (Tracked(publication), Tracked(_released_succ)) = native::publish_pointer_link::<C>(
                    &slot.ptr.atomic, marker, Tracked(&mut link_word), Tracked(&mut *seen),
                    Tracked(staged_link), Ghost(successor), Ghost(vacant_stamp),
                );
                proof {
                    let tracked link_share = loan.finish();
                    ThreadView::contains_trans(seen@, before_store, orig_seen);
                    let tracked (next_state, link_out) = C::close_mp_link(
                        key, orig_payload, prior_link_word, write, orig_share,
                        orig_seen, before_store, seen@, link_word, link_share, publication, rest,
                    );
                    state = next_state;
                    out = link_out;
                }
            });
            Tracked(out)
        }}
    }
}
