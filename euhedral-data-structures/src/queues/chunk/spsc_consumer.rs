// verus: proven
//! Unified single-consumer slot observation, peek, take, rollback, and handoff conversion.

#[cfg(verus_keep_ghost)]
pub(in crate::queues) mod proof;

#[cfg(verus_keep_ghost)]
use super::boxed_storage::spsc_ops_types::SpscLinkObserved;
use super::boxed_storage::spsc_ops_types::{
    SpscClaimed, SpscHeldFront, SpscObserveOut, SpscReaderToken, SpscRegistry, SpscShared,
    SpscTakenSlot, SpscTicketInstance,
};
#[cfg(verus_keep_ghost)]
use super::compact_payload::ParkingReceipt;
#[cfg(verus_keep_ghost)]
use super::compact_payload::parked_front::{ParkedCompactFront, canonical as legacy_parking};
#[cfg(verus_keep_ghost)]
use super::compact_payload::physical::{
    PublicationParts as CompactRecord, compact_parked_front_facts, prove_compact_parked_front,
};
use super::compact_payload::recover_compact_lease;
#[cfg(verus_keep_ghost)]
use super::compact_payload::{
    CompactPublication, CompactRead, compact_lease_visible_later, pack_release,
};
#[cfg(verus_keep_ghost)]
use super::empty_slots::sealed::Sealed;
#[cfg(verus_keep_ghost)]
use super::empty_slots::{compact_vacancy_but_matches, tagged_vacancy_but_matches};
#[cfg(verus_keep_ghost)]
use super::link_clear::{
    LinkWord, expose_compact_link_constants, expose_compact_link_words,
    expose_tagged_link_constants, expose_tagged_link_words,
};
#[cfg(verus_keep_ghost)]
use super::slot_link::returned;
use super::spsc_ops::{SpscSlotOps, SpscSlotSpec};
#[cfg(verus_keep_ghost)]
use super::spsc_ops::{expose_compact_spsc_spec, expose_tagged_spsc_spec};
#[cfg(verus_keep_ghost)]
use super::tagged_allocation::{match_tagged_vacancy, take_tagged_vacancy};
#[cfg(verus_keep_ghost)]
use super::tagged_payload::physical::{
    PublicationParts as TaggedRecord, Vacancy as TaggedVacancy, prove_tagged_parked_front,
    tagged_parked_front_facts,
};
#[cfg(verus_keep_ghost)]
use super::tagged_payload::{PublishedValue, ReadableValue};
use super::{CompactPointer, EMPTY, PointerSlot, SlotSpec, TaggedSlot};
#[cfg(verus_keep_ghost)]
use super::{FULL, LINK};
use crate::queues::consumer_reader::PhysicalReader;
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_reader::{ClaimedHistory, ReaderProgress};
use crate::queues::queue_utils::compact_slot_state;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::front_loan::{restore_current, withdraw};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::live::{
    LiveInterval, claimed_front, receive_live_spsc, retire_taken_live_spsc,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::front_history::{FrontMessage, front_history, visible_front};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::life::{Handoff, Life, Reader as LifeReader, seen_at};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::parts::LifeParts;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_spsc::consumer::{
    growing_classify_front_acquire, growing_lend_front, growing_poll_empty, growing_read_link,
    growing_reobserve_front, growing_republish_front, growing_restore_front_word,
    growing_retire_front, growing_take_front, growing_withdraw_front_word,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_spsc::{
    GrowingReaderMeta, GrowingSpscParts, SpscInterval, SpscParts, growing_spsc_valid, spsc_bounded,
    spsc_growing, spsc_into_bounded, spsc_into_growing,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::sees_latest;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::spsc_front_park::ParkedFrontEntry;
use core::ptr;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{LoadData, group_view_history, load_acquire};
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use proof::{
    SpscFrontWordLoan, SpscReadCtx, SpscWriteCtx, borrow_spsc_read_point,
    bounded_republish_front_ctx, close_spsc_reobserve, close_spsc_take_poll,
    close_spsc_take_transfer, compact_handoff_to_but, compact_mp_rest_to_but,
    extract_spsc_front_word, open_spsc_read, spsc_front_ticket, spsc_observe_done,
    spsc_observe_ready, spsc_republish_done, spsc_republish_ready, spsc_take_poll_done,
    spsc_take_ready, spsc_take_transfer_done, tagged_handoff_to_but, tagged_mp_rest_to_but,
};
#[cfg(verus_keep_ghost)]
use vstd::invariant::InvariantPredicate;
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant;
#[cfg(verus_keep_ghost)]
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
#[cfg(verus_keep_ghost)]
use vstd::resource::ghost_var::GhostVar;
use vstd::tokens::InstanceId;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

/// Sealed proof-mode and specification methods for unified SPSC consumer operations.
#[allow(
    private_bounds,
    private_interfaces,
    reason = "internal to the sealed SPSC consumer protocol"
)]
pub(in crate::queues) trait SpscConsumerProof<T>: SpscSlotSpec<T> + SlotSpec<T> {
    /// True when `peek_spsc` borrows the slot's atomic word permission (`PointerSlot`).
    spec fn spsc_needs_word_loan() -> bool;

    /// Injectivity of `Self::spsc_claim_history()` on atomic word permissions.
    proof fn claim_history_injective(
        a: AtomicPointsTo<Self::MarkerWord>,
        b: AtomicPointsTo<Self::MarkerWord>,
    )
        requires (Self::spsc_claim_history())(a) == (Self::spsc_claim_history())(b),
        ensures a == b;

    /// True when `readable` matches `slot`, `point`, `msg`, and logical item `item`.
    spec fn front_readable_matches_record(
        slot: &Self,
        readable: Self::FrontReadable,
        point: AtomicPointsTo<Self::MarkerWord>,
        msg: FrontMessage<Self::MarkerWord>,
        item: T,
    ) -> bool;

    /// True when `readable` was unpacked directly from `rec` at `slot` (point-independent).
    spec fn front_readable_from_record(
        slot: &Self,
        readable: Self::FrontReadable,
        rec: Self::Record,
    ) -> bool;

    /// Rebinds a `FrontReadable` unpacked from `rec` to any current slot point recording `rec`.
    proof fn front_readable_rebind_point(
        slot: &Self,
        slots: Seq<Self>,
        index: usize,
        readable: Self::FrontReadable,
        rec: Self::Record,
        point: AtomicPointsTo<Self::MarkerWord>,
        msg: FrontMessage<Self::MarkerWord>,
    )
        requires
            index < slots.len(),
            *slot == slots[index as int],
            Self::front_readable_from_record(slot, readable, rec),
            (Self::spsc_records(slots))(index, Some(rec), point, msg),
        ensures
            Self::front_readable_matches_record(slot, readable, point, msg, Self::item(rec));

    /// A published slot record uniquely determines its front message (word, timestamp, message view).
    proof fn record_determines_message(
        slots: Seq<Self>,
        index: usize,
        rec: Self::Record,
        pt1: AtomicPointsTo<Self::MarkerWord>,
        msg1: FrontMessage<Self::MarkerWord>,
        pt2: AtomicPointsTo<Self::MarkerWord>,
        msg2: FrontMessage<Self::MarkerWord>,
    )
        requires
            (Self::spsc_records(slots))(index, Some(rec), pt1, msg1),
            (Self::spsc_records(slots))(index, Some(rec), pt2, msg2),
        ensures
            msg1 == msg2;

    /// Upgrades a matched `FrontReadable` (with word loan when needed) to `front_readable_valid`.
    proof fn front_readable_matches_implies_valid(
        slot: &Self,
        readable: Self::FrontReadable,
        point: AtomicPointsTo<Self::MarkerWord>,
        msg: FrontMessage<Self::MarkerWord>,
        item: T,
        word_loan: Option<AtomicPointsTo<Self::MarkerWord>>,
        view: ThreadView,
    )
        requires
            Self::front_readable_matches_record(slot, readable, point, msg, item),
            word_loan.is_some() == Self::spsc_needs_word_loan(),
            word_loan matches Some(wpt) ==> wpt == point,
            Self::spsc_needs_word_loan() ==> sees_latest(point, view, msg.stamp),
            Self::spsc_needs_word_loan() ==> view.contains(msg.message),
            Self::spsc_needs_word_loan() ==> point.covers_messages(msg.stamp, view),
        ensures
            Self::front_readable_valid(slot, readable, word_loan, view),
            Self::spsc_readable_item(readable) == item;

    /// Relates `Publisher::accepts` (used in `LiveShared`) to `SpscSlotSpec` predicates.
    proof fn accepts_implies_spsc_key(
        key: crate::queues::verus::growing_physical::life::LifeKey<
            Self::Record, Self::Vacancy, Self::MarkerWord,
        >,
        slots: Seq<Self>,
    )
        requires Self::accepts(key, slots),
        ensures
            key.empty == Self::link_vacancy(),
            key.full == Self::spsc_payload_word(),
            key.vacant == Self::spsc_vacant(slots),
            forall |idx: usize, rec: Self::Record, pt: AtomicPointsTo<Self::MarkerWord>, msg: FrontMessage<Self::MarkerWord>|
                #![trigger (key.records)(idx, rec, pt, msg)]
                #![trigger (Self::spsc_records(slots))(idx, Some(rec), pt, msg)]
                (key.records)(idx, rec, pt, msg) <==> (Self::spsc_records(slots))(idx, Some(rec), pt, msg),
            forall |w: Self::MarkerWord| #[trigger] (key.full)(w) ==> Self::is_payload_word(w);

    /// True when `readable` (plus optional `word_loan` for compact slots) permits borrowing `*slot`.
    spec fn front_readable_valid(
        slot: &Self,
        readable: Self::FrontReadable,
        word_loan: Option<AtomicPointsTo<Self::MarkerWord>>,
        view: ThreadView,
    ) -> bool;

    /// Monotonicity of `front_readable_valid` under view extension.
    proof fn front_readable_valid_later(
        slot: &Self,
        readable: Self::FrontReadable,
        word_loan: Option<AtomicPointsTo<Self::MarkerWord>>,
        earlier: ThreadView,
        later: ThreadView,
    )
        requires
            Self::front_readable_valid(slot, readable, word_loan, earlier),
            later.contains(earlier),
        ensures
            Self::front_readable_valid(slot, readable, word_loan, later);

    /// Converts non-LINK retired vacancies and word points from an MP chunk crossing into `Self::Initialization`.
    proof fn mp_rest_to_but(
        slots: Seq<Self>,
        index: usize,
        tracked rest: Map<usize, Self::Vacancy>,
        tracked points: Map<usize, AtomicPointsTo<Self::MarkerWord>>,
        empties: Map<usize, nat>,
        floor: ThreadView,
        tracked seen: ViewSeen,
    ) -> (tracked init: Self::Initialization)
        requires
            index < slots.len(),
            slots.len() <= usize::MAX,
            seen@.contains(floor),
            forall |i: usize| #[trigger] rest.contains_key(i) <==> (i < slots.len() && i != index),
            forall |i: usize| #[trigger] rest.contains_key(i) ==>
                (Self::spsc_vacant(slots))(i, rest[i], floor),
            forall |i: usize| #[trigger] points.contains_key(i) <==> (i < slots.len() && i != index),
            forall |i: usize| #[trigger] empties.contains_key(i) <==> i < slots.len(),
            forall |i: usize| i < slots.len() && i != index ==> {
                &&& (#[trigger] points[i]).loc() == slots[i as int].link_location()
                &&& seen_at(points[i], floor, empties[i])
                &&& floor.contains(points[i].hist().thread_view(empties[i]))
                &&& points[i].covers_messages(empties[i], floor)
                &&& front_history(points[i], empties[i], Self::link_vacancy(), None)
            },
        ensures
            Self::slots_vacant_but(slots, init, index),
            Self::vacancy_view(init) == seen@;

    /// Restores any lent front atomic word back into `shared` without runtime instructions.
    proof fn restore_held_word_spsc(
        tracked shared: &SpscShared<Self>,
        tracked reader: &mut PhysicalReader,
        tracked rmeta: Option<&SpscReaderToken<Self>>,
        tracked instance: Option<SpscTicketInstance>,
        tracked held: &mut SpscHeldFront<T, Self>,
        tracked credit: OpenInvariantCredit,
    )
        requires
            old(reader).id() == shared.spsc_key().reader(),
            old(reader)@.claimed(),
            !old(reader)@.taken && !old(reader)@.parked && !old(reader)@.front_parked,
            old(held).word_loan_matches(shared, *old(reader)),
            old(held).front.ticket == old(reader)@.ticket - 1,
            old(reader)@.claim.unwrap().history == (Self::spsc_claim_history())(old(held).front.point),
            shared.is_bounded() ==> shared.constant().claim_history == Self::spsc_claim_history(),
            !shared.is_bounded() ==> {
                &&& shared.growing_key().claim_history == Self::spsc_claim_history()
                &&& rmeta matches Some(rm)
                &&& rm.id() == shared.growing_key().reader_meta
                &&& instance == Some(rm@.instance)
            },
        ensures
            final(held).front == old(held).front,
            final(held).word_loan.is_none(),
            final(reader).id() == old(reader).id(),
            final(reader)@.ticket == old(reader)@.ticket,
            final(reader)@.published == old(reader)@.published,
            final(reader)@.claim == old(reader)@.claim,
            final(reader)@.seen == old(reader)@.seen,
            final(reader)@.parked == old(reader)@.parked,
            final(reader)@.taken == old(reader)@.taken,
            final(reader)@.republished == old(reader)@.republished,
            final(reader)@.front_parked == old(reader)@.front_parked,
            final(held).word_loan_matches(shared, *final(reader)),
        opens_invariants [shared.namespace()];

    /// Retires a taken slot after `Sink::push` succeeds, with zero runtime instructions.
    proof fn retire_spsc_transfer(
        tracked shared: &SpscShared<Self>,
        tracked registry: &SpscRegistry,
        tracked reader: &mut PhysicalReader,
        tracked rmeta: &mut Option<SpscReaderToken<Self>>,
        tracked instance: Option<SpscTicketInstance>,
        tracked taken: SpscTakenSlot<T, Self>,
        tracked credit: OpenInvariantCredit,
        slots: Seq<Self>,
        view: ThreadView,
    ) -> (tracked claim: SpscClaimed<Self>)
        requires
            shared.spsc_key().registry() == Some(registry.id()),
            slots.len() == shared.spsc_key().slots(),
            0 < slots.len() <= usize::MAX,
            taken.valid_for(shared, registry.id(), slots, *old(reader), *old(rmeta), view),
            shared.is_bounded() ==> Self::spsc_bounded_key_typed(shared.constant(), slots) && instance.is_none(),
            !shared.is_bounded() ==> {
                &&& *old(rmeta) matches Some(rm) && instance == Some(rm@.instance)
            },
        ensures
            claim == taken.claim,
            final(reader).id() == old(reader).id(),
            final(reader)@.ticket == old(reader)@.ticket,
            final(reader)@.published == old(reader)@.published,
            !final(reader)@.claimed() && !final(reader)@.taken && !final(reader)@.republished,
            !final(reader)@.parked && !final(reader)@.front_parked,
            final(reader)@.seen == old(reader)@.seen,
            shared.is_bounded() ==> !final(reader)@.loaned() && final(rmeta).is_none(),
            !shared.is_bounded() ==> {
                &&& final(reader)@.loan_floor == old(reader)@.loan_floor
                &&& *old(rmeta) matches Some(orm)
                &&& *final(rmeta) matches Some(nrm)
                &&& nrm.id() == orm.id()
                &&& nrm@ == (GrowingReaderMeta { taken_vacancy: None, ..orm@ })
            },
        opens_invariants [shared.namespace()];

    /// Converts the `Handoff` from `observe_spsc(LINK)` plus `link_vac` into chunk retirement pieces.
    proof fn spsc_handoff_to_retirement(
        slots: Seq<Self>,
        index: usize,
        tracked handoff: Handoff<Option<Self::Record>, Self::Vacancy, Self::MarkerWord>,
        tracked link_vac: Self::Vacancy,
        tracked seen: ViewSeen,
    ) -> (tracked out: (Self::Initialization, Self::LinkCell, AtomicPointsTo<Self::MarkerWord>))
        requires
            index < slots.len(),
            slots.len() <= usize::MAX,
            seen@.contains(handoff.consumer),
            seen@.contains(handoff.link_view),
            (Self::spsc_vacant(slots))(index, link_vac, handoff.link_view),
            forall |i: usize| #[trigger] handoff.rest.contains_key(i) <==> (i < slots.len() && i != index),
            forall |i: usize| #[trigger] handoff.rest.contains_key(i) ==>
                (Self::spsc_vacant(slots))(i, handoff.rest[i], handoff.consumer),
            forall |i: usize| #[trigger] handoff.points.contains_key(i) <==> i < slots.len(),
            forall |i: usize| #[trigger] handoff.empties.contains_key(i) <==> i < slots.len(),
            forall |i: usize| i < slots.len() ==> {
                &&& (#[trigger] handoff.points[i]).loc() == slots[i as int].link_location()
                &&& seen_at(handoff.points[i], handoff.consumer, handoff.empties[i])
                &&& handoff.consumer.contains(handoff.points[i].hist().thread_view(handoff.empties[i]))
                &&& handoff.points[i].covers_messages(handoff.empties[i], handoff.consumer)
                &&& front_history(
                    handoff.points[i], handoff.empties[i], Self::link_vacancy(),
                    if i == index { Some(handoff.message) } else { None },
                )
            },
        ensures
            Self::slots_vacant_but(slots, out.0, index),
            Self::vacancy_view(out.0) == seen@,
            Self::link_cell_vacant(slots, index, out.1),
            out.2 == handoff.points[index];

    /// Exposes the claim-history shape of a validated parked front entry.
    proof fn spsc_parked_front_claim_facts(
        slots: Seq<Self>,
        registry: InstanceId,
        fc: crate::queues::consumer_reader::FrontClaim,
        pv: ThreadView,
        entry: crate::queues::verus::spsc_front_park::ParkedFrontEntry<
            Self::FrontReadable,
            Self::Record,
            Self::MarkerWord,
        >,
    )
        requires
            Self::spsc_parked_front_valid(slots, registry, fc, pv, entry),
        ensures
            0 <= entry.ticket,
            entry.index < slots.len(),
            entry.index as int == entry.ticket % (slots.len() as int),
            fc.history == (Self::spsc_claim_history())(entry.point),
            entry.claim.registry() == registry,
            entry.claim.record().ticket == entry.ticket,
            Self::spsc_readable_item(entry.readable) == Self::item(entry.claim.record().payload),
            Self::front_readable_matches_record(
                &slots[entry.index as int],
                entry.readable,
                entry.point,
                entry.message,
                Self::item(entry.claim.record().payload),
            ),
            sees_latest(entry.point, pv, entry.message.stamp),
            pv.contains(entry.message.message),
            Self::spsc_needs_word_loan() ==> entry.point.covers_messages(entry.message.stamp, pv);

    /// Resumes a legacy marked `ParkingReceipt` (bounded `PointerSlot`) into a unified `SpscHeldFront`.
    proof fn resume_legacy_parking_spsc(
        tracked protocol: &Self::BoundedProtocol,
        flag: Loc,
        tracked credit: OpenInvariantCredit,
        tracked reader: &PhysicalReader,
        tracked receipt: &mut ParkingReceipt,
        tracked view: ViewSeen,
        slots: Seq<Self>,
        key: crate::queues::verus::bounded_spsc::BoundedKey,
        namespace: int,
        writer: Loc,
        initial: ThreadView,
    ) -> (tracked held: SpscHeldFront<T, Self>)
        requires
            slots.len() <= usize::MAX,
            Self::bounded_slots_match(*protocol, slots, key, namespace, reader.id(), writer, initial),
            0 <= reader@.published,
            old(receipt).mark().is_some(),
            Some(old(receipt).id()) == Self::parking_id(*protocol),
            old(receipt).matches_reader(*reader, flag),
            !reader@.loaned(),
            !reader@.front_parked,
            !reader@.taken,
            !reader@.republished,
            view@.contains(reader@.seen),
        ensures
            final(receipt).id() == old(receipt).id(),
            final(receipt).mark().is_none(),
            held.front.ticket == reader@.published,
            held.front.ticket == reader@.ticket - 1,
            held.word_loan.is_none(),
            Self::spsc_parked_front_valid(
                slots, Self::protocol_registry(*protocol), reader@.claim.unwrap(), view@, held.front,
            ),
        opens_invariants [legacy_parking::parking_namespace()];
}

/// Sealed unified single-consumer slot operations for [`TaggedSlot`] and [`PointerSlot`].
#[allow(
    dead_code,
    private_bounds,
    private_interfaces,
    reason = "SPSC-only slot operations superseded at runtime by unified_consumer"
)]
pub(in crate::queues) trait SpscConsumerOps<T>: SpscConsumerProof<T> + SpscSlotOps<T> {
    /// Observes the front slot with one Acquire load across bounded and growing queues.
    ///
    /// # Safety
    ///
    /// The caller must hold the sole consumer role and borrow the current head chunk's front slot.
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        reason = "ghost witnesses erase from native Rust"
    )]
    #[verifier::spinoff_prover]
    unsafe fn observe_spsc(
        &self,
        Tracked(shared): Tracked<&SpscShared<Self>>,
        Tracked(registry): Tracked<&SpscRegistry>,
        Tracked(reader): Tracked<&mut PhysicalReader>,
        Tracked(rmeta): Tracked<&mut Option<SpscReaderToken<Self>>>,
        Tracked(instance): Tracked<Option<SpscTicketInstance>>,
        Tracked(held): Tracked<Option<SpscHeldFront<T, Self>>>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Ghost(slots): Ghost<Seq<Self>>,
        Ghost(for_peek): Ghost<bool>,
    ) -> (out: (u8, Tracked<SpscObserveOut<T, Self>>))
        requires
            spsc_observe_ready(self, shared, registry, *old(reader), *old(rmeta), instance, held, old(view)@, slots),
        ensures
            spsc_observe_done(
                self, shared, registry, *old(reader), *final(reader), *old(rmeta), *final(rmeta),
                held, old(view)@, final(view)@, slots, for_peek && Self::spsc_needs_word_loan(),
                out.0, out.1@,
            ),
        opens_invariants [shared.namespace()]
        no_unwind;

    /// Borrows the claimed front payload in place without modifying the slot.
    ///
    /// # Safety
    ///
    /// The caller must hold the sole consumer role and keep the slot's chunk and front claim live for `'a`.
    /// Acquire the current publication and inherit all previous clears before borrowing.
    /// Keep the word unchanged through the last use of the reference.
    #[allow(
        clippy::too_many_arguments,
        reason = "ghost witnesses erase from native Rust"
    )]
    unsafe fn peek_spsc<'a>(
        &'a self,
        Tracked(held): Tracked<&'a SpscHeldFront<T, Self>>,
        Tracked(view): Tracked<&'a ViewSeen>,
        Ghost(shared): Ghost<SpscShared<Self>>,
        Ghost(registry): Ghost<InstanceId>,
        Ghost(slots): Ghost<Seq<Self>>,
        Ghost(reader): Ghost<PhysicalReader>,
    ) -> (item: &'a T)
        requires
            held.valid_for(&shared, registry, slots, reader, view@, Self::spsc_needs_word_loan()),
            *self == slots[held.front.index as int],
        ensures
            *item == Self::spsc_readable_item(held.front.readable),
            *item == Self::item(held.front.claim.record().payload),
        opens_invariants none
        no_unwind;

    /// Borrows a front payload in place without opening any invariants across SPSC, live MP, and bounded MP.
    ///
    /// # Safety
    ///
    /// The caller must hold exclusive consumer access and keep the slot's chunk and front custody live for `'a`.
    /// Acquire the current publication and inherit all previous clears before borrowing.
    /// Keep the slot unchanged through the last use of the reference.
    unsafe fn peek_front_readable<'a>(
        &'a self,
        Tracked(readable): Tracked<&'a Self::FrontReadable>,
        Tracked(word_loan): Tracked<Option<&'a AtomicPointsTo<Self::MarkerWord>>>,
        Tracked(view): Tracked<&'a ViewSeen>,
    ) -> (item: &'a T)
        requires
            Self::front_readable_valid(
                self,
                *readable,
                match word_loan { Some(pt) => Some(*pt), None => None },
                view@,
            ),
        ensures
            *item == Self::spsc_readable_item(*readable),
        opens_invariants none
        no_unwind;

    /// Takes the claimed front item and immediately retires its slot vacancy (`poll` / `drain`).
    ///
    /// # Safety
    ///
    /// The caller must hold the sole consumer role and own the claimed front slot.
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        reason = "ghost witnesses erase from native Rust"
    )]
    unsafe fn take_spsc_poll(
        &self,
        Tracked(shared): Tracked<&SpscShared<Self>>,
        Tracked(registry): Tracked<&SpscRegistry>,
        Tracked(reader): Tracked<&mut PhysicalReader>,
        Tracked(rmeta): Tracked<&mut Option<SpscReaderToken<Self>>>,
        Tracked(instance): Tracked<Option<SpscTicketInstance>>,
        Tracked(held): Tracked<SpscHeldFront<T, Self>>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Ghost(slots): Ghost<Seq<Self>>,
    ) -> (out: (T, Tracked<SpscClaimed<Self>>))
        requires
            spsc_take_ready(self, shared, registry, *old(reader), *old(rmeta), instance, held, old(view)@, slots),
        ensures
            spsc_take_poll_done(
                shared, *old(reader), *final(reader), *old(rmeta), *final(rmeta),
                held, old(view)@, final(view)@, out.0, out.1@,
            ),
        opens_invariants any
        no_unwind;

    /// Takes the claimed front item while leaving its slot in `Taken` for `sc_transfer`.
    ///
    /// # Safety
    ///
    /// The caller must hold the sole consumer role and own the claimed front slot.
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        reason = "ghost witnesses erase from native Rust"
    )]
    unsafe fn take_spsc_transfer(
        &self,
        Tracked(shared): Tracked<&SpscShared<Self>>,
        Tracked(registry): Tracked<&SpscRegistry>,
        Tracked(reader): Tracked<&mut PhysicalReader>,
        Tracked(rmeta): Tracked<&mut Option<SpscReaderToken<Self>>>,
        Tracked(instance): Tracked<Option<SpscTicketInstance>>,
        Tracked(held): Tracked<SpscHeldFront<T, Self>>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Ghost(slots): Ghost<Seq<Self>>,
    ) -> (out: (T, Tracked<SpscTakenSlot<T, Self>>))
        requires
            spsc_take_ready(self, shared, registry, *old(reader), *old(rmeta), instance, held, old(view)@, slots),
        ensures
            spsc_take_transfer_done(
                shared, registry, slots, *old(reader), *final(reader), *old(rmeta), *final(rmeta),
                held, old(view)@, final(view)@, out.0, out.1@,
            ),
        opens_invariants any
        no_unwind;

    /// Republishes a rejected item back into the taken front slot after `Sink::push` returns `Err(item)`.
    ///
    /// # Safety
    ///
    /// The caller must hold the sole consumer role and own the taken front slot.
    #[allow(
        clippy::too_many_arguments,
        reason = "ghost witnesses erase from native Rust"
    )]
    unsafe fn republish_spsc_transfer(
        &self,
        value: T,
        Tracked(shared): Tracked<&SpscShared<Self>>,
        Tracked(registry): Tracked<&SpscRegistry>,
        Tracked(reader): Tracked<&mut PhysicalReader>,
        Tracked(rmeta): Tracked<&mut Option<SpscReaderToken<Self>>>,
        Tracked(instance): Tracked<Option<SpscTicketInstance>>,
        Tracked(taken): Tracked<SpscTakenSlot<T, Self>>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Ghost(slots): Ghost<Seq<Self>>,
    )
        requires
            spsc_republish_ready(
                self, value, shared, registry, *old(reader), *old(rmeta), instance, taken, old(view)@, slots,
            ),
        ensures
            spsc_republish_done::<T, Self>(
                shared, *old(reader), *final(reader), *old(rmeta), *final(rmeta), old(view)@, final(view)@,
            ),
        opens_invariants any
        no_unwind;
}

#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments, reason = "proof-only split helper for bounded tagged observe")]
pub(super) proof fn finish_tagged_observe_bounded<T>(
    slot: &TaggedSlot<T>,
    tracked shared: &SpscShared<TaggedSlot<T>>,
    tracked registry: &SpscRegistry,
    slots: Seq<TaggedSlot<T>>,
    idx: usize,
    ticket: int,
    raw: u8,
    read: LoadData,
    before: ThreadView,
    tracked after: ViewSeen,
    tracked live: crate::queues::verus::bounded_physical::live::LiveParts<TaggedRecord<T>, TaggedVacancy<T>, u8>,
    pt_val: AtomicPointsTo<u8>,
    tracked reader: &mut PhysicalReader,
    tracked held_opt: Option<ParkedFrontEntry<ReadableValue<T>, TaggedRecord<T>, u8>>,
) -> (tracked out: (
    SpscParts<TaggedRecord<T>, TaggedVacancy<T>, u8>,
    SpscObserveOut<T, TaggedSlot<T>>,
))
    requires
        shared.is_bounded(),
        shared.spsc_key().registry() == Some(registry.id()),
        TaggedSlot::<T>::spsc_bounded_key_typed(shared.constant(), slots),
        shared.constant().vacancy == EMPTY,
        shared.constant().payload == TaggedSlot::<T>::spsc_payload_word(),
        shared.constant().claim_history == TaggedSlot::<T>::spsc_claim_history(),
        shared.constant().same_item == TaggedSlot::<T>::spsc_same_item(),
        slots.len() == shared.spsc_key().slots(),
        0 < slots.len() <= usize::MAX,
        0 <= ticket,
        idx < slots.len(),
        idx as int == ticket % slots.len() as int,
        *slot == slots[idx as int],
        ticket == spsc_front_ticket(*old(reader)),
        old(reader).id() == shared.constant().reader,
        !old(reader)@.loaned() && !old(reader)@.taken && !old(reader)@.parked && !old(reader)@.front_parked,
        before.contains(old(reader)@.seen),
        after@.contains(before),
        held_opt.is_some() == old(reader)@.claimed(),
        held_opt matches Some(hf) ==> {
            &&& !old(reader)@.republished
            &&& hf.ticket == ticket
            &&& hf.index == idx
            &&& crate::queues::chunk::tagged_payload::physical::tagged_parked_front_valid(
                slots, registry.id(), old(reader)@.claim.unwrap(), before, hf,
            )
        },
        LiveInterval::inv(shared.constant(), live),
        live.0.1.0.contains_key(idx),
        pt_val == live.0.1.0[idx].0,
        pt_val.loc() == slot.state.loc(),
        old(reader)@.claimed() ==>
            (shared.constant().claim_history)(pt_val) == old(reader)@.claim.unwrap().history,
        read.order == Ordering::Acquire,
        load_acquire(pt_val, before, after@, raw, read.timestamp, read.message_view),
    ensures
        SpscInterval::inv(shared.spsc_key(), out.0),
        spsc_observe_done(
            slot, shared, registry, *old(reader), *final(reader),
            None, None,
            match held_opt {
                Some(front) => Some(SpscHeldFront { phantom: core::marker::PhantomData, front, word_loan: None }),
                None => None,
            },
            before, after@, slots, false, raw, out.1,
        ),
{
    let ghost bkey = shared.constant();
    expose_tagged_spsc_spec::<T>(slots);
    expose_tagged_link_constants::<T>(LINK);
    expose_tagged_link_words(slot, LINK);
    if held_opt.is_some() {
        let tracked hf = held_opt.tracked_unwrap();
        tagged_parked_front_facts(slots, registry.id(), reader@.claim.unwrap(), before, hf);
        assert(pt_val == hf.point);
        pt_val.get_timestamp_monotonic(before, hf.seen);
        assert(read.timestamp == hf.message.stamp);
        assert(raw == FULL);
        let tracked updated = ParkedFrontEntry {
            readable: hf.readable,
            claim: hf.claim,
            ticket: hf.ticket,
            index: hf.index,
            point: hf.point,
            empty_stamp: hf.empty_stamp,
            message: hf.message,
            seen: after@,
            was_republished: hf.was_republished,
        };
        pt_val.get_timestamp_monotonic(after@, before);
        ThreadView::contains_trans(after@, before, hf.seen);
        ThreadView::contains_trans(after@, hf.seen, hf.message.message);
        prove_tagged_parked_front(slots, registry.id(), reader@.claim.unwrap(), after@, updated);
        (
            spsc_bounded(bkey, live),
            SpscObserveOut {
                full: Some(SpscHeldFront {
                    phantom: core::marker::PhantomData, front: updated, word_loan: None,
                }),
                link: None,
                empty: None,
            },
        )
    } else {
        let ghost was_repub = reader@.republished;
        let tracked (next_live, rec_opt, Ghost(front_read), claim_opt, empty_opt) =
            receive_live_spsc(bkey, live, registry, reader, before, after@, raw, read);
        let tracked next_spsc = spsc_bounded(bkey, next_live);
        if raw == EMPTY {
            assert(rec_opt.is_none());
            (next_spsc, SpscObserveOut { full: None, link: None, empty: empty_opt })
        } else {
            assert(raw == FULL);
            let tracked rec = rec_opt.tracked_unwrap();
            let tracked claim = claim_opt.tracked_unwrap();
            let ghost msg = front_read.publication.unwrap();
            let tracked pub_val = PublishedValue::unpack_recorded(slots, idx, rec, front_read.point, msg);
            let tracked readable = pub_val.access(slot, front_read.point, after);
            returned::expose_tagged_item(claim.record().payload);
            returned::expose_tagged_item(rec);
            if was_repub {
                assert((bkey.same_item)(claim.record().payload, rec));
            } else {
                assert(claim.record().payload == rec);
            }
            front_read.point.get_timestamp_monotonic(after@, before);
            let tracked entry = ParkedFrontEntry {
                readable,
                claim,
                ticket,
                index: idx,
                point: front_read.point,
                empty_stamp: front_read.empty,
                message: msg,
                seen: after@,
                was_republished: was_repub,
            };
            prove_tagged_parked_front(slots, registry.id(), reader@.claim.unwrap(), after@, entry);
            (
                next_spsc,
                SpscObserveOut {
                    full: Some(SpscHeldFront {
                        phantom: core::marker::PhantomData, front: entry, word_loan: None,
                    }),
                    link: None,
                    empty: None,
                },
            )
        }
    }
}

#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments, reason = "proof-only split helper for bounded compact observe")]
pub(super) proof fn finish_compact_observe_bounded<T: CompactPointer>(
    slot: &PointerSlot<T>,
    tracked shared: &SpscShared<PointerSlot<T>>,
    tracked registry: &SpscRegistry,
    slots: Seq<PointerSlot<T>>,
    idx: usize,
    ticket: int,
    loaded: *mut u8,
    read: LoadData,
    before: ThreadView,
    tracked after: ViewSeen,
    for_peek: bool,
    tracked live: crate::queues::verus::bounded_physical::live::LiveParts<CompactRecord<T>, (), *mut u8>,
    pt_val: AtomicPointsTo<*mut u8>,
    tracked reader: &mut PhysicalReader,
    tracked held_opt: Option<ParkedFrontEntry<CompactRead<T>, CompactRecord<T>, *mut u8>>,
) -> (tracked out: (
    SpscParts<CompactRecord<T>, (), *mut u8>,
    SpscObserveOut<T, PointerSlot<T>>,
))
    requires
        shared.is_bounded(),
        shared.spsc_key().registry() == Some(registry.id()),
        PointerSlot::<T>::spsc_bounded_key_typed(shared.constant(), slots),
        shared.constant().vacancy == ptr::null_mut::<u8>(),
        shared.constant().payload == PointerSlot::<T>::spsc_payload_word(),
        shared.constant().claim_history == PointerSlot::<T>::spsc_claim_history(),
        shared.constant().same_item == PointerSlot::<T>::spsc_same_item(),
        slots.len() == shared.spsc_key().slots(),
        0 < slots.len() <= usize::MAX,
        0 <= ticket,
        idx < slots.len(),
        idx as int == ticket % slots.len() as int,
        *slot == slots[idx as int],
        ticket == spsc_front_ticket(*old(reader)),
        old(reader).id() == shared.constant().reader,
        !old(reader)@.loaned() && !old(reader)@.taken && !old(reader)@.parked && !old(reader)@.front_parked,
        before.contains(old(reader)@.seen),
        after@.contains(before),
        held_opt.is_some() == old(reader)@.claimed(),
        held_opt matches Some(hf) ==> {
            &&& !old(reader)@.republished
            &&& hf.ticket == ticket
            &&& hf.index == idx
            &&& crate::queues::chunk::compact_payload::physical::compact_parked_front_valid(
                slots, registry.id(), old(reader)@.claim.unwrap(), before, hf,
            )
        },
        LiveInterval::inv(shared.constant(), live),
        live.0.1.0.contains_key(idx),
        pt_val == live.0.1.0[idx].0,
        pt_val.loc() == slot.ptr.loc(),
        old(reader)@.claimed() ==>
            (shared.constant().claim_history)(pt_val) == old(reader)@.claim.unwrap().history,
        read.order == Ordering::Acquire,
        load_acquire(pt_val, before, after@, loaded, read.timestamp, read.message_view),
    ensures
        SpscInterval::inv(shared.spsc_key(), out.0),
        spsc_observe_done(
            slot, shared, registry, *old(reader), *final(reader),
            None, None,
            match held_opt {
                Some(front) => Some(SpscHeldFront { phantom: core::marker::PhantomData, front, word_loan: None }),
                None => None,
            },
            before, after@, slots, for_peek,
            if loaded.addr() == 0 { EMPTY } else if loaded.addr() == crate::queues::queue_utils::LINK_ADDRESS { LINK } else { FULL },
            out.1,
        ),
{
    let ghost bkey = shared.constant();
    expose_compact_spsc_spec::<T>(slots);
    expose_compact_link_constants::<T>(PointerSlot::<T>::spsc_link_word());
    expose_compact_link_words(slot, PointerSlot::<T>::spsc_link_word());
    if held_opt.is_some() {
        let tracked hf = held_opt.tracked_unwrap();
        compact_parked_front_facts(slots, registry.id(), reader@.claim.unwrap(), before, hf);
        assert(pt_val == hf.point);
        pt_val.get_timestamp_monotonic(before, hf.seen);
        assert(read.timestamp == hf.message.stamp);
        assert(loaded == hf.message.word);
        let tracked updated = ParkedFrontEntry {
            readable: hf.readable,
            claim: hf.claim,
            ticket: hf.ticket,
            index: hf.index,
            point: hf.point,
            empty_stamp: hf.empty_stamp,
            message: hf.message,
            seen: after@,
            was_republished: hf.was_republished,
        };
        pt_val.get_timestamp_monotonic(after@, before);
        ThreadView::contains_trans(after@, before, hf.seen);
        ThreadView::contains_trans(after@, hf.seen, hf.message.message);
        hf.point.covers_later(hf.message.stamp, hf.seen, after@);
        prove_compact_parked_front(slots, registry.id(), reader@.claim.unwrap(), after@, updated);
        let tracked (next_live, wl) = if for_peek {
            let tracked (rest, loan) = withdraw(bkey, live, reader);
            assert(loan.cell().0 == updated.point);
            (rest, Some(SpscFrontWordLoan { bounded: Some(loan), growing: None }))
        } else {
            (live, None)
        };
        (
            spsc_bounded(bkey, next_live),
            SpscObserveOut {
                full: Some(SpscHeldFront {
                    phantom: core::marker::PhantomData, front: updated, word_loan: wl,
                }),
                link: None,
                empty: None,
            },
        )
    } else {
        let ghost was_repub = reader@.republished;
        let tracked (next_live, rec_opt, Ghost(front_read), claim_opt, empty_opt) =
            receive_live_spsc(bkey, live, registry, reader, before, after@, loaded, read);
        if loaded.addr() == 0 {
            assert(loaded == ptr::null_mut::<u8>());
            assert(rec_opt.is_none());
            (spsc_bounded(bkey, next_live), SpscObserveOut { full: None, link: None, empty: empty_opt })
        } else {
            assert(loaded.addr() != crate::queues::queue_utils::LINK_ADDRESS);
            let tracked rec = rec_opt.tracked_unwrap();
            let tracked claim = claim_opt.tracked_unwrap();
            let ghost msg = front_read.publication.unwrap();
            let tracked pub_val = CompactPublication::unpack_recorded(slots, idx, rec, front_read.point, msg);
            let tracked readable = pub_val.access(slot, front_read.point, after);
            returned::expose_compact_item(claim.record().payload);
            returned::expose_compact_item(rec);
            if was_repub {
                assert((bkey.same_item)(claim.record().payload, rec));
            } else {
                assert(claim.record().payload == rec);
            }
            front_read.point.get_timestamp_monotonic(after@, before);
            let tracked entry = ParkedFrontEntry {
                readable,
                claim,
                ticket,
                index: idx,
                point: front_read.point,
                empty_stamp: front_read.empty,
                message: msg,
                seen: after@,
                was_republished: was_repub,
            };
            prove_compact_parked_front(slots, registry.id(), reader@.claim.unwrap(), after@, entry);
            let tracked (final_live, wl) = if for_peek {
                let tracked (rest, loan) = withdraw(bkey, next_live, reader);
                assert(loan.cell().0 == entry.point);
                (rest, Some(SpscFrontWordLoan { bounded: Some(loan), growing: None }))
            } else {
                (next_live, None)
            };
            (
                spsc_bounded(bkey, final_live),
                SpscObserveOut {
                    full: Some(SpscHeldFront {
                        phantom: core::marker::PhantomData, front: entry, word_loan: wl,
                    }),
                    link: None,
                    empty: None,
                },
            )
        }
    }
}

#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments, reason = "proof-only split helper for growing tagged observe")]
pub(super) proof fn finish_tagged_observe_growing<T>(
    slot: &TaggedSlot<T>,
    tracked shared: &SpscShared<TaggedSlot<T>>,
    tracked registry: &SpscRegistry,
    slots: Seq<TaggedSlot<T>>,
    idx: usize,
    ticket: int,
    raw: u8,
    read: LoadData,
    before: ThreadView,
    tracked after: ViewSeen,
    tracked parts: GrowingSpscParts<TaggedRecord<T>, TaggedVacancy<T>, u8>,
    tracked rl: Life<Option<TaggedRecord<T>>, TaggedVacancy<T>, u8>,
    tracked rl_reader: GhostVar<LifeReader<Option<TaggedRecord<T>>, TaggedVacancy<T>>>,
    before_rl_parts: LifeParts<Option<TaggedRecord<T>>, TaggedVacancy<T>, u8>,
    before_rl: Life<Option<TaggedRecord<T>>, TaggedVacancy<T>, u8>,
    tracked reader: &mut PhysicalReader,
    tracked rm: &mut SpscReaderToken<TaggedSlot<T>>,
    tracked held_opt: Option<ParkedFrontEntry<ReadableValue<T>, TaggedRecord<T>, u8>>,
) -> (tracked out: (
    SpscParts<TaggedRecord<T>, TaggedVacancy<T>, u8>,
    SpscObserveOut<T, TaggedSlot<T>>,
))
    requires
        !shared.is_bounded(),
        shared.spsc_key().registry() == Some(registry.id()),
        shared.growing_key().vacancy == EMPTY,
        shared.growing_key().payload == TaggedSlot::<T>::spsc_payload_word(),
        shared.growing_key().link == LINK,
        shared.growing_key().claim_history == TaggedSlot::<T>::spsc_claim_history(),
        shared.growing_key().same_item == TaggedSlot::<T>::spsc_same_item(),
        slots.len() == shared.spsc_key().slots(),
        0 < slots.len() <= usize::MAX,
        0 <= ticket,
        idx < slots.len(),
        idx as int == ticket % slots.len() as int,
        *slot == slots[idx as int],
        ticket == spsc_front_ticket(*old(reader)),
        old(reader).id() == shared.growing_key().reader,
        old(rm).id() == shared.growing_key().reader_meta,
        old(reader)@.loan_floor matches Some((tag, _)) && tag == 0,
        !old(reader)@.taken && !old(reader)@.parked && !old(reader)@.front_parked,
        before.contains(old(reader)@.seen),
        after@.contains(before),
        held_opt.is_some() == old(reader)@.claimed(),
        held_opt matches Some(hf) ==> {
            &&& !old(reader)@.republished
            &&& hf.ticket == ticket
            &&& hf.index == idx
            &&& crate::queues::chunk::tagged_payload::physical::tagged_parked_front_valid(
                slots, registry.id(), old(reader)@.claim.unwrap(), before, hf,
            )
        },
        !parts.lives.contains_key(old(rm)@.generation),
        Life::from_parts(before_rl_parts) == before_rl,
        rl == before_rl,
        rl.valid(),
        rl.loaned_word.is_none(),
        rl.key == old(rm)@.life_key,
        rl.key.empty == shared.growing_key().vacancy,
        rl.key.full == shared.growing_key().payload,
        rl.key.link == shared.growing_key().link,
        rl.key.cells == crate::queues::chunk::empty_slots::sealed::physical_cells(
            slots, |s: TaggedSlot<T>| s.link_location(),
        ),
        rl.key.vacant == TaggedSlot::<T>::spsc_vacant(slots),
        rl.key.records == TaggedSlot::<T>::spsc_records(slots),
        rl.key.link_records == TaggedSlot::<T>::spsc_link_records(slots),
        rl.instance == old(rm)@.instance,
        rl_reader.id() == rl.key.reader,
        rl_reader@ == rl.reader@,
        rl.consumed == ticket,
        (rl.hold() is Loaned) == old(reader)@.claimed(),
        (rl.hold() is Free) == !old(reader)@.claimed(),
        rl.frozen matches Some(fr) ==> rl.key.first < fr,
        old(reader)@.seen.contains(rl.floor),
        rl.points.contains_key(idx),
        rl.points[idx].loc() == rl.key.cells[idx as int],
        rl.key.index(ticket) == idx,
        (old(reader)@.claimed() ==>
            (shared.growing_key().claim_history)(rl.points[idx]) == old(reader)@.claim.unwrap().history),
        growing_spsc_valid(shared.growing_key(), GrowingSpscParts {
            lives: parts.lives.insert(
                old(rm)@.generation,
                (before_rl_parts, (Ghost((old(rm)@.instance, old(rm)@.share_id, old(rm)@.marker_claim)), rl_reader)),
            ),
            ..parts
        }),
        read.order == Ordering::Acquire,
        load_acquire(rl.points[idx], before, after@, raw, read.timestamp, read.message_view),
        old(rm)@.pending_handoff.is_none(),
        old(rm)@.taken_vacancy.is_none(),
    ensures
        SpscInterval::inv(shared.spsc_key(), out.0),
        spsc_observe_done(
            slot, shared, registry, *old(reader), *final(reader),
            Some(*old(rm)), Some(*final(rm)),
            match held_opt {
                Some(front) => Some(SpscHeldFront { phantom: core::marker::PhantomData, front, word_loan: None }),
                None => None,
            },
            before, after@, slots, false, raw, out.1,
        ),
{
    let ghost gkey = shared.growing_key();
    let ghost old_gen = rm@.generation;
    expose_tagged_spsc_spec::<T>(slots);
    expose_tagged_link_constants::<T>(LINK);
    expose_tagged_link_words(slot, LINK);
    ThreadView::contains_trans(before, reader@.seen, rl.floor);
    growing_classify_front_acquire(&rl, before, after@, raw, read);
    if held_opt.is_some() {
        let tracked hf = held_opt.tracked_unwrap();
        tagged_parked_front_facts(
            slots, registry.id(), reader@.claim.unwrap(), before, hf,
        );
        let tracked next_parts = growing_reobserve_front(
            gkey, parts, rl, rl_reader, before_rl_parts, reader, rm,
        );
        assert(before_rl.points[idx] == hf.point);
        assert(raw == FULL);
        let tracked updated = ParkedFrontEntry {
            readable: hf.readable,
            claim: hf.claim,
            ticket: hf.ticket,
            index: hf.index,
            point: hf.point,
            empty_stamp: hf.empty_stamp,
            message: hf.message,
            seen: after@,
            was_republished: hf.was_republished,
        };
        hf.point.get_timestamp_monotonic(after@, before);
        ThreadView::contains_trans(after@, before, hf.seen);
        ThreadView::contains_trans(after@, hf.seen, hf.message.message);
        prove_tagged_parked_front(slots, registry.id(), reader@.claim.unwrap(), after@, updated);
        (
            spsc_growing(gkey, next_parts),
            SpscObserveOut {
                full: Some(SpscHeldFront {
                    phantom: core::marker::PhantomData, front: updated, word_loan: None,
                }),
                link: None,
                empty: None,
            },
        )
    } else if raw == EMPTY {
        let tracked (next_parts, empty_obs) = growing_poll_empty(
            gkey, parts, rl, rl_reader, before_rl_parts, registry, reader, rm, read, before, after@, raw,
        );
        (spsc_growing(gkey, next_parts), SpscObserveOut { full: None, link: None, empty: Some(empty_obs) })
    } else if raw == LINK {
        let tracked (next_parts, handoff, Ghost(meta)) = growing_read_link(
            gkey, parts, rl, rl_reader, before_rl_parts, before_rl,
            reader, rm, read, before, after@, raw,
        );
        assert forall |i: usize| i < slots.len() implies
            (#[trigger] handoff.points[i]).loc() == slots[i as int].link_location()
        by {
            assert(before_rl.key.cells[i as int] == slots[i as int].link_location());
        };
        (
            spsc_growing(gkey, next_parts),
            SpscObserveOut {
                full: None,
                link: Some(SpscLinkObserved {
                    handoff,
                    meta,
                    load: read,
                    before,
                    after: after@,
                    old_gen,
                    old_idx: idx,
                }),
                empty: None,
            },
        )
    } else {
        assert((gkey.payload)(raw));
        assert(raw == FULL);
        let ghost was_repub = reader@.republished;
        let ghost empty_stamp = before_rl.empties[idx];
        before_rl.slot_words(idx);
        let tracked (next_parts, rec, claim, Ghost(msg), Ghost(pt)) = growing_lend_front(
            gkey, parts, rl, rl_reader, before_rl_parts, before_rl,
            reader, rm, read, before, after@, raw,
        );
        let tracked pub_val = PublishedValue::unpack_recorded(slots, idx, rec, pt, msg);
        let tracked readable = pub_val.access(slot, pt, after);
        returned::expose_tagged_item(claim.record().payload);
        returned::expose_tagged_item(rec);
        if was_repub {
            assert((gkey.same_item)(claim.record().payload, rec));
        } else {
            assert(claim.record().payload == rec);
        }
        let tracked entry = ParkedFrontEntry {
            readable,
            claim,
            ticket,
            index: idx,
            point: pt,
            empty_stamp,
            message: msg,
            seen: after@,
            was_republished: was_repub,
        };
        prove_tagged_parked_front(slots, registry.id(), reader@.claim.unwrap(), after@, entry);
        (
            spsc_growing(gkey, next_parts),
            SpscObserveOut {
                full: Some(SpscHeldFront {
                    phantom: core::marker::PhantomData, front: entry, word_loan: None,
                }),
                link: None,
                empty: None,
            },
        )
    }
}

#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments, reason = "proof-only split helper for growing compact reobserve")]
pub(super) proof fn finish_compact_observe_growing_held<T: CompactPointer>(
    slot: &PointerSlot<T>,
    tracked shared: &SpscShared<PointerSlot<T>>,
    tracked registry: &SpscRegistry,
    slots: Seq<PointerSlot<T>>,
    idx: usize,
    ticket: int,
    loaded: *mut u8,
    read: LoadData,
    before: ThreadView,
    tracked after: ViewSeen,
    for_peek: bool,
    tracked parts: GrowingSpscParts<CompactRecord<T>, (), *mut u8>,
    tracked rl: Life<Option<CompactRecord<T>>, (), *mut u8>,
    tracked rl_reader: GhostVar<LifeReader<Option<CompactRecord<T>>, ()>>,
    before_rl_parts: LifeParts<Option<CompactRecord<T>>, (), *mut u8>,
    before_rl: Life<Option<CompactRecord<T>>, (), *mut u8>,
    tracked reader: &mut PhysicalReader,
    tracked rm: &mut SpscReaderToken<PointerSlot<T>>,
    tracked inst_loan: Option<SpscTicketInstance>,
    tracked hf: ParkedFrontEntry<CompactRead<T>, CompactRecord<T>, *mut u8>,
) -> (tracked out: (
    SpscParts<CompactRecord<T>, (), *mut u8>,
    SpscObserveOut<T, PointerSlot<T>>,
))
    requires
        !shared.is_bounded(),
        shared.spsc_key().registry() == Some(registry.id()),
        shared.growing_key().vacancy == ptr::null_mut::<u8>(),
        shared.growing_key().payload == PointerSlot::<T>::spsc_payload_word(),
        shared.growing_key().link == PointerSlot::<T>::spsc_link_word(),
        shared.growing_key().claim_history == PointerSlot::<T>::spsc_claim_history(),
        shared.growing_key().same_item == PointerSlot::<T>::spsc_same_item(),
        slots.len() == shared.spsc_key().slots(),
        0 < slots.len() <= usize::MAX,
        0 <= ticket,
        idx < slots.len(),
        idx as int == ticket % slots.len() as int,
        *slot == slots[idx as int],
        ticket == spsc_front_ticket(*old(reader)),
        old(reader).id() == shared.growing_key().reader,
        old(rm).id() == shared.growing_key().reader_meta,
        inst_loan == Some(old(rm)@.instance),
        old(reader)@.loan_floor matches Some((tag, _)) && tag == 0,
        old(reader)@.claimed(),
        !old(reader)@.republished && !old(reader)@.taken && !old(reader)@.parked && !old(reader)@.front_parked,
        before.contains(old(reader)@.seen),
        after@.contains(before),
        hf.ticket == ticket,
        hf.index == idx,
        crate::queues::chunk::compact_payload::physical::compact_parked_front_valid(
            slots, registry.id(), old(reader)@.claim.unwrap(), before, hf,
        ),
        !parts.lives.contains_key(old(rm)@.generation),
        Life::from_parts(before_rl_parts) == before_rl,
        rl == before_rl,
        rl.valid(),
        rl.loaned_word.is_none(),
        rl.key == old(rm)@.life_key,
        rl.key.empty == shared.growing_key().vacancy,
        rl.key.full == shared.growing_key().payload,
        rl.key.link == shared.growing_key().link,
        rl.key.cells == crate::queues::chunk::empty_slots::sealed::physical_cells(
            slots, |s: PointerSlot<T>| s.link_location(),
        ),
        rl.key.vacant == PointerSlot::<T>::spsc_vacant(slots),
        rl.key.records == PointerSlot::<T>::spsc_records(slots),
        rl.key.link_records == PointerSlot::<T>::spsc_link_records(slots),
        rl.instance == old(rm)@.instance,
        rl_reader.id() == rl.key.reader,
        rl_reader@ == rl.reader@,
        rl.consumed == ticket,
        rl.hold() is Loaned,
        old(reader)@.seen.contains(rl.floor),
        rl.points.contains_key(idx),
        rl.points[idx].loc() == rl.key.cells[idx as int],
        rl.key.index(ticket) == idx,
        (shared.growing_key().claim_history)(rl.points[idx]) == old(reader)@.claim.unwrap().history,
        growing_spsc_valid(shared.growing_key(), GrowingSpscParts {
            lives: parts.lives.insert(
                old(rm)@.generation,
                (before_rl_parts, (Ghost((old(rm)@.instance, old(rm)@.share_id, old(rm)@.marker_claim)), rl_reader)),
            ),
            ..parts
        }),
        read.order == Ordering::Acquire,
        load_acquire(rl.points[idx], before, after@, loaded, read.timestamp, read.message_view),
        old(rm)@.pending_handoff.is_none(),
        old(rm)@.taken_vacancy.is_none(),
    ensures
        SpscInterval::inv(shared.spsc_key(), out.0),
        spsc_observe_done(
            slot, shared, registry, *old(reader), *final(reader),
            Some(*old(rm)), Some(*final(rm)),
            Some(SpscHeldFront { phantom: core::marker::PhantomData, front: hf, word_loan: None }),
            before, after@, slots, for_peek,
            if loaded.addr() == 0 { EMPTY } else if loaded.addr() == crate::queues::queue_utils::LINK_ADDRESS { LINK } else { FULL },
            out.1,
        ),
{
    let ghost gkey = shared.growing_key();
    expose_compact_spsc_spec::<T>(slots);
    expose_compact_link_constants::<T>(PointerSlot::<T>::spsc_link_word());
    expose_compact_link_words(slot, PointerSlot::<T>::spsc_link_word());
    ThreadView::contains_trans(before, reader@.seen, rl.floor);
    growing_classify_front_acquire(&rl, before, after@, loaded, read);
    compact_parked_front_facts(
        slots, registry.id(), reader@.claim.unwrap(), before, hf,
    );
    let tracked next_parts = growing_reobserve_front(
        gkey, parts, rl, rl_reader, before_rl_parts, reader, rm,
    );
    assert(before_rl.points[idx] == hf.point);
    assert(loaded == hf.message.word);
    let tracked updated = ParkedFrontEntry {
        readable: hf.readable,
        claim: hf.claim,
        ticket: hf.ticket,
        index: hf.index,
        point: hf.point,
        empty_stamp: hf.empty_stamp,
        message: hf.message,
        seen: after@,
        was_republished: hf.was_republished,
    };
    hf.point.get_timestamp_monotonic(after@, before);
    ThreadView::contains_trans(after@, before, hf.seen);
    ThreadView::contains_trans(after@, hf.seen, hf.message.message);
    hf.point.covers_later(hf.message.stamp, hf.seen, after@);
    prove_compact_parked_front(slots, registry.id(), reader@.claim.unwrap(), after@, updated);
    let tracked (final_parts, wl) = if for_peek {
        let tracked (rest, wp) = growing_withdraw_front_word(
            gkey, next_parts, inst_loan.tracked_unwrap(), reader, rm,
        );
        assert(wp == updated.point);
        (rest, Some(SpscFrontWordLoan { bounded: None, growing: Some(wp) }))
    } else {
        (next_parts, None)
    };
    (
        spsc_growing(gkey, final_parts),
        SpscObserveOut {
            full: Some(SpscHeldFront {
                phantom: core::marker::PhantomData, front: updated, word_loan: wl,
            }),
            link: None,
            empty: None,
        },
    )
}

#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments, reason = "proof-only split helper for growing compact fresh observe")]
pub(super) proof fn finish_compact_observe_growing_fresh<T: CompactPointer>(
    slot: &PointerSlot<T>,
    tracked shared: &SpscShared<PointerSlot<T>>,
    tracked registry: &SpscRegistry,
    slots: Seq<PointerSlot<T>>,
    idx: usize,
    ticket: int,
    loaded: *mut u8,
    read: LoadData,
    before: ThreadView,
    tracked after: ViewSeen,
    for_peek: bool,
    tracked parts: GrowingSpscParts<CompactRecord<T>, (), *mut u8>,
    tracked rl: Life<Option<CompactRecord<T>>, (), *mut u8>,
    tracked rl_reader: GhostVar<LifeReader<Option<CompactRecord<T>>, ()>>,
    before_rl_parts: LifeParts<Option<CompactRecord<T>>, (), *mut u8>,
    before_rl: Life<Option<CompactRecord<T>>, (), *mut u8>,
    tracked reader: &mut PhysicalReader,
    tracked rm: &mut SpscReaderToken<PointerSlot<T>>,
    tracked inst_loan: Option<SpscTicketInstance>,
) -> (tracked out: (
    SpscParts<CompactRecord<T>, (), *mut u8>,
    SpscObserveOut<T, PointerSlot<T>>,
))
    requires
        !shared.is_bounded(),
        shared.spsc_key().registry() == Some(registry.id()),
        shared.growing_key().vacancy == ptr::null_mut::<u8>(),
        shared.growing_key().payload == PointerSlot::<T>::spsc_payload_word(),
        shared.growing_key().link == PointerSlot::<T>::spsc_link_word(),
        shared.growing_key().claim_history == PointerSlot::<T>::spsc_claim_history(),
        shared.growing_key().same_item == PointerSlot::<T>::spsc_same_item(),
        slots.len() == shared.spsc_key().slots(),
        0 < slots.len() <= usize::MAX,
        0 <= ticket,
        idx < slots.len(),
        idx as int == ticket % slots.len() as int,
        *slot == slots[idx as int],
        ticket == spsc_front_ticket(*old(reader)),
        old(reader).id() == shared.growing_key().reader,
        old(rm).id() == shared.growing_key().reader_meta,
        inst_loan == Some(old(rm)@.instance),
        old(reader)@.loan_floor matches Some((tag, _)) && tag == 0,
        !old(reader)@.claimed() && !old(reader)@.taken && !old(reader)@.parked && !old(reader)@.front_parked,
        before.contains(old(reader)@.seen),
        after@.contains(before),
        !parts.lives.contains_key(old(rm)@.generation),
        Life::from_parts(before_rl_parts) == before_rl,
        rl == before_rl,
        rl.valid(),
        rl.loaned_word.is_none(),
        rl.key == old(rm)@.life_key,
        rl.key.empty == shared.growing_key().vacancy,
        rl.key.full == shared.growing_key().payload,
        rl.key.link == shared.growing_key().link,
        rl.key.cells == crate::queues::chunk::empty_slots::sealed::physical_cells(
            slots, |s: PointerSlot<T>| s.link_location(),
        ),
        rl.key.vacant == PointerSlot::<T>::spsc_vacant(slots),
        rl.key.records == PointerSlot::<T>::spsc_records(slots),
        rl.key.link_records == PointerSlot::<T>::spsc_link_records(slots),
        rl.instance == old(rm)@.instance,
        rl_reader.id() == rl.key.reader,
        rl_reader@ == rl.reader@,
        rl.consumed == ticket,
        rl.hold() is Free,
        rl.frozen matches Some(fr) ==> rl.key.first < fr,
        old(reader)@.seen.contains(rl.floor),
        rl.points.contains_key(idx),
        rl.points[idx].loc() == rl.key.cells[idx as int],
        rl.key.index(ticket) == idx,
        growing_spsc_valid(shared.growing_key(), GrowingSpscParts {
            lives: parts.lives.insert(
                old(rm)@.generation,
                (before_rl_parts, (Ghost((old(rm)@.instance, old(rm)@.share_id, old(rm)@.marker_claim)), rl_reader)),
            ),
            ..parts
        }),
        read.order == Ordering::Acquire,
        load_acquire(rl.points[idx], before, after@, loaded, read.timestamp, read.message_view),
        old(rm)@.pending_handoff.is_none(),
        old(rm)@.taken_vacancy.is_none(),
    ensures
        SpscInterval::inv(shared.spsc_key(), out.0),
        spsc_observe_done(
            slot, shared, registry, *old(reader), *final(reader),
            Some(*old(rm)), Some(*final(rm)),
            None,
            before, after@, slots, for_peek,
            if loaded.addr() == 0 { EMPTY } else if loaded.addr() == crate::queues::queue_utils::LINK_ADDRESS { LINK } else { FULL },
            out.1,
        ),
{
    let ghost gkey = shared.growing_key();
    let ghost old_gen = rm@.generation;
    expose_compact_spsc_spec::<T>(slots);
    expose_compact_link_constants::<T>(PointerSlot::<T>::spsc_link_word());
    expose_compact_link_words(slot, PointerSlot::<T>::spsc_link_word());
    ThreadView::contains_trans(before, reader@.seen, rl.floor);
    growing_classify_front_acquire(&rl, before, after@, loaded, read);
    if loaded.addr() == 0 {
        assert(loaded == gkey.vacancy || (gkey.payload)(loaded) || loaded == gkey.link);
        assert(!((gkey.payload)(loaded)));
        assert(gkey.link.addr() == crate::queues::queue_utils::LINK_ADDRESS);
        assert(loaded != gkey.link);
        assert(loaded == ptr::null_mut::<u8>());
        let tracked (next_parts, empty_obs) = growing_poll_empty(
            gkey, parts, rl, rl_reader, before_rl_parts, registry, reader, rm, read, before, after@, loaded,
        );
        (spsc_growing(gkey, next_parts), SpscObserveOut { full: None, link: None, empty: Some(empty_obs) })
    } else if loaded.addr() == crate::queues::queue_utils::LINK_ADDRESS {
        assert(loaded == gkey.vacancy || (gkey.payload)(loaded) || loaded == gkey.link);
        assert(!((gkey.payload)(loaded)));
        assert(gkey.vacancy.addr() == 0);
        assert(loaded != gkey.vacancy);
        assert(loaded == PointerSlot::<T>::spsc_link_word());
        let tracked (next_parts, handoff, Ghost(meta)) = growing_read_link(
            gkey, parts, rl, rl_reader, before_rl_parts, before_rl,
            reader, rm, read, before, after@, loaded,
        );
        assert forall |i: usize| i < slots.len() implies
            (#[trigger] handoff.points[i]).loc() == slots[i as int].link_location()
        by {
            assert(before_rl.key.cells[i as int] == slots[i as int].link_location());
        };
        (
            spsc_growing(gkey, next_parts),
            SpscObserveOut {
                full: None,
                link: Some(SpscLinkObserved {
                    handoff,
                    meta,
                    load: read,
                    before,
                    after: after@,
                    old_gen,
                    old_idx: idx,
                }),
                empty: None,
            },
        )
    } else {
        assert((gkey.payload)(loaded));
        let ghost was_repub = reader@.republished;
        let ghost empty_stamp = before_rl.empties[idx];
        before_rl.slot_words(idx);
        let tracked (next_parts, rec, claim, Ghost(msg), Ghost(pt)) = growing_lend_front(
            gkey, parts, rl, rl_reader, before_rl_parts, before_rl,
            reader, rm, read, before, after@, loaded,
        );
        assert(before_rl.key.index(ticket) == idx);
        visible_front(
            pt, empty_stamp, before_rl.key.empty, msg, before_rl.floor, after@,
        );
        let tracked pub_val = CompactPublication::unpack_recorded(slots, idx, rec, pt, msg);
        let tracked readable = pub_val.access(slot, pt, after);
        returned::expose_compact_item(claim.record().payload);
        returned::expose_compact_item(rec);
        if was_repub {
            assert((gkey.same_item)(claim.record().payload, rec));
        } else {
            assert(claim.record().payload == rec);
        }
        let tracked entry = ParkedFrontEntry {
            readable,
            claim,
            ticket,
            index: idx,
            point: pt,
            empty_stamp,
            message: msg,
            seen: after@,
            was_republished: was_repub,
        };
        prove_compact_parked_front(slots, registry.id(), reader@.claim.unwrap(), after@, entry);
        let tracked (final_parts, wl) = if for_peek {
            let tracked (rest, wp) = growing_withdraw_front_word(
                gkey, next_parts, inst_loan.tracked_unwrap(), reader, rm,
            );
            assert(wp == entry.point);
            (rest, Some(SpscFrontWordLoan { bounded: None, growing: Some(wp) }))
        } else {
            (next_parts, None)
        };
        (
            spsc_growing(gkey, final_parts),
            SpscObserveOut {
                full: Some(SpscHeldFront {
                    phantom: core::marker::PhantomData, front: entry, word_loan: wl,
                }),
                link: None,
                empty: None,
            },
        )
    }
}

} // verus!

verus! {

impl<T> SpscConsumerProof<T> for TaggedSlot<T> {
    open spec fn spsc_needs_word_loan() -> bool { false }

    proof fn claim_history_injective(a: AtomicPointsTo<u8>, b: AtomicPointsTo<u8>) {
        expose_tagged_spsc_spec::<T>(Seq::empty());
    }

    closed spec fn front_readable_matches_record(
        slot: &Self,
        readable: ReadableValue<T>,
        point: AtomicPointsTo<u8>,
        msg: FrontMessage<u8>,
        item: T,
    ) -> bool {
        &&& readable.matches(slot, point)
        &&& readable.matches_slot(slot)
        &&& readable.item() == item
        &&& readable.receipt().timestamp == msg.stamp
        &&& readable.receipt().message_view == msg.message
    }

    closed spec fn front_readable_from_record(
        slot: &Self,
        readable: ReadableValue<T>,
        rec: TaggedRecord<T>,
    ) -> bool {
        readable.matches_parts(slot, rec)
    }

    proof fn front_readable_rebind_point(
        slot: &Self,
        slots: Seq<Self>,
        index: usize,
        readable: ReadableValue<T>,
        rec: TaggedRecord<T>,
        point: AtomicPointsTo<u8>,
        msg: FrontMessage<u8>,
    ) {
        expose_tagged_spsc_spec::<T>(slots);
        returned::expose_tagged_item(rec);
        readable.rebind_from_parts(slots, index, rec, point, msg);
    }

    proof fn record_determines_message(
        slots: Seq<Self>,
        index: usize,
        rec: TaggedRecord<T>,
        pt1: AtomicPointsTo<u8>,
        msg1: FrontMessage<u8>,
        pt2: AtomicPointsTo<u8>,
        msg2: FrontMessage<u8>,
    ) {
        expose_tagged_spsc_spec::<T>(slots);
        super::tagged_payload::physical::tagged_records_message(slots, index, rec, pt1, msg1);
        super::tagged_payload::physical::tagged_records_message(slots, index, rec, pt2, msg2);
    }

    proof fn front_readable_matches_implies_valid(
        slot: &Self,
        readable: ReadableValue<T>,
        point: AtomicPointsTo<u8>,
        msg: FrontMessage<u8>,
        item: T,
        word_loan: Option<AtomicPointsTo<u8>>,
        view: ThreadView,
    ) {
        expose_tagged_spsc_spec::<T>(Seq::empty());
        assert(Self::front_readable_matches_record(slot, readable, point, msg, item));
        assert(readable.matches_slot(slot));
        assert(Self::front_readable_valid(slot, readable, word_loan, view));
    }

    proof fn accepts_implies_spsc_key(
        key: crate::queues::verus::growing_physical::life::LifeKey<
            Self::Record, Self::Vacancy, Self::MarkerWord,
        >,
        slots: Seq<Self>,
    ) {
        returned::expose_tagged_accepts::<T>(key, slots);
        expose_tagged_spsc_spec::<T>(slots);
        expose_tagged_link_constants::<T>(FULL);
        assert forall |w: u8| #[trigger] (key.full)(w) implies Self::is_payload_word(w) by {
            assert(w == FULL);
            crate::queues::chunk::link_clear::expose_tagged_link_spec::<T>(w);
        };
    }

    closed spec fn front_readable_valid(
        slot: &Self,
        readable: ReadableValue<T>,
        _word_loan: Option<AtomicPointsTo<u8>>,
        _view: ThreadView,
    ) -> bool {
        readable.matches_slot(slot)
    }

    proof fn front_readable_valid_later(
        _slot: &Self,
        _readable: ReadableValue<T>,
        _word_loan: Option<AtomicPointsTo<u8>>,
        _earlier: ThreadView,
        _later: ThreadView,
    ) {}

    proof fn mp_rest_to_but(
        slots: Seq<Self>,
        index: usize,
        tracked rest: Map<usize, TaggedVacancy<T>>,
        tracked points: Map<usize, AtomicPointsTo<u8>>,
        empties: Map<usize, nat>,
        floor: ThreadView,
        tracked seen: ViewSeen,
    ) -> (tracked init: Self::Initialization) {
        expose_tagged_spsc_spec::<T>(slots);
        expose_tagged_link_constants::<T>(EMPTY);
        assert forall |i: usize| i < slots.len() implies #[trigger] slots[i as int].link_location() == slots[i as int].state.loc() by {
            expose_tagged_link_words(&slots[i as int], EMPTY);
        };
        let tracked init = tagged_mp_rest_to_but(slots, index, rest, points, empties, floor, seen);
        tagged_vacancy_but_matches(slots, init, index, arbitrary());
        init
    }

    proof fn restore_held_word_spsc(
        tracked shared: &SpscShared<Self>,
        tracked reader: &mut PhysicalReader,
        tracked rmeta: Option<&SpscReaderToken<Self>>,
        tracked instance: Option<SpscTicketInstance>,
        tracked held: &mut SpscHeldFront<T, Self>,
        tracked credit: OpenInvariantCredit,
    ) {
        expose_tagged_spsc_spec::<T>(Seq::empty());
        if held.word_loan.is_some() {
            let tracked wl = held.word_loan.tracked_take();
            if wl.bounded.is_some() {
                let tracked loan = wl.bounded.tracked_unwrap();
                restore_current(shared, credit, reader, loan);
            } else {
                let tracked point = wl.growing.tracked_unwrap();
                let ghost skey = shared.spsc_key();
                let ghost gkey = shared.growing_key();
                let tracked rm = rmeta.tracked_unwrap();
                let tracked inst = instance.tracked_unwrap();
                open_atomic_invariant_in_proof!(credit => shared.objective().inner() => spsc => {
                    let tracked parts = spsc_into_growing(spsc, skey);
                    let tracked next = growing_restore_front_word(gkey, parts, inst, reader, rm, point);
                    spsc = spsc_growing(gkey, next);
                });
            }
        }
    }

    proof fn retire_spsc_transfer(
        tracked shared: &SpscShared<Self>,
        tracked _registry: &SpscRegistry,
        tracked reader: &mut PhysicalReader,
        tracked rmeta: &mut Option<SpscReaderToken<Self>>,
        tracked instance: Option<SpscTicketInstance>,
        tracked taken: SpscTakenSlot<T, Self>,
        tracked credit: OpenInvariantCredit,
        slots: Seq<Self>,
        _view: ThreadView,
    ) -> (tracked claim: SpscClaimed<Self>) {
        expose_tagged_spsc_spec::<T>(slots);
        let tracked SpscTakenSlot { vacancy, claim, .. } = taken;
        let ghost skey = shared.spsc_key();
        open_atomic_invariant_in_proof!(credit => shared.objective().inner() => spsc => {
            if shared.is_bounded() {
                let ghost bkey = shared.constant();
                let tracked live = spsc_into_bounded(spsc, skey);
                crate::queues::verus::bounded_physical::live::live_parts_valid(bkey, live);
                crate::queues::verus::bounded_physical::physical_parts_valid(bkey, live.0);
                live.0.1.1.1.0.0.agree(reader);
                let ghost idx = bkey.index(reader@.ticket - 1);
                let ghost cell_view = live.0.1.0[idx].1@.1;
                assert(cell_view == reader@.seen) by {
                    let win = crate::queues::verus::bounded_spsc::Window::from_parts(live.0.0);
                    assert(win.taken matches Some(ret) && ret.seen == cell_view && reader@.seen == ret.seen);
                };
                super::tagged_allocation::tagged_vacancy_later(slots, idx, vacancy, taken.seen, cell_view);
                let tracked next = retire_taken_live_spsc(bkey, live, reader, vacancy);
                spsc = spsc_bounded(bkey, next);
            } else {
                let ghost gkey = shared.growing_key();
                let tracked parts = spsc_into_growing(spsc, skey);
                let tracked rm = rmeta.tracked_borrow_mut();
                let tracked next = growing_retire_front(
                    gkey, parts, instance.tracked_unwrap(), reader, rm, vacancy,
                );
                spsc = spsc_growing(gkey, next);
            }
        });
        claim
    }

    proof fn spsc_handoff_to_retirement(
        slots: Seq<Self>,
        index: usize,
        tracked handoff: Handoff<Option<TaggedRecord<T>>, TaggedVacancy<T>, u8>,
        tracked link_vac: TaggedVacancy<T>,
        tracked seen: ViewSeen,
    ) -> (tracked out: (Self::Initialization, Self::LinkCell, AtomicPointsTo<u8>)) {
        expose_tagged_spsc_spec::<T>(slots);
        expose_tagged_link_constants::<T>(EMPTY);
        assert forall |i: usize| i < slots.len() implies #[trigger] slots[i as int].link_location() == slots[i as int].state.loc() by {
            expose_tagged_link_words(&slots[i as int], EMPTY);
        };
        let tracked (init, cell, tag) = tagged_handoff_to_but(slots, index, handoff, link_vac, seen);
        tagged_vacancy_but_matches(slots, init, index, cell);
        (init, cell, tag)
    }

    proof fn spsc_parked_front_claim_facts(
        slots: Seq<Self>,
        registry: InstanceId,
        fc: crate::queues::consumer_reader::FrontClaim,
        pv: ThreadView,
        entry: crate::queues::verus::spsc_front_park::ParkedFrontEntry<
            Self::FrontReadable,
            Self::Record,
            Self::MarkerWord,
        >,
    ) {
        expose_tagged_spsc_spec::<T>(slots);
        tagged_parked_front_facts(slots, registry, fc, pv, entry);
        entry.readable.expose_matches_slot(&slots[entry.index as int], entry.point);
        returned::expose_tagged_item(entry.claim.record().payload);
        entry.point.get_timestamp_monotonic(pv, entry.seen);
        ThreadView::contains_trans(pv, entry.seen, entry.message.message);
    }

    proof fn resume_legacy_parking_spsc(
        tracked protocol: &Self::BoundedProtocol,
        _flag: Loc,
        tracked _credit: OpenInvariantCredit,
        tracked _reader: &PhysicalReader,
        tracked _receipt: &mut ParkingReceipt,
        tracked _view: ViewSeen,
        _slots: Seq<Self>,
        _key: crate::queues::verus::bounded_spsc::BoundedKey,
        _namespace: int,
        _writer: Loc,
        _initial: ThreadView,
    ) -> (tracked held: SpscHeldFront<T, Self>) {
        super::empty_slots::tagged_parking_none(*protocol);
        assert(false);
        proof_from_false()
    }
}

impl<T: CompactPointer> SpscConsumerProof<T> for PointerSlot<T> {
    open spec fn spsc_needs_word_loan() -> bool { true }

    proof fn claim_history_injective(a: AtomicPointsTo<*mut u8>, b: AtomicPointsTo<*mut u8>) {
        expose_compact_spsc_spec::<T>(Seq::empty());
    }

    closed spec fn front_readable_matches_record(
        slot: &Self,
        readable: CompactRead<T>,
        point: AtomicPointsTo<*mut u8>,
        msg: FrontMessage<*mut u8>,
        item: T,
    ) -> bool {
        &&& readable.matches(slot, point)
        &&& readable.item() == item
        &&& readable.raw() == msg.word
        &&& readable.stamp() == msg.stamp
        &&& readable.required_view() == msg.message
    }

    closed spec fn front_readable_from_record(
        slot: &Self,
        readable: CompactRead<T>,
        rec: CompactRecord<T>,
    ) -> bool {
        readable.matches_parts(slot, rec)
    }

    proof fn front_readable_rebind_point(
        slot: &Self,
        slots: Seq<Self>,
        index: usize,
        readable: CompactRead<T>,
        rec: CompactRecord<T>,
        point: AtomicPointsTo<*mut u8>,
        msg: FrontMessage<*mut u8>,
    ) {
        expose_compact_spsc_spec::<T>(slots);
        returned::expose_compact_item(rec);
        readable.rebind_from_parts(slots, index, rec, point, msg);
    }

    proof fn record_determines_message(
        slots: Seq<Self>,
        index: usize,
        rec: CompactRecord<T>,
        pt1: AtomicPointsTo<*mut u8>,
        msg1: FrontMessage<*mut u8>,
        pt2: AtomicPointsTo<*mut u8>,
        msg2: FrontMessage<*mut u8>,
    ) {
        expose_compact_spsc_spec::<T>(slots);
        CompactPublication::<T>::records_message(slots, index, rec, pt1, msg1);
        CompactPublication::<T>::records_message(slots, index, rec, pt2, msg2);
    }

    proof fn front_readable_matches_implies_valid(
        slot: &Self,
        readable: CompactRead<T>,
        point: AtomicPointsTo<*mut u8>,
        msg: FrontMessage<*mut u8>,
        item: T,
        word_loan: Option<AtomicPointsTo<*mut u8>>,
        view: ThreadView,
    ) {
        expose_compact_spsc_spec::<T>(Seq::empty());
        assert(Self::front_readable_matches_record(slot, readable, point, msg, item));
        assert(Self::spsc_needs_word_loan());
        assert(word_loan == Some(point));
        assert(Self::front_readable_valid(slot, readable, word_loan, view));
    }

    proof fn accepts_implies_spsc_key(
        key: crate::queues::verus::growing_physical::life::LifeKey<
            Self::Record, Self::Vacancy, Self::MarkerWord,
        >,
        slots: Seq<Self>,
    ) {
        returned::expose_compact_accepts::<T>(key, slots);
        expose_compact_spsc_spec::<T>(slots);
        expose_compact_link_constants::<T>(ptr::null_mut());
        assert forall |w: *mut u8| #[trigger] (key.full)(w) implies Self::is_payload_word(w) by {
            crate::queues::chunk::link_clear::expose_compact_link_spec::<T>(w);
        };
    }

    closed spec fn front_readable_valid(
        slot: &Self,
        readable: CompactRead<T>,
        word_loan: Option<AtomicPointsTo<*mut u8>>,
        view: ThreadView,
    ) -> bool {
        &&& word_loan matches Some(pt)
        &&& readable.matches(slot, pt)
        &&& sees_latest(pt, view, readable.stamp())
        &&& pt.covers_messages(readable.stamp(), view)
        &&& view.contains(readable.required_view())
    }

    proof fn front_readable_valid_later(
        slot: &Self,
        readable: CompactRead<T>,
        word_loan: Option<AtomicPointsTo<*mut u8>>,
        earlier: ThreadView,
        later: ThreadView,
    ) {
        let pt = word_loan.unwrap();
        pt.get_timestamp_monotonic(later, earlier);
        pt.covers_later(readable.stamp(), earlier, later);
        ThreadView::contains_trans(later, earlier, readable.required_view());
    }

    proof fn mp_rest_to_but(
        slots: Seq<Self>,
        index: usize,
        tracked _rest: Map<usize, ()>,
        tracked points: Map<usize, AtomicPointsTo<*mut u8>>,
        empties: Map<usize, nat>,
        floor: ThreadView,
        tracked seen: ViewSeen,
    ) -> (tracked init: Self::Initialization) {
        expose_compact_spsc_spec::<T>(slots);
        expose_compact_link_constants::<T>(ptr::null_mut());
        assert forall |i: usize| i < slots.len() implies #[trigger] slots[i as int].link_location() == slots[i as int].ptr.loc() by {
            expose_compact_link_words(&slots[i as int], ptr::null_mut());
        };
        let tracked init = compact_mp_rest_to_but(slots, index, points, empties, floor, seen);
        compact_vacancy_but_matches(slots, init, index);
        init
    }

    proof fn restore_held_word_spsc(
        tracked shared: &SpscShared<Self>,
        tracked reader: &mut PhysicalReader,
        tracked rmeta: Option<&SpscReaderToken<Self>>,
        tracked instance: Option<SpscTicketInstance>,
        tracked held: &mut SpscHeldFront<T, Self>,
        tracked credit: OpenInvariantCredit,
    ) {
        expose_compact_spsc_spec::<T>(Seq::empty());
        if held.word_loan.is_some() {
            let tracked wl = held.word_loan.tracked_take();
            if wl.bounded.is_some() {
                let tracked loan = wl.bounded.tracked_unwrap();
                restore_current(shared, credit, reader, loan);
            } else {
                let tracked point = wl.growing.tracked_unwrap();
                let ghost skey = shared.spsc_key();
                let ghost gkey = shared.growing_key();
                let tracked rm = rmeta.tracked_unwrap();
                let tracked inst = instance.tracked_unwrap();
                open_atomic_invariant_in_proof!(credit => shared.objective().inner() => spsc => {
                    let tracked parts = spsc_into_growing(spsc, skey);
                    let tracked next = growing_restore_front_word(gkey, parts, inst, reader, rm, point);
                    spsc = spsc_growing(gkey, next);
                });
            }
        }
    }

    proof fn retire_spsc_transfer(
        tracked shared: &SpscShared<Self>,
        tracked _registry: &SpscRegistry,
        tracked reader: &mut PhysicalReader,
        tracked rmeta: &mut Option<SpscReaderToken<Self>>,
        tracked instance: Option<SpscTicketInstance>,
        tracked taken: SpscTakenSlot<T, Self>,
        tracked credit: OpenInvariantCredit,
        slots: Seq<Self>,
        _view: ThreadView,
    ) -> (tracked claim: SpscClaimed<Self>) {
        expose_compact_spsc_spec::<T>(slots);
        let tracked SpscTakenSlot { vacancy, claim, .. } = taken;
        let ghost skey = shared.spsc_key();
        open_atomic_invariant_in_proof!(credit => shared.objective().inner() => spsc => {
            if shared.is_bounded() {
                let ghost bkey = shared.constant();
                let tracked live = spsc_into_bounded(spsc, skey);
                let tracked next = retire_taken_live_spsc(bkey, live, reader, vacancy);
                spsc = spsc_bounded(bkey, next);
            } else {
                let ghost gkey = shared.growing_key();
                let tracked parts = spsc_into_growing(spsc, skey);
                let tracked rm = rmeta.tracked_borrow_mut();
                let tracked next = growing_retire_front(
                    gkey, parts, instance.tracked_unwrap(), reader, rm, vacancy,
                );
                spsc = spsc_growing(gkey, next);
            }
        });
        claim
    }

    proof fn spsc_handoff_to_retirement(
        slots: Seq<Self>,
        index: usize,
        tracked handoff: Handoff<Option<CompactRecord<T>>, (), *mut u8>,
        tracked _link_vac: (),
        tracked seen: ViewSeen,
    ) -> (tracked out: (Self::Initialization, Self::LinkCell, AtomicPointsTo<*mut u8>)) {
        expose_compact_spsc_spec::<T>(slots);
        expose_compact_link_constants::<T>(ptr::null_mut());
        assert forall |i: usize| i < slots.len() implies #[trigger] slots[i as int].link_location() == slots[i as int].ptr.loc() by {
            expose_compact_link_words(&slots[i as int], ptr::null_mut());
        };
        let tracked (init, cell, tag) = compact_handoff_to_but(slots, index, handoff, seen);
        compact_vacancy_but_matches(slots, init, index);
        (init, cell, tag)
    }

    proof fn spsc_parked_front_claim_facts(
        slots: Seq<Self>,
        registry: InstanceId,
        fc: crate::queues::consumer_reader::FrontClaim,
        pv: ThreadView,
        entry: crate::queues::verus::spsc_front_park::ParkedFrontEntry<
            Self::FrontReadable,
            Self::Record,
            Self::MarkerWord,
        >,
    ) {
        expose_compact_spsc_spec::<T>(slots);
        compact_parked_front_facts(slots, registry, fc, pv, entry);
        entry.point.covers_later(entry.message.stamp, entry.seen, pv);
        returned::expose_compact_item(entry.claim.record().payload);
        entry.point.get_timestamp_monotonic(pv, entry.seen);
        ThreadView::contains_trans(pv, entry.seen, entry.message.message);
    }

    proof fn resume_legacy_parking_spsc(
        tracked protocol: &Self::BoundedProtocol,
        flag: Loc,
        tracked credit: OpenInvariantCredit,
        tracked reader: &PhysicalReader,
        tracked receipt: &mut ParkingReceipt,
        tracked view: ViewSeen,
        slots: Seq<Self>,
        key: crate::queues::verus::bounded_spsc::BoundedKey,
        namespace: int,
        writer: Loc,
        initial: ThreadView,
    ) -> (tracked held: SpscHeldFront<T, Self>) {
        expose_compact_spsc_spec::<T>(slots);
        super::empty_slots::compact_bounded_slots_match(
            *protocol, slots, key, namespace, reader.id(), writer, initial,
        );
        super::empty_slots::expose_compact_protocol_registry(*protocol);
        super::empty_slots::compact_parking_matches(*protocol);
        let tracked restored = ParkedCompactFront::retire_current_physical(
            protocol, flag, credit, reader, receipt, view,
        );
        let tracked front = restored.into_spsc_held_front(slots, protocol, *reader, view@);
        SpscHeldFront { phantom: core::marker::PhantomData, front, word_loan: None }
    }
}

pub(in crate::queues::chunk) proof fn expose_tagged_front_readable<T>(
    slot: &TaggedSlot<T>,
    readable: ReadableValue<T>,
    rec: Option<TaggedRecord<T>>,
    point: AtomicPointsTo<u8>,
    msg: FrontMessage<u8>,
    item: T,
    word_loan: Option<AtomicPointsTo<u8>>,
    view: ThreadView,
)
    ensures
        TaggedSlot::<T>::front_readable_matches_record(slot, readable, point, msg, item) == (
            readable.matches(slot, point)
            && readable.matches_slot(slot)
            && readable.item() == item
            && readable.receipt().timestamp == msg.stamp
            && readable.receipt().message_view == msg.message
        ),
        rec matches Some(r) ==>
            TaggedSlot::<T>::front_readable_from_record(slot, readable, r) == readable.matches_parts(slot, r),
        TaggedSlot::<T>::front_readable_valid(slot, readable, word_loan, view) == readable.matches_slot(slot),
{}

pub(in crate::queues::chunk) proof fn expose_compact_front_readable<T: CompactPointer>(
    slot: &PointerSlot<T>,
    readable: CompactRead<T>,
    rec: Option<CompactRecord<T>>,
    point: AtomicPointsTo<*mut u8>,
    msg: FrontMessage<*mut u8>,
    item: T,
    word_loan: Option<AtomicPointsTo<*mut u8>>,
    view: ThreadView,
)
    ensures
        PointerSlot::<T>::front_readable_matches_record(slot, readable, point, msg, item) == (
            readable.matches(slot, point)
            && readable.item() == item
            && readable.raw() == msg.word
            && readable.stamp() == msg.stamp
            && readable.required_view() == msg.message
        ),
        rec matches Some(r) ==>
            PointerSlot::<T>::front_readable_from_record(slot, readable, r) == readable.matches_parts(slot, r),
        PointerSlot::<T>::front_readable_valid(slot, readable, word_loan, view) == (
            word_loan matches Some(pt)
            && readable.matches(slot, pt)
            && sees_latest(pt, view, readable.stamp())
            && pt.covers_messages(readable.stamp(), view)
            && view.contains(readable.required_view())
        ),
{}

} // verus!

#[verus_verify]
impl<T> SpscConsumerOps<T> for TaggedSlot<T> {
    #[inline(always)]
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        reason = "ghost witnesses erase from native Rust"
    )]
    #[verus_verify(spinoff_prover)]
    unsafe fn observe_spsc(
        &self,
        _shared: Tracked<&SpscShared<Self>>,
        _registry: Tracked<&SpscRegistry>,
        _reader: Tracked<&mut PhysicalReader>,
        _rmeta: Tracked<&mut Option<SpscReaderToken<Self>>>,
        _instance: Tracked<Option<SpscTicketInstance>>,
        _held: Tracked<Option<SpscHeldFront<T, Self>>>,
        _view: Tracked<&mut ViewSeen>,
        _slots: Ghost<Seq<Self>>,
        _for_peek: Ghost<bool>,
    ) -> (u8, Tracked<SpscObserveOut<T, Self>>) {
        proof_decl! {
            let tracked shared = _shared.get();
            let tracked registry = _registry.get();
            let tracked reader = _reader.get();
            let tracked rmeta = _rmeta.get();
            let tracked instance = _instance.get();
            let tracked mut held = _held.get();
            let tracked view = _view.get();
            let tracked (held_opt, wl_opt) = if held.is_some() {
                let tracked SpscHeldFront { phantom: _, front, word_loan } = held.tracked_unwrap();
                (Some(front), word_loan)
            } else {
                (None, None)
            };
            let ghost inst_ghost = instance;
            let ghost rmeta_ghost = if rmeta.is_some() { Some(rmeta.unwrap()@) } else { None };
            let ghost slots = _slots@;
            expose_tagged_spsc_spec::<T>(slots);
            if let Some(hf) = &held_opt {
                tagged_parked_front_facts(slots, registry.id(), reader@.claim.unwrap(), view@, *hf);
            }
            let ghost ticket = spsc_front_ticket(*reader);
            let ghost idx = (ticket % (slots.len() as int)) as usize;
            let ghost old_gen = match rmeta_ghost { Some(rm) => rm.generation, None => 0nat };
            expose_tagged_link_constants::<T>(LINK);
            expose_tagged_link_words(self, LINK);
            self.bounded_word_is_tag();
            assert(self.state.loc() == slots[idx as int].link_location());
            assert(self.state.loc() == slots[idx as int].bounded_word());
            let tracked mut out_obs;
        }
        let state;
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let ghost before = view@;
                let ghost skey = shared.spsc_key();
                let tracked ctx = open_spsc_read(
                    skey, spsc, reader,
                    match &*rmeta { Some(rm) => Some(rm), None => None },
                    instance, wl_opt, Self::spsc_claim_history(),
                );
                let tracked point = borrow_spsc_read_point(skey, &ctx, reader, rmeta_ghost, inst_ghost);
                let (raw, Ghost(read)) = self.state.atomic.load(
                    Ordering::Acquire, Tracked(&mut *view), Tracked(point),
                );
                state = raw;
                proof {
                    let ghost pt_val = *point;
                    if ctx.bounded.is_some() {
                        let tracked live = ctx.bounded.tracked_unwrap();
                        let ghost bkey = shared.constant();
                        if held_opt.is_some() {
                            let tracked hf = held_opt.tracked_unwrap();
                            tagged_parked_front_facts(
                                slots, registry.id(), reader@.claim.unwrap(), before, hf,
                            );
                            assert(pt_val == hf.point);
                            pt_val.get_timestamp_monotonic(before, hf.seen);
                            assert(read.timestamp == hf.message.stamp);
                            assert(raw == FULL);
                            let tracked updated = ParkedFrontEntry {
                                readable: hf.readable,
                                claim: hf.claim,
                                ticket: hf.ticket,
                                index: hf.index,
                                point: hf.point,
                                empty_stamp: hf.empty_stamp,
                                message: hf.message,
                                seen: view@,
                                was_republished: hf.was_republished,
                            };
                            pt_val.get_timestamp_monotonic(view@, before);
                            ThreadView::contains_trans(view@, before, hf.seen);
                            ThreadView::contains_trans(view@, hf.seen, hf.message.message);
                            prove_tagged_parked_front(slots, registry.id(), reader@.claim.unwrap(), view@, updated);
                            out_obs = SpscObserveOut {
                                full: Some(SpscHeldFront {
                                    phantom: core::marker::PhantomData, front: updated, word_loan: None,
                                }),
                                link: None,
                                empty: None,
                            };
                            spsc = spsc_bounded(bkey, live);
                        } else {
                            let ghost was_repub = reader@.republished;
                            let tracked (next_live, rec_opt, Ghost(front_read), claim_opt, empty_opt) =
                                receive_live_spsc(bkey, live, registry, reader, before, view@, raw, read);
                            spsc = spsc_bounded(bkey, next_live);
                            if raw == EMPTY {
                                assert(rec_opt.is_none());
                                out_obs = SpscObserveOut { full: None, link: None, empty: empty_opt };
                            } else {
                                assert(raw == FULL);
                                let tracked rec = rec_opt.tracked_unwrap();
                                let tracked claim = claim_opt.tracked_unwrap();
                                let ghost msg = front_read.publication.unwrap();
                                let tracked pub_val = PublishedValue::unpack_recorded(slots, idx, rec, front_read.point, msg);
                                let tracked readable = pub_val.access(self, front_read.point, *view);
                                returned::expose_tagged_item(claim.record().payload);
                                returned::expose_tagged_item(rec);
                                if was_repub {
                                    assert((bkey.same_item)(claim.record().payload, rec));
                                } else {
                                    assert(claim.record().payload == rec);
                                }
                                front_read.point.get_timestamp_monotonic(view@, before);
                                let tracked entry = ParkedFrontEntry {
                                    readable,
                                    claim,
                                    ticket,
                                    index: idx,
                                    point: front_read.point,
                                    empty_stamp: front_read.empty,
                                    message: msg,
                                    seen: view@,
                                    was_republished: was_repub,
                                };
                                prove_tagged_parked_front(slots, registry.id(), reader@.claim.unwrap(), view@, entry);
                                out_obs = SpscObserveOut {
                                    full: Some(SpscHeldFront {
                                        phantom: core::marker::PhantomData, front: entry, word_loan: None,
                                    }),
                                    link: None,
                                    empty: None,
                                };
                            }
                        }
                    } else {
                        let tracked (parts, rl, rl_reader, before_rl_parts, before_rl) = ctx.growing.tracked_unwrap();
                        let tracked rm = rmeta.tracked_borrow_mut();
                        let tracked (next_spsc, obs) = finish_tagged_observe_growing(
                            self, shared, registry, slots, idx, ticket, raw, read, before, *view,
                            parts, rl, rl_reader, before_rl_parts@, before_rl@, reader, rm, held_opt,
                        );
                        spsc = next_spsc;
                        out_obs = obs;
                    }
                }
            });
            (state, Tracked(out_obs))
        }}
    }

    #[inline(always)]
    #[allow(
        clippy::too_many_arguments,
        reason = "ghost witnesses erase from native Rust"
    )]
    unsafe fn peek_spsc<'a>(
        &'a self,
        _held: Tracked<&'a SpscHeldFront<T, Self>>,
        _view: Tracked<&'a ViewSeen>,
        _shared: Ghost<SpscShared<Self>>,
        _registry: Ghost<InstanceId>,
        _slots: Ghost<Seq<Self>>,
        _reader: Ghost<PhysicalReader>,
    ) -> &'a T {
        proof_decl! {
            let tracked held = _held.get();
            let ghost slots = _slots@;
            let ghost registry = _registry@;
            let ghost reader = _reader@;
            expose_tagged_spsc_spec::<T>(slots);
            tagged_parked_front_facts(slots, registry, reader@.claim.unwrap(), _view@@, held.front);
            held.front.readable.expose_matches_slot(self, held.front.point);
            returned::expose_tagged_item(held.front.claim.record().payload);
        }
        proof_with! { Tracked(&held.front.readable) }
        self.borrow_readable()
    }

    #[inline(always)]
    unsafe fn peek_front_readable<'a>(
        &'a self,
        _readable: Tracked<&'a Self::FrontReadable>,
        _word_loan: Tracked<Option<&'a AtomicPointsTo<u8>>>,
        _view: Tracked<&'a ViewSeen>,
    ) -> &'a T {
        proof_decl! {
            let tracked readable = _readable.get();
            expose_tagged_spsc_spec::<T>(Seq::empty());
        }
        proof_with! { Tracked(readable) }
        self.borrow_readable()
    }

    #[inline(always)]
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        reason = "ghost witnesses erase from native Rust"
    )]
    unsafe fn take_spsc_poll(
        &self,
        _shared: Tracked<&SpscShared<Self>>,
        _registry: Tracked<&SpscRegistry>,
        _reader: Tracked<&mut PhysicalReader>,
        _rmeta: Tracked<&mut Option<SpscReaderToken<Self>>>,
        _instance: Tracked<Option<SpscTicketInstance>>,
        _held: Tracked<SpscHeldFront<T, Self>>,
        _view: Tracked<&mut ViewSeen>,
        _slots: Ghost<Seq<Self>>,
    ) -> (T, Tracked<SpscClaimed<Self>>) {
        proof_decl! {
            let tracked shared = _shared.get();
            let tracked registry = _registry.get();
            let tracked reader = _reader.get();
            let tracked rmeta = _rmeta.get();
            let tracked instance = _instance.get();
            let tracked held = _held.get();
            let tracked view = _view.get();
            let ghost slots = _slots@;
            expose_tagged_spsc_spec::<T>(slots);
            let ghost idx = held.front.index;
            let ghost prev_stamp = held.front.message.stamp;
            let ghost front_seen = held.front.seen;
            tagged_parked_front_facts(slots, registry.id(), reader@.claim.unwrap(), view@, held.front);
            held.front.readable.expose_matches_slot(self, held.front.point);
            returned::expose_tagged_item(held.front.claim.record().payload);
            let tracked SpscHeldFront { phantom: _, front, word_loan: _ } = held;
            let tracked ParkedFrontEntry { readable, claim, .. } = front;
            let tracked mut perm = readable.into_value(self);
            expose_tagged_link_constants::<T>(EMPTY);
            expose_tagged_link_words(self, EMPTY);
            self.bounded_word_is_tag();
            assert(self.state.loc() == slots[idx as int].link_location());
            assert(self.state.loc() == slots[idx as int].bounded_word());
            let tracked inst_retire = match &instance { Some(i) => Some(i.clone()), None => None };
        }
        let item = {
            proof_with! { Tracked(&mut perm) }
            self.value.take()
        };
        proof_decl! {
            let ghost before_take = view@;
            let tracked (vac, taken_view) = ViewAt::new_incl(perm, *view);
            *view = taken_view;
            ThreadView::contains_trans(view@, before_take, reader@.seen);
            ThreadView::contains_trans(view@, before_take, front_seen);
            let ghost start = view@;
        }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let ghost skey = shared.spsc_key();
                let tracked (mut point, ctx) = extract_spsc_front_word(
                    skey, spsc, reader,
                    match &*rmeta { Some(rm) => Some(rm), None => None },
                    instance,
                );
                let Ghost(clear) = self.state.atomic.store(
                    EMPTY, Ordering::Relaxed, Tracked(&mut *view), Tracked(&mut point),
                );
                proof {
                    ThreadView::contains_trans(view@, start, vac.thread_view());
                    match_tagged_vacancy(slots, idx, vac, view@);
                    spsc = close_spsc_take_poll(
                        skey, ctx, point, vac, clear, start, view@, prev_stamp, front_seen, front.point,
                        reader, rmeta, inst_retire,
                    );
                }
            });
            (item, Tracked(claim))
        }}
    }

    #[inline(always)]
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        reason = "ghost witnesses erase from native Rust"
    )]
    unsafe fn take_spsc_transfer(
        &self,
        _shared: Tracked<&SpscShared<Self>>,
        _registry: Tracked<&SpscRegistry>,
        _reader: Tracked<&mut PhysicalReader>,
        _rmeta: Tracked<&mut Option<SpscReaderToken<Self>>>,
        _instance: Tracked<Option<SpscTicketInstance>>,
        _held: Tracked<SpscHeldFront<T, Self>>,
        _view: Tracked<&mut ViewSeen>,
        _slots: Ghost<Seq<Self>>,
    ) -> (T, Tracked<SpscTakenSlot<T, Self>>) {
        proof_decl! {
            let tracked shared = _shared.get();
            let tracked registry = _registry.get();
            let tracked reader = _reader.get();
            let tracked rmeta = _rmeta.get();
            let tracked instance = _instance.get();
            let tracked held = _held.get();
            let tracked view = _view.get();
            let ghost slots = _slots@;
            expose_tagged_spsc_spec::<T>(slots);
            let ghost ticket = held.front.ticket;
            let ghost idx = held.front.index;
            let ghost prev_stamp = held.front.message.stamp;
            let ghost front_seen = held.front.seen;
            tagged_parked_front_facts(slots, registry.id(), reader@.claim.unwrap(), view@, held.front);
            held.front.readable.expose_matches_slot(self, held.front.point);
            returned::expose_tagged_item(held.front.claim.record().payload);
            let tracked SpscHeldFront { phantom: _, front, word_loan: _ } = held;
            let tracked ParkedFrontEntry { readable, claim, .. } = front;
            let tracked mut perm = readable.into_value(self);
            expose_tagged_link_constants::<T>(EMPTY);
            expose_tagged_link_words(self, EMPTY);
            self.bounded_word_is_tag();
            assert(self.state.loc() == slots[idx as int].link_location());
            assert(self.state.loc() == slots[idx as int].bounded_word());
        }
        let item = {
            proof_with! { Tracked(&mut perm) }
            self.value.take()
        };
        proof_decl! {
            let ghost before_take = view@;
            let tracked (vac, taken_view) = ViewAt::new_incl(perm, *view);
            *view = taken_view;
            ThreadView::contains_trans(view@, before_take, reader@.seen);
            ThreadView::contains_trans(view@, before_take, front_seen);
            let ghost start = view@;
            let tracked mut out_taken;
        }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let ghost skey = shared.spsc_key();
                let tracked (mut point, ctx) = extract_spsc_front_word(
                    skey, spsc, reader,
                    match &*rmeta { Some(rm) => Some(rm), None => None },
                    instance,
                );
                let Ghost(clear) = self.state.atomic.store(
                    EMPTY, Ordering::Relaxed, Tracked(&mut *view), Tracked(&mut point),
                );
                proof {
                    ThreadView::contains_trans(view@, start, vac.thread_view());
                    match_tagged_vacancy(slots, idx, vac, view@);
                    let tracked (next_spsc, out_vac) = close_spsc_take_transfer(
                        skey, ctx, point, vac, clear, start, view@, prev_stamp, front_seen, front.point,
                        reader, rmeta,
                    );
                    spsc = next_spsc;
                    ThreadView::contains_trans(view@, start, front_seen);
                    ThreadView::contains_trans(view@, front_seen, front.message.message);
                    ThreadView::contains_trans(view@, front.message.message, claim.record().message.message);
                    claim.ready_later(front.message.message, view@);
                    out_taken = SpscTakenSlot {
                        phantom: core::marker::PhantomData,
                        vacancy: out_vac,
                        claim,
                        ticket,
                        index: idx,
                        empty_stamp: clear.timestamp,
                        seen: view@,
                    };
                }
            });
            (item, Tracked(out_taken))
        }}
    }

    #[inline(always)]
    #[allow(
        clippy::too_many_arguments,
        reason = "ghost witnesses erase from native Rust"
    )]
    unsafe fn republish_spsc_transfer(
        &self,
        value: T,
        _shared: Tracked<&SpscShared<Self>>,
        _registry: Tracked<&SpscRegistry>,
        _reader: Tracked<&mut PhysicalReader>,
        _rmeta: Tracked<&mut Option<SpscReaderToken<Self>>>,
        _instance: Tracked<Option<SpscTicketInstance>>,
        _taken: Tracked<SpscTakenSlot<T, Self>>,
        _view: Tracked<&mut ViewSeen>,
        _slots: Ghost<Seq<Self>>,
    ) {
        proof_decl! {
            let tracked shared = _shared.get();
            let tracked reader = _reader.get();
            let tracked rmeta = _rmeta.get();
            let tracked instance = _instance.get();
            let tracked taken = _taken.get();
            let tracked view = _view.get();
            let ghost slots = _slots@;
            expose_tagged_spsc_spec::<T>(slots);
            let ghost idx = taken.index;
            let ghost init_view = view@;
            let tracked SpscTakenSlot { vacancy, claim, .. } = taken;
            let tracked mut perm = take_tagged_vacancy(slots, idx, vacancy, taken.seen, *view);
            expose_tagged_link_constants::<T>(FULL);
            expose_tagged_link_words(self, FULL);
            self.bounded_word_is_tag();
            assert(self.state.loc() == slots[idx as int].link_location());
            assert(self.state.loc() == slots[idx as int].bounded_word());
        }
        {
            proof_with! { Tracked(&mut perm) }
            self.value.put(value);
        }
        proof_decl! {
            let tracked (staged, initialized) = ViewAt::new_incl(perm, *view);
            *view = initialized;
            let ghost start = view@;
            ThreadView::contains_trans(start, init_view, reader@.seen);
        }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let ghost skey = shared.spsc_key();
                let tracked (mut point, ctx) = extract_spsc_front_word(
                    skey, spsc, reader,
                    match &*rmeta { Some(rm) => Some(rm), None => None },
                    instance,
                );
                let Tracked(seal) = self.state.publish_tag(Tracked(&mut point), Tracked(&mut *view));
                proof {
                    let ghost release = seal.receipt();
                    let tracked published = PublishedValue::from_tag_release(self, point, staged, seal);
                    let tracked right_rec = published.pack_recorded(slots, idx, point);
                    returned::expose_tagged_item(right_rec);
                    returned::expose_tagged_item(claim.record().payload);
                    Self::spsc_same_item_eq(claim.record().payload, right_rec);
                    claim.ready_later(init_view, start);
                    if ctx.bounded.is_some() {
                        let tracked (bctx, prior_point) = ctx.bounded.tracked_unwrap();
                        let ghost bkey = shared.constant();
                        spsc = bounded_republish_front_ctx(
                            bkey, bctx, point, prior_point@, right_rec, claim, FULL, release, start, view@, reader,
                        );
                    } else {
                        let tracked (parts, rl, rl_reader, before_rl_parts, before_rl) = ctx.growing.tracked_unwrap();
                        let ghost gkey = shared.growing_key();
                        let tracked rm = rmeta.tracked_borrow_mut();
                        before_rl@.key.index_is_mod(before_rl@.consumed);
                        assert(before_rl@.key.cells.len() == slots.len());
                        assert(before_rl@.key.index(before_rl@.consumed) == idx);
                        assert(before_rl@.key.records == Self::spsc_records(slots));
                        let tracked next_parts = growing_republish_front(
                            gkey, parts, rl, rl_reader, before_rl_parts@, before_rl@,
                            right_rec, claim, point, FULL, release, start, view@, reader, rm,
                        );
                        spsc = spsc_growing(gkey, next_parts);
                    }
                }
            });
            proof { ThreadView::contains_trans(view@, start, init_view); }
        }}
    }
}

#[verus_verify]
impl<T: CompactPointer> SpscConsumerOps<T> for PointerSlot<T> {
    #[inline(always)]
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        reason = "ghost witnesses erase from native Rust"
    )]
    #[verus_verify(spinoff_prover)]
    unsafe fn observe_spsc(
        &self,
        _shared: Tracked<&SpscShared<Self>>,
        _registry: Tracked<&SpscRegistry>,
        _reader: Tracked<&mut PhysicalReader>,
        _rmeta: Tracked<&mut Option<SpscReaderToken<Self>>>,
        _instance: Tracked<Option<SpscTicketInstance>>,
        _held: Tracked<Option<SpscHeldFront<T, Self>>>,
        _view: Tracked<&mut ViewSeen>,
        _slots: Ghost<Seq<Self>>,
        _for_peek: Ghost<bool>,
    ) -> (u8, Tracked<SpscObserveOut<T, Self>>) {
        proof_decl! {
            let tracked shared = _shared.get();
            let tracked registry = _registry.get();
            let tracked reader = _reader.get();
            let tracked rmeta = _rmeta.get();
            let tracked instance = _instance.get();
            let tracked mut held = _held.get();
            let tracked view = _view.get();
            let tracked (held_opt, wl_opt) = if held.is_some() {
                let tracked SpscHeldFront { phantom: _, front, word_loan } = held.tracked_unwrap();
                (Some(front), word_loan)
            } else {
                (None, None)
            };
            let ghost inst_ghost = instance;
            let tracked inst_loan = match &instance { Some(i) => Some(i.clone()), None => None };
            let ghost rmeta_ghost = if rmeta.is_some() { Some(rmeta.unwrap()@) } else { None };
            let ghost slots = _slots@;
            expose_compact_spsc_spec::<T>(slots);
            if let Some(hf) = &held_opt {
                compact_parked_front_facts(slots, registry.id(), reader@.claim.unwrap(), view@, *hf);
            }
            let ghost for_peek = _for_peek@;
            let ghost ticket = spsc_front_ticket(*reader);
            let ghost idx = (ticket % (slots.len() as int)) as usize;
            let ghost old_gen = match rmeta_ghost { Some(rm) => rm.generation, None => 0nat };
            expose_compact_link_constants::<T>(Self::spsc_link_word());
            expose_compact_link_words(self, Self::spsc_link_word());
            self.bounded_word_is_tag();
            assert(self.ptr.loc() == slots[idx as int].link_location());
            assert(self.ptr.loc() == slots[idx as int].bounded_word());
            let tracked mut out_obs;
        }
        let raw;
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let ghost before = view@;
                let ghost skey = shared.spsc_key();
                let tracked ctx = open_spsc_read(
                    skey, spsc, reader,
                    match &*rmeta { Some(rm) => Some(rm), None => None },
                    instance, wl_opt, Self::spsc_claim_history(),
                );
                let tracked point = borrow_spsc_read_point(skey, &ctx, reader, rmeta_ghost, inst_ghost);
                let (loaded, Ghost(read)) = self.ptr.atomic.load(
                    Ordering::Acquire, Tracked(&mut *view), Tracked(point),
                );
                raw = loaded;
                proof {
                    let ghost pt_val = *point;
                    if ctx.bounded.is_some() {
                        let tracked live = ctx.bounded.tracked_unwrap();
                        let ghost bkey = shared.constant();
                        if held_opt.is_some() {
                            let tracked hf = held_opt.tracked_unwrap();
                            compact_parked_front_facts(
                                slots, registry.id(), reader@.claim.unwrap(), before, hf,
                            );
                            assert(pt_val == hf.point);
                            pt_val.get_timestamp_monotonic(before, hf.seen);
                            assert(read.timestamp == hf.message.stamp);
                            assert(loaded == hf.message.word);
                            let tracked updated = ParkedFrontEntry {
                                readable: hf.readable,
                                claim: hf.claim,
                                ticket: hf.ticket,
                                index: hf.index,
                                point: hf.point,
                                empty_stamp: hf.empty_stamp,
                                message: hf.message,
                                seen: view@,
                                was_republished: hf.was_republished,
                            };
                            pt_val.get_timestamp_monotonic(view@, before);
                            ThreadView::contains_trans(view@, before, hf.seen);
                            ThreadView::contains_trans(view@, hf.seen, hf.message.message);
                            hf.point.covers_later(hf.message.stamp, hf.seen, view@);
                            prove_compact_parked_front(slots, registry.id(), reader@.claim.unwrap(), view@, updated);
                            let tracked (next_live, wl) = if for_peek {
                                let tracked (rest, loan) = withdraw(bkey, live, reader);
                                assert(loan.cell().0 == updated.point);
                                (rest, Some(SpscFrontWordLoan { bounded: Some(loan), growing: None }))
                            } else {
                                (live, None)
                            };
                            out_obs = SpscObserveOut {
                                full: Some(SpscHeldFront {
                                    phantom: core::marker::PhantomData, front: updated, word_loan: wl,
                                }),
                                link: None,
                                empty: None,
                            };
                            spsc = spsc_bounded(bkey, next_live);
                        } else {
                            let ghost was_repub = reader@.republished;
                            let tracked (next_live, rec_opt, Ghost(front_read), claim_opt, empty_opt) =
                                receive_live_spsc(bkey, live, registry, reader, before, view@, loaded, read);
                            if loaded.addr() == 0 {
                                assert(loaded == ptr::null_mut::<u8>());
                                assert(rec_opt.is_none());
                                spsc = spsc_bounded(bkey, next_live);
                                out_obs = SpscObserveOut { full: None, link: None, empty: empty_opt };
                            } else {
                                assert(loaded.addr() != crate::queues::queue_utils::LINK_ADDRESS);
                                let tracked rec = rec_opt.tracked_unwrap();
                                let tracked claim = claim_opt.tracked_unwrap();
                                let ghost msg = front_read.publication.unwrap();
                                let tracked pub_val = CompactPublication::unpack_recorded(slots, idx, rec, front_read.point, msg);
                                let tracked readable = pub_val.access(self, front_read.point, *view);
                                returned::expose_compact_item(claim.record().payload);
                                returned::expose_compact_item(rec);
                                if was_repub {
                                    assert((bkey.same_item)(claim.record().payload, rec));
                                } else {
                                    assert(claim.record().payload == rec);
                                }
                                front_read.point.get_timestamp_monotonic(view@, before);
                                let tracked entry = ParkedFrontEntry {
                                    readable,
                                    claim,
                                    ticket,
                                    index: idx,
                                    point: front_read.point,
                                    empty_stamp: front_read.empty,
                                    message: msg,
                                    seen: view@,
                                    was_republished: was_repub,
                                };
                                prove_compact_parked_front(slots, registry.id(), reader@.claim.unwrap(), view@, entry);
                                let tracked (final_live, wl) = if for_peek {
                                    let tracked (rest, loan) = withdraw(bkey, next_live, reader);
                                    assert(loan.cell().0 == entry.point);
                                    (rest, Some(SpscFrontWordLoan { bounded: Some(loan), growing: None }))
                                } else {
                                    (next_live, None)
                                };
                                spsc = spsc_bounded(bkey, final_live);
                                out_obs = SpscObserveOut {
                                    full: Some(SpscHeldFront {
                                        phantom: core::marker::PhantomData, front: entry, word_loan: wl,
                                    }),
                                    link: None,
                                    empty: None,
                                };
                            }
                        }
                    } else {
                        let tracked (parts, rl, rl_reader, before_rl_parts, before_rl) = ctx.growing.tracked_unwrap();
                        let tracked rm = rmeta.tracked_borrow_mut();
                        let tracked (next_spsc, obs) = if held_opt.is_some() {
                            let tracked hf = held_opt.tracked_unwrap();
                            finish_compact_observe_growing_held(
                                self, shared, registry, slots, idx, ticket, loaded, read, before, *view, for_peek,
                                parts, rl, rl_reader, before_rl_parts@, before_rl@, reader, rm, inst_loan, hf,
                            )
                        } else {
                            finish_compact_observe_growing_fresh(
                                self, shared, registry, slots, idx, ticket, loaded, read, before, *view, for_peek,
                                parts, rl, rl_reader, before_rl_parts@, before_rl@, reader, rm, inst_loan,
                            )
                        };
                        spsc = next_spsc;
                        out_obs = obs;
                    }
                }
            });
        }};
        let state = compact_slot_state(raw.addr());
        verus_exec_expr! { (state, Tracked(out_obs)) }
    }

    #[inline(always)]
    #[allow(
        clippy::too_many_arguments,
        reason = "ghost witnesses erase from native Rust"
    )]
    unsafe fn peek_spsc<'a>(
        &'a self,
        _held: Tracked<&'a SpscHeldFront<T, Self>>,
        _view: Tracked<&'a ViewSeen>,
        _shared: Ghost<SpscShared<Self>>,
        _registry: Ghost<InstanceId>,
        _slots: Ghost<Seq<Self>>,
        _reader: Ghost<PhysicalReader>,
    ) -> &'a T {
        proof_decl! {
            let tracked held = _held.get();
            let tracked view = _view.get();
            let ghost slots = _slots@;
            let ghost registry = _registry@;
            let ghost reader = _reader@;
            expose_compact_spsc_spec::<T>(slots);
            compact_parked_front_facts(slots, registry, reader@.claim.unwrap(), view@, held.front);
            returned::expose_compact_item(held.front.claim.record().payload);
            held.front.point.get_timestamp_monotonic(view@, held.front.seen);
            held.front.point.covers_later(held.front.message.stamp, held.front.seen, view@);
            ThreadView::contains_trans(view@, held.front.seen, held.front.message.message);
            let tracked wl_ref = held.word_loan.tracked_borrow();
            let tracked point_ref: &'a AtomicPointsTo<*mut u8> = if wl_ref.bounded.is_some() {
                wl_ref.bounded.tracked_borrow().borrow_point()
            } else {
                wl_ref.growing.tracked_borrow()
            };
        }
        // SAFETY: The loan excludes reuse. The consumer inherited earlier
        // clears and acquired the publication before taking the loan.
        unsafe {
            proof_with! { Tracked(&held.front.readable), Tracked(point_ref), Tracked(view) }
            self.peek_payload()
        }
    }

    #[inline(always)]
    unsafe fn peek_front_readable<'a>(
        &'a self,
        _readable: Tracked<&'a Self::FrontReadable>,
        _word_loan: Tracked<Option<&'a AtomicPointsTo<*mut u8>>>,
        _view: Tracked<&'a ViewSeen>,
    ) -> &'a T {
        proof_decl! {
            let tracked readable = _readable.get();
            let tracked point_ref = _word_loan.get().tracked_unwrap();
            let tracked view = _view.get();
            expose_compact_spsc_spec::<T>(Seq::empty());
        }
        // SAFETY: The loan excludes reuse. The consumer inherited earlier
        // clears and acquired the publication before taking the loan.
        unsafe {
            proof_with! { Tracked(readable), Tracked(point_ref), Tracked(view) }
            self.peek_payload()
        }
    }

    #[inline(always)]
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        reason = "ghost witnesses erase from native Rust"
    )]
    unsafe fn take_spsc_poll(
        &self,
        _shared: Tracked<&SpscShared<Self>>,
        _registry: Tracked<&SpscRegistry>,
        _reader: Tracked<&mut PhysicalReader>,
        _rmeta: Tracked<&mut Option<SpscReaderToken<Self>>>,
        _instance: Tracked<Option<SpscTicketInstance>>,
        _held: Tracked<SpscHeldFront<T, Self>>,
        _view: Tracked<&mut ViewSeen>,
        _slots: Ghost<Seq<Self>>,
    ) -> (T, Tracked<SpscClaimed<Self>>) {
        proof_decl! {
            let tracked shared = _shared.get();
            let tracked registry = _registry.get();
            let tracked reader = _reader.get();
            let tracked rmeta = _rmeta.get();
            let tracked instance = _instance.get();
            let tracked held = _held.get();
            let tracked view = _view.get();
            let ghost slots = _slots@;
            expose_compact_spsc_spec::<T>(slots);
            let ghost idx = held.front.index;
            let ghost prev_stamp = held.front.message.stamp;
            let ghost front_seen = held.front.seen;
            let ghost expected_raw = held.front.message.word;
            let ghost init_view = view@;
            compact_parked_front_facts(slots, registry.id(), reader@.claim.unwrap(), init_view, held.front);
            returned::expose_compact_item(held.front.claim.record().payload);
            let tracked SpscHeldFront { phantom: _, front, word_loan: _ } = held;
            let tracked ParkedFrontEntry { readable, claim, .. } = front;
            let tracked (lease, write_pub) = readable.into_lease_matched(self, front.point);
            expose_compact_link_constants::<T>(ptr::null_mut());
            expose_compact_link_words(self, ptr::null_mut());
            self.bounded_word_is_tag();
            assert(self.ptr.loc() == slots[idx as int].link_location());
            assert(self.ptr.loc() == slots[idx as int].bounded_word());
            let ghost inst_ghost = instance;
            let ghost rmeta_ghost = if rmeta.is_some() { Some(rmeta.unwrap()@) } else { None };
            let tracked inst_a = match &instance { Some(i) => Some(i.clone()), None => None };
            let tracked inst_b = match &instance { Some(i) => Some(i.clone()), None => None };
        }
        let raw;
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let ghost skey = shared.spsc_key();
                let tracked ctx = open_spsc_read(
                    skey, spsc, reader,
                    match &*rmeta { Some(rm) => Some(rm), None => None },
                    inst_a, None, Self::spsc_claim_history(),
                );
                let tracked point = borrow_spsc_read_point(skey, &ctx, reader, rmeta_ghost, inst_ghost);
                let (loaded, Ghost(read)) = self.ptr.atomic.load(
                    Ordering::Relaxed, Tracked(&mut *view), Tracked(point),
                );
                raw = loaded;
                proof {
                    let ghost pt_val = *point;
                    assert(pt_val == front.point);
                    write_pub.recorded_message(pt_val);
                    pt_val.get_timestamp_monotonic(init_view, front_seen);
                    assert(read.timestamp == prev_stamp);
                    assert(loaded == expected_raw);
                    spsc = close_spsc_reobserve(
                        skey, ctx, reader,
                        match &*rmeta { Some(rm) => Some(rm), None => None },
                        inst_ghost,
                    );
                }
            });
        }};
        proof_decl! {
            let ghost start = view@;
            ThreadView::contains_trans(start, init_view, reader@.seen);
            ThreadView::contains_trans(start, init_view, front_seen);
        }
        let empty_ptr = ptr::null_mut();
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let ghost skey = shared.spsc_key();
                let tracked (mut point, ctx) = extract_spsc_front_word(
                    skey, spsc, reader,
                    match &*rmeta { Some(rm) => Some(rm), None => None },
                    inst_b,
                );
                let Ghost(clear) = self.ptr.atomic.store(
                    empty_ptr, Ordering::Relaxed, Tracked(&mut *view), Tracked(&mut point),
                );
                proof {
                    spsc = close_spsc_take_poll(
                        skey, ctx, point, (), clear, start, view@, prev_stamp, front_seen, front.point,
                        reader, rmeta, instance,
                    );
                }
            });
        }};
        proof_decl! {
            ThreadView::contains_trans(view@, start, front_seen);
            ThreadView::contains_trans(view@, front_seen, front.message.message);
            compact_lease_visible_later(lease, front.message.message, view@);
            ThreadView::contains_trans(view@, start, init_view);
        }
        // SAFETY: The latest load returned the exact original pointer and its lease is consumed.
        let value = verus_exec_expr! { unsafe { recover_compact_lease(raw, Tracked(lease), Tracked(&*view)) } };
        verus_exec_expr! { (value, Tracked(claim)) }
    }

    #[inline(always)]
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        reason = "ghost witnesses erase from native Rust"
    )]
    unsafe fn take_spsc_transfer(
        &self,
        _shared: Tracked<&SpscShared<Self>>,
        _registry: Tracked<&SpscRegistry>,
        _reader: Tracked<&mut PhysicalReader>,
        _rmeta: Tracked<&mut Option<SpscReaderToken<Self>>>,
        _instance: Tracked<Option<SpscTicketInstance>>,
        _held: Tracked<SpscHeldFront<T, Self>>,
        _view: Tracked<&mut ViewSeen>,
        _slots: Ghost<Seq<Self>>,
    ) -> (T, Tracked<SpscTakenSlot<T, Self>>) {
        proof_decl! {
            let tracked shared = _shared.get();
            let tracked registry = _registry.get();
            let tracked reader = _reader.get();
            let tracked rmeta = _rmeta.get();
            let tracked instance = _instance.get();
            let tracked held = _held.get();
            let tracked view = _view.get();
            let ghost slots = _slots@;
            expose_compact_spsc_spec::<T>(slots);
            let ghost ticket = held.front.ticket;
            let ghost idx = held.front.index;
            let ghost prev_stamp = held.front.message.stamp;
            let ghost front_seen = held.front.seen;
            let ghost expected_raw = held.front.message.word;
            let ghost init_view = view@;
            compact_parked_front_facts(slots, registry.id(), reader@.claim.unwrap(), init_view, held.front);
            returned::expose_compact_item(held.front.claim.record().payload);
            let tracked SpscHeldFront { phantom: _, front, word_loan: _ } = held;
            let tracked ParkedFrontEntry { readable, claim, .. } = front;
            let tracked (lease, write_pub) = readable.into_lease_matched(self, front.point);
            expose_compact_link_constants::<T>(ptr::null_mut());
            expose_compact_link_words(self, ptr::null_mut());
            self.bounded_word_is_tag();
            assert(self.ptr.loc() == slots[idx as int].link_location());
            assert(self.ptr.loc() == slots[idx as int].bounded_word());
            let ghost inst_ghost = instance;
            let ghost rmeta_ghost = if rmeta.is_some() { Some(rmeta.unwrap()@) } else { None };
            let tracked inst_a = match &instance { Some(i) => Some(i.clone()), None => None };
        }
        let raw;
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let ghost skey = shared.spsc_key();
                let tracked ctx = open_spsc_read(
                    skey, spsc, reader,
                    match &*rmeta { Some(rm) => Some(rm), None => None },
                    inst_a, None, Self::spsc_claim_history(),
                );
                let tracked point = borrow_spsc_read_point(skey, &ctx, reader, rmeta_ghost, inst_ghost);
                let (loaded, Ghost(read)) = self.ptr.atomic.load(
                    Ordering::Relaxed, Tracked(&mut *view), Tracked(point),
                );
                raw = loaded;
                proof {
                    let ghost pt_val = *point;
                    assert(pt_val == front.point);
                    write_pub.recorded_message(pt_val);
                    pt_val.get_timestamp_monotonic(init_view, front_seen);
                    assert(read.timestamp == prev_stamp);
                    assert(loaded == expected_raw);
                    spsc = close_spsc_reobserve(
                        skey, ctx, reader,
                        match &*rmeta { Some(rm) => Some(rm), None => None },
                        inst_ghost,
                    );
                }
            });
        }};
        proof_decl! {
            let ghost start = view@;
            ThreadView::contains_trans(start, init_view, reader@.seen);
            ThreadView::contains_trans(start, init_view, front_seen);
            let tracked mut out_taken;
        }
        let empty_ptr = ptr::null_mut();
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let ghost skey = shared.spsc_key();
                let tracked (mut point, ctx) = extract_spsc_front_word(
                    skey, spsc, reader,
                    match &*rmeta { Some(rm) => Some(rm), None => None },
                    instance,
                );
                let Ghost(clear) = self.ptr.atomic.store(
                    empty_ptr, Ordering::Relaxed, Tracked(&mut *view), Tracked(&mut point),
                );
                proof {
                    let tracked (next_spsc, out_vac) = close_spsc_take_transfer(
                        skey, ctx, point, (), clear, start, view@, prev_stamp, front_seen, front.point,
                        reader, rmeta,
                    );
                    spsc = next_spsc;
                    ThreadView::contains_trans(view@, start, front_seen);
                    ThreadView::contains_trans(view@, front_seen, front.message.message);
                    ThreadView::contains_trans(view@, front.message.message, claim.record().message.message);
                    claim.ready_later(front.message.message, view@);
                    out_taken = SpscTakenSlot {
                        phantom: core::marker::PhantomData,
                        vacancy: out_vac,
                        claim,
                        ticket,
                        index: idx,
                        empty_stamp: clear.timestamp,
                        seen: view@,
                    };
                }
            });
        }};
        proof_decl! {
            ThreadView::contains_trans(view@, start, front_seen);
            ThreadView::contains_trans(view@, front_seen, front.message.message);
            compact_lease_visible_later(lease, front.message.message, view@);
            ThreadView::contains_trans(view@, start, init_view);
        }
        // SAFETY: The latest load returned the exact original pointer and its lease is consumed.
        let value = verus_exec_expr! { unsafe { recover_compact_lease(raw, Tracked(lease), Tracked(&*view)) } };
        verus_exec_expr! { (value, Tracked(out_taken)) }
    }

    #[inline(always)]
    #[allow(
        clippy::too_many_arguments,
        reason = "ghost witnesses erase from native Rust"
    )]
    unsafe fn republish_spsc_transfer(
        &self,
        value: T,
        _shared: Tracked<&SpscShared<Self>>,
        _registry: Tracked<&SpscRegistry>,
        _reader: Tracked<&mut PhysicalReader>,
        _rmeta: Tracked<&mut Option<SpscReaderToken<Self>>>,
        _instance: Tracked<Option<SpscTicketInstance>>,
        _taken: Tracked<SpscTakenSlot<T, Self>>,
        _view: Tracked<&mut ViewSeen>,
        _slots: Ghost<Seq<Self>>,
    ) {
        proof_decl! {
            let tracked shared = _shared.get();
            let tracked reader = _reader.get();
            let tracked rmeta = _rmeta.get();
            let tracked instance = _instance.get();
            let tracked taken = _taken.get();
            let tracked view = _view.get();
            let ghost slots = _slots@;
            let ghost idx = taken.index;
            let ghost init_view = view@;
            let tracked SpscTakenSlot { claim, .. } = taken;
            let tracked owner;
        }
        let raw = {
            proof_with! { Tracked(&mut *view) => Tracked(owner) }
            Self::stage_payload(value)
        };
        proof_decl! {
            let ghost start = view@;
            ThreadView::contains_trans(start, init_view, reader@.seen);
            expose_compact_spsc_spec::<T>(slots);
            expose_compact_link_constants::<T>(raw);
            expose_compact_link_words(self, raw);
            self.bounded_word_is_tag();
            assert(self.ptr.loc() == slots[idx as int].link_location());
            assert(self.ptr.loc() == slots[idx as int].bounded_word());
        }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let ghost skey = shared.spsc_key();
                let tracked (mut point, ctx) = extract_spsc_front_word(
                    skey, spsc, reader,
                    match &*rmeta { Some(rm) => Some(rm), None => None },
                    instance,
                );
                let Tracked(seal) = self.ptr.atomic.store_for_peek(
                    raw, Tracked(&mut point), Tracked(&mut *view),
                );
                proof {
                    let ghost release = seal.receipt();
                    let tracked right_rec = pack_release(slots, idx, point, owner, seal, raw, value);
                    returned::expose_compact_item(right_rec);
                    returned::expose_compact_item(claim.record().payload);
                    Self::spsc_same_item_eq(claim.record().payload, right_rec);
                    claim.ready_later(init_view, start);
                    if ctx.bounded.is_some() {
                        let tracked (bctx, prior_point) = ctx.bounded.tracked_unwrap();
                        let ghost bkey = shared.constant();
                        spsc = bounded_republish_front_ctx(
                            bkey, bctx, point, prior_point@, right_rec, claim, raw, release, start, view@, reader,
                        );
                    } else {
                        let tracked (parts, rl, rl_reader, before_rl_parts, before_rl) = ctx.growing.tracked_unwrap();
                        let ghost gkey = shared.growing_key();
                        let tracked rm = rmeta.tracked_borrow_mut();
                        before_rl@.key.index_is_mod(before_rl@.consumed);
                        assert(before_rl@.key.cells.len() == slots.len());
                        assert(before_rl@.key.index(before_rl@.consumed) == idx);
                        assert(before_rl@.key.records == Self::spsc_records(slots));
                        let tracked next_parts = growing_republish_front(
                            gkey, parts, rl, rl_reader, before_rl_parts@, before_rl@,
                            right_rec, claim, point, raw, release, start, view@, reader, rm,
                        );
                        spsc = spsc_growing(gkey, next_parts);
                    }
                }
            });
            proof { ThreadView::contains_trans(view@, start, init_view); }
        }}
    }
}
