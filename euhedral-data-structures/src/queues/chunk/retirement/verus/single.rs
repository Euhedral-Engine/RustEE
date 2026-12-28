// verus: proven
//! Join an optional parked front with the stored tickets of a single-producer chunk.

use super::super::packet::{CompactHeld, compact_key, remaining_from, tagged_key};
use super::super::sealed::SlotRetirement;
use super::super::slots::{pack_compact_scan, pack_tagged_scan};
use super::generation::FinalSlot;
use crate::queues::chunk::compact_payload::physical as compact;
use crate::queues::chunk::front_selection::{FrontWord, Marker};
use crate::queues::chunk::link_clear::{
    expose_compact_link_constants, expose_compact_link_words, expose_tagged_link_constants,
    expose_tagged_link_words,
};
use crate::queues::chunk::slot_link::returned::{Payload, expose_compact_item, expose_tagged_item};
use crate::queues::chunk::spsc_ops::{
    SpscSlotSpec, expose_compact_spsc_spec, expose_tagged_spsc_spec,
};
use crate::queues::chunk::tagged_payload::physical as tagged;
use crate::queues::chunk::{
    CompactPointer, LINK, LINK_ADDRESS, LinkWord, PointerSlot, SlotStorage, TaggedSlot,
};
use crate::queues::core::assembly::activation::physical::physical_cells;
use crate::queues::verus::bounded_physical::{FrontClaim, PhysicalKey};
use crate::queues::verus::bounded_spsc::BoundedKey;
use crate::queues::verus::growing_spsc::cleanup::{
    SingleLife, limit, marker_right, parked, same_layout, settled, withdraw,
};
use crate::queues::verus::spsc_front_park::ParkedFrontEntry;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history};
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen, group_thread_view_axioms};
use vstd::prelude::*;
use vstd::tokens::InstanceId;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub(in crate::queues) type Front<S> = ParkedFrontEntry<
    <S as FrontWord>::FrontReadable, <S as FrontWord>::Record, Marker<S>,
>;

pub(in crate::queues) type Slots<S> = SingleLife<
    <S as FrontWord>::Record, <S as FrontWord>::Vacancy, Marker<S>,
>;

/// The live slot predicates must refer to this allocation's own cells.
pub(in crate::queues) open spec fn accepts<T, S: SlotStorage<T>>(
    slots: Seq<S>, life: Slots<S>,
) -> bool {
    &&& life.key.cells == physical_cells(slots, |slot: S| slot.link_location())
    &&& life.key.vacant == S::spsc_vacant(slots)
    &&& life.key.records == S::spsc_records(slots)
    &&& life.key.empty == S::link_vacancy()
    &&& life.key.link == S::spsc_link_word()
    &&& life.key.full == S::spsc_payload_word()
}

pub(in crate::queues) open spec fn front_valid<T, S: SlotStorage<T>>(
    slots: Seq<S>, life: Slots<S>, entry: Option<Front<S>>, claim: Option<(int, FrontClaim)>,
    registry: InstanceId, pv: ThreadView,
) -> bool {
    match (entry, claim) {
        (None, None) => parked(life).is_none(),
        (Some(e), Some((t, fc))) => {
            let i = life.key.index(t);
            &&& parked(life) == Some(t)
            &&& e.ticket == t
            &&& S::spsc_parked_front_valid(slots, registry, fc, pv, e)
            &&& fc.stamp == life.message(t).unwrap().stamp
            &&& fc.history == (S::spsc_claim_history())(life.all_points()[i])
        },
        _ => false,
    }
}

pub(in crate::queues) trait SingleFinal<T>: FinalSlot<T> {
    proof fn finish_single(
        slots: Seq<Self>, tracked life: Slots<Self>, tracked vacancy: Option<Self::Vacancy>,
        tracked front: Option<Front<Self>>, claim: Option<(int, FrontClaim)>,
        registry: InstanceId, pv: ThreadView, tracked seen: ViewSeen,
    ) -> (tracked out: (Self::Terminal, ViewSeen))
        requires
            accepts(slots, life), settled(life, seen@), marker_right(life, vacancy, seen@),
            front_valid(slots, life, front, claim, registry, pv),
        ensures
            out.1@.contains(seen@),
            Self::suffix(slots, out.0, 0, out.1@),
            forall |t: int| #[trigger] Self::items(out.0).contains_key(t) <==> life.consumed <= t < limit(life),
            forall |t: int| #[trigger] life.records.contains_key(t) ==>
                Self::items(out.0)[t] == Self::item(life.records[t].unwrap()),
            front matches Some(e) ==> {
                &&& e.claim.registry() == registry
                &&& e.claim.record().ticket == e.ticket
                &&& Self::items(out.0).contains_key(e.ticket)
                &&& Self::items(out.0)[e.ticket] == Self::item(e.claim.record().payload)
            };
}

proof fn later<R, E, V>(life: SingleLife<R, E, V>, vacancy: Option<E>, earlier: ThreadView, seen: ThreadView)
    requires settled(life, earlier), marker_right(life, vacancy, earlier), seen.contains(earlier),
    ensures settled(life, seen), marker_right(life, vacancy, seen),
{
    ThreadView::contains_trans(seen, earlier, life.floor);
    assert forall |t: int| #[trigger] life.live(t) implies
        seen.contains(life.message(t).unwrap().message) by {
        ThreadView::contains_trans(seen, earlier, life.message(t).unwrap().message);
    };
}

impl<T> SingleFinal<T> for TaggedSlot<T> {
    #[verifier::spinoff_prover]
    proof fn finish_single(
        slots: Seq<Self>, tracked life: Slots<Self>, tracked vacancy: Option<Self::Vacancy>,
        tracked front: Option<Front<Self>>, claim: Option<(int, FrontClaim)>,
        registry: InstanceId, pv: ThreadView, tracked seen: ViewSeen,
    ) -> (tracked out: (Self::Terminal, ViewSeen)) {
        expose_tagged_spsc_spec(slots);
        expose_tagged_link_constants::<T>(life.key.link);
        let cells = physical_cells(slots, |s: Self| s.bounded_word());
        assert(cells =~= life.key.cells) by {
            assert forall |i: int| 0 <= i < slots.len() implies #[trigger] cells[i] == life.key.cells[i] by {
                slots[i].bounded_word_is_tag();
                expose_tagged_link_words(&slots[i], LINK);
            };
        };
        let scan = PhysicalKey {
            window: BoundedKey { cells, ..arbitrary::<BoundedKey>() },
            vacancy: life.key.empty,
            payload: life.key.full,
            records: |i: usize, r: tagged::PublicationParts<T>, point: AtomicPointsTo<u8>, message|
                tagged::records(slots, i, r, point, message),
            vacant: life.key.vacant,
            ..arbitrary::<PhysicalKey<tagged::PublicationParts<T>, tagged::Vacancy<T>, u8>>()
        };
        let marker = |word: u8| word == LINK;
        assert(tagged_key(slots, scan));
        assert(same_layout(life, scan, marker));
        let ghost original = life;
        let ghost before = seen@;
        let tracked view;
        let tracked held;
        if front.is_some() {
            let tracked e = front.tracked_unwrap();
            tagged::tagged_parked_front_facts(slots, registry, claim.unwrap().1, pv, e);
            let t = e.ticket;
            let i = life.key.index(t);
            assert(life.live(t));
            life.key.index_is_mod(t);
            life.slot_words(i);
            assert(e.index == i);
            assert((Self::spsc_claim_history())(e.point) == (Self::spsc_claim_history())(life.all_points()[i]));
            assert(e.point == life.points[i]);
            assert(e.message.stamp == life.message(t).unwrap().stamp);
            assert(e.message == life.message(t).unwrap());
            expose_tagged_item(e.claim.record().payload);
            let tracked (read, cover) = ViewAt::new(e.readable);
            held = Some((Ghost(t), read));
            view = seen.join(cover);
        } else {
            held = None;
            view = seen;
        }
        later(original, vacancy, before, view@);
        let tracked parts = withdraw(life, vacancy, scan, view@, marker);
        assert(remaining_from(scan, parts, 0, parked(original)));
        let tracked packet = pack_tagged_scan(slots, scan, parts, view@, held);
        assert forall |t: int| #[trigger] original.records.contains_key(t) implies
            Self::items(packet)[t] == Self::item(original.records[t].unwrap()) by {
            assert(original.marks.contains_key(t));
            assert(original.live(t));
            assert(original.state(t) is Published);
            assert(parts.1.contains_key(t));
            expose_tagged_item(original.records[t].unwrap());
        };
        (packet, view)
    }
}

impl<T: CompactPointer> SingleFinal<T> for PointerSlot<T> {
    #[verifier::spinoff_prover]
    proof fn finish_single(
        slots: Seq<Self>, tracked life: Slots<Self>, tracked vacancy: Option<Self::Vacancy>,
        tracked front: Option<Front<Self>>, claim: Option<(int, FrontClaim)>,
        registry: InstanceId, pv: ThreadView, tracked seen: ViewSeen,
    ) -> (tracked out: (Self::Terminal, ViewSeen)) {
        expose_compact_spsc_spec(slots);
        expose_compact_link_constants::<T>(life.key.link);
        let cells = physical_cells(slots, |s: Self| s.bounded_word());
        assert(cells =~= life.key.cells) by {
            assert forall |i: int| 0 <= i < slots.len() implies #[trigger] cells[i] == life.key.cells[i] by {
                slots[i].bounded_word_is_tag();
                expose_compact_link_words(&slots[i], life.key.link);
            };
        };
        let scan = PhysicalKey {
            window: BoundedKey { cells, ..arbitrary::<BoundedKey>() },
            vacancy: life.key.empty,
            payload: life.key.full,
            records: |i: usize, r: compact::PublicationParts<T>, point: AtomicPointsTo<*mut u8>, message|
                compact::records(slots, i, r, point, message),
            vacant: life.key.vacant,
            ..arbitrary::<PhysicalKey<compact::PublicationParts<T>, (), *mut u8>>()
        };
        let marker = |word: *mut u8| word.addr() == LINK_ADDRESS;
        assert(compact_key(slots, scan));
        assert(same_layout(life, scan, marker));
        let ghost original = life;
        let ghost before = seen@;
        let tracked view;
        let tracked held;
        if front.is_some() {
            let tracked e = front.tracked_unwrap();
            compact::compact_parked_front_facts(slots, registry, claim.unwrap().1, pv, e);
            let t = e.ticket;
            let i = life.key.index(t);
            assert(life.live(t));
            life.key.index_is_mod(t);
            life.slot_words(i);
            assert(e.index == i);
            assert((Self::spsc_claim_history())(e.point) == (Self::spsc_claim_history())(life.all_points()[i]));
            assert(e.point == life.points[i]);
            assert(e.message.stamp == life.message(t).unwrap().stamp);
            assert(e.message == life.message(t).unwrap());
            expose_compact_item(e.claim.record().payload);
            let tracked (read, cover) = ViewAt::new(e.readable);
            held = Some(CompactHeld { ticket: t, read });
            view = seen.join(cover);
        } else {
            held = None;
            view = seen;
        }
        later(original, vacancy, before, view@);
        let tracked parts = withdraw(life, vacancy, scan, view@, marker);
        assert(remaining_from(scan, parts, 0, parked(original)));
        let tracked packet = pack_compact_scan(slots, scan, parts, view@, held);
        assert forall |t: int| #[trigger] original.records.contains_key(t) implies
            Self::items(packet)[t] == Self::item(original.records[t].unwrap()) by {
            assert(original.marks.contains_key(t));
            assert(original.live(t));
            assert(original.state(t) is Published);
            assert(parts.1.contains_key(t));
            expose_compact_item(original.records[t].unwrap());
        };
        (packet, view)
    }
}

} // verus!
