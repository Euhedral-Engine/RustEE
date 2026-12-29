// verus: proven
//! Recover the bounded interval after a unified peek or an idle return.

use super::super::packet::{
    CompactHeld, compact_key, prepare_complete, prepare_complete_claimed, remaining_from,
    tagged_key,
};
use super::super::sealed::SlotRetirement;
use super::super::slots::{pack_compact_scan, pack_tagged_scan};
use super::single::{Front, SingleFinal};
use super::single_chain::Offer;
use crate::queues::chunk::compact_payload::physical as compact;
use crate::queues::chunk::empty_slots;
use crate::queues::chunk::front_selection::{FrontWord, Marker};
use crate::queues::chunk::link_clear::{
    expose_compact_link_constants, expose_tagged_link_constants,
};
use crate::queues::chunk::sealed::Sealed;
use crate::queues::chunk::slot_link::returned::{Payload, expose_compact_item, expose_tagged_item};
use crate::queues::chunk::spsc_ops::{
    SpscSlotSpec, expose_compact_spsc_spec, expose_tagged_spsc_spec,
};
use crate::queues::chunk::tagged_payload::physical as tagged;
use crate::queues::chunk::{
    CompactPointer, EMPTY, LINK, LINK_ADDRESS, PointerSlot, SlotStorage, TaggedSlot,
};
use crate::queues::core::Core;
use crate::queues::core::assembly::activation::bounded_slot_namespace;
use crate::queues::verus::bounded_physical::live::{PhysicalWriter, live_parts_valid};
use crate::queues::verus::bounded_physical::terminal::{
    TerminalParts, held_cell, scan_bounded, terminal_valid,
};
use crate::queues::verus::bounded_physical::{
    PhysicalInvariant, PhysicalKey, PhysicalReader, agrees_with_window, all_cells,
    physical_parts_valid,
};
use crate::queues::verus::bounded_spsc::{BoundedKey, Window};
use crate::queues::verus::publication_registry::stored_agrees_with;
use crate::queues::verus::spsc_front_park::{spsc_front_park_namespace, unpark_bounded_front};
use euhedral_weak_memory::atomic_weak::group_view_history;
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen, group_thread_view_axioms};
use std::ptr;
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

type Key<S> = PhysicalKey<<S as FrontWord>::Record, <S as FrontWord>::Vacancy, Marker<S>>;
type Shared<S> = PhysicalInvariant<<S as FrontWord>::Record, <S as FrontWord>::Vacancy, Marker<S>>;
type State<S> = TerminalParts<<S as FrontWord>::Record, <S as FrontWord>::Vacancy, Marker<S>>;
type Read<S> = ViewAt<<S as FrontWord>::FrontReadable>;

pub(in crate::queues) open spec fn front_ready<T, S: SlotStorage<T>>(
    slots: Seq<S>, registry: InstanceId, r: PhysicalReader, front: Option<Front<S>>, seen: ThreadView,
) -> bool {
    &&& seen.contains(r@.seen)
    &&& !r@.taken && !r@.loaned() && !r@.parked && !r@.front_parked
    &&& match front {
        None => r@.at_published_head(),
        Some(e) => {
            &&& r@.claimed() && r@.ticket == r@.published + 1
            &&& e.ticket == r@.published
            &&& S::spsc_parked_front_valid(slots, registry, r@.claim.unwrap(), seen, e)
        }
    }
}

/// Reopen only the front already held on this reader. The published
/// consumer head stays put and the queue's slot word stays unchanged.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn withdraw_front<T, S: SlotStorage<T>>(
    tracked core: &Core<T, S>, tracked reader: &mut PhysicalReader, tracked seen: ViewSeen,
    tracked park_credit: OpenInvariantCredit, tracked shared_credit: OpenInvariantCredit,
) -> (tracked out: Option<Front<S>>)
    requires
        core.bounded_spsc_attached(),
        old(reader).id() == core.spsc_reader_id(),
        old(reader)@.at_published_head(), !old(reader)@.parked, seen@.contains(old(reader)@.seen),
    ensures
        final(reader).id() == old(reader).id(),
        final(reader)@.published == old(reader)@.published,
        out.is_some() == old(reader)@.front_parked,
        front_ready(core.bounded_meta_opt().unwrap().binding.slot_values(), core.spsc_registry_id(), *final(reader), out, seen@),
    opens_invariants [bounded_slot_namespace(), spsc_front_park_namespace()]
{
    if reader@.front_parked {
        let tracked (shared, registry, park) = core.borrow_bounded_spsc_with_park();
        let slots = core.bounded_meta_opt().unwrap().binding.slot_values();
        let tracked entry = unpark_bounded_front(park, shared, reader, seen,
            park_credit, shared_credit);
        let fc = reader@.claim.unwrap();
        let pv = choose |pv: ThreadView| #[trigger] seen@.contains(pv)
            && (park.constant().entry_valid)(fc, pv, entry);
        S::spsc_parked_front_valid_later(slots, registry.id(), fc, pv, seen@, entry);
        Some(entry)
    } else {
        None
    }
}

spec fn held<S: FrontWord>(front: Option<Front<S>>) -> Option<int> {
    match front { Some(e) => Some(e.ticket), None => None }
}

spec fn ready_word<S: FrontWord>(
    key: Key<S>, state: State<S>, front: Option<Front<S>>, read: Option<Read<S>>, seen: ThreadView,
) -> bool {
    match (front, read) {
        (None, None) => true,
        (Some(e), Some(v)) => {
            let i = key.index(e.ticket);
            &&& v.value() == e.readable && seen.contains(v.thread_view())
            &&& held_cell(key, state, e.ticket)
            &&& e.message.stamp == state.3@.0[i].1.stamp
            &&& (key.claim_history)(e.point) == (key.claim_history)(state.0[i].0)
        },
        _ => false,
    }
}

/// A returned producer and reader agree with the live interval. The
/// prefix held by peek is either absent or exactly the published head.
/// The registry still authenticates an offer after a refused transfer.
#[verifier::spinoff_prover]
proof fn settle<T, S: SlotStorage<T>>(
    slots: Seq<S>, tracked shared: Shared<S>, tracked w: PhysicalWriter, tracked r: PhysicalReader,
    tracked front: Option<Front<S>>, tracked seen: ViewSeen, tracked offer: Option<&Offer<S>>,
) -> (tracked out: (State<S>, Option<Read<S>>, ViewSeen))
    requires
        shared.is_bounded(), shared.constant().registry.is_some(),
        shared.constant().claim_history == S::spsc_claim_history(),
        shared.constant().same_item == S::spsc_same_item(),
        w.id() == shared.constant().writer, !w@.reserved, seen@.contains(w@.seen),
        r.id() == shared.constant().reader,
        front_ready(slots, shared.constant().registry.unwrap(), r, front, seen@),
        offer matches Some(o) ==> o.registry() == shared.constant().registry.unwrap(),
    ensures
        out.2@.contains(seen@), out.2@.contains(shared.constant().initial),
        terminal_valid(shared.constant(), out.0, out.2@, held::<S>(front)),
        remaining_from(shared.constant(), out.0, 0, held::<S>(front)),
        ready_word::<S>(shared.constant(), out.0, front, out.1, out.2@),
        0 <= r@.published <= r@.ticket <= w@.end,
        forall |p: int| #[trigger] out.0.1.contains_key(p) <==> r@.ticket <= p < w@.end,
        offer matches Some(o) ==> {
            let p = o.record().ticket;
            &&& out.0.1.contains_key(p) ==> S::item(out.0.1[p].0) == S::item(o.record().payload)
            &&& front matches Some(e) ==> p == e.ticket ==> e.claim.record() == o.record()
        },
    opens_invariants [shared.namespace()]
{
    let key = shared.constant();
    let tracked live = shared.into_inner();
    live_parts_valid(key, live);
    let tracked (parts, (authority, (_, journal))) = live;
    authority.agree(&w);
    physical_parts_valid(key, parts);
    parts.1.1.1.0.0.agree(&r);
    let window = Window::from_parts(parts.0);
    let tracked view;
    let tracked read;
    if front.is_some() {
        let tracked e = front.tracked_unwrap();
        S::spsc_parked_front_facts(slots, key.registry.unwrap(), r@.claim.unwrap(), seen@, e);
        if let Some(o) = offer {
            if e.ticket == o.record().ticket {
                e.claim.agrees_with(o);
            }
        }
        let tracked (item, cover) = ViewAt::new(e.readable);
        read = Some(item);
        view = seen.join(cover);
    } else {
        read = None;
        view = seen;
    }
    ThreadView::contains_trans(view@, seen@, w@.seen);
    ThreadView::contains_trans(view@, seen@, r@.seen);
    ThreadView::contains_trans(view@, r@.seen, key.initial);
    assert forall |i: usize| #[trigger] parts.1.1.0@.contains_key(i) implies
        view@.contains(parts.1.1.0@[i].1.message) by {
        let msg = parts.1.1.0@[i].1.message;
        if w@.seen.contains(msg) {
            ThreadView::contains_trans(view@, w@.seen, msg);
        } else {
            ThreadView::contains_trans(view@, r@.seen, msg);
        }
    };
    if let Some(o) = offer {
        let p = o.record().ticket;
        if window.rights.contains_key(p) {
            let tracked stored = journal.1.tracked_borrow(p);
            stored_agrees_with(stored, o);
            S::spsc_same_item_eq(o.record().payload, window.rights[p].0);
            assert(S::item(window.rights[p].0) == S::item(o.record().payload));
        }
    }
    let tracked state;
    if front.is_some() {
        let i = key.index(r@.ticket - 1);
        let cells = all_cells(parts.1.0, parts.1.1.1.0.1@);
        assert(agrees_with_window(key, window, cells, parts.1.1.0@, i));
        assert(r@.claim.unwrap().stamp == parts.1.1.0@[i].1.stamp);
        state = prepare_complete_claimed(key, parts, r, view@);
    } else {
        state = prepare_complete(key, parts, r, view@);
    }
    (state, read, view)
}

pub(in crate::queues) trait BoundedFinal<T>: SingleFinal<T> {
    proof fn finish_bounded(
        tracked protocol: Self::BoundedProtocol, slots: Seq<Self>, window: BoundedKey, initial: ThreadView,
        tracked w: PhysicalWriter, tracked r: PhysicalReader, tracked front: Option<Front<Self>>,
        tracked seen: ViewSeen, tracked offer: Option<&Offer<Self>>,
    ) -> (tracked out: (Self::Terminal, ViewSeen))
        requires
            Self::bounded_slots_match(protocol, slots, window, bounded_slot_namespace(), r.id(), w.id(), initial),
            !w@.reserved, seen@.contains(w@.seen),
            front_ready(slots, Self::protocol_registry(protocol), r, front, seen@),
            offer matches Some(o) ==> o.registry() == Self::protocol_registry(protocol),
        ensures
            out.1@.contains(seen@), out.1@.contains(initial),
            Self::suffix(slots, out.0, 0, out.1@),
            forall |p: int| #[trigger] Self::items(out.0).contains_key(p)
                <==> r@.published <= p < w@.end,
            front matches Some(e) ==> {
                &&& Self::items(out.0).contains_key(e.ticket)
                &&& Self::items(out.0)[e.ticket] == Self::item(e.claim.record().payload)
            },
            offer matches Some(o) ==> {
                let p = o.record().ticket;
                &&& r@.published <= p < w@.end ==> Self::items(out.0)[p] == Self::item(o.record().payload)
            },
        opens_invariants [bounded_slot_namespace()];
}

impl<T> BoundedFinal<T> for TaggedSlot<T> {
    #[verifier::spinoff_prover]
    proof fn finish_bounded(
        tracked protocol: Self::BoundedProtocol, slots: Seq<Self>, window: BoundedKey, initial: ThreadView,
        tracked w: PhysicalWriter, tracked r: PhysicalReader, tracked front: Option<Front<Self>>,
        tracked seen: ViewSeen, tracked offer: Option<&Offer<Self>>,
    ) -> (tracked out: (Self::Terminal, ViewSeen)) {
        expose_tagged_spsc_spec(slots);
        expose_tagged_link_constants::<T>(EMPTY);
        empty_slots::expose_tagged_protocol_registry(protocol);
        empty_slots::tagged_bounded_slots_match(
            protocol, slots, window, bounded_slot_namespace(), r.id(), w.id(), initial,
        );
        let key = protocol.shared_key();
        let registry = protocol.registry_id();
        let tracked _borrowed = protocol.borrow_slots_physical();
        let tracked shared = protocol.into_slots();
        assert(tagged_key(slots, key));
        let ghost original = front;
        let tracked (state, read, view) = settle::<T, Self>(slots, shared, w, r, front, seen, offer);
        let marker = |word: u8| word == LINK;
        scan_bounded(key, state, view@, held::<Self>(original), marker);
        let tracked loan;
        if original.is_some() {
            let e = original.unwrap();
            let fc = r@.claim.unwrap();
            tagged::tagged_parked_front_facts(slots, registry, fc, seen@, e);
            let i = key.index(e.ticket);
            assert(e.index == i);
            assert((Self::spsc_claim_history())(e.point) == (Self::spsc_claim_history())(state.0[i].0));
            assert(e.point == state.0[i].0);
            assert(e.message == state.3@.0[i].1);
            expose_tagged_item(e.claim.record().payload);
            let tracked value = read.tracked_unwrap();
            loan = Some((Ghost(e.ticket), value));
        } else {
            loan = None;
        }
        let tracked packet = pack_tagged_scan(slots, key, state, view@, loan);
        assert forall |p: int| #[trigger] Self::items(packet).contains_key(p)
            <==> r@.published <= p < w@.end by {
            assert(state.1.contains_key(p) <==> r@.ticket <= p < w@.end);
        };
        if let Some(o) = offer {
            let p = o.record().ticket;
            if r@.published <= p < w@.end {
                if p >= r@.ticket {
                    assert(state.1.contains_key(p));
                    expose_tagged_item(state.1[p].0);
                } else {
                    assert(original.unwrap().claim.record() == o.record());
                }
                assert(Self::items(packet)[p] == Self::item(o.record().payload));
            }
        }
        (packet, view)
    }
}

impl<T: CompactPointer> BoundedFinal<T> for PointerSlot<T> {
    #[verifier::spinoff_prover]
    proof fn finish_bounded(
        tracked protocol: Self::BoundedProtocol, slots: Seq<Self>, window: BoundedKey, initial: ThreadView,
        tracked w: PhysicalWriter, tracked r: PhysicalReader, tracked front: Option<Front<Self>>,
        tracked seen: ViewSeen, tracked offer: Option<&Offer<Self>>,
    ) -> (tracked out: (Self::Terminal, ViewSeen)) {
        expose_compact_spsc_spec(slots);
        expose_compact_link_constants::<T>(ptr::null_mut());
        empty_slots::expose_compact_protocol_registry(protocol);
        empty_slots::compact_bounded_slots_match(
            protocol, slots, window, bounded_slot_namespace(), r.id(), w.id(), initial,
        );
        let key = protocol.shared_key();
        let registry = protocol.registry_id();
        let tracked _borrowed = protocol.borrow_slots_physical();
        let tracked shared = protocol.into_slots();
        assert(compact_key(slots, key));
        let ghost original = front;
        let tracked (state, read, view) = settle::<T, Self>(slots, shared, w, r, front, seen, offer);
        let marker = |word: *mut u8| word.addr() == LINK_ADDRESS;
        scan_bounded(key, state, view@, held::<Self>(original), marker);
        let tracked loan;
        if original.is_some() {
            let e = original.unwrap();
            let fc = r@.claim.unwrap();
            compact::compact_parked_front_facts(slots, registry, fc, seen@, e);
            let i = key.index(e.ticket);
            assert(e.index == i);
            assert((Self::spsc_claim_history())(e.point) == (Self::spsc_claim_history())(state.0[i].0));
            assert(e.point == state.0[i].0);
            assert(e.message == state.3@.0[i].1);
            expose_compact_item(e.claim.record().payload);
            let tracked value = read.tracked_unwrap();
            loan = Some(CompactHeld { ticket: e.ticket, read: value });
        } else {
            loan = None;
        }
        let tracked packet = pack_compact_scan(slots, key, state, view@, loan);
        assert forall |p: int| #[trigger] Self::items(packet).contains_key(p)
            <==> r@.published <= p < w@.end by {
            assert(state.1.contains_key(p) <==> r@.ticket <= p < w@.end);
        };
        if let Some(o) = offer {
            let p = o.record().ticket;
            if r@.published <= p < w@.end {
                if p >= r@.ticket {
                    assert(state.1.contains_key(p));
                    expose_compact_item(state.1[p].0);
                } else {
                    assert(original.unwrap().claim.record() == o.record());
                }
                assert(Self::items(packet)[p] == Self::item(o.record().payload));
            }
        }
        (packet, view)
    }
}
} // verus!
