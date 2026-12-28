// verus: proven
//! Borrows the exact compact FIFO publication using the native peek leaf.

use crate::queues::chunk::compact_allocation::compact_payload_word;
use crate::queues::chunk::compact_payload::physical::{PublicationParts, packed_item, records};
use crate::queues::chunk::compact_payload::{CompactPublication, CompactRead};
use crate::queues::chunk::{CompactPointer, PointerSlot};
use crate::queues::verus::bounded_physical::front_loan::{restore, withdraw};
use crate::queues::verus::bounded_physical::live::{
    LiveInterval, LiveParts, finish_clear_live, live_parts_valid, receive_live,
};
use crate::queues::verus::bounded_physical::{
    ClaimedHistory, PhysicalKey, PhysicalReader, physical_parts_valid,
};
use crate::queues::verus::front_history::{FrontMessage, FrontRead};
use crate::queues::verus::publication_registry::{ClaimedPublication, EnqueuedPublication};
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history};
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;

verus! {
broadcast use {group_view_history, group_thread_view_axioms};

type Key<T> = PhysicalKey<PublicationParts<T>, (), *mut u8>;
type Live<T> = LiveParts<PublicationParts<T>, (), *mut u8>;
type Claim<T> = ClaimedPublication<PublicationParts<T>, *mut u8>;
type Held<T> = (Claim<T>, CompactRead<T>);
type Enqueue<T> = EnqueuedPublication<PublicationParts<T>, *mut u8>;

spec fn front_ready<T: CompactPointer>(
    slot: &PointerSlot<T>, slots: Seq<PointerSlot<T>>, key: Key<T>, live: Live<T>,
    reader: PhysicalReader, view: ViewSeen, enqueue: Enqueue<T>,
) -> bool {
    let index = key.index(reader@.ticket);
    &&& LiveInterval::inv(key, live)
    &&& reader.id() == key.reader && reader@.at_published_head() && !reader@.republished && !reader@.front_parked && !reader@.parked
    &&& view@.contains(reader@.seen)
    &&& index < slots.len() && index < key.window.cells.len()
    &&& live.0.1.0.contains_key(index)
    &&& *slot == slots[index as int]
    &&& slot.bounded_word() == key.window.cells[index as int]
    &&& key.records == |i: usize, payload: PublicationParts<T>, point: AtomicPointsTo<*mut u8>,
        message: FrontMessage<*mut u8>| records(slots, i, payload, point, message)
    &&& key.vacancy == core::ptr::null_mut::<u8>()
    &&& key.payload == compact_payload_word()
    &&& key.claim_history == |point: AtomicPointsTo<*mut u8>| ClaimedHistory::Pointer(Ghost(point))
    &&& key.vacant == |_: usize, _: (), _: euhedral_weak_memory::thread_view::ThreadView| true
    &&& key.registry == Some(enqueue.registry()) && enqueue.record().ticket == reader@.ticket
}
}

#[verus_verify]
#[verus_spec(hit =>
    with Ghost(slots): Ghost<Seq<PointerSlot<T>>>, Ghost(key): Ghost<Key<T>>,
        Tracked(live): Tracked<Live<T>>, Tracked(reader): Tracked<&mut PhysicalReader>,
        Tracked(view): Tracked<&mut ViewSeen>, Tracked(enqueue): Tracked<&Enqueue<T>>
        -> retained: (Tracked<Live<T>>, Tracked<Option<Held<T>>>, Ghost<FrontRead<*mut u8>>)
    requires front_ready(slot, slots, key, live, *old(reader), *old(view), *enqueue),
    ensures
        LiveInterval::inv(key, retained.0@),
        final(reader)@.published == old(reader)@.published, !final(reader)@.parked, !final(reader)@.loaned(),
        hit == retained.1@.is_some(),
        hit == retained.2@.publication.is_some(),
        retained.2@.point == live.0.1.0[key.index(old(reader)@.ticket)].0,
        retained.2@.at(slot.bounded_word(), old(reader)@.ticket, key.index(old(reader)@.ticket),
            key.vacancy, old(view)@, final(view)@),
        !hit ==> final(reader)@ == old(reader)@ && retained.0@ == live,
        retained.1@ matches Some(held) ==> {
            &&& held.0.record() == enqueue.record()
            &&& held.1.item() == packed_item(enqueue.record().payload)
            &&& held.1.stamp() == held.0.record().message.stamp
            &&& held.1.raw() == held.0.record().message.word
            &&& sees_latest(retained.2@.point, final(view)@, held.1.stamp())
            &&& final(view)@.contains(held.1.required_view())
            &&& final(reader)@.ticket == old(reader)@.ticket + 1
            &&& final(reader)@.claim matches Some(front) && {
                &&& front.slot == retained.2@.point.loc()
                &&& front.stamp == held.1.stamp()
                &&& front.history == ClaimedHistory::Pointer(Ghost(retained.2@.point))
            }
            &&& final(reader).id() == old(reader).id()
            &&& final(reader)@.seen == old(reader)@.seen
            &&& retained.0@.0.1.0 == live.0.1.0
            &&& held.1.matches(slot, retained.0@.0.1.0[key.index(old(reader)@.ticket)].0)
        },
        final(view)@.contains(old(view)@),
    opens_invariants none
    no_unwind
)]
fn compact_front_peek<T: CompactPointer>(slot: &PointerSlot<T>) -> bool {
    proof_decl! {
        let ghost before = view@;
        let ghost index = key.index(reader@.ticket);
        live_parts_valid(key, live);
        physical_parts_valid(key, live.0);
        live.0.1.1.1.0.0.agree(reader);
        assert(live.0.1.1.1.0.1@.is_none());
        assert(live.0.1.0.contains_key(index));
        let tracked point = &live.0.1.0.tracked_borrow(index).0;
        slot.bounded_word_is_tag();
        assert(slot.ptr.loc() == point.loc());
        let ghost load;
    }
    let observed = {
        proof_with! { Tracked(point), Tracked(&mut *view), Tracked(None) => (_, Ghost(load)) }
        slot.ptr.observe_link::<T>()
    };
    proof_decl! {
        let tracked (live, packed, Ghost(acquire), claim) =
            receive_live(key, live, reader, before, view@, observed, load);
        let tracked restored;
        let tracked held;
    }
    let hit = if observed.addr() == 0 {
        proof! {
            assert(acquire.publication.is_none());
            restored = live;
            held = None;
        }
        false
    } else {
        proof_decl! {
            let tracked packed = packed.tracked_unwrap();
            let tracked claim = claim.tracked_unwrap();
            let tracked (rest, loan) = withdraw(key, live, reader);
            claim.agrees_with(enqueue);
            assert(loan.cell().0 == acquire.point);
            assert(loan.message().stamp == acquire.publication.unwrap().stamp);
            let tracked publication = CompactPublication::unpack_recorded(
                slots, index, packed, acquire.point, acquire.publication.unwrap());
            let tracked readable = publication.access(slot, acquire.point, *view);
        }
        {
            proof_decl! { let tracked point = loan.borrow_point(); }
            // SAFETY: The consumer handoff covers the previous clear.
            // The acquired item and word remain on loan during this borrow.
            let item = unsafe {
                proof_with! { Tracked(&readable), Tracked(point), Tracked(&*view) }
                slot.peek_payload()
            };
            proof! { assert(*item == packed_item(enqueue.record().payload)); }
        }
        proof! {
            restored = restore(key, rest, reader, loan);
            held = Some((claim, readable));
        }
        true
    };
    proof_with! { |= (Tracked(restored), Tracked(held), Ghost(acquire)) }
    hit
}

/// Repeats the original native peek and takes the same publication under an ordered handoff.
#[verus_verify]
#[verus_spec(item =>
    with Ghost(slots): Ghost<Seq<PointerSlot<T>>>, Ghost(key): Ghost<Key<T>>,
        Tracked(live): Tracked<Live<T>>, Tracked(reader): Tracked<&mut PhysicalReader>,
        Tracked(view): Tracked<&mut ViewSeen>, Tracked(enqueue): Tracked<&Enqueue<T>>
        -> cleared: Tracked<Live<T>>
    requires
        front_ready(slot, slots, key, live, *old(reader), *old(view), *enqueue),
        ({
            let point = live.0.1.0[key.index(old(reader)@.ticket)].0;
            let record = enqueue.record();
            &&& sees_latest(point, old(view)@, record.message.stamp)
            &&& point.hist().get_value(record.message.stamp) == Some(record.message.word)
            &&& record.message.word.addr() != 0
        }),
    ensures
        item == packed_item(enqueue.record().payload),
        LiveInterval::inv(key, cleared@),
        final(reader)@.ticket == old(reader)@.ticket + 1,
        final(reader)@.published == old(reader)@.published,
        final(reader)@.claim.is_none(), final(reader)@.seen == final(view)@,
    opens_invariants any
    no_unwind
)]
fn the_ordered_front_can_be_peeked_twice_and_taken<T: CompactPointer>(slot: &PointerSlot<T>) -> T {
    proof_decl! {
        let ghost before_peek = view@;
        let ghost index = key.index(reader@.ticket);
        let ghost prior_point = live.0.1.0[index].0;
        let tracked live_after_peek;
        let tracked held;
        let ghost acquire;
    }
    let observed = {
        proof_with! {
            Ghost(slots), Ghost(key), Tracked(live), Tracked(&mut *reader), Tracked(&mut *view), Tracked(enqueue)
                => (Tracked(live_after_peek), Tracked(held), Ghost(acquire))
        }
        compact_front_peek(slot)
    };
    proof_decl! {
        assert(acquire.point == prior_point);
        assert(observed) by {
            assert(acquire.read.timestamp >= enqueue.record().message.stamp);
            assert(acquire.point.hist().contains_timestamp(acquire.read.timestamp));
            assert(acquire.read.timestamp == enqueue.record().message.stamp);
            assert(acquire.word == enqueue.record().message.word);
        }
        let tracked (claim, readable) = held.tracked_unwrap();
        let ghost snapshot = live_after_peek;
        let ghost reader_before_loan = reader@;
        let tracked (rest, loan) = withdraw(key, live_after_peek, reader);
        assert(loan.cell().0 == prior_point);
        assert(reader@.claim.unwrap().history == ClaimedHistory::Pointer(Ghost(loan.cell().0)));
    }
    {
        proof_decl! { let tracked point = loan.borrow_point(); }
        // SAFETY: The consumer handoff covers the previous clear.
        // The acquired item and word remain on loan during this borrow.
        let again = unsafe {
            proof_with! { Tracked(&readable), Tracked(point), Tracked(&*view) }
            slot.peek_payload()
        };
        proof! { assert(*again == packed_item(claim.record().payload)); }
    }
    proof_decl! {
        let tracked restored = restore(key, rest, reader, loan);
        assert(restored.0.0 == snapshot.0.0);
        assert(restored.0.1.0 =~= snapshot.0.1.0);
        assert(restored.0.1.1.0 == snapshot.0.1.1.0);
        assert(restored.0.1.1.1.1 == snapshot.0.1.1.1.1);
        assert(restored.1 == snapshot.1);
        assert(restored.0.1.1.1.0.1@.is_none());
        assert(reader@ == reader_before_loan);
        live_parts_valid(key, restored);
        physical_parts_valid(key, restored.0);
        restored.0.1.1.1.0.0.agree(reader);
        let ghost original = restored;
        let tracked ((positions, (mut cells, publications)), actors) = restored;
        let tracked (mut point, vacancy) = cells.tracked_remove(index);
        let ghost clear;
        let ghost reload;
        let ghost loaded;
    }
    let item = {
        proof_with! {
            Tracked(readable), Tracked(&mut point), Tracked(&mut *view)
                => (Ghost(clear), Ghost(reload), Ghost(loaded))
        }
        slot.take_payload()
    };
    proof_decl! {
        assert(reload.timestamp == claim.record().message.stamp);
        assert(item == packed_item(enqueue.record().payload));
        cells.tracked_insert(index, (point, vacancy));
        assert(cells =~= original.0.1.0.insert(index, (point, vacancy)));
        let tracked changed = ((positions, (cells, publications)), actors);
        let tracked next = finish_clear_live(key, original, changed, reader, clear, loaded, view@, ());
        assert(view@.contains(before_peek));
    }
    proof_with! { |= Tracked(next) }
    item
}
