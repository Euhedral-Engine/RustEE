// verus: proven
//! An actual old-chunk poll preserves the frozen boundary.

use crate::queues::chunk::tagged_payload::PublishedValue;
use crate::queues::chunk::{Chunk, FULL};
use crate::queues::queue_utils::{RESIZING, RingLayout};
use crate::queues::sp_access::QueueWord;
use crate::queues::sp_access::verus::{HeadCursor, HeadRight, ResizeClaim};
use crate::queues::verus::sp_credit::{represents, sees_latest};
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

verus! {
broadcast use group_view_history;
}

#[verus_verify]
#[verus_spec(item =>
    with Tracked(claim): Tracked<&ResizeClaim>, Tracked(head): Tracked<&mut HeadRight>,
        Tracked(cursor): Tracked<HeadCursor>, Tracked(published): Tracked<PublishedValue<T>>,
        Tracked(tag): Tracked<&mut AtomicPointsTo<u8>>, Tracked(view): Tracked<&mut ViewSeen>,
        Ghost(vacant): Ghost<nat>
    requires
        word.loc() == old(head).word().loc(),
        chunk.slot_values().len() == ring.slots(),
        cursor.at(ticket), !cursor.position().pending,
        cursor.position().completed < cursor.position().limit,
        claim.before_boundary(*old(head), cursor),
        claim.sample().ticket & RESIZING == 0,
        represents(claim.sample().ticket, claim.sample().logical_tail),
        {
            let index = (ticket as int / 2) % ring.slots() as int;
            let slot = &chunk.slot_values()[index];
            &&& 0 <= index < ring.slots()
            &&& slot.bounded_word() == old(tag).loc()
            &&& published.matches(slot, *old(tag))
        },
        sees_latest(*old(tag), old(view)@, published.receipt().timestamp),
        sees_latest(old(head).word(), old(view)@, old(head).tip()),
        cursor.position().logical() == claim.sample().logical_tail ==> {
            &&& claim.boundary_slot(*old(tag), vacant)
            &&& old(tag).get_timestamp(old(view)@) matches Some(floor) && vacant <= floor
        },
    ensures
        item == published.item(),
        final(head).valid(), final(head).word().loc() == claim.head(),
        final(head).positions()[final(head).tip()] <= claim.sample().logical_tail,
    opens_invariants any
)]
fn a_full_old_slot_can_only_advance_to_the_boundary<T>(
    chunk: &Chunk<T>,
    ring: &RingLayout,
    word: &QueueWord,
    ticket: i64,
) -> T {
    let index = ring.index(ticket);
    let slot = verus_exec_expr! { unsafe { chunk.slot_by_index(index) } };
    proof_decl! {
        slot.bounded_word_is_tag();
        let ghost before_read = view@;
        let ghost old_tag = *tag;
        let ghost original = cursor;
        let tracked mut cursor = cursor;
        let ghost read;
    }
    let (tag_word, (_, observed_load)) = verus_exec_expr! {
        slot.state.observe_link::<Chunk<T>>(Tracked(&*tag), Tracked(view), Tracked(None))
    };
    proof! {
        read = observed_load@;
    }
    proof_decl! {
        let ghost after_read = view@;
        published.recorded_tag(slot, *tag);
        assert(read.timestamp == published.receipt().timestamp);
        assert(tag_word == FULL);
        let tracked readable = published.access(slot, *tag, *view);
    }
    let item = {
        proof_with! { Tracked(readable), Tracked(tag), Tracked(view) => _ }
        slot.take_payload()
    };
    let advanced = {
        proof_with! { Tracked(&mut cursor) }
        QueueWord::sc_advance::<false>(ticket)
    };
    proof! {
        claim.advance_before_boundary(*head, original, cursor, old_tag, vacant, before_read, after_read, read);
        head.word().get_timestamp_monotonic(view@, before_read);
    }
    {
        proof_with! { Tracked(head), Tracked(view), Tracked(cursor) => _ }
        word.sc_publish_head(advanced);
    }
    item
}
