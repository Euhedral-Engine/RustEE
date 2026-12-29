// verus: proven
//! The compact LINK Acquire and clear preserve the exact pointer history.

use crate::queues::chunk::link_clear::{LinkClearance, expose_compact_link_words};
use crate::queues::chunk::raw_owner::{DetachedChunk, recover_raw};
use crate::queues::chunk::successor::ChunkNext;
use crate::queues::chunk::{Chunk, CompactPointer, PointerSlot};
use crate::queues::queue_utils::LINK_ADDRESS;
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::atomic_weak::{group_view_history, store_relaxed};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use std::{ptr, sync::atomic::Ordering};
use vstd::prelude::*;

verus! {
broadcast use {group_thread_view_axioms, group_view_history};
}

#[verus_verify]
#[verus_spec(result =>
    requires marker.addr() == LINK_ADDRESS,
    ensures result.slot_values().len() == 2,
)]
fn compact_clear_records_the_original_acquired_pointer<T: CompactPointer>(
    marker: *mut u8,
) -> Box<Chunk<T, PointerSlot<T>>> {
    proof_decl! {
        let tracked mut tag;
        let tracked tag_seen;
        let ghost empty;
        let tracked mut next;
        let tracked next_seen;
        let ghost null;
        let tracked ready;
        let tracked custody;
    }
    let slot = {
        proof_with! { => (Tracked(tag), Tracked(tag_seen), Ghost(empty)) }
        PointerSlot::<T>::initialize_payload()
    };
    let successor_word = {
        proof_with! { => (Tracked(next), Tracked(next_seen), Ghost(null)) }
        ChunkNext::<Chunk<T, PointerSlot<T>>>::new()
    };
    let boxed = {
        proof_with! { => (_, _, _, _, _, _) }
        Chunk::<T, PointerSlot<T>>::new(2)
    };
    let owner = {
        proof_with! { => Tracked(ready) }
        DetachedChunk::from_box(boxed)
    };
    let raw = {
        proof_with! { => Tracked(custody) }
        owner.into_raw_parts()
    };
    proof_decl! {
        let ghost original = custody;
        let tracked mut seen = tag_seen.join(next_seen);
        next.get_timestamp_monotonic(seen@, next_seen@);
        let ghost before_stage = seen@;
        let tracked staged;
        let tracked link_right;
        let tracked released;
    }
    {
        proof_with! { Tracked(&mut next), Tracked(&mut seen), Tracked(custody), Tracked(ready),
        Tracked(None), Ghost(tag.loc()), Ghost(null) => (Tracked(staged), Tracked(link_right), _) }
        successor_word.stage(raw);
    }
    proof_decl! {
        tag.get_timestamp_monotonic(seen@, tag_seen@);
        ThreadView::contains_trans(seen@, before_stage, tag_seen@);
        let ghost vacant = tag;
        let ghost floor = seen@;
        tag.covers_initial(empty, ptr::null_mut::<u8>(), tag_seen@, floor);
    }
    {
        proof_with! { Tracked(&mut tag), Tracked(&mut seen), Tracked(link_right), Tracked(&next),
        Ghost(empty) => (Tracked(released), _) }
        slot.ptr.publish_link::<Chunk<T, PointerSlot<T>>>(marker);
    }
    proof_decl! { let tracked handoff; let ghost observed; let ghost published_tag = tag; }
    let word = {
        proof_with! { Tracked(&tag), Tracked(&mut seen), Tracked(Some(&released)) =>
        (Tracked(handoff), Ghost(observed)) }
        slot.ptr.observe_link::<Chunk<T, PointerSlot<T>>>()
    };
    proof_decl! {
        released.expose_record(tag);
        assert(observed.timestamp == released.receipt().timestamp);
        let tracked acquired = handoff.tracked_unwrap();
        let tracked moved;
        let tracked followed;
    }
    let pointer = {
        proof_with! { Tracked(&next), Tracked(&mut seen), Tracked(staged), Tracked(acquired),
        Ghost(None) => (Tracked(moved), Tracked(followed)) }
        successor_word.follow()
    };
    proof_decl! {
        expose_compact_link_words(&slot, word);
        assert(word == marker);
        assert(moved == original);
        let ghost before = seen@;
        vacant.covers_publication(tag, empty, floor, marker, observed.timestamp,
            observed.message_view, before);
    }
    let vacancy = verus_exec_expr! { unsafe {
        slot.clear_followed_link(Tracked(&mut tag), Tracked(&mut seen), Ghost(followed.link_receipt()))
    } };
    proof_decl! {
        let ghost cleared = vacancy@;
        assert(published_tag.hist().get_value(observed.timestamp) == Some(marker));
        assert(store_relaxed(published_tag, tag, before, seen@, ptr::null_mut::<u8>(),
            cleared.timestamp, cleared.message_view));
        assert(cleared.order == Ordering::Relaxed);
        assert(sees_latest(tag, seen@, cleared.timestamp));
    }
    {
        proof_with! { Tracked(&mut next), Tracked(&mut seen), Tracked(followed) }
        successor_word.clear();
    }
    verus_exec_expr! { unsafe { recover_raw(pointer, Tracked(moved), Tracked(seen)) } }
}
