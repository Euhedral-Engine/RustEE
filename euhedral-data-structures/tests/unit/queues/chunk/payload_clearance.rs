// verus: proven
//! Clears native tagged and compact cells from their original publication.

use crate::queues::chunk::{CompactPointer, EMPTY, FULL, PointerSlot, TaggedSlot};
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::atomic_weak::{group_view_history, load_relaxed, store_relaxed};
use euhedral_weak_memory::thread_view::group_thread_view_axioms;
use std::ptr;
use std::sync::atomic::Ordering;
use vstd::prelude::*;

verus! { broadcast use {group_view_history, group_thread_view_axioms}; }

#[verus_verify]
fn the_tagged_item_and_its_vacant_value_cell_survive_the_exact_clear<T>(item: T) {
    proof_decl! {
        let tracked initial;
        let tracked mut tag;
        let tracked mut view;
        let ghost empty;
    }
    let slot = {
        proof_with! { => (Tracked(initial), Tracked(tag), Tracked(view), Ghost(empty)) }
        TaggedSlot::<T>::initialize_payload()
    };
    proof_decl! { let tracked published; }
    {
        proof_with! { Tracked(initial), Tracked(&mut tag), Tracked(&mut view), Ghost(empty) => Tracked(published) }
        slot.publish_payload(item);
    }
    proof_decl! {
        let ghost stamp = published.receipt().timestamp;
        let ghost read;
    }
    let (observed, (_, observed_load)) = verus_exec_expr! {
        slot.state.observe_link::<()>(Tracked(&tag), Tracked(&mut view), Tracked(None))
    };
    proof! {
        read = observed_load@;
    }
    proof_decl! {
        published.recorded_tag(&slot, tag);
        assert(tag.hist().contains_timestamp(read.timestamp));
        assert(read.timestamp == stamp && observed == FULL);
        let ghost before = tag;
        let ghost start = view@;
        let tracked readable = published.access(&slot, tag, view);
        let tracked vacant;
        let ghost clear;
        let ghost after;
    }
    let recovered = {
        proof_with! {
            Tracked(readable), Tracked(&mut tag), Tracked(&mut view) => (Tracked(vacant), Ghost(clear), Ghost(after))
        }
        slot.take_payload()
    };
    proof! {
        assert(recovered == item);
        assert(vacant.value().id() == slot.value.id() && vacant.value().is_uninit());
        assert(clear.order == Ordering::Relaxed && stamp < clear.timestamp);
        assert(store_relaxed(before, tag, start, after, EMPTY, clear.timestamp, clear.message_view));
        assert(sees_latest(tag, view@, clear.timestamp));
    }
}

#[verus_verify]
fn the_original_compact_pointer_is_loaded_and_cleared_before_recovery<T: CompactPointer>(item: T) {
    proof_decl! { let tracked mut point; let tracked mut view; let ghost empty; }
    let slot = {
        proof_with! { => (Tracked(point), Tracked(view), Ghost(empty)) }
        PointerSlot::<T>::initialize_payload()
    };
    proof_decl! { let tracked published; }
    {
        proof_with! { Tracked(&mut point), Tracked(&mut view), Ghost(empty) => Tracked(published) }
        slot.publish_payload(item);
    }
    proof_decl! {
        let ghost stamp = published.stamp();
        let ghost pointer = published.raw();
        let ghost read;
    }
    let observed = {
        proof_with! { Tracked(&point), Tracked(&mut view), Tracked(None) => (_, Ghost(read)) }
        slot.ptr.observe_link::<()>()
    };
    proof_decl! {
        published.recorded_message(&slot, point);
        assert(point.hist().contains_timestamp(read.timestamp));
        assert(read.timestamp == stamp && observed == pointer);
        let ghost before = point;
        let ghost start = view@;
        let tracked readable = published.access(&slot, point, view);
        let ghost clear;
        let ghost load;
        let ghost loaded;
    }
    let recovered = {
        proof_with! { Tracked(readable), Tracked(&mut point), Tracked(&mut view) => (Ghost(clear), Ghost(load), Ghost(loaded)) }
        slot.take_payload()
    };
    proof! {
        assert(recovered == item);
        assert(load.order == Ordering::Relaxed && load.timestamp == stamp);
        assert(load_relaxed(before, start, loaded, pointer, load.timestamp, load.message_view));
        assert(clear.order == Ordering::Relaxed && stamp < clear.timestamp);
        assert(store_relaxed(before, point, loaded, view@, ptr::null_mut(), clear.timestamp, clear.message_view));
        assert(sees_latest(point, view@, clear.timestamp));
    }
}
