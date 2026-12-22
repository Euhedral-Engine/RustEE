// verus: proven
//! Identifies the original compact parking state through its actual Core allocation.

use crate::queues::chunk::{CompactPointer, PointerSlot};
use crate::queues::core::Core;
use crate::queues::queue_utils::MAX_SIZE;
use std::sync::Arc;
use vstd::prelude::*;

#[verus_verify]
fn compact_parking_tracks_its_original_allocation<T: CompactPointer>() {
    proof! { assert(2 < MAX_SIZE) by (compute); }
    proof_decl! {
        let tracked left_role;
        let tracked left_view;
        let tracked left_start;
        let tracked left_pending;
    }
    let mut left = {
        proof_with! { Ghost(false) => (_, _, Tracked(left_role), Tracked(left_view), Tracked(left_start), Tracked(left_pending)) }
        Core::<T, PointerSlot<T>>::bounded(1, false, true)
    };
    proof_decl! { let tracked left_packet; }
    {
        proof_with! { Ghost(1), Ghost(3), Tracked(left_start), Tracked(&left_pending) => Tracked(left_packet) }
        left.attach_compact_bounded_protocol();
    }
    let left_owner = Arc::new(left);
    verus_exec_expr! { Core::register_arc(&left_owner, Tracked(left_pending)) };

    proof_decl! {
        let tracked right_start;
        let tracked right_pending;
    }
    let mut right = {
        proof_with! { Ghost(false) => (_, _, _, _, Tracked(right_start), Tracked(right_pending)) }
        Core::<T, PointerSlot<T>>::bounded(2, false, true)
    };
    {
        proof_with! { Ghost(2), Ghost(3), Tracked(right_start), Tracked(&right_pending) => _ }
        right.attach_compact_bounded_protocol();
    }
    let right_owner = Arc::new(right);
    verus_exec_expr! { Core::register_arc(&right_owner, Tracked(right_pending)) };

    let typed = verus_exec_expr! { left_owner.borrow_compact_bounded_protocol() };
    proof! {
        let tracked left = typed.get();
        let tracked role = left_role.tracked_unwrap();
        assert(role.matches(&left_owner.role_fields().consumer_flag()));
        assert(left_view@.contains(role.required_view()));
        assert(left.reader_id() == left_packet.0.id());
        assert(left_owner.bounded_capacity() == Some(1));
        assert(right_owner.bounded_capacity() == Some(2));
        assert(left.window_key().matches_core(&*left_owner));
        assert(!left.window_key().matches_core(&*right_owner));
        let tracked _parking = left.borrow_parking(&*left_owner);
    }
}

#[verus_verify]
fn the_held_compact_constructor_transfers_its_idle_receipt_once<T: CompactPointer>() {
    proof! { assert(1 < MAX_SIZE) by (compute); }
    proof_decl! {
        let tracked producer;
        let tracked consumer;
        let tracked start;
        let tracked pending;
        let tracked prepared;
    }
    let mut core = {
        proof_with! { Ghost(true) => (Tracked(producer), _, Tracked(consumer), _, Tracked(start), Tracked(pending)) }
        Core::<T, PointerSlot<T>>::bounded(1, true, true)
    };
    {
        proof_with! { Ghost(1), Ghost(true), Tracked(start), Tracked(&pending), Tracked(consumer), Tracked(producer) => Tracked(prepared) }
        core.prepare_bounded_handles();
    }
    proof_decl! {
        let ghost actors = prepared.0.attached.unwrap();
        let ghost enrolled = core.reader_parking_id();
        crate::queues::chunk::empty_slots::compact_parking_id(core.compact_bounded_protocol());
        let tracked idle;
    }
    {
        proof_with! { Ghost(actors), Tracked(&pending) => Tracked(idle) }
        core.take_initial_compact_parking();
    }
    proof! {
        assert(enrolled == Some(idle.id()));
        assert(idle.mark().is_none());
        assert(!core.compact_bounded_protocol().has_parking_start());
    }
    let owner = Arc::new(core);
    verus_exec_expr! { Core::register_arc(&owner, Tracked(pending)) };
}

#[verus_verify]
fn the_free_compact_constructor_transfers_its_idle_receipt_once<T: CompactPointer>() {
    proof! { assert(1 < MAX_SIZE) by (compute); }
    proof_decl! {
        let tracked start;
        let tracked pending;
        let tracked prepared;
    }
    let mut core = {
        proof_with! { Ghost(true), Ghost(true) => (_, _, _, _, Tracked(start), Tracked(pending)) }
        Core::<T, PointerSlot<T>>::bounded_with_role_start(1, false, false)
    };
    {
        proof_with! { Ghost(1), Ghost(true), Tracked(start), Tracked(&pending) => Tracked(prepared) }
        core.prepare_bounded_free();
    }
    proof_decl! {
        let ghost actors = prepared.attached.unwrap();
        let ghost enrolled = core.reader_parking_id();
        crate::queues::chunk::empty_slots::compact_parking_id(core.compact_bounded_protocol());
        let tracked idle;
    }
    {
        proof_with! { Ghost(actors), Tracked(&pending) => Tracked(idle) }
        core.take_initial_compact_parking();
    }
    proof! {
        assert(enrolled == Some(idle.id()));
        assert(idle.mark().is_none());
        assert(!core.compact_bounded_protocol().has_parking_start());
    }
    let owner = Arc::new(core);
    verus_exec_expr! { Core::register_arc(&owner, Tracked(pending)) };
}
