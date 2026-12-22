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
