// verus: proven
//! The installer observes closure or the closer observes the installed value.

use super::{AttachTrace, CloseTrace, EdgeFlag, EdgeSlot};
use euhedral_weak_memory::atomic_weak::full_fence::*;
use vstd::prelude::*;

verus! {

pub(crate) proof fn receiver_seen<T>(
    slot: &EdgeSlot<T>, closed: &EdgeFlag,
    attach: AttachTrace, close: CloseTrace,
    installer_saw_closed: bool, closer_saw_receiver: bool,
)
    requires
        slot.attach_trace(closed, attach, installer_saw_closed),
        slot.close_trace(closed, close, closer_saw_receiver),
    ensures installer_saw_closed || closer_saw_receiver,
{
    if !installer_saw_closed && !closer_saw_receiver {
        let (publish, check) = attach;
        let (swap, fence, read) = close;
        sc_order_respects_sequence(publish, check);
        sc_load_before_later_write(check, swap);
        sc_order_respects_sequence(swap, fence);
        sc_fence_before_later_write(fence, read, publish);
        assert(sc_rank(publish) < sc_rank(publish));
    }
}

} // verus!

verus! {

/// The composed paths supply an eligible observation and cannot both win notification.
pub(crate) proof fn paired_notification<T>(
    slot: &EdgeSlot<T>, closed: &EdgeFlag, told: &EdgeFlag,
    attach: (AttachTrace, bool), close: (CloseTrace, bool),
    tracked attaching_right: Option<super::super::edge_flag::Right>,
    tracked closing_right: &Option<super::super::edge_flag::Right>,
)
    requires
        slot.attach_trace(closed, attach.0, attach.1),
        slot.close_trace(closed, close.0, close.1),
        attaching_right matches Some(right) ==> told.authorizes(right),
        *closing_right matches Some(right) ==> told.authorizes(right),
    ensures
        attach.1 || close.1,
        !(attaching_right.is_some() && closing_right.is_some()),
{
    receiver_seen(slot, closed, attach.0, close.0, attach.1, close.1);
    if attaching_right.is_some() && closing_right.is_some() {
        told.excludes_duplicate(attaching_right.tracked_unwrap(), closing_right.tracked_borrow());
    }
}

} // verus!
