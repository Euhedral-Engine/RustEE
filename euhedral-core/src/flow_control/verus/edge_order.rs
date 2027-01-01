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
