// verus: proven
//! The installer observes closure or the closer observes the installed value.

use super::publication::{Seal, Stamp, agree};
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

/// The successful attachment and winning close are the only notification callers.
pub(crate) proof fn paired_notification<T>(
    slot: &EdgeSlot<T>, closed: &EdgeFlag, told: &EdgeFlag,
    attach: (AttachTrace, bool), close: (CloseTrace, bool),
    attaching: Option<(Event, Event)>, closing: Option<(Event, Event)>,
    tracked sent: &Stamp<T>, tracked acquired: Option<Stamp<T>>,
    tracked attaching_right: Option<super::super::edge_flag::Right>,
    tracked closing_right: &Option<super::super::edge_flag::Right>,
)
    requires
        slot.attach_trace(closed, attach.0, attach.1),
        slot.close_trace(closed, close.0, close.1),
        sent.loc() == slot.publication(), sent.value() is Published,
        acquired.is_some() == close.1,
        acquired matches Some(stamp) ==> stamp.loc() == slot.publication() && stamp.value() is Published,
        // The receiver selector accepts the installed receiver.
        attach.1 ==> attaching.is_some(),
        close.1 ==> closing.is_some(),
        attaching matches Some(events) ==> told.attempt(events, attaching_right.is_some()),
        closing matches Some(events) ==> told.attempt(events, closing_right.is_some()),
        // Only these two operations can set this receiver's notification flag.
        attaching matches Some(events) ==> (
            attaching.unwrap().0 == events.1 || (closing matches Some(other) && other.0 == events.1)
        ),
        closing matches Some(events) ==> (
            closing.unwrap().0 == events.1 || (attaching matches Some(other) && other.0 == events.1)
        ),
        attaching_right matches Some(right) ==> told.authorizes(right),
        *closing_right matches Some(right) ==> told.authorizes(right),
    ensures
        acquired matches Some(stamp) ==> stamp.value() == sent.value(),
        attaching_right.is_some() != closing_right.is_some(),
{
    if acquired.is_some() {
        agree(sent, acquired.tracked_borrow());
    }
    receiver_seen(slot, closed, attach.0, close.0, attach.1, close.1);
    if attaching_right.is_some() && closing_right.is_some() {
        told.excludes_duplicate(attaching_right.tracked_unwrap(), closing_right.tracked_borrow());
    }
}

} // verus!
