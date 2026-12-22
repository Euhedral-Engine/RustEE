// verus: proven
//! Affine custody for an interval of bounded FIFO tickets.

use vstd::prelude::*;

verus! {

pub(in crate::queues) open spec fn occupies<R>(entries: Map<int, R>, first: int, end: int) -> bool {
    forall |ticket: int| #[trigger] entries.contains_key(ticket) <==> first <= ticket < end
}

/// Moves the actual rear right into the vacant ticket.
pub(in crate::queues) proof fn append<R>(
    tracked entries: &mut Map<int, R>, first: int, end: int, limit: usize, tracked right: R,
)
    requires occupies(*old(entries), first, end), 0 <= end - first < limit,
    ensures
        *final(entries) == old(entries).insert(end, right),
        occupies(*final(entries), first, end + 1),
        end + 1 - first <= limit,
{
    assert(!entries.contains_key(end));
    entries.tracked_insert(end, right);
    assert forall |ticket: int| #[trigger] entries.contains_key(ticket) <==> first <= ticket < end + 1 by {
        if ticket != end {
            assert(old(entries).contains_key(ticket) <==> first <= ticket < end);
        }
    };
}

/// Removes and returns the unique right at the occupied front.
pub(in crate::queues) proof fn remove_front<R>(
    tracked entries: &mut Map<int, R>, first: int, end: int,
) -> (tracked right: R)
    requires occupies(*old(entries), first, end), first < end,
    ensures
        right == old(entries)[first],
        *final(entries) == old(entries).remove(first),
        occupies(*final(entries), first + 1, end),
        forall |ticket: int| first < ticket < end ==> #[trigger] final(entries)[ticket] == old(entries)[ticket],
{
    assert(entries.contains_key(first));
    let tracked right = entries.tracked_remove(first);
    assert forall |ticket: int| #[trigger] entries.contains_key(ticket) <==> first + 1 <= ticket < end by {
        if ticket != first {
            assert(old(entries).contains_key(ticket) <==> first <= ticket < end);
        }
    };
    right
}

} // verus!
