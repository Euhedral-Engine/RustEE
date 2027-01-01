// verus: proven

use euhedral_data_structures::queues::{Consumer, Single};
#[cfg(verus_keep_ghost)]
use euhedral_data_structures::queues::{MpDequeue, MpLiveSession, TaggedSlot};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

#[inline]
#[verus_spec(result =>
    with Tracked(session): Tracked<&MpLiveSession<T, TaggedSlot<T>>>,
        Tracked(view): Tracked<&mut ViewSeen>
        -> dequeued: Tracked<Option<MpDequeue<T, TaggedSlot<T>>>>
    requires
        session.matches_consumer(old(consumer)),
        old(consumer).mp_attached_at(old(view)@),
    ensures
        session.matches_consumer(final(consumer)),
        final(consumer).mp_attached_at(final(view)@),
        final(view)@.contains(old(view)@),
        dequeued@.is_some() == result.is_some(),
        result matches Some(entry) ==> dequeued@ matches Some(receipt)
            && session.dequeued(&receipt) && receipt.item() == entry,
    opens_invariants any
)]
pub(super) fn poll<T>(consumer: &mut Consumer<T, Single>) -> Option<T> {
    proof_with! { Tracked(&mut *view), Tracked(None) => (_, _, Tracked(dequeued), _, _) }
    let result = consumer.poll();
    proof_decl! {
        session.bind_same_consumer(old(consumer), final(consumer));
        if let Some(receipt) = &dequeued {
            session.bind_dequeue(final(consumer), receipt);
        }
    }
    proof_with! { |= Tracked(dequeued) }
    result
}
