// verus: proven
#[cfg(verus_keep_ghost)]
use euhedral_data_structures::queues::{
    MpCycleBudget, MpCycleObserver, MpLiveSession, MpOfferReceipt, TaggedSlot,
};
use euhedral_data_structures::queues::{Multi, Producer};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};
use vstd::prelude::*;

verus! {

broadcast use group_thread_view_axioms;

} // verus!

#[inline]
#[verus_spec(
    with Tracked(session): Tracked<&MpLiveSession<T, TaggedSlot<T>>>,
        Tracked(observer): Tracked<&MpCycleObserver>,
        Tracked(budget): Tracked<&mut MpCycleBudget>,
        Tracked(view): Tracked<&mut ViewSeen>
        -> receipt: Tracked<MpOfferReceipt<T, TaggedSlot<T>>>
    requires
        session.matches_producer(producer),
        !session.is_bounded(),
        session.owns_budget(old(budget)),
        session.observer_ready(observer, old(view)@),
        old(budget).remaining() >= 2,
    ensures
        final(view)@.contains(old(view)@),
        session.owns_budget(final(budget)),
        final(budget).remaining() == old(budget).remaining() - 2,
        session.observer_ready(observer, final(view)@),
        receipt@.accepted(),
        receipt@.item() == Some(item),
        session.published_offer(&receipt@, item),
    opens_invariants any
)]
#[allow(
    clippy::unused_unit,
    reason = "the verified signature returns a tracked receipt"
)]
pub(super) fn publish<T>(producer: &Producer<T, Multi>, item: T) {
    proof_with! { Tracked(session), Tracked(observer), Tracked(budget), Tracked(view) => Tracked(receipt) }
    let result = producer.offer(item);
    if result.is_err() {
        unreachable!("upstream handle queues are unbounded");
    }
    proof_with! { |= Tracked(receipt) }
    ()
}
