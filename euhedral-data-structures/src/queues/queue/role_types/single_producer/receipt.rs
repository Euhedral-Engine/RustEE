// verus: proven
//! Proof receipt type and batch wrapping for public single-producer `offer` and `fill`.

use super::super::single_consumer::writer_bounds_observation;
use super::{Producer, Single};
use crate::queues::chunk::SlotStorage;
use crate::queues::chunk::spsc_ops_types::SpscEnqueued;
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;
use vstd::shared::Shared;

verus! {

/// Proof receipt witnessing that a single-producer `offer` or `fill` published `item` at `ticket`.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub tracked struct SpscEnqueue<T, S: SlotStorage<T>> {
    phantom: core::marker::PhantomData<T>,
    tracked inner: Shared<SpscEnqueued<S>>,
}

impl<T, S: SlotStorage<T>> SpscEnqueue<T, S> {
    pub closed spec fn registry(&self) -> vstd::tokens::InstanceId {
        self.inner@.registry()
    }

    pub closed spec fn ticket(&self) -> int {
        self.inner@.record().ticket
    }

    pub closed spec fn item(&self) -> T {
        S::item(self.inner@.record().payload)
    }

    /// Release publication `ThreadView` established by the slot store for this ticket.
    pub closed spec fn published_view(&self) -> ThreadView {
        self.inner@.record().message.message
    }

    /// Every publication precedes the next ticket, even after a different producer takes the role.
    pub proof fn before_writer(
        tracked &self, tracked producer: &Producer<T, Single, S>,
        tracked credit: vstd::invariant::OpenInvariantCredit, view: ThreadView,
    )
        requires
            producer.spsc_attached_at(view),
            self.registry() == producer.spsc_registry(),
        ensures 0 <= self.ticket() < producer.spsc_ticket(),
        opens_invariants [producer.spsc_slot_namespace()]
    {
        let tracked publication = self.borrow_inner().observe();
        writer_bounds_observation(producer, &publication, credit, view);
    }

    /// Duplicates this immutable publication witness.
    pub proof fn duplicate(tracked &self) -> (tracked copy: Self)
        ensures
            copy.registry() == self.registry(),
            copy.ticket() == self.ticket(),
            copy.item() == self.item(),
            copy.published_view() == self.published_view(),
    {
        Self { phantom: core::marker::PhantomData, inner: self.inner.clone() }
    }

    pub(in crate::queues) proof fn borrow_inner(tracked &self) -> (tracked inner: &SpscEnqueued<S>)
        ensures
            inner.registry() == self.registry(),
            inner.record().ticket == self.ticket(),
            S::item(inner.record().payload) == self.item(),
            inner.record().message.message == self.published_view(),
    {
        self.inner.borrow()
    }

    pub(in crate::queues) proof fn wrap(tracked inner: SpscEnqueued<S>) -> (tracked receipt: Self)
        ensures
            receipt.registry() == inner.registry(),
            receipt.ticket() == inner.record().ticket,
            receipt.item() == S::item(inner.record().payload),
            receipt.published_view() == inner.record().message.message,
    {
        Self { phantom: core::marker::PhantomData, inner: Shared::new(inner) }
    }
}

pub(super) proof fn wrap_receipt_map<T, S: SlotStorage<T>>(
    tracked raw: Map<int, SpscEnqueued<S>>,
    len: int,
    reg: vstd::tokens::InstanceId,
    base_ticket: int,
    items: Seq<T>,
    covering_view: ThreadView,
) -> (tracked wrapped: Map<int, SpscEnqueue<T, S>>)
    requires
        0 <= len <= items.len(),
        forall |i: int| #[trigger] raw.contains_key(i) <==> 0 <= i < len,
        forall |i: int| 0 <= i < len ==> {
            let enq = #[trigger] raw[i];
            &&& enq.registry() == reg
            &&& enq.record().ticket == base_ticket + i
            &&& S::item(enq.record().payload) == items[i]
            &&& covering_view.contains(enq.record().message.message)
        },
    ensures
        forall |i: int| #[trigger] wrapped.contains_key(i) <==> 0 <= i < len,
        forall |i: int| 0 <= i < len ==> {
            let enq = #[trigger] wrapped[i];
            &&& enq.registry() == reg
            &&& enq.ticket() == base_ticket + i
            &&& enq.item() == items[i]
            &&& covering_view.contains(enq.published_view())
        },
    decreases len,
{
    if len == 0 {
        Map::tracked_empty()
    } else {
        let tracked mut rest = raw;
        let tracked last = rest.tracked_remove(len - 1);
        let tracked mut out = wrap_receipt_map(rest, len - 1, reg, base_ticket, items, covering_view);
        out.tracked_insert(len - 1, SpscEnqueue::wrap(last));
        out
    }
}

pub(super) proof fn record_enqueue_map<T, S: SlotStorage<T>>(
    tracked dst: &mut Map<int, SpscEnqueue<T, S>>,
    tracked wrapped: &Map<int, SpscEnqueue<T, S>>,
    len: int,
    base_ticket: int,
)
    requires
        0 <= len,
        forall |i: int| 0 <= i < len ==> #[trigger] wrapped.contains_key(i),
    ensures
        forall |t: int| !(base_ticket <= t < base_ticket + len) ==> (
            #[trigger] final(dst).contains_key(t) == old(dst).contains_key(t)
            && (old(dst).contains_key(t) ==> final(dst)[t] == old(dst)[t])
        ),
        forall |i: int| 0 <= i < len ==> {
            &&& #[trigger] final(dst).contains_key(base_ticket + i)
            &&& final(dst)[base_ticket + i].registry() == wrapped[i].registry()
            &&& final(dst)[base_ticket + i].ticket() == wrapped[i].ticket()
            &&& final(dst)[base_ticket + i].item() == wrapped[i].item()
            &&& final(dst)[base_ticket + i].published_view() == wrapped[i].published_view()
        },
    decreases len,
{
    if len > 0 {
        record_enqueue_map(dst, wrapped, len - 1, base_ticket);
        let tracked copy = wrapped.tracked_borrow(len - 1).duplicate();
        dst.tracked_insert(base_ticket + len - 1, copy);
    }
}

} // verus!
