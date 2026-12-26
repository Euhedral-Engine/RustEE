// verus: proven
//! Proof receipt type and batch wrapping for public single-producer `offer` and `fill`.

use crate::queues::chunk::SlotStorage;
use crate::queues::chunk::spsc_ops_types::SpscEnqueued;
use vstd::prelude::*;

verus! {

/// Proof receipt witnessing that a single-producer `offer` or `fill` published `item` at `ticket`.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub tracked struct SpscEnqueue<T, S: SlotStorage<T>> {
    phantom: core::marker::PhantomData<T>,
    tracked inner: SpscEnqueued<S>,
}

impl<T, S: SlotStorage<T>> SpscEnqueue<T, S> {
    pub closed spec fn registry(&self) -> vstd::tokens::InstanceId {
        self.inner.registry()
    }

    pub closed spec fn ticket(&self) -> int {
        self.inner.record().ticket
    }

    pub closed spec fn item(&self) -> T {
        S::item(self.inner.record().payload)
    }

    pub(in crate::queues) proof fn borrow_inner(tracked &self) -> (tracked inner: &SpscEnqueued<S>)
        ensures
            inner.registry() == self.registry(),
            inner.record().ticket == self.ticket(),
            S::item(inner.record().payload) == self.item(),
    {
        &self.inner
    }

    pub(in crate::queues) proof fn wrap(tracked inner: SpscEnqueued<S>) -> (tracked receipt: Self)
        ensures
            receipt.registry() == inner.registry(),
            receipt.ticket() == inner.record().ticket,
            receipt.item() == S::item(inner.record().payload),
    {
        Self { phantom: core::marker::PhantomData, inner }
    }
}

pub(super) proof fn wrap_receipt_map<T, S: SlotStorage<T>>(
    tracked raw: Map<int, SpscEnqueued<S>>,
    len: int,
    reg: vstd::tokens::InstanceId,
    base_ticket: int,
    items: Seq<T>,
) -> (tracked wrapped: Map<int, SpscEnqueue<T, S>>)
    requires
        0 <= len <= items.len(),
        forall |i: int| #[trigger] raw.contains_key(i) <==> 0 <= i < len,
        forall |i: int| 0 <= i < len ==> {
            let enq = #[trigger] raw[i];
            &&& enq.registry() == reg
            &&& enq.record().ticket == base_ticket + i
            &&& S::item(enq.record().payload) == items[i]
        },
    ensures
        forall |i: int| #[trigger] wrapped.contains_key(i) <==> 0 <= i < len,
        forall |i: int| 0 <= i < len ==> {
            let enq = #[trigger] wrapped[i];
            &&& enq.registry() == reg
            &&& enq.ticket() == base_ticket + i
            &&& enq.item() == items[i]
        },
    decreases len,
{
    if len == 0 {
        Map::tracked_empty()
    } else {
        let tracked mut rest = raw;
        let tracked last = rest.tracked_remove(len - 1);
        let tracked mut out = wrap_receipt_map(rest, len - 1, reg, base_ticket, items);
        out.tracked_insert(len - 1, SpscEnqueue::wrap(last));
        out
    }
}

} // verus!
