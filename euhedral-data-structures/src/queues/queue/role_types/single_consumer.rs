// verus: proven
//! Proof receipt types (`SpscDequeue`, `SpscPeek`) for public single-consumer operations.

#[cfg(verus_keep_ghost)]
use super::SpscEnqueue;
use crate::queues::chunk::SlotStorage;
use crate::queues::chunk::spsc_ops_types::SpscClaimed;
use vstd::prelude::*;

verus! {

/// Proof receipt witnessing that a single-consumer `poll`, `drain`, `drain_to`, `clear`, or
/// `QueuedBatch::next` removed `item` at `ticket`.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub tracked struct SpscDequeue<T, S: SlotStorage<T>> {
    phantom: core::marker::PhantomData<T>,
    tracked inner: SpscClaimed<S>,
}

impl<T, S: SlotStorage<T>> SpscDequeue<T, S> {
    pub closed spec fn registry(&self) -> vstd::tokens::InstanceId {
        self.inner.registry()
    }

    pub closed spec fn ticket(&self) -> int {
        self.inner.record().ticket
    }

    pub closed spec fn item(&self) -> T {
        S::item(self.inner.record().payload)
    }

    pub(in crate::queues) proof fn wrap(tracked inner: SpscClaimed<S>) -> (tracked receipt: Self)
        ensures
            receipt.registry() == inner.registry(),
            receipt.ticket() == inner.record().ticket,
            receipt.item() == S::item(inner.record().payload),
    {
        Self { phantom: core::marker::PhantomData, inner }
    }

    /// Ties a dequeued item at `ticket` to the matching [`SpscEnqueue`] publication.
    pub proof fn agrees_with(tracked &self, tracked enq: &SpscEnqueue<T, S>)
        requires
            self.registry() == enq.registry(),
            self.ticket() == enq.ticket(),
        ensures
            self.item() == enq.item(),
    {
        let tracked enq_inner = enq.borrow_inner();
        self.inner.agrees_with(enq_inner);
    }
}

/// Borrowed proof receipt witnessing that a single-consumer `peek` observed `item` at `ticket`.
#[allow(dead_code, reason = "proof-only receipt erased from native builds")]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub tracked struct SpscPeek<'a, T, S: SlotStorage<T>> {
    phantom: core::marker::PhantomData<T>,
    tracked inner: &'a SpscClaimed<S>,
}

impl<'a, T, S: SlotStorage<T>> SpscPeek<'a, T, S> {
    pub closed spec fn registry(&self) -> vstd::tokens::InstanceId {
        self.inner.registry()
    }

    pub closed spec fn ticket(&self) -> int {
        self.inner.record().ticket
    }

    pub closed spec fn item(&self) -> T {
        S::item(self.inner.record().payload)
    }

    pub(in crate::queues) proof fn wrap(tracked inner: &'a SpscClaimed<S>) -> (tracked receipt: Self)
        ensures
            receipt.registry() == inner.registry(),
            receipt.ticket() == inner.record().ticket,
            receipt.item() == S::item(inner.record().payload),
    {
        Self { phantom: core::marker::PhantomData, inner }
    }

    /// Ties a peeked item at `ticket` to the matching [`SpscEnqueue`] publication.
    pub proof fn agrees_with(tracked &self, tracked enq: &SpscEnqueue<T, S>)
        requires
            self.registry() == enq.registry(),
            self.ticket() == enq.ticket(),
        ensures
            self.item() == enq.item(),
    {
        let tracked enq_inner = enq.borrow_inner();
        self.inner.agrees_with(enq_inner);
    }
}

pub(in crate::queues) proof fn wrap_dequeue_map<T, S: SlotStorage<T>>(
    tracked raw: Map<int, SpscClaimed<S>>,
    len: int,
    reg: vstd::tokens::InstanceId,
    base_ticket: int,
) -> (tracked wrapped: Map<int, SpscDequeue<T, S>>)
    requires
        0 <= len,
        forall |i: int| #[trigger] raw.contains_key(i) <==> 0 <= i < len,
        forall |i: int| 0 <= i < len ==> {
            let c = #[trigger] raw[i];
            &&& c.registry() == reg
            &&& c.record().ticket == base_ticket + i
        },
    ensures
        forall |i: int| #[trigger] wrapped.contains_key(i) <==> 0 <= i < len,
        forall |i: int| 0 <= i < len ==> {
            let d = #[trigger] wrapped[i];
            &&& d.registry() == reg
            &&& d.ticket() == base_ticket + i
            &&& d.item() == S::item(raw[i].record().payload)
        },
    decreases len,
{
    if len == 0 {
        Map::tracked_empty()
    } else {
        let tracked mut rest = raw;
        let tracked last = rest.tracked_remove(len - 1);
        let tracked mut out = wrap_dequeue_map(rest, len - 1, reg, base_ticket);
        out.tracked_insert(len - 1, SpscDequeue::wrap(last));
        out
    }
}

pub(in crate::queues) proof fn append_dequeue_map<T, S: SlotStorage<T>>(
    tracked first: &mut Map<int, SpscDequeue<T, S>>,
    first_len: int,
    tracked second: Map<int, SpscDequeue<T, S>>,
    second_len: int,
    reg: vstd::tokens::InstanceId,
    base_ticket: int,
)
    requires
        0 <= first_len,
        0 <= second_len,
        forall |i: int| #[trigger] old(first).contains_key(i) <==> 0 <= i < first_len,
        forall |i: int| 0 <= i < first_len ==> {
            let d = #[trigger] old(first)[i];
            &&& d.registry() == reg
            &&& d.ticket() == base_ticket + i
        },
        forall |i: int| #[trigger] second.contains_key(i) <==> 0 <= i < second_len,
        forall |i: int| 0 <= i < second_len ==> {
            let d = #[trigger] second[i];
            &&& d.registry() == reg
            &&& d.ticket() == base_ticket + first_len + i
        },
    ensures
        forall |i: int| #[trigger] final(first).contains_key(i) <==> 0 <= i < first_len + second_len,
        forall |i: int| 0 <= i < first_len + second_len ==> {
            let d = #[trigger] final(first)[i];
            &&& d.registry() == reg
            &&& d.ticket() == base_ticket + i
        },
    decreases second_len,
{
    if second_len > 0 {
        let tracked mut rest = second;
        let tracked last = rest.tracked_remove(second_len - 1);
        append_dequeue_map(first, first_len, rest, second_len - 1, reg, base_ticket);
        first.tracked_insert(first_len + second_len - 1, last);
    }
}

} // verus!
