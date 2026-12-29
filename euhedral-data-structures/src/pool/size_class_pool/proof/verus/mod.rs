// verus: proven
//! Preissued return permissions for one class drain.

use crate::pool::banked_lifo::dispatch::{
    OrderObservation, Popped, SlotCustody, removed_tips, used_tagged_pop, witnessed_pop,
};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

mod custody;
mod vault;
mod vault_storage;

pub(in crate::pool::size_class_pool) use custody::{
    PairChain, SlotPair, actors_after_pop, actors_ready, chain_values, receipts_after_return,
    receipts_ready, skip_step, top, values_step,
};
pub(in crate::pool::size_class_pool) use vault::ValueVault;
pub use vault::{
    LedgerKey, SizeClassPoolAccess, SizeClassPoolGroup, ValuePublication, WithdrawnEntry,
    class_slots_of, tally,
};

use super::super::{
    CreditCall, CreditReceipt, CreditRequest, SizeClassPool, SizeClassPoolInitial, SlotReturn,
};

verus! {

/// Proof receipt returned by [`SizeClassPool::push`].
#[allow(dead_code, reason = "push receipts are used only in proofs")]
pub tracked struct PushReceipt {
    pub tracked invalid: Option<CreditCall>,
    pub tracked credit: Option<CreditReceipt>,
    pub tracked publication: Option<ValuePublication>,
    pub ghost slot: Option<u32>,
}

impl PushReceipt {
    pub open spec fn accepted(self) -> bool {
        self.publication.is_some()
    }

    pub open spec fn invalid_class(self) -> bool {
        self.invalid.is_some()
    }

    pub open spec fn full(self) -> bool {
        &&& self.invalid.is_none()
        &&& self.publication.is_none()
        &&& self.credit.is_some()
        &&& self.credit.unwrap().element().2.full()
    }
}

/// The winning physical update and the specific link it handed off.
pub ghost struct PopSource {
    pub(in crate::pool::size_class_pool) evidence: (Popped, SlotCustody, ThreadView),
}

/// Proof receipt returned by [`SizeClassPool::pop`].
#[allow(dead_code, reason = "pop receipts are used only in proofs")]
pub tracked struct PopReceipt {
    /// One available-order update by this scoped caller on success.
    pub ghost edit: Option<OrderObservation>,
    pub tracked entry: Option<WithdrawnEntry>,
    pub tracked returned: Option<SlotReturn>,
    pub tracked rights: ReturnRights,
    pub ghost source: Option<PopSource>,
}

impl PopReceipt {
    /// The physical tips before and after the winning update, including
    /// a detached cursor update when an epoch closed during the call.
    pub closed spec fn tips(self) -> Option<(u32, u32)> {
        if self.source.is_some() { Some(removed_tips(self.source.unwrap().evidence.0)) } else { None }
    }

    /// The publication stamp attached to the link that the update removed.
    pub closed spec fn removed_stamp(self) -> Option<nat> {
        if self.source.is_some() { self.source.unwrap().evidence.1.0.stamp() } else { None }
    }

    pub closed spec fn tagged(self) -> bool {
        self.source.is_some() && used_tagged_pop(self.source.unwrap().evidence.0)
    }

    pub(in crate::pool::size_class_pool) proof fn empty_source(self)
        requires self.source.is_none(),
        ensures self.tips().is_none(), self.removed_stamp().is_none(),
    {}

    pub(in crate::pool::size_class_pool) proof fn record_source<const CLASSES: usize>(
        self, pool: &SizeClassPool<CLASSES>, class: nat, invoked: ThreadView, returned: ThreadView,
    )
        requires
            self.source.is_some(), self.entry.is_some(), class < CLASSES,
            self.entry.unwrap().class() == class,
            ({
                let (step, custody, at) = self.source.unwrap().evidence;
                let slot = self.entry.unwrap().slot();
                &&& returned.contains(at)
                &&& witnessed_pop(step, &pool.lifo, &pool.head_at(class), Some(slot), Some(custody), invoked, at)
                &&& removed_tips(step) == (slot, custody.0.write.value().successor)
                &&& custody.0.stamp() == Some(self.entry.unwrap().stamp())
            }),
        ensures
            self.removed(pool, class, invoked, returned),
            self.tips().is_some(), self.tips().unwrap().0 == self.entry.unwrap().slot(),
            self.removed_stamp() == Some(self.entry.unwrap().stamp()),
            self.tagged() == used_tagged_pop(self.source.unwrap().evidence.0),
    {}

    /// The link custody returned by the physical update carries the successor
    /// selected by that update, before the bitmap can reuse this slot.
    pub closed spec fn removed<const CLASSES: usize>(
        self, pool: &SizeClassPool<CLASSES>, class: nat, invoked: ThreadView, returned: ThreadView,
    ) -> bool {
        let (step, custody, at) = self.source.unwrap().evidence;
        let slot = self.entry.unwrap().slot();
        &&& self.source.is_some() && self.entry.is_some() && class < CLASSES
        &&& self.entry.unwrap().class() == class
        &&& self.removed_stamp() == Some(self.entry.unwrap().stamp())
        &&& returned.contains(at)
        &&& witnessed_pop(step, &pool.lifo, &pool.head_at(class), Some(slot), Some(custody), invoked, at)
        &&& self.tips() == Some((slot, custody.0.write.value().successor))
    }
}

/// Proof receipt returned by [`SizeClassPool::drain_class`].
#[allow(dead_code, reason = "drain receipts are used only in proofs")]
pub tracked struct DrainReceipt {
    /// One available-order update by this scoped caller on success.
    pub ghost edit: Option<OrderObservation>,
    pub ghost order: Seq<u32>,
    pub ghost values: Seq<u64>,
    pub ghost delivered: Seq<u64>,
    pub tracked entries: Map<nat, WithdrawnEntry>,
    pub tracked returns: Map<nat, SlotReturn>,
    pub tracked rights: ReturnRights,
}

/// An affine batch of return calls from the same pool.
pub tracked struct ReturnRights {
    ghost pool: InstanceId,
    ghost next: nat,
    ghost end: nat,
    tracked calls: Map<nat, CreditCall>,
}

impl ReturnRights {
    /// Uses the existing return call for a single-slot operation.
    pub proof fn from_call(tracked call: CreditCall) -> (tracked rights: Self)
        requires call.value() == CreditRequest::Return,
        ensures
            rights.valid_for(call.instance_id()),
            rights.next_id() == call.key(),
            rights.end_id() == call.key() + 1,
            rights.remaining() == Map::<nat, CreditCall>::empty().insert(call.key(), call),
    {
        let pool = call.instance_id();
        let id = call.key();
        let tracked mut calls = Map::tracked_empty();
        calls.tracked_insert(id, call);
        Self { pool, next: id, end: id + 1, calls }
    }

    pub closed spec fn pool_id(self) -> InstanceId {
        self.pool
    }

    pub closed spec fn next_id(self) -> nat {
        self.next
    }

    pub closed spec fn end_id(self) -> nat {
        self.end
    }

    pub closed spec fn remaining(self) -> Map<nat, CreditCall> {
        self.calls
    }

    pub open spec fn valid_for(self, pool: InstanceId) -> bool {
        let calls = self.remaining();
        &&& self.pool_id() == pool
        &&& self.next_id() <= self.end_id()
        &&& forall|id: nat| #[trigger] calls.dom().contains(id) <==> self.next_id() <= id < self.end_id()
        &&& forall|id: nat| #[trigger] calls.dom().contains(id) ==> {
            let call = calls[id];
            &&& call.instance_id() == pool
            &&& call.key() == id
            &&& call.value() == CreditRequest::Return
        }
    }

    pub open spec fn spent_next(self, before: Self) -> bool {
        &&& self.valid_for(before.pool_id())
        &&& self.next_id() == before.next_id() + 1
        &&& self.end_id() == before.end_id()
        &&& self.remaining() == before.remaining().remove(before.next_id())
    }

    pub(in crate::pool::size_class_pool) proof fn take_next(tracked self) -> (tracked result: (CreditCall, Self))
        requires self.valid_for(self.pool_id()), self.next_id() < self.end_id(),
        ensures
            result.0 == self.remaining()[self.next_id()],
            result.0.instance_id() == self.pool_id(),
            result.0.key() == self.next_id(),
            result.0.value() == CreditRequest::Return,
            result.1.spent_next(self),
    {
        let id = self.next_id();
        assert(self.remaining().dom().contains(id));
        let expected = self.remaining()[id];
        assert(expected.instance_id() == self.pool_id());
        assert(expected.key() == id);
        assert(expected.value() == CreditRequest::Return);
        let tracked mut calls = self.calls;
        let tracked call = calls.tracked_remove(id);
        (call, Self { pool: self.pool, next: self.next + 1, end: self.end, calls })
    }
}

impl<const CLASSES: usize> SizeClassPool<CLASSES> {
    /// Issues the batch before dispatch using the constructor's issuer.
    pub proof fn issue_return_rights(
        tracked &self, base: int, tracked startup: &mut SizeClassPoolInitial, count: nat,
    ) -> (tracked rights: ReturnRights)
        requires self.can_issue_credit(base, *old(startup)),
        ensures
            self.can_issue_credit(base, *final(startup)),
            final(startup).same_pool_context(*old(startup)),
            final(startup).has_access() == old(startup).has_access(),
            old(startup).has_access() ==> final(startup).initial_access() == old(startup).initial_access(),
            rights.valid_for(self.credit_id()),
            rights.next_id() == old(startup).credit_calls(),
            rights.end_id() == final(startup).credit_calls(),
            final(startup).credit_calls() == old(startup).credit_calls() + count,
            count == 0 ==> *final(startup) == *old(startup),
        decreases count,
    {
        let first = startup.credit_calls();
        if count == 0 {
            startup.same_pool_context_refl();
            ReturnRights { pool: self.credit_id(), next: first, end: first, calls: Map::tracked_empty() }
        } else {
            let ghost before = *startup;
            let tracked call = self.issue_credit(base, startup, CreditRequest::Return);
            let ghost mid = *startup;
            let tracked tail = self.issue_return_rights(base, startup, (count - 1) as nat);
            SizeClassPoolInitial::same_pool_context_trans(*startup, mid, before);
            let tracked mut calls = tail.calls;
            calls.tracked_insert(first, call);
            ReturnRights { pool: self.credit_id(), next: first, end: tail.end, calls }
        }
    }
}

} // verus!
