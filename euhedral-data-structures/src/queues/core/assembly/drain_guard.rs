// verus: proven
//! Transfer the payment for a consumed slot before invoking its callback.

use super::{Core, SlotStorage, UnifiedActiveFront};
use crate::atomics::Leaving;
use crate::queues::chunk::live_window_types::PubReceipt as ErasedPubReceipt;
use crate::queues::erased_queue_types::Entry;
pub(in crate::queues) use crate::queues::erased_queue_types::Payment;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::observations;
#[cfg(verus_keep_ghost)]
use vstd::invariant::create_open_invariant_credit;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

verus! {

pub(in crate::queues) trait DrainTarget {
    spec fn target(&self) -> Option<(InstanceId, Loc)>;
    spec fn valid(&self) -> bool;
}

pub(in crate::queues) trait DrainGuard: DrainTarget {
    fn record(&self, Tracked(state): Tracked<&mut Payment>,
        Tracked(entry): Tracked<Entry>)
        requires
            self.valid(), self.target().is_some() == old(state).value.is_some(),
            old(state).value.is_some() ==> old(state).value.unwrap().0.id() == self.target().unwrap().1,
            self.target() matches Some(t) ==> (entry.value matches Some(e)
                && e.instance_id() == t.0 && e.multiset().len() == 1),
        ensures
            final(state).value.is_some() == old(state).value.is_some(),
            old(state).value.is_some() ==> final(state).value.unwrap().0.id() == old(state).value.unwrap().0.id()
                && final(state).value.unwrap().0@.0 == old(state).value.unwrap().0@.0 + 1
                && final(state).value.unwrap().1 == old(state).value.unwrap().1,
        no_unwind;
}

impl DrainTarget for () {
    open spec fn target(&self) -> Option<(InstanceId, Loc)> { None }
    open spec fn valid(&self) -> bool { true }
}

impl<'a, 'b> DrainTarget for &'a Leaving<'b> {
    open spec fn target(&self) -> Option<(InstanceId, Loc)> { Some((self.id(), self.handle_id())) }
    open spec fn valid(&self) -> bool { self.wf() }
}

impl DrainGuard for () {
    #[inline(always)]
    fn record(&self, Tracked(_state): Tracked<&mut Payment>,
        Tracked(_entry): Tracked<Entry>) {}
}

}

#[verus_verify]
impl<'a, 'b> DrainGuard for &'a Leaving<'b> {
    #[inline(always)]
    fn record(&self, _state: Tracked<&mut Payment>, _entry: Tracked<Entry>) {
        proof_decl! {
            let tracked state = _state.get();
            let tracked (mut handle, reader) = state.value.tracked_take();
        }
        proof_with! { Tracked(_entry.get().value.tracked_unwrap()), Tracked(&mut handle) }
        self.add(1);
        proof! { state.value = Some((handle, reader)); }
    }
}

verus! {

pub(in crate::queues) open spec fn ready<T, S: SlotStorage<T>, D: DrainGuard>(
    guard: &D, state: Payment, core: &Core<T, S>, position: int,
) -> bool {
    &&& guard.valid()
    &&& guard.target().is_some() == state.value.is_some()
    &&& state.value matches Some((handle, credit)) ==> {
        &&& core.mp_attached()
        &&& handle.id() == guard.target().unwrap().1
        &&& credit.ready(core.mp_live_shared(), guard.target().unwrap().0, position)
    }
}

pub(in crate::queues) open spec fn added(before: Payment, after: Payment, count: int) -> bool {
    &&& before.value.is_some() == after.value.is_some()
    &&& before.value.is_some() ==> after.value.unwrap().0@.0 == before.value.unwrap().0@.0 + count
}

#[inline(always)]
pub(in crate::queues) fn accept<T, S: SlotStorage<T>, D: DrainGuard>(
    _core: &Core<T, S>, guard: &D, Tracked(state): Tracked<&mut Payment>,
    Tracked(active): Tracked<&UnifiedActiveFront<T, S>>,
    Tracked(receipt): Tracked<Option<&ErasedPubReceipt<T>>>, Ghost(position): Ghost<int>,
)
    requires
        ready(guard, *old(state), _core, position),
        old(state).value.is_some() ==> (active.mp matches Some(front)
            && front.cursor.head_tok.id() == _core.mp_live_shared().constant().consumer_id
            && front.cursor.head_tok@.gen_consumed == position + 1),
        old(state).value.is_some() ==> (receipt matches Some(r)
            && observations::pub_issued(*r, _core.mp_live_shared().constant().pub_log)
            && r.1@.0 == position),
    ensures ready(guard, *final(state), _core, position + 1), added(*old(state), *final(state), 1),
    no_unwind
{
    let tracked entry;
    proof {
        if state.value.is_some() {
            let tracked (handle, mut credit) = state.value.tracked_take();
            let tracked shared = _core.borrow_mp_protocol().shared.borrow();
            entry = Some(credit.take(shared, guard.target().unwrap().0, receipt.tracked_unwrap(),
                &active.mp.tracked_borrow().cursor.head_tok,
                create_open_invariant_credit(), create_open_invariant_credit()));
            state.value = Some((handle, credit));
        } else {
            entry = None;
        }
    }
    guard.record(Tracked(state), Tracked(Entry { value: entry }));
}

}
