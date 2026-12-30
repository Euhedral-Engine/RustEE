// verus: proven
//! Transfer the payment for a consumed slot before invoking its callback.

use super::{Core, SlotStorage, UnifiedActiveFront};
use crate::atomics::Leaving;
#[cfg(verus_keep_ghost)]
use crate::atomics::{CountMachine, LeavingHandle};
use crate::queues::chunk::live_window_types::PubReceipt as ErasedPubReceipt;
#[cfg(verus_keep_ghost)]
use crate::queues::partitioned::DrainCredits;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::observations;
#[cfg(verus_keep_ghost)]
use vstd::invariant::create_open_invariant_credit;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

#[cfg(not(verus_keep_ghost))]
pub(in crate::queues) type Payment = ();

#[cfg(not(verus_keep_ghost))]
type Entry = ();

verus! {

#[cfg(verus_keep_ghost)]
type Entry = Option<CountMachine::entries_multiset>;

#[cfg(verus_keep_ghost)]
pub(in crate::queues) type Payment = Option<(LeavingHandle, DrainCredits)>;

pub(in crate::queues) trait DrainGuard {
    spec fn target(&self) -> Option<(InstanceId, Loc)>;
    spec fn valid(&self) -> bool;

    fn record(&self, Tracked(state): Tracked<&mut Payment>,
        Tracked(entry): Tracked<Entry>)
        requires
            self.valid(), self.target().is_some() == old(state).is_some(),
            old(state).is_some() ==> old(state).unwrap().0.id() == self.target().unwrap().1,
            self.target() matches Some(t) ==> (entry matches Some(e)
                && e.instance_id() == t.0 && e.multiset().len() == 1),
        ensures
            final(state).is_some() == old(state).is_some(),
            old(state).is_some() ==> final(state).unwrap().0.id() == old(state).unwrap().0.id()
                && final(state).unwrap().0@.0 == old(state).unwrap().0@.0 + 1
                && final(state).unwrap().1 == old(state).unwrap().1,
        no_unwind;
}

impl DrainGuard for () {
    open spec fn target(&self) -> Option<(InstanceId, Loc)> { None }
    open spec fn valid(&self) -> bool { true }

    #[inline(always)]
    fn record(&self, Tracked(_state): Tracked<&mut Payment>,
        Tracked(_entry): Tracked<Entry>) {}
}

}

#[verus_verify]
impl<'a, 'b> DrainGuard for &'a Leaving<'b> {
    verus! {
    open spec fn target(&self) -> Option<(InstanceId, Loc)> { Some((self.id(), self.handle_id())) }
    open spec fn valid(&self) -> bool { self.wf() }
    }

    #[inline(always)]
    fn record(&self, _state: Tracked<&mut Payment>, _entry: Tracked<Entry>) {
        proof_decl! {
            let tracked state = _state.get();
            let tracked (mut handle, reader) = state.tracked_take();
        }
        proof_with! { Tracked(_entry.get().tracked_unwrap()), Tracked(&mut handle) }
        self.add(1);
        proof! { *state = Some((handle, reader)); }
    }
}

verus! {

pub(in crate::queues) open spec fn ready<T, S: SlotStorage<T>, D: DrainGuard>(
    guard: &D, state: Payment, core: &Core<T, S>, position: int,
) -> bool {
    &&& guard.valid()
    &&& guard.target().is_some() == state.is_some()
    &&& state matches Some((handle, credit)) ==> {
        &&& core.mp_attached()
        &&& handle.id() == guard.target().unwrap().1
        &&& credit.ready(core.mp_live_shared(), guard.target().unwrap().0, position)
    }
}

pub(in crate::queues) open spec fn added(before: Payment, after: Payment, count: int) -> bool {
    &&& before.is_some() == after.is_some()
    &&& before.is_some() ==> after.unwrap().0@.0 == before.unwrap().0@.0 + count
}

#[inline(always)]
pub(in crate::queues) fn accept<T, S: SlotStorage<T>, D: DrainGuard>(
    core: &Core<T, S>, guard: &D, Tracked(state): Tracked<&mut Payment>,
    Tracked(active): Tracked<&UnifiedActiveFront<T, S>>,
    Tracked(receipt): Tracked<Option<&ErasedPubReceipt<T>>>, Ghost(position): Ghost<int>,
)
    requires
        ready(guard, *old(state), core, position),
        old(state).is_some() ==> (active.mp matches Some(front)
            && front.cursor.head_tok.id() == core.mp_live_shared().constant().consumer_id
            && front.cursor.head_tok@.gen_consumed == position + 1),
        old(state).is_some() ==> (receipt matches Some(r)
            && observations::pub_issued(*r, core.mp_live_shared().constant().pub_log)
            && r.1@.0 == position),
    ensures ready(guard, *final(state), core, position + 1), added(*old(state), *final(state), 1),
    no_unwind
{
    let tracked entry;
    proof {
        if state.is_some() {
            let tracked (handle, mut credit) = state.tracked_take();
            let tracked shared = core.borrow_mp_protocol().shared.borrow();
            entry = Some(credit.take(shared, guard.target().unwrap().0, receipt.tracked_unwrap(),
                &active.mp.tracked_borrow().cursor.head_tok,
                create_open_invariant_credit(), create_open_invariant_credit()));
            *state = Some((handle, credit));
        } else {
            entry = None;
        }
    }
    guard.record(Tracked(state), Tracked(entry));
}

}
