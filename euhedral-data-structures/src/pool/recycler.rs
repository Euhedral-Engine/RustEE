// verus: proven
use std::sync::Arc;

use vstd::prelude::*;
use vstd::resource::ghost_var::GhostVar;

use crate::queues::{Multi, Producer};

use super::return_gate::{self, ReturnGate};
use native::{WeakReturn, clone_weak, downgrade, offer, upgrade};

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use native::weak_target;
use vstd::cell::CellId;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;

mod native;

pub(super) use native::OfferObservation;

verus! {

#[verifier::reject_recursive_types(T)]
struct ReturnQueue<T> {
    producer: Producer<T, Multi>,
    gate: ReturnGate,
}

#[verifier::reject_recursive_types(T)]
pub(super) struct ReturnOwner<T> {
    queue: Arc<ReturnQueue<T>>,
    #[allow(dead_code, reason = "the gate right is used only by proofs")]
    right: Tracked<GhostVar<bool>>,
}

/// Weak handle that returns items to a single-owner or shared pool from any thread.
///
/// Dropping the pool closes admission to new returns. Returns accepted before
/// the close may finish. `recycle` drops rejected items and returns `false`.
#[verifier::reject_recursive_types(T)]
pub struct PoolRecycler<T> {
    producer: WeakReturn<ReturnQueue<T>>,
}

#[allow(dead_code, reason = "used only in proof receipts")]
#[verifier::reject_recursive_types(T)]
pub ghost enum RecycleAttempt<T> {
    NoProducer,
    OwnerClosed { closed_gate: CellId },
    Offered { open_gate: CellId, observed: OfferObservation<T> },
}

impl<T> ReturnOwner<T> {
    pub(super) closed spec fn producer(&self) -> Producer<T, Multi> {
        self.queue.producer
    }

    pub closed spec fn gate_id(&self) -> Loc {
        self.queue.gate.owner_id()
    }

    pub closed spec fn namespace(&self) -> int {
        self.queue.gate.namespace()
    }

    pub closed spec fn is_closed(&self) -> bool {
        self.right@@
    }

    #[verifier::type_invariant]
    closed spec fn bound_to_gate(&self) -> bool {
        self.right@.id() == self.gate_id()
    }
}

impl<T> PoolRecycler<T> {
    pub closed spec fn return_producer(&self) -> Producer<T, Multi> {
        weak_target(self.producer).producer
    }

    pub closed spec fn gate_location(&self) -> CellId {
        weak_target(self.producer).gate.location()
    }

    pub closed spec fn gate_id(&self) -> Loc {
        weak_target(self.producer).gate.owner_id()
    }

    pub closed spec fn namespace(&self) -> int {
        weak_target(self.producer).gate.namespace()
    }
}

} // verus!

#[verus_spec(owner =>
    with Ghost(namespace): Ghost<int>
    ensures owner.namespace() == namespace, !owner.is_closed(), owner.producer() == producer,
)]
pub(super) fn create_owner<T>(producer: Producer<T, Multi>) -> ReturnOwner<T> {
    proof_decl! { let tracked right; }
    let gate = {
        proof_with! { Ghost(namespace) => Tracked(right) }
        return_gate::create()
    };
    let queue = Arc::new(ReturnQueue { producer, gate });
    verus_exec_expr! { ReturnOwner { queue, right: Tracked(right) } }
}

impl<T> ReturnOwner<T> {
    #[verus_spec(recycler =>
        ensures recycler.gate_id() == self.gate_id(), recycler.namespace() == self.namespace(),
        opens_invariants none
        no_unwind
    )]
    #[inline]
    pub(super) fn recycler(&self) -> PoolRecycler<T> {
        PoolRecycler {
            producer: downgrade(&self.queue),
        }
    }

    #[verus_spec(result =>
        with -> observed: Ghost<OfferObservation<T>>
        ensures
            observed@ == (self.producer(), item, result),
            result matches Err(rejected) ==> rejected == item,
        opens_invariants none
        no_unwind
    )]
    #[inline]
    pub(super) fn offer(&self, item: T) -> Result<(), T> {
        let (result, _observed) = offer(&self.queue.producer, item);
        proof_with! { |= _observed }
        result
    }

    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen>
        requires !old(self).is_closed(),
        ensures final(self).gate_id() == old(self).gate_id(), final(self).is_closed(),
        opens_invariants [old(self).namespace()]
        no_unwind
    )]
    pub(super) fn close(&mut self) {
        proof_decl! { use_type_invariant(&*self); }
        proof_decl! { let ghost _closed; }
        proof_with! { Tracked(view), Tracked(self.right.borrow_mut()) => Ghost(_closed) }
        self.queue.gate.close();
    }
}

impl<T> PoolRecycler<T> {
    /// Returns an item, or hands the original item back when admission or the offer is refused.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>,
             Tracked(closed): Tracked<Option<&GhostVar<bool>>>
             -> receipt: Ghost<RecycleAttempt<T>>
        requires closed is Some ==> closed.unwrap().id() == self.gate_id() && closed.unwrap()@,
        ensures
            result matches Err(rejected) ==> rejected == item,
            closed is Some ==> result == Err(item),
            match receipt@ {
                RecycleAttempt::NoProducer => result == Err(item) && final(view)@ == old(view)@,
                RecycleAttempt::OwnerClosed { closed_gate } => closed_gate == self.gate_location() && result == Err(item),
                RecycleAttempt::Offered { open_gate, observed } => open_gate == self.gate_location()
                    && observed == (self.return_producer(), item, result) && closed is None,
            },
    )]
    #[inline]
    pub fn try_recycle(&self, item: T) -> Result<(), T> {
        match upgrade(&self.producer) {
            Some(producer) => {
                proof_decl! { let ghost receipt; }
                let result = {
                    proof_with! { Tracked(&mut *view), Tracked(closed) => Ghost(receipt) }
                    self.try_recycle_with_producer(producer, item)
                };
                proof_with! { |= Ghost(receipt) }
                result
            }
            None => {
                proof_with! { |= Ghost(RecycleAttempt::NoProducer) }
                Err(item)
            }
        }
    }

    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>,
             Tracked(closed): Tracked<Option<&GhostVar<bool>>>
             -> receipt: Ghost<RecycleAttempt<T>>
        requires
            *producer == weak_target(self.producer),
            closed is Some ==> closed.unwrap().id() == self.gate_id() && closed.unwrap()@,
        ensures
            result matches Err(rejected) ==> rejected == item,
            closed is Some ==> result == Err(item),
            match receipt@ {
                RecycleAttempt::NoProducer => false,
                RecycleAttempt::OwnerClosed { closed_gate } => closed_gate == self.gate_location() && result == Err(item),
                RecycleAttempt::Offered { open_gate, observed } => open_gate == self.gate_location()
                    && observed == (self.return_producer(), item, result) && closed is None,
            },
    )]
    #[inline]
    fn try_recycle_with_producer(&self, producer: Arc<ReturnQueue<T>>, item: T) -> Result<(), T> {
        proof_decl! { let ghost admission; }
        let accepted = {
            proof_with! { Tracked(&mut *view), Tracked(closed) => Ghost(admission) }
            producer.gate.accepts_return()
        };
        if accepted {
            let (result, _offered) = offer(&producer.producer, item);
            proof_decl! { let ghost receipt = RecycleAttempt::Offered { open_gate: admission.1, observed: _offered@ }; }
            proof_with! { |= Ghost(receipt) }
            result
        } else {
            proof_decl! { let ghost receipt = RecycleAttempt::OwnerClosed { closed_gate: admission.1 }; }
            proof_with! { |= Ghost(receipt) }
            Err(item)
        }
    }

    #[verus_spec(clone =>
        ensures clone.gate_id() == self.gate_id(), clone.namespace() == self.namespace(),
        opens_invariants none
        no_unwind
    )]
    #[inline]
    pub(super) fn clone_handle(&self) -> Self {
        Self {
            producer: clone_weak(&self.producer),
        }
    }
}

#[cfg(test)]
#[path = "../../tests/unit/pool/recycler.rs"]
mod tests;
