// verus: proven
use std::mem::replace;
use std::sync::Arc;

use vstd::prelude::*;
use vstd::resource::ghost_var::GhostVar;

use crate::queues::{Multi, Producer};

use super::return_gate::{self, ReturnGate};
use native::{WeakReturn, clone_weak, downgrade, offer, upgrade};

#[cfg(verus_keep_ghost)]
use super::queue_boundary::{producer_id, queue_capacity};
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

impl<T> ReturnQueue<T> {
    closed spec fn snapshot(&self) -> Self {
        *self
    }
}

#[verifier::reject_recursive_types(T)]
struct LiveReturnOwner<T> {
    queue: Arc<ReturnQueue<T>>,
    #[allow(dead_code, reason = "the gate right is used only by proofs")]
    right: Tracked<GhostVar<bool>>,
}

#[verifier::reject_recursive_types(T)]
pub(super) struct ReturnOwner<T> {
    live: Option<LiveReturnOwner<T>>,
    #[allow(dead_code, reason = "the queue model is used only by proofs")]
    queue_model: Ghost<ReturnQueue<T>>,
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
        self.queue_model@.producer
    }

    pub closed spec fn gate_id(&self) -> Loc {
        self.queue_model@.gate.owner_id()
    }

    pub closed spec fn namespace(&self) -> int {
        self.queue_model@.gate.namespace()
    }

    pub closed spec fn is_closed(&self) -> bool {
        self.live.is_none()
    }

    #[verifier::type_invariant]
    closed spec fn bound_to_gate(&self) -> bool {
        match self.live {
            Some(live) => *live.queue == self.queue_model@
                && live.right@.id() == self.gate_id() && !live.right@@,
            None => true,
        }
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

    pub closed spec fn return_queue(&self) -> Loc {
        producer_id(self.return_producer())
    }

    pub closed spec fn return_capacity(&self) -> usize {
        queue_capacity(self.return_queue())
    }
}

impl<T> Clone for PoolRecycler<T> {
    #[inline]
    fn clone(&self) -> (clone: Self)
        ensures
            clone.gate_id() == self.gate_id(), clone.namespace() == self.namespace(),
            clone.return_producer() == self.return_producer(),
            clone.return_queue() == self.return_queue(), clone.return_capacity() == self.return_capacity(),
            clone.gate_location() == self.gate_location(),
    {
        Self { producer: clone_weak(&self.producer) }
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
    verus_exec_expr! {{
        let ghost queue_model = queue.snapshot();
        ReturnOwner { live: Some(LiveReturnOwner { queue, right: Tracked(right) }), queue_model: Ghost(queue_model) }
    }}
}

impl<T> ReturnOwner<T> {
    #[verus_spec(queue =>
        requires !self.is_closed(),
        ensures **queue == self.queue_model@,
        opens_invariants none
        no_unwind
    )]
    #[inline]
    fn live_queue(&self) -> &Arc<ReturnQueue<T>> {
        proof_decl! { use_type_invariant(self); }
        match &self.live {
            Some(live) => &live.queue,
            None => unreachable!("the pool owner is live"),
        }
    }

    #[verus_spec(recycler =>
        requires !self.is_closed(),
        ensures
            recycler.gate_id() == self.gate_id(), recycler.namespace() == self.namespace(),
            recycler.return_producer() == self.producer(),
            recycler.return_queue() == producer_id(self.producer()),
            recycler.return_capacity() == queue_capacity(producer_id(self.producer())),
        opens_invariants none
        no_unwind
    )]
    #[inline]
    pub(super) fn recycler(&self) -> PoolRecycler<T> {
        PoolRecycler {
            producer: downgrade(self.live_queue()),
        }
    }

    #[verus_spec(result =>
        with -> observed: Ghost<OfferObservation<T>>
        requires !self.is_closed(),
        ensures
            observed@ == (self.producer(), item, result),
            result matches Err(rejected) ==> rejected == item,
        opens_invariants none
        no_unwind
    )]
    #[inline]
    pub(super) fn offer(&self, item: T) -> Result<(), T> {
        let (result, _observed) = offer(&self.live_queue().producer, item);
        proof_with! { |= _observed }
        result
    }

    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen> -> closed: Tracked<Option<GhostVar<bool>>>
        ensures
            final(self).gate_id() == old(self).gate_id(), final(self).is_closed(),
            closed@.is_some() == !old(self).is_closed(),
            closed@ matches Some(witness) ==> witness.id() == old(self).gate_id() && witness@,
        opens_invariants [old(self).namespace()]
    )]
    #[allow(
        clippy::mem_replace_option_with_none,
        reason = "Verus specifies which invariants replacement can open"
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns the close witness alongside unit"
    )]
    pub(super) fn close(&mut self) {
        proof_decl! { use_type_invariant(&*self); }
        if let Some(live) = replace(&mut self.live, None) {
            proof_decl! {
                let tracked mut right = live.right.get();
                let ghost _receipt;
            }
            proof_with! { Tracked(view), Tracked(&mut right) => Ghost(_receipt) }
            live.queue.gate.close();
            proof_with! { |= Tracked(Some(right)) }
            ()
        } else {
            proof_with! { |= Tracked(None) }
            ()
        }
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
}

#[cfg(test)]
#[path = "../../tests/unit/pool/recycler.rs"]
mod tests;
