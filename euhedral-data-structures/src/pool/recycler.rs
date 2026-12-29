// verus: proven
use std::mem::replace;
use std::sync::Arc;

use vstd::prelude::*;
use vstd::resource::ghost_var::GhostVar;

use crate::queues::{Multi, Producer};

#[cfg(verus_keep_ghost)]
use super::queue_boundary::QueueShared;
use super::queue_boundary::{OwnsOccurrence, QueueAccess, Reservation, offer};
use super::return_gate::{self, ReturnGate};
#[cfg(verus_keep_ghost)]
use crate::queues::QueueWrite;
use native::{WeakReturn, clone_weak, downgrade, upgrade};

#[cfg(verus_keep_ghost)]
use super::queue_boundary::producer_id;
#[cfg(verus_keep_ghost)]
use crate::queues::ownership::QueueAuthority;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use native::weak_target;
use vstd::cell::CellId;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

mod native;

pub(super) use super::queue_boundary::OfferObservation;

verus! {

#[verifier::reject_recursive_types(T)]
struct ReturnQueue<T> {
    producer: Producer<T, Multi>,
    gate: ReturnGate,
    access: QueueAccess<T>,
}

impl<T> ReturnQueue<T> {
    closed spec fn snapshot(&self) -> Self {
        *self
    }

    #[verifier::type_invariant]
    closed spec fn bound(&self) -> bool {
        &&& self.access.matches_producer(&self.producer)
        &&& self.access.id() == producer_id(self.producer)
        &&& self.access.namespace() == self.gate.namespace()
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
    OwnerClosed { closed_gate: CellId, gate_history: AtomicPointsTo<bool>, read: nat },
    Offered { open_gate: CellId, observed: OfferObservation<T> },
}

#[allow(dead_code, reason = "return custody is used only by proofs")]
#[verifier::reject_recursive_types(T)]
pub tracked struct ReturnReceipt<T> {
    pub ghost attempt: RecycleAttempt<T>,
    pub rejected: Option<OwnsOccurrence<T>>,
    pub tracked accepted: Option<Reservation<T>>,
}

#[allow(dead_code, reason = "return custody is used only by proofs")]
#[verifier::reject_recursive_types(T)]
pub tracked struct OfferReceipt<T> {
    pub ghost observed: OfferObservation<T>,
    pub rejected: Option<OwnsOccurrence<T>>,
    pub tracked accepted: Option<Reservation<T>>,
}

impl<T> OfferReceipt<T> {
    pub open spec fn accounts_for(self, queue: Loc, capacity: usize, original: OwnsOccurrence<T>, result: Result<(), T>) -> bool {
        &&& self.accepted == self.observed.transfer
        &&& self.accepted matches Some(sent) ==> original.precedes(self.observed.ledger, sent.before.tail() as int)
        &&& self.observed.accounts_for(queue, capacity, original.occurrence(), result)
        &&& result.is_ok() == self.rejected.is_none()
        &&& result matches Err(rejected) ==> self.rejected == Some(original) && rejected == original.occurrence().value
    }
}

impl<T> ReturnReceipt<T> {
    pub open spec fn preserves(self, original: OwnsOccurrence<T>, result: Result<(), T>) -> bool {
        &&& result.is_ok() == self.rejected.is_none()
        &&& result matches Err(refused) ==> self.rejected == Some(original)
            && refused == original.occurrence().value
        &&& self.accepted == match self.attempt {
            RecycleAttempt::Offered { observed, .. } => observed.transfer,
            _ => None,
        }
        &&& self.attempt matches RecycleAttempt::Offered { observed, .. }
            ==> observed.original == original.occurrence()
    }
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

    pub(super) open spec fn queue_credential(&self) -> Loc {
        self.authority().credential()
    }

    pub(super) open spec fn ledger_id(&self) -> InstanceId {
        self.authority().ledger_id()
    }

    pub(super) closed spec fn authority(&self) -> QueueAuthority {
        self.queue_model@.access.authority()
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

    pub closed spec fn queue_credential(&self) -> Loc {
        weak_target(self.producer).access.credential()
    }

    pub closed spec fn ledger_id(&self) -> InstanceId {
        weak_target(self.producer).access.ledger_id()
    }

    pub closed spec fn return_queue(&self) -> Loc {
        producer_id(self.return_producer())
    }

    pub closed spec fn return_capacity(&self) -> usize {
        weak_target(self.producer).access.capacity()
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
            clone.queue_credential() == self.queue_credential(),
            clone.ledger_id() == self.ledger_id(),
    {
        Self { producer: clone_weak(&self.producer) }
    }
}

} // verus!

#[verus_spec(owner =>
    with Ghost(namespace): Ghost<int>
    requires access.matches_producer(&producer), access.id() == producer_id(producer), access.namespace() == namespace,
    ensures
        owner.namespace() == namespace, !owner.is_closed(), owner.producer() == producer,
        owner.authority() == access.authority(),
)]
pub(super) fn create_owner<T>(
    producer: Producer<T, Multi>,
    access: QueueAccess<T>,
) -> ReturnOwner<T> {
    proof_decl! { let tracked right; }
    let gate = {
        proof_with! { Ghost(namespace) => Tracked(right) }
        return_gate::create()
    };
    let queue = Arc::new(ReturnQueue {
        producer,
        gate,
        access,
    });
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
            recycler.return_capacity() == self.authority().capacity(),
            recycler.queue_credential() == self.queue_credential(),
            recycler.ledger_id() == self.ledger_id(),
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
        with Tracked(shared): Tracked<&mut QueueWrite>, Tracked(owned): Tracked<OwnsOccurrence<T>> -> receipt: Tracked<OfferReceipt<T>>
        requires !self.is_closed(), old(shared).id() == self.queue_credential(), old(shared).ready(), owned.occurrence().value == item,
        ensures
            receipt@.observed.producer == self.producer(),
            old(shared).offered(final(shared), self.authority().capacity(), receipt@.accepted),
            receipt@.observed.ledger == self.ledger_id(),
            receipt@.accounts_for(producer_id(self.producer()), self.authority().capacity(), owned, result),
        opens_invariants [self.namespace()]
    )]
    #[inline]
    pub(super) fn offer(&self, item: T) -> Result<(), T> {
        let queue = self.live_queue();
        proof_decl! { use_type_invariant(&**queue); }
        let (result, _observed, _remaining, _accepted) = verus_exec_expr!(offer(
            &queue.producer,
            item,
            &queue.access,
            Tracked(shared),
            Tracked(owned)
        ));
        proof_decl! {
            let tracked receipt = OfferReceipt { observed: _observed@, rejected: _remaining.get(), accepted: _accepted.get() };
        }
        proof_with! { |= Tracked(receipt) }
        result
    }

    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen> -> closed: Tracked<Option<GhostVar<bool>>>
        ensures
            final(self).gate_id() == old(self).gate_id(), final(self).is_closed(),
            closed@.is_some() == !old(self).is_closed(),
            closed@ matches Some(witness) ==> witness.id() == old(self).gate_id() && witness@,
        opens_invariants any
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
             Tracked(closed): Tracked<Option<&GhostVar<bool>>>,
             Tracked(shared): Tracked<Option<&QueueShared>>,
             Tracked(owned): Tracked<OwnsOccurrence<T>>
             -> receipt: Tracked<ReturnReceipt<T>>
        requires
            owned.occurrence().value == item,
            closed.is_some() || shared.is_some(),
            shared matches Some(credential) ==> credential.id() == self.queue_credential(),
            closed is Some ==> closed.unwrap().id() == self.gate_id() && closed.unwrap()@,
        ensures
            receipt@.preserves(owned, result),
            receipt@.accepted matches Some(sent) ==> owned.precedes(self.ledger_id(), sent.before.tail() as int),
            closed is Some ==> result == Err(item),
            match receipt@.attempt {
                RecycleAttempt::NoProducer => result == Err(item) && final(view)@ == old(view)@,
                RecycleAttempt::OwnerClosed { closed_gate, gate_history, read } => closed_gate == self.gate_location()
                    && gate_history.loc() == closed_gate
                    && gate_history.hist().contains_timestamp(read) && gate_history.hist().value(read)
                    && result == Err(item),
                RecycleAttempt::Offered { open_gate, observed } => open_gate == self.gate_location()
                    && observed.producer == self.return_producer()
                    && observed.ledger == self.ledger_id()
                    && observed.accounts_for(self.return_queue(), self.return_capacity(), owned.occurrence(), result)
                    && closed is None,
            },
    )]
    #[inline]
    pub fn try_recycle(&self, item: T) -> Result<(), T> {
        match upgrade(&self.producer) {
            Some(producer) => {
                proof_decl! { let tracked receipt; }
                let result = {
                    proof_with! { Tracked(&mut *view), Tracked(closed), Tracked(shared), Tracked(owned) => Tracked(receipt) }
                    self.try_recycle_with_producer(producer, item)
                };
                proof_with! { |= Tracked(receipt) }
                result
            }
            None => {
                proof_decl! {
                    let tracked receipt = ReturnReceipt {
                        attempt: RecycleAttempt::NoProducer, rejected: Some(owned), accepted: None,
                    };
                }
                proof_with! { |= Tracked(receipt) }
                Err(item)
            }
        }
    }

    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>,
             Tracked(closed): Tracked<Option<&GhostVar<bool>>>,
             Tracked(shared): Tracked<Option<&QueueShared>>,
             Tracked(owned): Tracked<OwnsOccurrence<T>>
             -> receipt: Tracked<ReturnReceipt<T>>
        requires
            *producer == weak_target(self.producer),
            owned.occurrence().value == item,
            closed.is_some() || shared.is_some(),
            shared matches Some(credential) ==> credential.id() == self.queue_credential(),
            closed is Some ==> closed.unwrap().id() == self.gate_id() && closed.unwrap()@,
        ensures
            receipt@.preserves(owned, result),
            receipt@.accepted matches Some(sent) ==> owned.precedes(self.ledger_id(), sent.before.tail() as int),
            closed is Some ==> result == Err(item),
            match receipt@.attempt {
                RecycleAttempt::NoProducer => false,
                RecycleAttempt::OwnerClosed { closed_gate, gate_history, read } => closed_gate == self.gate_location()
                    && gate_history.loc() == closed_gate
                    && gate_history.hist().contains_timestamp(read) && gate_history.hist().value(read)
                    && result == Err(item),
                RecycleAttempt::Offered { open_gate, observed } => open_gate == self.gate_location()
                    && observed.producer == self.return_producer()
                    && observed.ledger == self.ledger_id()
                    && observed.accounts_for(self.return_queue(), self.return_capacity(), owned.occurrence(), result)
                    && closed is None,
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
            proof_decl! {
                use_type_invariant(&*producer);
                let tracked mut writer = shared.tracked_unwrap().writer();
                let tracked credential = &mut writer;
            }
            let (result, _offered, _remaining, _accepted) = verus_exec_expr!(offer(
                &producer.producer,
                item,
                &producer.access,
                Tracked(credential),
                Tracked(owned)
            ));
            proof_decl! {
                let tracked receipt = ReturnReceipt {
                    attempt: RecycleAttempt::Offered { open_gate: admission.1, observed: _offered@ },
                    rejected: _remaining.get(), accepted: _accepted.get(),
                };
            }
            proof_with! { |= Tracked(receipt) }
            result
        } else {
            proof_decl! {
                let tracked receipt = ReturnReceipt {
                    attempt: RecycleAttempt::OwnerClosed {
                        closed_gate: admission.1, gate_history: admission.2, read: admission.0.load_timestamp,
                    },
                    rejected: Some(owned), accepted: None,
                };
            }
            proof_with! { |= Tracked(receipt) }
            Err(item)
        }
    }
}

#[cfg(test)]
#[path = "../../tests/unit/pool/recycler.rs"]
mod tests;
