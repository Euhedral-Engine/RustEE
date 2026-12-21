// verus: trusted
//! Standard weak handles and the bounded queue's Phase 5 offer boundary.

#[cfg(verus_keep_ghost)]
use super::super::queue_boundary::producer_id;
use super::super::queue_boundary::{Occurrence, OwnsOccurrence, QueueAccess, Refusal, Reservation};
use std::sync::{Arc, Weak};

use crate::queues::{Multi, Producer};
use vstd::prelude::*;

verus! {

#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub(super) struct WeakReturn<T>(Weak<T>);

pub uninterp spec fn weak_target<T>(weak: WeakReturn<T>) -> T;

#[allow(dead_code, reason = "offer receipts are used only by proofs")]
#[verifier::reject_recursive_types(T)]
pub ghost struct OfferObservation<T> {
    pub producer: Producer<T, Multi>,
    pub original: Occurrence<T>,
    pub result: Result<(), T>,
    pub transfer: Option<Reservation<T>>,
    pub refused: Option<Refusal<T>>,
}

type ObservedOffer<T> = (Result<(), T>, Ghost<OfferObservation<T>>, Tracked<Option<OwnsOccurrence<T>>>);

#[inline]
#[verifier::external_body]
pub(super) fn downgrade<T>(strong: &Arc<T>) -> (weak: WeakReturn<T>)
    ensures weak_target(weak) == **strong,
    opens_invariants none
    no_unwind
{
    WeakReturn(Arc::downgrade(strong))
}

#[inline]
#[verifier::external_body]
pub(super) fn clone_weak<T>(weak: &WeakReturn<T>) -> (clone: WeakReturn<T>)
    ensures weak_target(clone) == weak_target(*weak),
    opens_invariants none
    no_unwind
{
    WeakReturn(Weak::clone(&weak.0))
}

#[inline]
#[verifier::external_body]
pub(super) fn upgrade<T>(weak: &WeakReturn<T>) -> (strong: Option<Arc<T>>)
    ensures strong matches Some(value) ==> *value == weak_target(*weak),
    opens_invariants none
    no_unwind
{
    weak.0.upgrade()
}

#[inline]
#[verifier::external_body]
pub(super) fn offer<T>(producer: &Producer<T, Multi>, item: T, _access: &QueueAccess<T>, Tracked(owned): Tracked<OwnsOccurrence<T>>)
    -> ((result, observed, remaining): ObservedOffer<T>)
    requires _access.id() == producer_id(*producer), owned.occurrence().value == item,
    ensures
        observed@.producer == *producer,
        observed@.original == owned.occurrence(),
        observed@.result == result,
        result.is_ok() == observed@.transfer.is_some(),
        result.is_err() == observed@.refused.is_some(),
        result.is_err() == remaining@.is_some(),
        observed@.transfer matches Some(transfer) ==> transfer.transfers(_access.id(), _access.capacity(), owned.occurrence()),
        observed@.refused matches Some(read) ==> read.observes(_access.id(), _access.capacity()),
        result matches Err(refused) ==> refused == item && remaining@.unwrap() == owned,
    opens_invariants [_access.namespace()]
{
    let result = producer.offer(item);
    (result, Ghost::assume_new(), Tracked::assume_new())
}

} // verus!
