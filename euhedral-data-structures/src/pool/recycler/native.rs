// verus: trusted
//! Standard weak handles and the bounded queue's Phase 5 offer boundary.

use std::sync::{Arc, Weak};

use crate::queues::{Multi, Producer};
use vstd::prelude::*;

verus! {

#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub(super) struct WeakReturn<T>(Weak<T>);

pub uninterp spec fn weak_target<T>(weak: WeakReturn<T>) -> T;

pub(in crate::pool) type OfferObservation<T> = (Producer<T, Multi>, T, Result<(), T>);
type ObservedOffer<T> = (Result<(), T>, Ghost<OfferObservation<T>>);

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
pub(super) fn offer<T>(producer: &Producer<T, Multi>, item: T)
    -> ((result, observed): ObservedOffer<T>)
    ensures
        observed@ == (*producer, item, result),
        result matches Err(refused) ==> refused == item,
    opens_invariants none
    no_unwind
{
    let ghost original = item;
    let result = producer.offer(item);
    (result, Ghost((*producer, original, result)))
}

} // verus!
