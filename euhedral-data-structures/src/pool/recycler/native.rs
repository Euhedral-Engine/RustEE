// verus: trusted
//! Standard weak handles for the object pool recycler.

use std::sync::{Arc, Weak};

use vstd::prelude::*;

verus! {

#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub(super) struct WeakReturn<T>(Weak<T>);

pub uninterp spec fn weak_target<T>(weak: WeakReturn<T>) -> T;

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

} // verus!
