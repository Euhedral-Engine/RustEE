// verus: trusted
//! Standard reference-counted allocation operations used by views.

use std::sync::Arc;
use std::sync::Weak;
use vstd::prelude::*;

verus! {

#[repr(transparent)]
#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub(in crate::flow_control) struct WeakRef<T: ?Sized>(Weak<T>);

pub uninterp spec fn strong_allocation<T: ?Sized>(value: &Arc<T>) -> nat;

pub uninterp spec fn weak_allocation<T: ?Sized>(value: &WeakRef<T>) -> nat;

#[inline]
#[verifier::external_body]
pub(in crate::flow_control) fn clone_strong<T: ?Sized>(value: &Arc<T>) -> (clone: Arc<T>)
    ensures
        strong_allocation(&clone) == strong_allocation(value),
{
    Arc::clone(value)
}

#[inline]
#[verifier::external_body]
pub(in crate::flow_control) fn downgrade<T: ?Sized>(value: &Arc<T>) -> (weak: WeakRef<T>)
    ensures weak_allocation(&weak) == strong_allocation(value),
{
    WeakRef(Arc::downgrade(value))
}

#[inline]
#[verifier::external_body]
pub(in crate::flow_control) fn upgrade<T: ?Sized>(weak: &WeakRef<T>) -> (value: Option<Arc<T>>)
    ensures value.is_some() ==> strong_allocation(&value.unwrap()) == weak_allocation(weak),
{
    weak.0.upgrade()
}

#[inline]
#[verifier::external_body]
pub(in crate::flow_control) fn same_weak_allocation<T: ?Sized>(a: &WeakRef<T>, b: &WeakRef<T>) -> (same: bool)
    ensures same <==> weak_allocation(a) == weak_allocation(b),
{
    Weak::ptr_eq(&a.0, &b.0)
}

} // verus!

#[cfg(not(verus_keep_ghost))]
impl<T: ?Sized> Clone for WeakRef<T> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}
