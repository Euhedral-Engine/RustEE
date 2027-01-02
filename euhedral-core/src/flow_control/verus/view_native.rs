// verus: trusted
//! Standard reference-counted allocation operations used by views.

#[cfg(verus_keep_ghost)]
use super::Held;
use super::RetainedCache;
use super::cold::ColdCache;
use std::any::Any;
use std::cell::{Cell, Ref, RefCell, RefMut};
#[cfg(verus_keep_ghost)]
use std::ops::{Deref, DerefMut};
use std::sync::Arc;
use std::sync::Weak;
use vstd::prelude::*;

verus! {

#[repr(transparent)]
#[verifier::external_body]
pub(in crate::flow_control) struct Value(Arc<dyn Any + Send + Sync>);

#[repr(transparent)]
#[verifier::external_body]
pub(in crate::flow_control) struct WeakValue(Weak<dyn Any + Send + Sync>);

#[repr(transparent)]
#[verifier::external_body]
pub(in crate::flow_control) struct ErasedPtr(*const (dyn Any + Send + Sync));

pub uninterp spec fn pointer_allocation(pointer: &ErasedPtr) -> nat;

#[inline]
#[verifier::external_body]
pub(in crate::flow_control) fn erased_ptr(owner: &Value) -> (pointer: ErasedPtr)
    ensures pointer_allocation(&pointer) == strong_allocation(owner),
{
    ErasedPtr(Arc::as_ptr(&owner.0))
}

pub uninterp spec fn strong_allocation(value: &Value) -> nat;

pub uninterp spec fn weak_allocation(value: &WeakValue) -> nat;

pub uninterp spec fn stored_type<T>(allocation: nat) -> bool;

pub uninterp spec fn stored_value<T>(allocation: nat) -> T;

pub uninterp spec fn data_address(owner: &Value) -> *const ();

#[inline]
#[verifier::external_body]
pub(in crate::flow_control) fn data_ptr(owner: &Value) -> (pointer: *const ())
    ensures pointer == data_address(owner), pointer.addr() != 0,
{
    Arc::as_ptr(&owner.0).cast::<()>()
}

#[inline]
#[verifier::external_body]
pub(in crate::flow_control) unsafe fn project_data<T: Send + Sync + 'static>(
    pointer: *const (),
    _owner: &Value,
) -> (value: &T)
    requires
        pointer == data_address(_owner),
        stored_type::<T>(strong_allocation(_owner)),
    ensures *value == stored_value::<T>(strong_allocation(_owner)),
{
    // SAFETY: the matching typed allocation is retained by the borrowed owner.
    unsafe { &*pointer.cast::<T>() }
}

impl Value {
    #[inline]
    #[verifier::external_body]
    pub(in crate::flow_control) fn erase<T: Send + Sync + 'static>(owner: Arc<T>) -> (value: Self)
        ensures
            stored_type::<T>(strong_allocation(&value)),
            stored_value::<T>(strong_allocation(&value)) == *owner,
    {
        Self(owner)
    }

    #[inline]
    #[verifier::external_body]
    pub(in crate::flow_control) fn project<T: Send + Sync + 'static>(&self) -> (value: Option<&T>)
        ensures
            value.is_some() <==> stored_type::<T>(strong_allocation(self)),
            value.is_some() ==> *value.unwrap() == stored_value::<T>(strong_allocation(self)),
    {
        self.0.downcast_ref::<T>()
    }

    #[inline]
    #[verifier::external_body]
    pub(in crate::flow_control) fn downcast<T: Send + Sync + 'static>(self) -> (value: Option<Arc<T>>)
        ensures
            value.is_some() <==> stored_type::<T>(strong_allocation(&self)),
            value.is_some() ==> *value.unwrap() == stored_value::<T>(strong_allocation(&self)),
    {
        self.0.downcast::<T>().ok()
    }
}

#[inline]
#[verifier::external_body]
pub(in crate::flow_control) fn clone_strong(value: &Value) -> (clone: Value)
    ensures strong_allocation(&clone) == strong_allocation(value),
{
    Value(Arc::clone(&value.0))
}

#[inline]
#[verifier::external_body]
pub(in crate::flow_control) fn downgrade(value: &Value) -> (weak: WeakValue)
    ensures weak_allocation(&weak) == strong_allocation(value),
{
    WeakValue(Arc::downgrade(&value.0))
}

#[inline]
#[verifier::external_body]
pub(in crate::flow_control) fn upgrade(weak: &WeakValue) -> (value: Option<Value>)
    ensures value.is_some() ==> strong_allocation(&value.unwrap()) == weak_allocation(weak),
{
    weak.0.upgrade().map(Value)
}

#[inline]
#[verifier::external_body]
pub(in crate::flow_control) fn duplicate_weak(weak: &WeakValue) -> (copy: WeakValue)
    ensures weak_allocation(&copy) == weak_allocation(weak),
{
    WeakValue(weak.0.clone())
}

#[inline]
#[verifier::external_body]
pub(in crate::flow_control) fn same_weak_allocation(a: &WeakValue, b: &WeakValue) -> (same: bool)
    ensures same <==> weak_allocation(a) == weak_allocation(b),
{
    Weak::ptr_eq(&a.0, &b.0)
}

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub struct ExRefCell<T: ?Sized>(RefCell<T>);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub struct ExRef<'a, T: ?Sized>(Ref<'a, T>);

pub uninterp spec fn shared_owner<'a, T: ?Sized>(guard: &Ref<'a, T>) -> &'a RefCell<T>;

pub uninterp spec fn shared_value<'a, 'b, T: ?Sized>(guard: &'b Ref<'a, T>) -> &'b T;

pub assume_specification<'a, T: ?Sized>[RefCell::<T>::borrow](cell: &'a RefCell<T>)
    -> (guard: Ref<'a, T>)
    ensures shared_owner(&guard) == cell,
;

pub assume_specification<'a, 'b, T: ?Sized>[<Ref<'a, T> as Deref>::deref](guard: &'b Ref<'a, T>)
    -> (value: &'b T)
    ensures value == shared_value(guard),
;


#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub struct ExRefMut<'a, T: ?Sized + 'a>(RefMut<'a, T>);

pub uninterp spec fn exclusive_owner<'a, T: ?Sized>(guard: &RefMut<'a, T>) -> &'a RefCell<T>;

pub uninterp spec fn exclusive_value<'a, 'b, T: ?Sized>(guard: &'b RefMut<'a, T>) -> &'b T;

/// Returns the standard exclusive guard when the cell is available.
#[inline]
#[verifier::external_body]
pub(in crate::flow_control) fn try_exclusive<T: ?Sized>(
    cell: &RefCell<T>,
) -> (guard: Option<RefMut<'_, T>>)
    ensures guard.is_some() ==> exclusive_owner(&guard.unwrap()) == cell,
{
    cell.try_borrow_mut().ok()
}

pub assume_specification<'a, 'b, T: ?Sized>[<RefMut<'a, T> as DerefMut>::deref_mut](
    guard: &'b mut RefMut<'a, T>,
) -> (value: &'b mut T)
    ensures
        &*value == exclusive_value(old(guard)),
        &*final(value) == exclusive_value(final(guard)),
        exclusive_owner(final(guard)) == exclusive_owner(old(guard)),
;


/// Standard RefCell with its underlying mutation API sealed behind the permission.
#[repr(transparent)]
pub(in crate::flow_control) struct ManagedRefCell<T>(RefCell<T>);

impl<T> ManagedRefCell<T> {
    pub closed spec fn inner(&self) -> &RefCell<T> {
        &self.0
    }
}

/// Exclusive proof ownership of the contents between successful borrows.
#[allow(dead_code, reason = "erased RefCell continuity permission")]
pub tracked struct CellContents<T> {
    cell: RefCell<T>,
    value: T,
}

impl<T> CellContents<T> {
    pub closed spec fn matches(&self, cell: &ManagedRefCell<T>) -> bool { self.cell == *cell.inner() }

    pub closed spec fn owner(&self) -> RefCell<T> { self.cell }

    pub closed spec fn value(&self) -> T { self.value }
}

pub(in crate::flow_control) struct BorrowedContents<'a, T> {
    guard: RefMut<'a, T>,
}

impl<'a, T> BorrowedContents<'a, T> {
    pub closed spec fn owner(&self) -> &'a RefCell<T> {
        exclusive_owner(&self.guard)
    }

    pub closed spec fn value(&self) -> T {
        *exclusive_value(&self.guard)
    }

    #[inline]
    pub(in crate::flow_control) fn get_mut(&mut self) -> (value: &mut T)
        ensures
            *value == old(self).value(),
            *final(value) == final(self).value(),
            final(self).owner() == old(self).owner(),
    {
        &mut self.guard
    }
}

/// Read the contents held by a live shared guard.
#[verifier::external_body]
#[inline]
pub(in crate::flow_control) fn borrow_shared_contents<'a, T>(
    cell: &'a ManagedRefCell<T>,
    Tracked(contents): Tracked<&'a CellContents<T>>,
) -> (guard: Ref<'a, T>)
    requires contents.matches(cell),
    ensures shared_owner(&guard) == cell.inner(), *shared_value(&guard) == contents.value(),
{
    cell.0.borrow()
}

#[verifier::external_body]
#[inline]
pub(in crate::flow_control) fn release_shared<T>(guard: Ref<'_, T>)
    no_unwind
{
    drop(guard);
}

/// Move proof ownership of the contents into a live native guard.
#[verifier::external_body]
#[inline]
pub(in crate::flow_control) fn borrow_contents<'a, T>(
    cell: &'a ManagedRefCell<T>,
    Tracked(contents): Tracked<CellContents<T>>,
) -> (borrowed: BorrowedContents<'a, T>)
    requires contents.matches(cell),
    ensures borrowed.owner() == cell.inner(), borrowed.value() == contents.value(),
{
    BorrowedContents { guard: cell.0.borrow_mut() }
}

/// Consume the guard that holds proof ownership and return that ownership to the cell.
#[verifier::external_body]
#[inline]
pub(in crate::flow_control) fn return_contents<T>(
    _cell: &ManagedRefCell<T>,
    borrowed: BorrowedContents<'_, T>,
) -> (out: Tracked<CellContents<T>>)
    requires borrowed.owner() == _cell.inner(),
    ensures out@.matches(_cell), out@.value() == borrowed.value(),
{
    drop(borrowed);
    Tracked::assume_new()
}


/// A standard Cell with no untracked executable mutation path.
#[repr(transparent)]
pub(in crate::flow_control) struct ManagedCell<T>(Cell<Option<T>>);

#[allow(dead_code, reason = "erased ownership of cold Cell contents")]
pub tracked struct MoveContents<T> {
    owner: Cell<Option<T>>,
    value: Option<T>,
}

impl<T> MoveContents<T> {
    pub closed spec fn matches(&self, cell: &ManagedCell<T>) -> bool {
        self.owner == cell.0
    }

    pub closed spec fn value(&self) -> Option<T> { self.value }
}

/// Owns the moved-out contents until explicit restoration or unwind.
pub(in crate::flow_control) struct RestoreContents<'a, T> {
    cell: &'a ManagedCell<T>,
    value: Option<T>,
}

impl<'a, T> RestoreContents<'a, T> {
    pub closed spec fn owner(&self) -> &'a ManagedCell<T> { self.cell }

    pub closed spec fn value(&self) -> Option<T> { self.value }

    #[inline]
    pub(in crate::flow_control) fn get(&self) -> (value: &Option<T>)
        ensures *value == self.value(),
    {
        &self.value
    }

    #[inline]
    pub(in crate::flow_control) fn get_mut(&mut self) -> (value: &mut Option<T>)
        ensures
            *value == old(self).value(),
            *final(value) == final(self).value(),
            final(self).owner() == old(self).owner(),
    {
        &mut self.value
    }

    #[inline]
    #[verifier::external_body]
    pub(in crate::flow_control) fn restore(mut self) -> (contents: Tracked<MoveContents<T>>)
        ensures contents@.matches(self.owner()), contents@.value() == self.value(),
    {
        self.cell.0.set(self.value.take());
        Tracked::assume_new()
    }
}

#[inline]
#[verifier::external_body]
pub(in crate::flow_control) fn take_moved<T>(
    cell: &ManagedCell<T>,
    Tracked(contents): Tracked<MoveContents<T>>,
) -> (guard: RestoreContents<'_, T>)
    requires contents.matches(cell),
    ensures guard.owner() == cell, guard.value() == contents.value(),
{
    RestoreContents { cell, value: cell.0.take() }
}

} // verus!

#[cfg(not(verus_keep_ghost))]
impl Clone for Value {
    fn clone(&self) -> Self {
        clone_strong(self)
    }
}

#[cfg(not(verus_keep_ghost))]
impl Clone for WeakValue {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[inline]
#[verus_spec(cell =>
    with -> contents: Tracked<CellContents<T>>
    ensures contents@.matches(&cell), contents@.value() == value,
)]
pub(in crate::flow_control) fn new_contents<T>(value: T) -> ManagedRefCell<T> {
    proof_with! { |= Tracked::assume_new() }
    ManagedRefCell(RefCell::new(value))
}

#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[inline]
#[verus_spec(value =>
    with Tracked(contents): Tracked<&CellContents<Held<Value>>>
    requires
        cache.owns(contents),
        exists|i: int| 0 <= i < contents.value().entries().len()
            && strong_allocation(&(#[trigger] contents.value().entries()[i]).1) == pointer_allocation(&pointer),
    ensures
        value.is_some() <==> stored_type::<T>(pointer_allocation(&pointer)),
        value.is_some() ==> *value.unwrap() == stored_value::<T>(pointer_allocation(&pointer)),
)]
#[allow(
    clippy::needless_lifetimes,
    reason = "the return borrows the cache, not the proof permission"
)]
pub(in crate::flow_control) unsafe fn project_cached<'cache, T: Send + Sync + 'static>(
    pointer: ErasedPtr,
    cache: &'cache RetainedCache,
) -> Option<&'cache T> {
    let _ = cache;
    // SAFETY: a matching strong owner remains in the borrowed append-only cache.
    unsafe { (&*pointer.0).downcast_ref::<T>() }
}

#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[inline]
#[verus_spec(value =>
    with Tracked(contents): Tracked<&MoveContents<Box<Vec<(u64, Value)>>>>
    requires
        _cache.owns(contents),
        exists|i: int| 0 <= i < ColdCache::entries(contents).len()
            && strong_allocation(&(#[trigger] ColdCache::entries(contents)[i]).1) == pointer_allocation(&pointer),
    ensures
        value.is_some() <==> stored_type::<T>(pointer_allocation(&pointer)),
        value.is_some() ==> *value.unwrap() == stored_value::<T>(pointer_allocation(&pointer)),
)]
#[allow(
    clippy::needless_lifetimes,
    reason = "the return borrows the cache, not the proof permission"
)]
pub(super) unsafe fn project_cold<'cache, T: Send + Sync + 'static>(
    pointer: ErasedPtr,
    _cache: &'cache ColdCache,
) -> Option<&'cache T> {
    // SAFETY: restoration leaves a matching owner in the borrowed cache.
    unsafe { (&*pointer.0).downcast_ref::<T>() }
}

#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[inline]
#[verus_spec(cell =>
    with -> contents: Tracked<MoveContents<T>>
    ensures contents@.matches(&cell), contents@.value().is_none(),
)]
pub(in crate::flow_control) const fn new_movable<T>() -> ManagedCell<T> {
    proof_with! { |= Tracked::assume_new() }
    ManagedCell(Cell::new(None))
}

#[cfg(not(verus_keep_ghost))]
impl<T> Drop for RestoreContents<'_, T> {
    fn drop(&mut self) {
        if let Some(value) = self.value.take() {
            self.cell.0.set(Some(value));
        }
    }
}
