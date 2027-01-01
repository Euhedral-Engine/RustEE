// verus: trusted
//! Standard cell projections under the caller's placement access permission.

use std::cell::UnsafeCell;
use vstd::prelude::*;

verus! {

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub struct ExUnsafeCell<T: ?Sized>(UnsafeCell<T>);

#[allow(dead_code, reason = "erased placement cell permission")]
pub tracked struct Access<T> {
    cell: UnsafeCell<T>,
    value: T,
}

impl<T> Access<T> {
    pub closed spec fn matches(&self, cell: &UnsafeCell<T>) -> bool {
        self.cell == *cell
    }

    pub closed spec fn value(&self) -> T {
        self.value
    }
}

#[verifier::external_body]
#[inline]
pub(super) unsafe fn shared<'a, T>(cell: &'a UnsafeCell<T>, Tracked(access): Tracked<&'a Access<T>>)
    -> (value: &'a T)
    requires access.matches(cell),
    ensures *value == access.value(),
{
    // SAFETY: the access permission permits reads for the borrow's lifetime.
    unsafe { &*cell.get() }
}

#[verifier::external_body]
#[inline]
pub(super) unsafe fn exclusive<'a, T>(cell: &'a UnsafeCell<T>, Tracked(access): Tracked<&'a mut Access<T>>)
    -> (value: &'a mut T)
    requires old(access).matches(cell),
    ensures
        *value == old(access).value(),
        final(access).matches(cell),
        final(access).value() == *final(value),
{
    // SAFETY: the caller owns exclusive, synchronized access to this value.
    unsafe { &mut *cell.get() }
}

} // verus!

#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[inline]
#[verus_spec(cell =>
    with -> access: Tracked<Access<T>>
    ensures access@.matches(&cell), access@.value() == value,
)]
pub(super) const fn new_cell<T>(value: T) -> UnsafeCell<T> {
    proof_with! { |= Tracked::assume_new() }
    UnsafeCell::new(value)
}
