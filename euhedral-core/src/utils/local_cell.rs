// verus: trusted
//! Single-threaded standard cell operations. One linear permission owns the current value.

use std::cell::Cell;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub struct ExCell<T: ?Sized>(Cell<T>);

pub tracked struct CellPermission<T: Copy> {
    owner: Cell<T>,
    value: T,
}

impl<T: Copy> CellPermission<T> {
    pub closed spec fn matches_cell(&self, cell: &Cell<T>) -> bool {
        self.owner == *cell
    }

    pub closed spec fn value(&self) -> T {
        self.value
    }
}

} // verus!

#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[inline(always)]
#[verus_spec(cell =>
    with -> permission: Tracked<CellPermission<T>>
    ensures permission@.matches_cell(&cell), permission@.value() == value,
)]
pub(super) const fn create<T: Copy>(value: T) -> Cell<T> {
    proof_with! { |= Tracked::assume_new() }
    Cell::new(value)
}

#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[inline(always)]
#[verus_spec(value =>
    with Tracked(permission): Tracked<&CellPermission<T>>
    requires permission.matches_cell(cell),
    ensures value == permission.value(),
)]
pub(super) fn read<T: Copy>(cell: &Cell<T>) -> T {
    cell.get()
}

#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[inline(always)]
#[verus_spec(
    with Tracked(permission): Tracked<&mut CellPermission<T>>
    requires old(permission).matches_cell(cell),
    ensures final(permission).matches_cell(cell), final(permission).value() == value,
)]
pub(super) fn write<T: Copy>(cell: &Cell<T>, value: T) {
    cell.set(value)
}
