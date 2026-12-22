// verus: trusted
//! Ordered ownership transfer into the queue's boxed storage.

use super::{Cell, CompactPointer, PointerSlot, TaggedSlot};
use vstd::prelude::*;

verus! {

#[verifier::external_body]
#[inline]
pub(super) fn box_tagged_slots<T>(slots: Vec<TaggedSlot<T>>) -> (boxed: Box<[TaggedSlot<T>]>)
    ensures boxed@ == slots@,
{
    slots.into_boxed_slice()
}

#[verifier::external_body]
#[inline]
pub(super) fn box_compact_slots<T: CompactPointer>(slots: Vec<PointerSlot<T>>) -> (boxed: Box<[PointerSlot<T>]>)
    ensures boxed@ == slots@,
{
    slots.into_boxed_slice()
}

#[verifier::external_body]
#[inline]
pub(super) fn box_recycler_cells<T>(cells: Vec<Cell<T>>) -> (boxed: Box<[Cell<T>]>)
    ensures boxed@ == cells@,
{
    cells.into_boxed_slice()
}

} // verus!

#[cfg(verus_keep_ghost)]
#[path = "../../../tests/unit/queues/chunk/typed_terminal.rs"]
mod typed_terminal;
