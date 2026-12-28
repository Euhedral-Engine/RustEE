// verus: proven
//! Identifies the original native pointer in a winning seal's chain.

use super::Linked;
use super::checked::Taken;
use super::head::Head;
use super::head_state::pointer_origins;
use super::types::{Admission, Seal};
use core::ptr::NonNull;
use vstd::prelude::*;
use vstd::raw_ptr::ptrs_mut_eq_sized;
use vstd::std_specs::iter::IteratorSpecImpl;

verus! {

// The concrete `next` and `next_owned` specs specify the yielded pointer, order sequence, and
// returned link lease directly; `NonNull<N>` has no spec-level constructor for a prophetic Seq.
impl<N: Linked> IteratorSpecImpl for Taken<N> {
    open spec fn obeys_prophetic_iter_laws(&self) -> bool { false }

    open spec fn remaining(&self) -> Seq<NonNull<N>> { Seq::empty() }

    open spec fn produces(&self) -> Seq<bool> { Seq::empty() }

    open spec fn decrease(&self) -> Option<nat> { Some(self.order().len()) }

    open spec fn peek(&self, _index: int) -> Option<NonNull<N>> { None }
}

pub(super) proof fn winning_chain_contains<N: Linked>(
    tracked head: &Head<N>,
    tracked entry: &Admission,
    tracked seal: &Seal,
    pointers: Map<usize, *mut N>,
    node: *mut N,
)
    requires
        head.wf(),
        entry.instance_id() == head.order_id(),
        seal.instance_id() == head.order_id(),
        entry.element().0 == seal.element().generation,
        entry.element().1 == node.addr(), entry.element().2 == node@.provenance,
        pointer_origins(pointers, seal.element().origins),
    ensures
        seal.element().pushed.contains(node.addr()),
        pointers.dom().contains(node.addr()),
        pointers[node.addr()] == node,
        seal.element().fields.dom().contains(node.addr()),
        seal.element().fields[node.addr()] == entry.element().3,
{
    head.admission_in_seal(entry, seal);
    ptrs_mut_eq_sized(pointers[node.addr()]);
    ptrs_mut_eq_sized(node);
}

} // verus!
