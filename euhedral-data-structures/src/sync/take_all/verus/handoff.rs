// verus: proven
//! Identifies the original native pointer in a winning seal's chain.

use super::head::Head;
use super::head_state::pointer_origins;
use super::types::{Admission, Seal};
use vstd::prelude::*;
use vstd::raw_ptr::ptrs_mut_eq_sized;

verus! {

pub(super) proof fn winning_chain_contains<N>(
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
        entry.element() == (seal.element().generation, node.addr(), node@.provenance),
        pointer_origins(pointers, seal.element().origins),
    ensures
        seal.element().pushed.contains(node.addr()),
        pointers.dom().contains(node.addr()),
        pointers[node.addr()] == node,
{
    head.admission_in_seal(entry, seal);
    ptrs_mut_eq_sized(pointers[node.addr()]);
    ptrs_mut_eq_sized(node);
}

} // verus!
