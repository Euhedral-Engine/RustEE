// verus: proven
//! Native allocation of empty slots in either representation.

use super::{CompactPointer, PointerSlot, TaggedSlot, compact_allocation, tagged_allocation};
use vstd::prelude::*;

pub(in crate::queues) mod sealed {
    use vstd::prelude::*;

    verus! {

    pub trait Sealed: Sized {
        fn boxed_empty(len: usize) -> (slots: Box<[Self]>)
            ensures slots@.len() == len;
    }

    }
}

use sealed::Sealed;

#[verus_verify]
impl<T> Sealed for TaggedSlot<T> {
    fn boxed_empty(len: usize) -> Box<[Self]> {
        proof_decl! { let tracked _initial; }
        proof_with! { => Tracked(_initial) }
        tagged_allocation::boxed_tagged(len)
    }
}

#[verus_verify]
impl<T: CompactPointer> Sealed for PointerSlot<T> {
    fn boxed_empty(len: usize) -> Box<[Self]> {
        proof_decl! { let tracked _initial; }
        proof_with! { => Tracked(_initial) }
        compact_allocation::boxed_compact(len)
    }
}
