// verus: proven
//! Native allocation of empty slots in either representation.

pub(in crate::queues) mod sealed {
    use super::super::retirement::sealed::SlotRetirement;
    use vstd::prelude::*;

    verus! {

    pub struct AllocationKey {
        _private: (),
    }

    pub(super) fn key() -> AllocationKey {
        AllocationKey { _private: () }
    }

    pub trait Sealed: Sized + SlotRetirement {
        type Initialization;
        type BoundedProtocol;

        spec fn slots_initialized(slots: Seq<Self>, initialization: Self::Initialization) -> bool;

        fn allocate_empty(
            len: usize,
            key: AllocationKey,
            initialization: &mut Tracked<Option<Self::Initialization>>,
        ) -> (slots: Box<[Self]>)
            requires old(initialization)@.is_none(),
            ensures
                slots@.len() == len,
                final(initialization)@.is_some(),
                Self::slots_initialized(slots@, final(initialization)@.unwrap());
    }

    }
}

use super::{CompactPointer, PointerSlot, TaggedSlot, compact_allocation, tagged_allocation};
use sealed::{AllocationKey, Sealed};
use vstd::prelude::*;

verus! {

impl<T> Sealed for TaggedSlot<T> {
    type Initialization = tagged_allocation::TaggedInitialization<T>;
    type BoundedProtocol = super::tagged_payload::TaggedBoundedState<T>;

    closed spec fn slots_initialized(slots: Seq<Self>, initialization: Self::Initialization) -> bool {
        tagged_allocation::initialized_tagged(slots, initialization.0, initialization.1@)
    }

    fn allocate_empty(
        len: usize,
        _key: AllocationKey,
        _initialization: &mut Tracked<Option<Self::Initialization>>,
    ) -> Box<[Self]> {
        let (slots, Tracked(rights)) = tagged_allocation::boxed_tagged(len);
        proof { *_initialization.borrow_mut() = Some(rights); }
        slots
    }
}

impl<T: CompactPointer> Sealed for PointerSlot<T> {
    type Initialization = compact_allocation::CompactInitialization;
    type BoundedProtocol = super::compact_payload::CompactBoundedState<T>;

    closed spec fn slots_initialized(slots: Seq<Self>, initialization: Self::Initialization) -> bool {
        compact_allocation::initialized_compact(slots, initialization.0, initialization.1@)
    }

    fn allocate_empty(
        len: usize,
        _key: AllocationKey,
        _initialization: &mut Tracked<Option<Self::Initialization>>,
    ) -> Box<[Self]> {
        let (slots, Tracked(rights)) = compact_allocation::boxed_compact(len);
        proof { *_initialization.borrow_mut() = Some(rights); }
        slots
    }
}

pub(in crate::queues) proof fn tagged_initialization_matches<T>(
    slots: Seq<TaggedSlot<T>>, initialization: tagged_allocation::TaggedInitialization<T>,
)
    ensures
        TaggedSlot::<T>::slots_initialized(slots, initialization)
            == tagged_allocation::initialized_tagged(slots, initialization.0, initialization.1@),
{}

pub(in crate::queues) proof fn compact_initialization_matches<T: CompactPointer>(
    slots: Seq<PointerSlot<T>>, initialization: compact_allocation::CompactInitialization,
)
    ensures
        PointerSlot::<T>::slots_initialized(slots, initialization)
            == compact_allocation::initialized_compact(slots, initialization.0, initialization.1@),
{}

} // verus!

#[verus_verify]
#[verus_spec(slots =>
    with -> initialization: Tracked<S::Initialization>
    ensures slots@.len() == len, S::slots_initialized(slots@, initialization@),
)]
pub(super) fn boxed_empty<S: Sealed>(len: usize) -> Box<[S]> {
    let mut initialization = verus_exec_expr! { Tracked(None) };
    let slots = S::allocate_empty(len, sealed::key(), &mut initialization);
    proof_decl! { let tracked initialized = initialization.get().tracked_unwrap(); }
    proof_with! { |= Tracked(initialized) }
    slots
}
