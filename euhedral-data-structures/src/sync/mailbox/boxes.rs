// verus: trusted
//! Disposal of retired mailbox values.

use super::types::ValueAuth;
#[cfg(verus_keep_ghost)]
use super::types::ValueWitness;
pub(super) use crate::box_lease::{BoxLease, allocate, into_box};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;

verus! {

#[verifier::reject_recursive_types(T)]
pub(super) tracked struct Disposal<T> {
    #[allow(dead_code, reason = "typed disposal agreement is only used in proofs")]
    authority: ValueAuth<T>,
}

impl<T> Disposal<T> {
    pub closed spec fn id(&self) -> Loc { self.authority.id() }

    pub closed spec fn value(&self) -> T { self.authority@@ }

    pub(super) proof fn agrees(tracked &self, tracked witness: &ValueWitness<T>)
        requires self.id() == witness.id(),
        ensures self.value() == witness@@,
    {
        self.authority.agree(witness);
    }
}

/// Destruction can run arbitrary `T::drop` and the global deallocator.
#[inline(always)]
#[verifier::external_body]
pub(super) fn dispose<T>(
    pointer: *mut T,
    Tracked(live): Tracked<BoxLease<T>>,
    Tracked(authority): Tracked<ValueAuth<T>>,
    Tracked(seen): Tracked<ViewSeen>,
) -> (receipt: Tracked<Disposal<T>>)
    requires
        pointer == live.pointer(),
        pointer.addr() != 0,
        seen@.contains(live.initialized_at()),
        authority@@ == live.value(),
    ensures receipt@.id() == authority.id(), receipt@.value() == live.value(),
    opens_invariants any
{
    // SAFETY: the matching lease owns this pointer and seen covers its initialization.
    drop(unsafe { into_box(pointer, Tracked(live), Tracked(seen)) });
    Tracked(Disposal { authority })
}

} // verus!
