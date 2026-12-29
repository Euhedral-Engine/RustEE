// verus: trusted
//! Exclusive in-place destruction of a tagged payload.

use super::TaggedPayload;
#[cfg(verus_keep_ghost)]
use crate::cleanup::Dropped;
use crate::cleanup::run_quietly;
use vstd::prelude::*;

// The caller holds the sole initialized permission and retires it even if the value's
// destructor unwinds. Keep the cell in place until the destructor finishes.
#[verus_verify]
impl<T> TaggedPayload<T> {
    #[inline(always)]
    #[cfg_attr(verus_keep_ghost, verifier::external_body)]
    #[verus_spec(
        with Tracked(permission): Tracked<vstd::cell::pcell_maybe_uninit::PointsTo<T>>
            -> dropped: Tracked<Dropped<T>>
        requires old(self).id() == permission.id(), permission.is_init(),
        ensures final(self).id() == old(self).id(), dropped@.value() == permission.value(),
        opens_invariants any
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    pub(in crate::queues::chunk) unsafe fn drop_in_place(&mut self) {
        proof_decl! { let tracked mut permission = permission; }
        let value = verus_exec_expr! { self.cell.borrow_mut(Tracked(&mut permission)) };
        // SAFETY: The exact initialized permission is consumed by this call.
        run_quietly(|| unsafe { core::ptr::drop_in_place(value) });
        proof_with! { |= Tracked::assume_new() }
        ()
    }
}

#[cfg(verus_keep_ghost)]
const _: fn() = || {
    use euhedral_weak_memory::thread_view::Objective;

    trait AmbiguousIfObjective<Marker> {
        fn check() {}
    }

    impl<T> AmbiguousIfObjective<()> for T {}
    impl<T: Objective> AmbiguousIfObjective<u8> for T {}

    let _ = <crate::queues::chunk::tagged_payload::ReadableValue<u64> as AmbiguousIfObjective<_>>::check;
};
