// verus: trusted
//! Standard Boolean atomics with a proof of initialization and acquire/release access.
//! The proof build uses the existing Boolean model. Every write to the
//! location must appear in the supplied history.

use core::sync::atomic::Ordering;

#[cfg(not(verus_keep_ghost))]
pub use core::sync::atomic::AtomicBool;

/// Construct a fresh atomic with the given initial value.
#[cfg(not(verus_keep_ghost))]
#[inline(always)]
pub fn new_bool(value: bool) -> AtomicBool {
    AtomicBool::new(value)
}

/// Read the given location. The proof contract requires Acquire.
#[cfg(not(verus_keep_ghost))]
#[inline(always)]
pub fn load_bool(atomic: &AtomicBool, order: Ordering) -> bool {
    atomic.load(order)
}

/// Write the given location. The proof contract requires Release.
#[cfg(not(verus_keep_ghost))]
#[inline(always)]
pub fn store_bool(atomic: &AtomicBool, value: bool, order: Ordering) {
    atomic.store(value, order);
}

#[cfg(verus_keep_ghost)]
pub use super::PAtomicWeakBool as AtomicBool;
#[cfg(verus_keep_ghost)]
use super::{AtomicPointsTo, LoadData, StoreData, load_acquire, store_release};
#[cfg(verus_keep_ghost)]
use crate::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[verus_verify]
#[verus_spec(atomic =>
    with -> initial: (Tracked<AtomicPointsTo<bool>>, Tracked<ViewSeen>, Ghost<nat>)
    ensures
        atomic.loc() == initial.0@.loc(),
        initial.0@.hist().is_singleton(initial.2@, (value, initial.1@@)),
        initial.0@.get_timestamp(initial.1@@) == Some(initial.2@),
)]
pub fn new_bool(value: bool) -> AtomicBool {
    let (atomic, point, view, stamp) = AtomicBool::new(value);
    proof_with! { |= (point, view, stamp) }
    atomic
}

#[cfg(verus_keep_ghost)]
#[verus_verify]
#[verus_spec(value =>
    with Tracked(view): Tracked<&mut ViewSeen>, Tracked(point): Tracked<&AtomicPointsTo<bool>>
        -> read: Ghost<LoadData>
    requires atomic.loc() == point.loc(), order == Ordering::Acquire,
    ensures
        read@.order == order,
        load_acquire(*point, old(view)@, final(view)@, value, read@.timestamp, read@.message_view),
    opens_invariants none
    no_unwind
)]
pub fn load_bool(atomic: &AtomicBool, order: Ordering) -> bool {
    let (value, read) = verus_exec_expr! { atomic.load(order, Tracked(view), Tracked(point)) };
    proof_with! { |= read }
    value
}

#[cfg(verus_keep_ghost)]
#[verus_verify]
#[verus_spec(
    with Tracked(view): Tracked<&mut ViewSeen>, Tracked(point): Tracked<&mut AtomicPointsTo<bool>>
        -> write: Ghost<StoreData>
    requires atomic.loc() == old(point).loc(), order == Ordering::Release,
    ensures
        write@.order == order,
        store_release(*old(point), *final(point), old(view)@, final(view)@, value,
            write@.timestamp, write@.message_view),
    opens_invariants none
    no_unwind
)]
pub fn store_bool(atomic: &AtomicBool, value: bool, order: Ordering) {
    let write = verus_exec_expr! { atomic.store(value, order, Tracked(view), Tracked(point)) };
    proof_with! { |= write }
    ()
}
