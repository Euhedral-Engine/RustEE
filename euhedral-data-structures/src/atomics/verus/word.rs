// verus: proven
//! Location and initialization facts shared by integer and bitwise floating-point atomics.

use crate::atomics::atomic_long::{LoadWitness, StoreWitness, UpdateWitness};
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{
    load_acquire, load_relaxed, store_relaxed, store_release, update_fail, update_success,
};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
use vstd::prelude::*;

verus! {

pub open spec fn read_from<T>(
    receipt: LoadWitness<T>, location: CellId, before: ThreadView, after: ThreadView, value: T, order: Ordering,
) -> bool {
    &&& receipt.0.loc() == location
    &&& receipt.1.order == order
    &&& match order {
        Ordering::Relaxed => load_relaxed(receipt.0, before, after, value, receipt.1.timestamp, receipt.1.message_view),
        Ordering::Acquire | Ordering::SeqCst => load_acquire(
            receipt.0, before, after, value, receipt.1.timestamp, receipt.1.message_view,
        ),
        _ => false,
    }
}

pub open spec fn stored_to<T>(
    receipt: StoreWitness<T>, location: CellId, before: ThreadView, after: ThreadView, value: T, order: Ordering,
) -> bool {
    &&& receipt.0.loc() == location
    &&& receipt.2.order == order
    &&& match order {
        Ordering::Relaxed => store_relaxed(
            receipt.0, receipt.1, before, after, value, receipt.2.timestamp, receipt.2.message_view,
        ),
        Ordering::Release | Ordering::SeqCst => store_release(
            receipt.0, receipt.1, before, after, value, receipt.2.timestamp, receipt.2.message_view,
        ),
        _ => false,
    }
}

pub open spec fn replaced_at<T>(
    receipt: UpdateWitness<T>, location: CellId, before: ThreadView, after: ThreadView,
    previous: T, next: T, order: Ordering,
) -> bool {
    &&& receipt.0.loc() == location
    &&& receipt.2.success_order == order
    &&& update_success(receipt.0, receipt.1, before, after, previous, next, order, receipt.2)
}

pub open spec fn exchanged_at<T>(
    receipt: UpdateWitness<T>, location: CellId, before: ThreadView, after: ThreadView,
    previous: T, next: T, success: Ordering, failure: Ordering, weak: bool,
    attempt: Result<T, T>,
) -> bool {
    &&& receipt.0.loc() == location
    &&& receipt.2.success_order == success
    &&& receipt.2.failure_order == Some(failure)
    &&& receipt.2.weak == Some(weak)
    &&& match attempt {
        Ok(value) => value == previous && update_success(
            receipt.0, receipt.1, before, after, previous, next, success, receipt.2,
        ),
        Err(witness) => (weak || witness != previous) && update_fail(
            receipt.0, receipt.1, before, after, witness, failure, receipt.2,
        ),
    }
}

} // verus!
