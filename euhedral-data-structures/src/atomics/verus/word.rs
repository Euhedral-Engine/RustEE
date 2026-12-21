// verus: proven
//! Location and initialization facts shared by integer and bitwise floating-point atomics.

use crate::atomics::atomic_long::{LoadWitness, RetryAttempt, StoreWitness, UpdateWitness};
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

pub open spec fn observed_attempt<T, W>(
    attempt: RetryAttempt<T, W>,
    location: CellId,
    encode: spec_fn(T) -> W,
    callback: spec_fn(T, T) -> bool,
    load_order: Ordering,
    failure_order: Ordering,
    weak: bool,
) -> bool {
    &&& read_from(attempt.load, location, attempt.before_load, attempt.before_exchange,
        encode(attempt.previous), load_order)
    &&& callback(attempt.previous, attempt.next)
    &&& exchanged_at(attempt.exchange, location, attempt.before_exchange, attempt.after_exchange,
        encode(attempt.previous), encode(attempt.next), Ordering::SeqCst, failure_order,
        weak, attempt.outcome)
}

pub open spec fn retry_views<T, W>(attempt: RetryAttempt<T, W>) -> (ThreadView, ThreadView) {
    (attempt.before_load, attempt.after_exchange)
}

pub open spec fn retry_chain<T, W>(
    attempts: Seq<RetryAttempt<T, W>>,
    location: CellId,
    encode: spec_fn(T) -> W,
    callback: spec_fn(T, T) -> bool,
    load_order: Ordering,
    failure_order: Ordering,
    weak: bool,
    entry: ThreadView,
    exit: ThreadView,
) -> bool {
    &&& chained_views(attempts, |attempt: RetryAttempt<T, W>| retry_views(attempt), entry, exit)
    &&& forall|i: int| 0 <= i < attempts.len() ==> observed_attempt(
        #[trigger] attempts[i], location, encode, callback, load_order, failure_order, weak,
    )
}

pub proof fn append_retry<T, W>(
    attempts: Seq<RetryAttempt<T, W>>,
    attempt: RetryAttempt<T, W>,
    location: CellId,
    encode: spec_fn(T) -> W,
    callback: spec_fn(T, T) -> bool,
    load_order: Ordering,
    failure_order: Ordering,
    weak: bool,
    entry: ThreadView,
)
    requires
        retry_chain(attempts, location, encode, callback, load_order, failure_order, weak,
            entry, attempt.before_load),
        observed_attempt(attempt, location, encode, callback, load_order, failure_order, weak),
    ensures
        retry_chain(attempts.push(attempt), location, encode, callback, load_order, failure_order, weak,
            entry, attempt.after_exchange),
{
    append_view(attempts, attempt, |event: RetryAttempt<T, W>| retry_views(event),
        entry, attempt.before_load, attempt.after_exchange);
    let extended = attempts.push(attempt);
    assert forall|i: int| 0 <= i < extended.len() implies observed_attempt(
        #[trigger] extended[i], location, encode, callback, load_order, failure_order, weak,
    ) by {
        if i == attempts.len() {
            assert(extended[i] == attempt);
        } else {
            assert(extended[i] == attempts[i]);
        }
    }
}

pub open spec fn earlier_attempts_failed<T, W>(attempts: Seq<RetryAttempt<T, W>>) -> bool {
    forall|i: int| 0 <= i < attempts.len() - 1 ==> (#[trigger] attempts[i]).outcome.is_err()
}

/// The view leaving each recorded operation is the view entering the next.
pub open spec fn chained_views<T>(
    events: Seq<T>,
    views: spec_fn(T) -> (ThreadView, ThreadView),
    entry: ThreadView,
    exit: ThreadView,
) -> bool {
    if events.len() == 0 {
        entry == exit
    } else {
        &&& views(events[0]).0 == entry
        &&& views(events.last()).1 == exit
        &&& forall|i: int| 1 <= i < events.len() ==>
            views(#[trigger] events[i]).0 == views(events[i - 1]).1
    }
}

pub proof fn append_view<T>(
    events: Seq<T>,
    event: T,
    views: spec_fn(T) -> (ThreadView, ThreadView),
    entry: ThreadView,
    before: ThreadView,
    after: ThreadView,
)
    requires chained_views(events, views, entry, before), views(event) == (before, after),
    ensures chained_views(events.push(event), views, entry, after),
{
    let extended = events.push(event);
    assert forall|i: int| 1 <= i < extended.len() implies
        views(#[trigger] extended[i]).0 == views(extended[i - 1]).1 by {
        if i == events.len() {
            assert(extended[i - 1] == events.last());
        } else {
            assert(extended[i] == events[i] && extended[i - 1] == events[i - 1]);
        }
    }
}

} // verus!
