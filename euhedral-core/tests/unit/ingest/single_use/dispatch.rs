// verus: proven
//! Client calls use the same slot and callbacks as source dispatch.

use super::{CLOSED, READY, Right, Slot};
use vstd::prelude::*;

verus! {

proof fn exclusive<T>(slot: &Slot<T>, tracked first: &Option<Right>, tracked second: Option<Right>)
    requires
        *first matches Some(r) ==> slot.owns(r),
        second matches Some(r) ==> slot.owns(r),
    ensures first.is_some() ==> second.is_none(),
{
    if first.is_some() && second.is_some() {
        slot.exclude_two_uses(second.tracked_unwrap(), first.tracked_borrow());
    }
}

fn zero_demand_and_missing_receiver_preserve_the_frame<T>(frame: T) {
    let slot = Slot::new(frame);
    let (count, Tracked(taken), Ghost(attempt), _) = slot.pull(
        0, |f: T| -> (out: (T, bool)) ensures out == (f, false), { (f, false) },
        |_: T| {}, (|| {}, |_: T, _: bool| {}, || {}),
    );
    assert(count == 0 && taken.is_none() && attempt.is_none());
    let (sent, Tracked(pushed), Ghost(request), _) = slot.request(
        0, || Some(true), |_: bool, _: T| {}, (|| {}, |_: T, _: bool| {}, || {}),
    );
    assert(!sent && pushed.is_none() && request.is_none());
    let (sent, Tracked(pushed), Ghost(request), _) = slot.request(
        1, || -> (target: Option<bool>) ensures target.is_none(), { None },
        |_: bool, _: T| {}, (|| {}, |_: T, _: bool| {}, || {}),
    );
    assert(!sent && pushed.is_none() && !request.unwrap().1);
}

fn pull_then_request_and_close_release_at_most_once<T>(frame: T, stop: bool) {
    let ghost original = frame;
    let slot = Slot::new(frame);
    let (count, Tracked(pulled), Ghost(attempt), Ghost(closure)) = slot.pull(
        1, |f: T| -> (out: (T, bool)) ensures out == (f, stop), { (f, stop) },
        |received: T| requires received == original, {},
        (|| {}, |released: T, _: bool| requires released == original, {}, || {}),
    );
    assert(count == 1 <==> attempt.unwrap().0 == READY && !stop);
    assert(stop && attempt.unwrap().0 == READY && pulled.is_none()
        ==> closure.unwrap().0.get_value(closure.unwrap().1) == Some(READY));
    assert(count == 1 ==> closure.unwrap().0.value(closure.unwrap().1) >= CLOSED);
    let (sent, Tracked(pushed), Ghost(request), Ghost(finished)) = slot.request(
        1, || -> (target: Option<bool>) ensures target == Some(true), { Some(true) },
        |target: bool, received: T| requires target && received == original, {},
        (|| {}, |released: T, _: bool| requires released == original, {}, || {}),
    );
    assert(sent == (request.unwrap().0 == READY));
    assert(sent ==> finished.unwrap().0.value(finished.unwrap().1) >= CLOSED);
    let (_, _, Tracked(disposed), _) = slot.complete(false, (|| {}, |_: T, _: bool| {}, || {}));
    proof {
        if pulled.is_some() {
            exclusive(&slot, &pulled, pushed);
            exclusive(&slot, &pulled, disposed);
        } else {
            exclusive(&slot, &pushed, disposed);
        }
        assert(count == 1 ==> !sent && disposed.is_none());
        assert(sent ==> disposed.is_none());
    }
}

fn a_successful_request_excludes_another_push<T>(frame: T, demand: u64)
    requires demand > 0,
{
    let ghost original = frame;
    let slot = Slot::new(frame);
    let (sent, Tracked(first), Ghost(attempt), _) = slot.request(
        demand, || -> (target: Option<u64>) ensures target == Some(demand), { Some(demand) },
        |target: u64, received: T| requires target == demand && received == original, {},
        (|| {}, |_: T, _: bool| {}, || {}),
    );
    assert(sent == (attempt.unwrap().0 == READY));
    let (again, Tracked(second), _, _) = slot.request(
        demand, || Some(demand), |_: u64, _: T| {}, (|| {}, |_: T, _: bool| {}, || {}),
    );
    proof {
        exclusive(&slot, &first, second);
        assert(sent ==> !again);
    }
}

fn closing_a_ready_source_excludes_later_delivery<T>(frame: T) {
    let slot = Slot::new(frame);
    let (first, Ghost(closed), Tracked(released), Tracked(notification)) =
        slot.complete(false, (|| {}, |_: T, _: bool| {}, || {}));
    assert(first == (closed.0.value((closed.1 - 1) as nat) < CLOSED));
    assert(released.is_some() == (closed.0.value((closed.1 - 1) as nat) == READY));
    let (again, _, Tracked(repeated), Tracked(next)) =
        slot.complete(false, (|| {}, |_: T, _: bool| {}, || {}));
    let (count, Tracked(pulled), _, _) = slot.pull(
        1, |f: T| -> (out: (T, bool)) ensures out == (f, false), { (f, false) },
        |_: T| {}, (|| {}, |_: T, _: bool| {}, || {}),
    );
    proof {
        if first && again {
            slot.exclude_two_uses(next.tracked_unwrap(), notification.tracked_borrow());
        }
        assert(first ==> !again);
        exclusive(&slot, &released, repeated);
        exclusive(&slot, &released, pulled);
        assert(released.is_some() ==> count == 0 && repeated.is_none());
    }
}

fn disposal_forwards_the_result_of_releasing_the_original_frame<T>(frame: T, held: bool) {
    let ghost original = frame;
    let receipt = Slot::dispose(
        frame, held,
        |f: T| -> (out: T) requires f == original, ensures out == original, { f },
        || requires held, {},
        || requires !held, {},
        |result: T| requires result == original, {},
    );
    assert(receipt@ == original);
}

} // verus!
