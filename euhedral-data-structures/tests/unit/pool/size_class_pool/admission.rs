// verus: proven
#![cfg(verus_keep_ghost)]
//! A checked-out slot consumes capacity even before the class head publishes it.

use super::super::construction::startup_bitmap_namespace;
use super::super::tally;
use super::super::value_slots::CreditRequest;
use super::SizeClassPool;
use crate::pool::banked_lifo::dispatch::progress::Operation;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::prelude::*;

/// Two callers use independent classes and the same value. The first checkout
/// remains outstanding, and both reservations come from the real constructor.
#[verus_verify]
#[verus_spec(result =>
    with Ghost(base): Ghost<int>, Tracked(initial): Tracked<ViewSeen>
    ensures
        (limit == 0 || limit > SizeClassPool::<CLASSES>::supported_entries()) ==> result.is_none(),
        result.is_some() ==> {
            let (first, second) = result.unwrap();
            &&& 0 < limit <= SizeClassPool::<CLASSES>::supported_entries()
            &&& first.is_ok() == (first_class < CLASSES)
            &&& second.is_ok() == (second_class < CLASSES && (first_class >= CLASSES || limit > 1))
            &&& first.is_ok() ==> (first.unwrap() as usize) < limit
            &&& second.is_ok() ==> (second.unwrap() as usize) < limit
            &&& first.is_ok() && second.is_ok() ==> first.unwrap() != second.unwrap()
            &&& first.is_err() ==> first == Err(value)
            &&& second.is_err() ==> second == Err(value)
        },
)]
pub(super) fn consecutive_reservations<const CLASSES: usize>(
    limit: usize,
    first_class: usize,
    second_class: usize,
    value: u64,
) -> Option<(Result<u32, u64>, Result<u32, u64>)> {
    proof_decl! { let tracked construction; }
    let built = {
        proof_with! { Ghost(base), Tracked(initial) => Tracked(construction) }
        SizeClassPool::<CLASSES>::with_max_entries(limit)
    };
    if built.is_err() {
        return None;
    }
    let pool = built.unwrap();
    proof_decl! {
        let tracked (mut view, startup, _) = construction;
        let tracked start = startup.tracked_unwrap();
        pool.startup_custody(limit, base, view@, start);
        let tracked (_, mut issuer, _) = start.into_parts();
        let ghost bitmap = startup_bitmap_namespace(base);
        let tracked first_call = pool.slots.issue(&mut issuer, CreditRequest::Reserve, bitmap);
        let tracked mut first;
    }
    let a = {
        proof_with! { Tracked(&mut view), Ghost(bitmap), Tracked(first_call) => Tracked(first) }
        pool.slots.acquire::<CLASSES>(first_class, value)
    };
    proof! {
        if first_class < CLASSES && a.is_err() {
            pool.slots.refusal_bound(bitmap, &issuer, first.receipt.tracked_borrow());
        }
        assert(a.is_ok() == (first_class < CLASSES));
    }
    proof_decl! {
        let tracked second_call = pool.slots.issue(&mut issuer, CreditRequest::Reserve, bitmap);
        let tracked second;
    }
    let b = {
        proof_with! { Tracked(&mut view), Ghost(bitmap), Tracked(second_call) => Tracked(second) }
        pool.slots.acquire::<CLASSES>(second_class, value)
    };
    proof! {
        if second_class < CLASSES && b.is_err() {
            if first_class >= CLASSES {
                pool.slots.unspent_refusal_bound(
                    bitmap, &issuer, second.receipt.tracked_borrow(), first.invalid.tracked_borrow(),
                );
            } else {
                pool.slots.refusal_bound(bitmap, &issuer, second.receipt.tracked_borrow());
            }
        }
        if a.is_ok() && b.is_ok() {
            pool.slots.distinct_grants(
                bitmap, &issuer, first.receipt.tracked_borrow(), second.receipt.tracked_borrow(),
            );
            pool.slots.distinct_slots(
                a.unwrap(), b.unwrap(),
                &mut first.checkout.tracked_borrow_mut().lease,
                &second.checkout.tracked_borrow().lease,
            );
        }
        assert(b.is_ok() == (second_class < CLASSES && (first_class >= CLASSES || limit > 1)));
    }
    Some((a, b))
}

/// Two simultaneous checkouts write the same payload to physical storage and
/// read it back from distinct published slots.
#[verus_verify]
#[verus_spec(result =>
    with Ghost(base): Ghost<int>, Tracked(initial): Tracked<ViewSeen>
    ensures
        (limit <= 1 || limit > SizeClassPool::<CLASSES>::supported_entries()
            || first_class >= CLASSES || second_class >= CLASSES) ==> result.is_none(),
        result.is_some() ==> {
            let ((idx_a, read_a), (idx_b, read_b)) = result.unwrap();
            &&& (idx_a as usize) < limit
            &&& (idx_b as usize) < limit
            &&& idx_a != idx_b
            &&& read_a == value
            &&& read_b == value
        },
)]
pub(super) fn equal_payload_writes<const CLASSES: usize>(
    limit: usize,
    first_class: usize,
    second_class: usize,
    value: u64,
) -> Option<((u32, u64), (u32, u64))> {
    if limit <= 1 || first_class >= CLASSES || second_class >= CLASSES {
        return None;
    }
    proof_decl! { let tracked construction; }
    let built = {
        proof_with! { Ghost(base), Tracked(initial) => Tracked(construction) }
        SizeClassPool::<CLASSES>::with_max_entries(limit)
    };
    if built.is_err() {
        return None;
    }
    let pool = built.unwrap();
    proof_decl! {
        let tracked (mut view, startup, _) = construction;
        let tracked start = startup.tracked_unwrap();
        pool.startup_custody(limit, base, view@, start);
        pool.started_class_walk(limit, base, view@, start, first_class as nat);
        let tracked calls = pool.lifo.slot_actor_catalog();
        let tracked (_, mut issuer, _) = start.into_parts();
        let ghost bitmap = startup_bitmap_namespace(base);
        let tracked first_call = pool.slots.issue(&mut issuer, CreditRequest::Reserve, bitmap);
        let tracked first_push = calls.public_call(Operation::Push(first_class, first_call.key()));
        let tracked first;
    }
    let a = {
        proof_with! { Tracked(&mut view), Ghost(bitmap), Tracked(first_call) => Tracked(first) }
        pool.slots.acquire::<CLASSES>(first_class, value)
    };
    proof! {
        if a.is_err() {
            pool.slots.refusal_bound(bitmap, &issuer, first.receipt.tracked_borrow());
        }
    }
    let idx_a = a.unwrap();
    proof_decl! {
        let tracked (_, first_checkout, _) = pool.authorize_checkout(
            idx_a, view@, first_push, first.checkout.tracked_unwrap(), first_class, first_call.key(),
        );
        let tracked written_a;
    }
    {
        proof_with! { Tracked(&mut view), Tracked(first_checkout) => Tracked(written_a) }
        pool.slots.write(idx_a, value);
    }
    proof_decl! {
        let tracked (mut pub_a, _, _) = written_a;
        let tracked second_call = pool.slots.issue(&mut issuer, CreditRequest::Reserve, bitmap);
        let tracked second_push = calls.public_call(Operation::Push(second_class, second_call.key()));
        let tracked second;
    }
    let b = {
        proof_with! { Tracked(&mut view), Ghost(bitmap), Tracked(second_call) => Tracked(second) }
        pool.slots.acquire::<CLASSES>(second_class, value)
    };
    proof! {
        if b.is_err() {
            pool.slots.refusal_bound(bitmap, &issuer, second.receipt.tracked_borrow());
        }
    }
    let idx_b = b.unwrap();
    proof_decl! {
        let ghost after_b_acquire = view@;
        let tracked (_, second_checkout, _) = pool.authorize_checkout(
            idx_b, view@, second_push, second.checkout.tracked_unwrap(), second_class, second_call.key(),
        );
        let tracked written_b;
    }
    {
        proof_with! { Tracked(&mut view), Tracked(second_checkout) => Tracked(written_b) }
        pool.slots.write(idx_b, value);
    }
    proof_decl! {
        let tracked (pub_b, _, _) = written_b;
        pool.slots.distinct_published(idx_a, idx_b, &mut pub_a, &pub_b);
        ThreadView::contains_trans(view@, after_b_acquire, pub_a.view);
    }
    let read_a = {
        proof_with! { Tracked(&mut view), Tracked(&pub_a) }
        pool.slots.read(idx_a)
    };
    let read_b = {
        proof_with! { Tracked(&mut view), Tracked(&pub_b) }
        pool.slots.read(idx_b)
    };
    Some(((idx_a, read_a), (idx_b, read_b)))
}

/// An invalid-class call leaves its pre-issued right unspent: the next valid
/// call succeeds even at limit 1, and a third valid call refuses at limit 1
/// while succeeding with a distinct slot above limit 1.
#[verus_verify]
#[verus_spec(result =>
    with Ghost(base): Ghost<int>, Tracked(initial): Tracked<ViewSeen>
    ensures
        (limit == 0 || limit > SizeClassPool::<CLASSES>::supported_entries()
            || invalid_class < CLASSES || valid_class >= CLASSES) ==> result.is_none(),
        result.is_some() ==> {
            let (first, second, third) = result.unwrap();
            &&& 0 < limit <= SizeClassPool::<CLASSES>::supported_entries()
            &&& first == Err(value)
            &&& second.is_ok()
            &&& (second.unwrap() as usize) < limit
            &&& third.is_ok() == (limit > 1)
            &&& third.is_ok() ==> (third.unwrap() as usize) < limit && third.unwrap() != second.unwrap()
            &&& third.is_err() ==> third == Err(value)
        },
)]
pub(super) fn refusal_after_invalid_and_grant<const CLASSES: usize>(
    limit: usize,
    invalid_class: usize,
    valid_class: usize,
    value: u64,
) -> Option<(Result<u32, u64>, Result<u32, u64>, Result<u32, u64>)> {
    if invalid_class < CLASSES || valid_class >= CLASSES {
        return None;
    }
    proof_decl! { let tracked construction; }
    let built = {
        proof_with! { Ghost(base), Tracked(initial) => Tracked(construction) }
        SizeClassPool::<CLASSES>::with_max_entries(limit)
    };
    if built.is_err() {
        return None;
    }
    let pool = built.unwrap();
    proof_decl! {
        let tracked (mut view, startup, _) = construction;
        let tracked start = startup.tracked_unwrap();
        pool.startup_custody(limit, base, view@, start);
        pool.started_class_walk(limit, base, view@, start, valid_class as nat);
        let tracked calls = pool.lifo.slot_actor_catalog();
        let tracked (_, mut issuer, _) = start.into_parts();
        let ghost bitmap = startup_bitmap_namespace(base);
        let tracked first_call = pool.slots.issue(&mut issuer, CreditRequest::Reserve, bitmap);
        let tracked first;
    }
    let a = {
        proof_with! { Tracked(&mut view), Ghost(bitmap), Tracked(first_call) => Tracked(first) }
        pool.slots.acquire::<CLASSES>(invalid_class, value)
    };
    proof_decl! {
        let tracked unspent = first.invalid.tracked_unwrap();
        let tracked second_call = pool.slots.issue(&mut issuer, CreditRequest::Reserve, bitmap);
        let tracked second_push = calls.public_call(Operation::Push(valid_class, second_call.key()));
        let tracked second;
    }
    let b = {
        proof_with! { Tracked(&mut view), Ghost(bitmap), Tracked(second_call) => Tracked(second) }
        pool.slots.acquire::<CLASSES>(valid_class, value)
    };
    proof! {
        if b.is_err() {
            pool.slots.unspent_refusal_bound(
                bitmap, &issuer, second.receipt.tracked_borrow(), &unspent,
            );
        }
    }
    let idx_b = b.unwrap();
    proof_decl! {
        let tracked second_receipt = second.receipt.tracked_unwrap();
        let tracked (_, second_checkout, _) = pool.authorize_checkout(
            idx_b, view@, second_push, second.checkout.tracked_unwrap(), valid_class, second_call.key(),
        );
        let tracked written_b;
    }
    {
        proof_with! { Tracked(&mut view), Tracked(second_checkout) => Tracked(written_b) }
        pool.slots.write(idx_b, value);
    }
    proof_decl! {
        let tracked (mut pub_b, _, _) = written_b;
        let tracked third_call = pool.slots.issue(&mut issuer, CreditRequest::Reserve, bitmap);
        let tracked third_push = calls.public_call(Operation::Push(valid_class, third_call.key()));
        let tracked third;
    }
    let c = {
        proof_with! { Tracked(&mut view), Ghost(bitmap), Tracked(third_call) => Tracked(third) }
        pool.slots.acquire::<CLASSES>(valid_class, value)
    };
    if let Ok(idx_c) = c {
        proof_decl! {
            let tracked third_receipt = third.receipt.tracked_unwrap();
            let tracked (_, third_checkout, _) = pool.authorize_checkout(
                idx_c, view@, third_push, third.checkout.tracked_unwrap(), valid_class, third_call.key(),
            );
            let tracked written_c;
        }
        {
            proof_with! { Tracked(&mut view), Tracked(third_checkout) => Tracked(written_c) }
            pool.slots.write(idx_c, value);
        }
        proof! {
            let tracked (pub_c, _, _) = written_c;
            pool.slots.unspent_distinct_grants(
                bitmap, &issuer, &second_receipt, &third_receipt, &unspent,
            );
            pool.slots.distinct_published(idx_b, idx_c, &mut pub_b, &pub_c);
        }
    } else {
        proof! {
            pool.slots.unspent_refusal_bound(
                bitmap, &issuer, third.receipt.tracked_borrow(), &unspent,
            );
        }
    }
    Some((a, b, c))
}

/// The first invocation keeps its physical checkout while the second
/// completes. Its later installation must win the first pop, even when
/// both callers submitted the same payload.
#[verus_verify]
#[verus_spec(out =>
    with Ghost(base): Ghost<int>, Tracked(initial): Tracked<ViewSeen>
    ensures out == (Some(first), Some(second)),
)]
pub(super) fn paused_checkout_publishes_above_the_intervening_push(
    first: u64,
    second: u64,
) -> (Option<u64>, Option<u64>) {
    proof_decl! { let tracked created; }
    let pool = {
        proof_with! { Ghost(base), Tracked(initial) => Tracked(created) }
        SizeClassPool::<2>::new()
    };
    proof_decl! {
        let ghost cap = SizeClassPool::<2>::DEFAULT_MAX_ENTRIES;
        let tracked (mut view, mut startup) = created;
        pool.project_started(cap, base, view@, startup);
        let ghost before_take = startup;
        let tracked access = startup.take_access();
        let tracked group = access.start_scope();
        let tracked (group, mut left) = group.fork();
        let tracked (group, mut right) = group.fork();
        pool.ready_after_take_access(cap, base, view@, before_take, startup);
        let ghost before = startup;
        let tracked call = pool.issue_credit(base, &mut startup, CreditRequest::Reserve);
        pool.ready_after_update(cap, base, view@, before, startup);
        let ghost start = view@;
        pool.project_ready_base(cap, base, start, startup);
        let tracked calls = pool.lifo.slot_actor_catalog();
        let tracked opened = left.open_push(calls, 0, call.key());
        let tracked admission;
    }
    let claimed = {
        proof_with! { Tracked(&mut view), Ghost(startup_bitmap_namespace(base)), Tracked(call) => Tracked(admission) }
        pool.slots.acquire::<2>(0, first)
    };
    proof! {
        if claimed.is_err() {
            pool.refusal_bound(base, &startup, admission.receipt.tracked_borrow());
            assert(false);
        }
    }
    let idx = claimed.unwrap();
    proof_decl! {
        let ghost parked = view@;
        pool.carry_ready(cap, base, start, parked, startup);
        let tracked (active, checkout, counter) = pool.authorize_checkout(
            idx, parked, opened, admission.checkout.tracked_unwrap(), 0, call.key(),
        );
        let ghost prior = active.key();
        right.pause(active);
        let ghost before = startup;
        let tracked peer = pool.issue_credit(base, &mut startup, CreditRequest::Reserve);
        pool.ready_after_update(cap, base, view@, before, startup);
        let tracked receipt;
    }
    let accepted = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut right), Tracked(peer) => Tracked(receipt) }
        pool.push(0, second)
    };
    proof_decl! {
        if accepted.is_err() {
            pool.refusal_bound(base, &startup, receipt.credit.tracked_borrow());
            assert(false);
        }
        assert(accepted == Ok(()));
        let ghost completed = receipt.publication.unwrap();
        assert(right.changes()((0, None)) == 1);
        completed.overlap(pool.slot_actor_id(), peer.key(), prior, Some(idx), 1);
        let ghost (id, clock, counts) = completed.counts();
        assert(prior < id < clock);
        let ghost sample = completed.head().unwrap();
        assert(sample.invocation == id && sample.ordinal == 0);
        assert(sample.calls.unfinished > 0 && sample.charged(cap as nat));
        assert(counts.bounded() && counts.unfinished > 0 && counts.returned > 0 && counts.published >= 1);
        assert(completed.pending_slot(prior) == Some(idx));
        let ghost (decided, pending, responses) = completed.decisions();
        assert(decided <= 2 && responses >= 1 && decided == pending + responses);
        let ghost (now, held, answered) = pool.during_decision(
            base, &startup, admission.pending.tracked_borrow(), receipt.publication.tracked_borrow().reading(receipt.credit.unwrap()),
        );
        assert(now == 2 && held == 1 && answered == 1);
        let tracked resumed = right.resume();
        assert(resumed == active);
        let ghost earlier = right.observation();
        left.follow(&right);
        checkout.lease.value_owner().seen_after(parked, view@);
        ThreadView::contains_trans(view@, parked, checkout.lease.released_view());
        checkout.link.point.get_timestamp_monotonic(view@, parked);
        assert(pool.slots.checked_out(idx, checkout, view@));
        let tracked posted;
    }
    {
        proof_with! {
            Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup),
            Tracked(&mut left), Tracked(checkout), Tracked(&resumed), Tracked(counter) => Tracked(posted)
        }
        pool.publish(0, idx, first);
    }
    proof_decl! {
        let tracked done = resumed.close(calls, 1);
        let tracked reading = pool.record_decision(base, &startup, 0, admission.receipt.tracked_borrow(),
            admission.pending.tracked_unwrap(), &done);
        let tracked latest = left.record_response(calls, call.key(), done, posted, reading, admission.receipt.unwrap());
        assert(latest.counts().0 == prior);
        let ghost later = left.observation();
        assert(later.revision > earlier.revision);
        let tracked group = group.join(right).join(left);
        let tracked mut access = group.finish();
        assert(later.revision == 2 && earlier.revision == 1);
        let ghost installed = access.order(0);
        assert(installed == later.orders[0]);
        assert(installed.drop_first() == earlier.orders[0]);
        assert(!earlier.orders[0].contains(idx));
        let ghost live = access.live_entries();
        assert(tally(live, (0, Some((idx as nat, latest.stamp(), first)))) == 1);
        assert(tally(live, (0, Some((completed.slot() as nat, completed.stamp(), second)))) == 1);
        assert(access.class_count(0) == 2);
        let ghost before = startup;
        let tracked rights = pool.issue_return_rights(base, &mut startup, 1);
        pool.ready_after_update(cap, base, view@, before, startup);
        let ghost before_pop = access;
        let tracked popped;
    }
    let a = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(rights) => Tracked(popped) }
        pool.pop(0)
    };
    proof_decl! {
        assert(a.is_some());
        assert(before_pop.ordered(0));
        assert(installed.len() == 2);
        assert(idx != completed.slot());
        assert(before_pop.class_slots(0).contains(idx as nat));
        assert(installed.contains(idx));
        if installed[0] != idx {
            assert(installed[1] == idx);
            assert(earlier.orders[0][0] == idx);
            assert(earlier.orders[0].contains(idx));
        }
        assert(a == Some(first));
        assert(popped.entry.unwrap().slot() == idx);
        assert(popped.entry.unwrap().stamp() == latest.stamp());
        assert(access.class_count(0) == 1);
        assert(before_pop.class_slots(0).contains(completed.slot() as nat));
        assert(installed.contains(completed.slot()));
        assert(installed[1] == completed.slot());
        assert(access.order(0)[0] == completed.slot());
        let ghost before = startup;
        let tracked rights = pool.issue_return_rights(base, &mut startup, 1);
        pool.ready_after_update(cap, base, view@, before, startup);
        let tracked popped;
    }
    let b = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(rights) => Tracked(popped) }
        pool.pop(0)
    };
    proof! {
        assert(b == Some(second));
        assert(popped.entry.unwrap().slot() == completed.slot());
        assert(popped.entry.unwrap().stamp() == completed.stamp());
        assert(access.class_count(0) == 0);
    }
    (a, b)
}
