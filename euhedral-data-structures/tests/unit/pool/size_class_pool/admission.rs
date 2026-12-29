// verus: proven
#![cfg(verus_keep_ghost)]
//! A checked-out slot consumes capacity even before the class head publishes it.

use super::super::available_slots::SlotCheckout;
use super::super::construction::startup_bitmap_namespace;
use super::super::value_slots::{CreditRequest, SlotActors};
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
        let tracked SlotCheckout { lease, link, actors } = first.checkout.tracked_unwrap();
        let tracked (_, actor) = first_push.authorize_push(calls, actors.actor, idx_a);
        let tracked first_checkout = SlotCheckout { lease, link, actors: SlotActors { actor, raw: actors.raw } };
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
        let tracked SlotCheckout { lease, link, actors } = second.checkout.tracked_unwrap();
        let tracked (_, actor) = second_push.authorize_push(calls, actors.actor, idx_b);
        let tracked second_checkout = SlotCheckout { lease, link, actors: SlotActors { actor, raw: actors.raw } };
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
        let tracked SlotCheckout { lease, link, actors } = second.checkout.tracked_unwrap();
        let tracked (_, actor) = second_push.authorize_push(calls, actors.actor, idx_b);
        let tracked second_checkout = SlotCheckout { lease, link, actors: SlotActors { actor, raw: actors.raw } };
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
            let tracked SlotCheckout { lease, link, actors } = third.checkout.tracked_unwrap();
            let tracked (_, actor) = third_push.authorize_push(calls, actors.actor, idx_c);
            let tracked third_checkout = SlotCheckout { lease, link, actors: SlotActors { actor, raw: actors.raw } };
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
