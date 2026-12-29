// verus: proven
#![cfg(verus_keep_ghost)]
//! Continuity from one claim to the next, including a guard moved before release.

use crate::sync::claim_cell::{
    ClaimCell, ClaimCursor, ClaimGuard, FailedRead, FlagRead, ReleaseOwner, ReleaseValue,
    ReleasedMessage, UnsharedClaimCell,
};
use euhedral_weak_memory::atomic_weak::full_fence::{Event, LocalOrder};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::invariant::create_open_invariant_credit;
use vstd::prelude::*;
use vstd::thread::IsThread;

type Attempt = (Ghost<Event>, IsThread, Option<FailedRead>);
type Unlock<T> = (
    Ghost<Event>,
    Ghost<Event>,
    IsThread,
    ViewSeen,
    ReleasedMessage,
    ReleaseValue<T>,
);

#[verus_verify]
#[verus_spec(_ =>
    with Ghost(previous): Ghost<T>, Tracked(cursor): Tracked<&mut Option<ClaimCursor<T>>> -> outcome: Tracked<Unlock<T>>
    requires
        guard.active(), guard.cell().wf(),
        *guard.payload_value() == previous,
        guard.cell().returning(*old(cursor), guard.claim_timestamp()),
        old(cursor).is_some(),
        guard.cell().valid(replacement),
        guard.cell().valid_release(replacement, Some(ReleaseOwner::standalone())),
    ensures
        final(cursor).is_some(),
        guard.cell().ready(final(cursor).unwrap(), outcome@.3@),
        final(cursor).unwrap()@.unwrap().1.unwrap().0@ == replacement,
        guard.cell().witnesses_release(outcome@.4, outcome@.0@),
        guard.cell().follows(Some((&outcome@.4, &outcome@.5)), outcome@.3@),
        final(cursor).unwrap()@.unwrap().0 == outcome@.4.element().stamp,
        outcome@.5@@ == replacement,
        guard.claim_timestamp() < final(cursor).unwrap()@.unwrap().0,
    opens_invariants any
)]
fn finish_elsewhere<T>(mut guard: ClaimGuard<'_, T>, replacement: T) {
    let borrowed = &*guard;
    proof! { assert(*borrowed == previous); }
    *guard = replacement;
    proof! { assert(*guard.payload_value() == replacement); }
    proof_decl! { let tracked released: Unlock<T>; }
    {
        proof_with! { Tracked(cursor) => Tracked(released) }
        guard.release_seq_cst();
    }
    proof_with! { |= Tracked(released) }
    ()
}

#[verus_verify]
#[verus_spec(_ =>
    opens_invariants any
)]
fn consecutive_claims<T>(initial: T, edited: T, replacement: T) {
    let mut cell = {
        proof_with! { Ghost(0) }
        ClaimCell::new(initial)
    };
    proof_decl! {
        let tracked (mut view, access) = cell.take_initial(initial);
        let tracked mut cursor = Some(access);
        let tracked first: Attempt;
    }
    let acquired = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursor), Tracked(None) => Tracked(first) }
        cell.try_claim()
    };
    proof! { assert(acquired.is_some()); }
    let mut guard = acquired.unwrap();
    let observed = &*guard;
    proof! { assert(*observed == initial); }
    *guard = edited;
    proof_decl! { let tracked released: Unlock<T>; }
    {
        proof_with! { Ghost(edited), Tracked(&mut cursor) => Tracked(released) }
        finish_elsewhere(guard, replacement);
    }
    proof_decl! { let tracked sampled: (FlagRead, ViewSeen); }
    let held = {
        proof_with! { Tracked(Some(released.3)), Tracked(Some(cursor.tracked_borrow())) => Tracked(sampled) }
        cell.is_claimed()
    };
    proof! {
        assert(!held);
        assert(sampled.0.element().1 == held);
        broadcast use euhedral_weak_memory::atomic_weak::group_view_history;
        cell.timestamp_monotone(released.3@, sampled.1@);
        assert(cell.ready(cursor.unwrap(), sampled.1@));
    }
    proof_decl! {
        let tracked mut next_view = sampled.1;
        let tracked second: Attempt;
    }
    let second_claim = {
        proof_with! { Tracked(&mut next_view), Tracked(&mut cursor), Tracked(None) => Tracked(second) }
        cell.try_claim()
    };
    proof! { assert(second_claim.is_some()); }
    let second_guard = second_claim.unwrap();
    proof_decl! { let ghost middle = second_guard.claim_timestamp(); }
    let recovered = &*second_guard;
    proof! { assert(*recovered == replacement); }
    proof_decl! { let tracked last: Unlock<T>; }
    {
        proof_with! { Tracked(&mut cursor) => Tracked(last) }
        second_guard.release_seq_cst();
    }
    proof_decl! {
        let tracked prior = Some((&released.4, &released.5));
        let tracked mut following = last.3;
        let tracked later: Attempt;
    }
    let later_claim = {
        proof_with! { Tracked(&mut following), Tracked(&mut cursor), Tracked(prior) => Tracked(later) }
        cell.try_claim()
    };
    let later_guard = later_claim.unwrap();
    proof_decl! { let tracked check = create_open_invariant_credit(); }
    proof! {
        let tracked other = cell.intervening_claim(check, &released.4, Some(&later_guard), None);
        assert(other.element() == (middle, true));
    }
    proof_decl! { let tracked returned: Unlock<T>; }
    {
        proof_with! { Tracked(&mut cursor) => Tracked(returned) }
        later_guard.release_seq_cst();
    }
    proof! {
        assert(cursor.unwrap()@.unwrap().1.unwrap().0@ == replacement);
        cell.take_back(cursor.tracked_unwrap(), returned.3);
        assert(cell.exclusive_value() == replacement);
        cell.lend_again();
        assert(cell.initial(replacement));
    }
    proof_decl! {
        let tracked (mut resumed, restored) = cell.take_initial(replacement);
        let tracked mut third_access = Some(restored);
        let tracked third: Attempt;
    }
    let third_claim = {
        proof_with! { Tracked(&mut resumed), Tracked(&mut third_access), Tracked(None) => Tracked(third) }
        cell.try_claim()
    };
    proof! { assert(third_claim.is_some()); }
    let third_guard = third_claim.unwrap();
    let after_lend = &*third_guard;
    proof! { assert(*after_lend == replacement); }
    proof_decl! { let tracked finish: Unlock<T>; }
    {
        proof_with! { Tracked(&mut third_access) => Tracked(finish) }
        third_guard.release_seq_cst();
    }
    proof! {
        cell.take_back(third_access.tracked_unwrap(), finish.3);
        assert(cell.exclusive_value() == replacement);
    }
}

#[verus_verify]
#[verus_spec(_ =>
    opens_invariants any
)]
fn shared_claim<T>(value: T, next: T) {
    let mut cell = {
        proof_with! { Ghost(0) }
        ClaimCell::new(value)
    };
    proof_decl! {
        let tracked (mut view, cursor) = cell.take_initial(value);
        let tracked mut access = Some(cursor);
        let tracked first: Attempt;
    }
    let first_claim = {
        proof_with! { Tracked(&mut view), Tracked(&mut access), Tracked(None) => Tracked(first) }
        cell.try_claim()
    };
    let mut guard = first_claim.unwrap();
    *guard = next;
    proof_decl! { let tracked released: Unlock<T>; }
    {
        proof_with! { Tracked(&mut access) => Tracked(released) }
        guard.release_seq_cst();
    }
    proof_decl! {
        let tracked credit = create_open_invariant_credit();
        cell.share_access(credit, access.tracked_take());
        view = released.3;
        let tracked prior = Some((&released.4, &released.5));
        let tracked result: Attempt;
    }
    let claim = {
        proof_with! { Tracked(&mut view), Tracked(&mut access), Tracked(prior) => Tracked(result) }
        cell.try_claim()
    };
    proof_decl! { let tracked check = create_open_invariant_credit(); }
    if claim.is_some() {
        let held = claim.unwrap();
        proof! {
            if *held.payload_value() != next {
                let tracked other = cell.intervening_claim(check, &released.4, Some(&held), None);
                assert(other.element().1 && other.element().0 < held.claim_timestamp());
            }
            assert(claim.unwrap().active());
            assert(*claim.unwrap().payload_value() == next
                || claim.unwrap().claim_timestamp() > released.4.element().stamp + 1);
        }
    } else {
        proof! {
            assert(result.2.is_some());
            assert(result.2.unwrap().element() > released.4.element().stamp);
            assert(cell.witnesses_failure(result.2.unwrap(), result.0@));
            cell.failure_witness_identity(result.2.unwrap(), result.0@);
            let tracked other = cell.intervening_claim(
                check, &released.4, None, Some(result.2.tracked_borrow()),
            );
            assert(other.element().1 && other.element().0 <= result.2.unwrap().element());
        }
    }
}

#[verus_verify]
fn share_after_initial_release<T>(initial: T, replacement: T) {
    let mut fresh = UnsharedClaimCell::new(initial, verus_exec_expr! { Ghost(0int) });
    let mut order = LocalOrder::begin();
    proof_decl! {
        let tracked mut view = ViewSeen::new();
    }
    let (mut guard, _, _) = verus_exec_expr! { fresh.claim_first(&mut order, Tracked(&mut view)) };
    proof! {
        assert(*guard.payload_value() == initial);
    }
    *guard = replacement;
    proof! {
        assert(*guard.payload_value() == replacement);
    }
    proof_decl! {
        let tracked rel: Unlock<T>;
    }
    {
        proof_with! { Tracked(&mut None) => Tracked(rel) }
        guard.release_seq_cst();
    }
    let cell = fresh.into_shared();
    proof! { assert(cell.shared_access()); }
}
