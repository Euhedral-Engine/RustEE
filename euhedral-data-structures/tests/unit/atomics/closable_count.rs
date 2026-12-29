// verus: proven
#![cfg(verus_keep_ghost)]
//! A failed empty close preserves the count. Entering a closed count still creates a debt.

use crate::atomics::{ClosableCount, CountCursor, CountMachine, Leaving, LeavingHandle};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::invariant::create_open_invariant_credit;
use vstd::prelude::*;

type Start = (CountMachine::state_at, ViewSeen, Option<CountCursor>);
type Admission = (CountMachine::entries_multiset, CountMachine::joined);
type Closing = (
    CountMachine::state_at,
    Result<CountMachine::closed_if_empty, CountMachine::close_if_empty_rights>,
    Option<CountMachine::closed_at>,
);

#[verus_verify]
fn empty_close_and_balanced_entries() {
    proof_decl! { let tracked start: Start; }
    let mut count = {
        proof_with! { Ghost(0), Ghost(1), Ghost(2), Ghost(true) => Tracked(start) }
        ClosableCount::new()
    };
    proof_decl! { let tracked (_, mut view, mut cursor) = start; }
    let initial = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursor), Ghost(None), Tracked(None), Tracked(None) => _ }
        count.count()
    };
    proof! { assert(initial == 0); }
    let closed = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursor), Ghost(None), Tracked(None) => _ }
        count.is_closed()
    };
    proof! { assert(!closed); }
    proof_decl! {
        let tracked right = count.enter_right(create_open_invariant_credit());
        let tracked in_open: Admission;
    }
    let entered = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursor), Ghost(None), Tracked(None), Tracked(right) => Tracked(in_open) }
        count.enter()
    };
    proof! { assert(entered); }
    proof_decl! {
        let ghost occupied = cursor.unwrap()@;
        let tracked close = count.close_if_empty_right(create_open_invariant_credit());
        let tracked missed: Closing;
    }
    let busy = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursor), Ghost(None), Tracked(None), Tracked(None), Tracked(close) => Tracked(missed) }
        count.close_if_empty()
    };
    proof! {
        assert(!busy && missed.1.is_err());
        assert(cursor.unwrap()@ == occupied);
    }
    let one = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursor), Ghost(None), Tracked(None), Tracked(None) => _ }
        count.count()
    };
    proof! { assert(one == 1); }
    {
        proof_with! { Tracked(&mut view), Tracked(&mut cursor), Tracked(in_open.0) => _ }
        count.leave(1);
    }
    proof_decl! {
        let tracked retry = missed.1.tracked_unwrap_err();
        let tracked sealed: Closing;
    }
    let won = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursor), Ghost(None), Tracked(None), Tracked(None), Tracked(retry) => Tracked(sealed) }
        count.close_if_empty()
    };
    proof! { assert(won && sealed.1.is_ok()); }
    proof_decl! {
        let tracked another = count.close_if_empty_right(create_open_invariant_credit());
    }
    let repeated = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursor), Ghost(None), Tracked(None), Tracked(None), Tracked(another) => _ }
        count.close_if_empty()
    };
    proof! { assert(!repeated); }
    proof_decl! {
        let tracked after = count.enter_right(create_open_invariant_credit());
        let tracked in_closed: Admission;
    }
    let accepted = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursor), Ghost(None), Tracked(None), Tracked(after) => Tracked(in_closed) }
        count.enter()
    };
    proof! { assert(!accepted && in_closed.0.multiset().len() == 1); }
    let debt = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursor), Ghost(None), Tracked(None), Tracked(None) => _ }
        count.count()
    };
    proof! { assert(debt == 1); }
    {
        proof_with! { Tracked(&mut view), Tracked(&mut cursor), Tracked(in_closed.0) => _ }
        count.leave(1);
    }
    let empty = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursor), Ghost(None), Tracked(None), Tracked(None) => _ }
        count.count()
    };
    proof! { assert(empty == 0); }
    let remains_closed = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursor), Ghost(None), Tracked(None) => _ }
        count.is_closed()
    };
    proof! { assert(remains_closed); }
    proof_decl! { let tracked credit = create_open_invariant_credit(); }
    proof! {
        count.share(credit, cursor.tracked_take(), view@);
        assert(count.shared());
    }
    proof_decl! { let tracked observed = sealed.2.tracked_unwrap(); }
    proof! {
        broadcast use euhedral_weak_memory::atomic_weak::group_view_history;
        assert(view@.contains(observed.element().1));
    }
    let shared = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursor), Ghost(Some(observed.element())), Tracked(Some(&observed)) => _ }
        count.is_closed()
    };
    proof! { assert(shared); }
}

#[verus_verify]
fn close_with_an_outstanding_entry() {
    proof_decl! { let tracked start: Start; }
    let count = {
        proof_with! { Ghost(0), Ghost(1), Ghost(2), Ghost(true) => Tracked(start) }
        ClosableCount::new()
    };
    proof_decl! {
        let tracked (_, mut view, mut cursor) = start;
        let tracked right = count.enter_right(create_open_invariant_credit());
        let tracked held: Admission;
    }
    let entered = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursor), Ghost(None), Tracked(None), Tracked(right) => Tracked(held) }
        count.enter()
    };
    proof! { assert(entered); }
    {
        proof_with! { Tracked(&mut view), Tracked(&mut cursor) => _ }
        count.close();
    }
    let occupied = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursor), Ghost(None), Tracked(None), Tracked(None) => _ }
        count.count()
    };
    proof! { assert(occupied == 1); }
    {
        proof_with! { Tracked(&mut view), Tracked(&mut cursor), Tracked(held.0) => _ }
        count.leave(1);
    }
    let closed = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursor), Ghost(None), Tracked(None) => _ }
        count.is_closed()
    };
    proof! { assert(closed && cursor.unwrap()@.unwrap().2 == 0); }
}

#[verus_verify]
fn shared_guard_releases_each_entry_once() {
    let count = ClosableCount::default();
    proof_decl! {
        let tracked mut view = ViewSeen::new();
        let tracked right = count.enter_right(create_open_invariant_credit());
        let tracked entered_tokens: Admission;
        let tracked mut guard: LeavingHandle;
    }
    proof! { count.shared_access(view@); }
    {
        proof_with! { Tracked(&mut view), Tracked(&mut None), Ghost(None), Tracked(None), Tracked(right) => Tracked(entered_tokens) }
        count.enter();
    }
    let leaving = {
        proof_with! { Ghost(3) => Tracked(guard) }
        Leaving::new(&count)
    };
    {
        proof_with! { Tracked(entered_tokens.0), Tracked(&mut guard) }
        leaving.add(1);
    }
    let held = {
        proof_with! { Tracked(&guard) }
        leaving.held()
    };
    proof! { assert(held == 1); }
    proof_decl! {
        let tracked first: CountMachine::left;
        let tracked repeated: CountMachine::left;
    }
    {
        proof_with! { Tracked(&mut view), Tracked(&mut guard) => Tracked(first) }
        leaving.leave_now();
    }
    {
        proof_with! { Tracked(&mut view), Tracked(&mut guard) => Tracked(repeated) }
        leaving.leave_now();
    }
    proof! {
        assert(first.count() == 1 && repeated.count() == 0);
        assert(guard@.0 == 0);
    }
}
